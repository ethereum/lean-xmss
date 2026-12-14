#!/usr/bin/env python3
"""The EVM verifier of leanXMSS, its embeddable bytecode, Solidity library, tests, and exact gas bounds.

    python3 evm/gen.py                 generates sources, compiles & links bytecode via solc, and writes tests
    python3 evm/gen.py --measure       runs `forge test` and writes gas.json (cross-checked against static gas proof)

The scheme is xmss.py's: hash values, the public parameter P and the randomizer R of 20 bytes; every tweakable hash
is Keccak-256(P || ADRSc || payload) truncated to 20 bytes, ADRSc FIPS 205's 22-byte compressed address; one tree of
height 32 over WOTS+C one-time keys of 80 chains of length 4 whose digits sum to 160; messages of 40 bytes, signatures
of 2,260 bytes, and an explicit 32-bit leaf index `e`. Every key and signature here is made and checked by xmss.py, run
with pycryptodome's Keccak-256 and hashlib's SHAKE256 in place of its pure-Python sponge.

The canonical EVM verifier is a legal Yul program (`yul/LeanXmssCore.yul`) compiled directly with pinned `solc 0.8.39`
(`--standard-json`, prague, optimizer runs 1,000,000, no CBOR metadata, no bytecode hash) without Foundry. It reserves
five inert `JUMPDEST` bytes at entry (`verbatim_0i_0o(hex"5b5b5b5b5b")`) and ends with ordinary `return(0, 32)`. At
build time, a checked instruction-boundary linker replaces the unique 4-byte `PUSH1 32; PUSH0; RETURN` epilogue at
equal width with `PUSH2 (4 + len(V)); JUMP` and strips bytes 0..3, yielding `bytecode/leanxmss.hex` (`V`, starting with
`0x5b` at PC = 4 and exiting strictly to the host continuation `JUMPDEST` at `PC = 4 + len(V)` with stack `[]`).

Any host contract (the EIP-8483 system contracts in `ethereum/sys-asm`, standalone `LeanXmssStandalone`, or test
wrappers) places a 4-byte `PUSH2 @dispatch; JUMP` at PC = 0..3, embeds `V` verbatim at PC = 4, places its continuation
`JUMPDEST` at `PC = 4 + len(V)`, writes `(sig_offset, root, P, e, m0, m1)` to `mem[0x20..0xc0]`, and jumps to PC = 4;
`V` writes `1` (valid) or `0` (invalid) to `mem[0x00]` and jumps to `4 + len(V)` with an empty stack, touching only
memory `[0x00, 0x6e0)`.

`yul/LeanXmssStandalone.yul` is compiled with inert `JUMPDEST` padding and linked to embed `V` verbatim at PC = 4,
the 5-byte continuation `JUMPDEST; PUSH1 32; PUSH0; RETURN` at `4 + len(V)`, and `PUSH2 0x0004; JUMP` at the call site.
Solidity consumers interact with this exact audited runtime via `src/ILeanXmss.sol` (STATICCALL interface),
`src/LeanXmss.sol` (typed internal library pinning `RUNTIME_CODEHASH`), and `src/LeanXmssDeployer.sol` (minimal
initcode deployer returning `ILeanXmss`).

A static Prague EVM bytecode analyzer in this file structurally proves pass independence and exact worst-case gas bounds
over all 80-digit codewords summing to 160 directly from the emitted bytecode (re-run inside `scripts/check.py` without
Foundry), and `--measure` cross-checks those bounds empirically against `forge test` on 1,024 signatures and rejected
calls.
"""

from fractions import Fraction
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tomllib

from Crypto.Hash import keccak

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, "..", "scripts")]
import scheme
import xmss

calls = 0       # the Keccak-256 calls xmss.py has made


def check(cond, msg="invariant failed"):
    """Validation check that cannot be stripped by `python -O`."""
    if not cond:
        raise ValueError(msg)


def K(data):
    return keccak.new(digest_bits=256, data=data).digest()


def counted(data):
    global calls
    calls += 1
    return K(data)


# xmss.py's sponges, fast: its functions look the names up at every call
xmss.keccak256 = counted
xmss.shake256 = lambda data, length: hashlib.shake_256(data).digest(length)

N, V, W, T, H, SIG = xmss.N, xmss.V, xmss.W, xmss.T, xmss.H, xmss.SIG
check((N, V, W, T, H, xmss.MSG_LEN, SIG) == (scheme.N, scheme.CHAINS, scheme.CHAIN_LENGTH, scheme.TARGET_SUM,
                                              scheme.H, scheme.MESSAGE, scheme.SIZE), "scheme/xmss parameter mismatch")
DB = W.bit_length() - 1             # bits of a digit
PER = 8 // DB                       # digits per byte
check(W == 1 << DB and V * DB == 8 * N and 32 < xmss.MSG_LEN <= 64 and PER == 4, "unsupported WOTS parameters")
TAIL = xmss.MSG_LEN - 32            # 8: the bytes of the message in m1

SOLC_VERSION = "0.8.39"
SOLC_COMMIT = "0.8.39+commit.ce47f2c8"
EVM_VERSION = "prague"
OPTIMIZER_RUNS = 1000000

SIG_AT = scheme.CALLDATA_HEAD       # 0xe4: the signature in standalone ABI calldata
RAW_CALLDATA = 2 * N + 4 + xmss.MSG_LEN + SIG  # 2,344: key (40) || BE32(e) (4) || message (40) || signature (2,260)
SELECTOR = int.from_bytes(K(b"verify(bytes32,bytes32,uint32,bytes32,bytes32,bytes)")[:4], "big")

# Memory map of LeanXmssCore.yul (single chain-step buffer at 0x00, leaf buffer at 0x60; no return slot)
AD = N                              # 0x14: 22-byte compressed address (ADRSc)
PL = N + 22                         # 0x2a: hash payload start
SECOND = PL + N                     # 0x3e: second child of a tree node
STEP = PL + N                       # 0x3e: bytes hashed by a chain step
PAIR = PL + 2 * N                   # 0x52: bytes hashed by a tree node
CHAIN_AT = AD + 17                  # 0x25: low byte of ADRSc word2 (chain index 0..79)
STEP_AT = AD + 21                   # 0x29: low byte of ADRSc word3 (chain position 0..2)
LEAF = 0x60                         # 0x60: one-time public key hash input P || ADRSc(WOTS_PK, e) || 80 ends
LEAF_ENDS = LEAF + PL               # 0x8a: start of the 80 chain ends (last write 0x6b6..0x6d6)
LEAF_LEN = PL + N * V               # 0x66a: 1,642 bytes
DIGEST = 3 * N + len(xmss.FRAME) + xmss.MSG_LEN + 4         # 0x7c: 124 bytes
MEMORY_END = -(-(LEAF_ENDS + N * (V - 1) + 32) // 32) * 32  # 0x6e0: highest memory byte accessed (32-byte rounded)
ENTRY_PC = 4                        # fixed entry JUMPDEST PC after the 4-byte host trampoline
WARM_CALL_GAS = 100                 # EIP-2929 warm account access cost for STATICCALL
STANDALONE_CONTINUATION = bytes.fromhex("5b60205ff3")       # JUMPDEST; PUSH1 32; PUSH0; RETURN (5 bytes)

check(AD + 32 > PL and LEAF >= PAIR - N + 32 and LEAF >= PL + 32 and W == 4 and V <= 256 and V % PER == 0)
check((PL & N) == 0 and (PL ^ N) == SECOND, "branchless Merkle XOR invariant failed")
check(MEMORY_END == 0x6e0 and MEMORY_END % 32 == 0)
check(len(xmss.FRAME) <= 32 and DIGEST == 0x7c and H == 32)
check(max(xmss.CHAIN, xmss.WOTS_PK, xmss.TREE) < 256)


def _canonical_codeword_digits():
    """Deterministic valid codeword of V digits summing to T (used for structural probing)."""
    q, r = divmod(T, W - 1)
    ds = [W - 1] * q + ([r] if r else []) + [0] * (V - q - (1 if r else 0))
    check(len(ds) == V and sum(ds) == T, "canonical codeword mismatch")
    return ds


def digit(d, i):
    """Digit i of the word d, as xmss.digits reads the digest: two bits, the most significant digit of a byte first."""
    return (d >> (256 - DB * (i + 1))) & (W - 1)


def ones(lane, count, at=0):
    """`count` ones, one at the bottom of each lane of `lane` bits, from bit `at` up."""
    return sum(1 << (at + lane * i) for i in range(count))


def digit_sum():
    """The sum of the V digits of DB bits (the first N bytes of word `d`) in lanes: Yul statements setting `x`,
    the Yul expression of the sum, and the same computation in Python over 256-bit words."""
    check(DB == 2 and N * 4 * (W - 1) < 256)
    shift = 256 - 8 * N
    m2, m4, one = ones(8, N) * 0x33, ones(8, N) * 0x0f, ones(8, N)
    fold = [
        f"let x := shr({shift}, d)",
        f"x := add(and(x, {m2:#x}), and(shr(2, x), {m2:#x}))",
        f"x := and(add(x, shr(4, x)), {m4:#x})",
    ]
    total = f"byte({32 - N}, mul(x, {one:#x}))"

    def py(d):
        word = (1 << 256) - 1
        x = d >> shift
        x = ((x & m2) + ((x >> 2) & m2)) & word
        x = ((x + (x >> 4)) & m4) & word
        return (((x * one) & word) >> (8 * (N - 1))) & 0xff
    return fold, total, py


def plain_sum(d):
    """The sum of the V digits of `d`, one by one, as xmss.digits reads them."""
    return sum(digit(d, i) for i in range(V))


def digit_patterns():
    """Words to check the sum of the digits on: for each byte of the code, its 256 values, the other digits all 0,
    all 3, alternately 3 and 0, or those of a hash, the bits past the code all 0 or all 1; and words of hashes."""
    tail = (1 << (256 - 8 * N)) - 1
    code = ~tail & ((1 << 256) - 1)
    bases = [0, code, ones(4, 64) * 3 & code] + [int.from_bytes(K(bytes([i])), "big") for i in range(2)]
    for base in bases:
        for word in (base & code, (base & code) | tail):
            for at in range(248, 248 - 8 * N, -8):
                for x in range(256):
                    yield (word & ~(255 << at)) | (x << at)
    for i in range(4096):
        yield int.from_bytes(K(b"digits" + i.to_bytes(4, "big")), "big")


def foundry_settings():
    """Verifies evm/foundry.toml `[profile.default]` matches all pinned compiler and isolation settings."""
    with open(os.path.join(HERE, "foundry.toml"), "rb") as f:
        cfg = tomllib.load(f)
    prof = cfg.get("profile", {}).get("default", {})
    solc = prof.get("solc")
    evm_version = prof.get("evm_version")
    opt = prof.get("optimizer")
    runs = prof.get("optimizer_runs")
    via_ir = prof.get("via_ir")
    cbor = prof.get("cbor_metadata")
    bhash = prof.get("bytecode_hash")
    isolate = prof.get("isolate")
    check(solc == SOLC_VERSION and evm_version == EVM_VERSION
          and opt is True and type(runs) is int and runs == OPTIMIZER_RUNS
          and via_ir is True and cbor is False and bhash == "none" and isolate is False,
          f"foundry.toml [profile.default] mismatch: solc={solc!r}, evm={evm_version!r}, opt={opt!r}, "
          f"runs={runs!r}, via_ir={via_ir!r}, cbor={cbor!r}, bytecode_hash={bhash!r}, isolate={isolate!r}")
    return solc, evm_version


# ---------------------------------------------------------------- direct solc compilation (no Foundry required)

def _check_solc_binary(path):
    if not path or not os.path.isfile(path) or not os.access(path, os.X_OK):
        return None
    run = subprocess.run([path, "--version"], capture_output=True, text=True)
    if run.returncode != 0:
        return None
    m = re.search(r"Version:\s*(\S+)", run.stdout)
    return m.group(1) if m else ""


def find_solc():
    """Finds the pinned solc binary (`SOLC_COMMIT`). Fails fast if `$SOLC` is set explicitly and invalid;
    otherwise searches PATH and cached svm directories."""
    explicit = os.environ.get("SOLC")
    if explicit:
        ver = _check_solc_binary(explicit)
        check(ver is not None and ver.startswith(SOLC_COMMIT),
              f"SOLC={explicit!r} is missing or wrong version (saw {ver!r}, expected prefix {SOLC_COMMIT!r})")
        return explicit, ver

    candidates = []
    which = shutil.which("solc")
    if which:
        candidates.append(which)
    xdg = os.environ.get("XDG_DATA_HOME")
    if xdg:
        candidates.append(os.path.join(xdg, "svm", SOLC_VERSION, f"solc-{SOLC_VERSION}"))
    candidates.extend([
        os.path.expanduser(f"~/.local/share/svm/{SOLC_VERSION}/solc-{SOLC_VERSION}"),
        os.path.expanduser(f"~/.svm/{SOLC_VERSION}/solc-{SOLC_VERSION}"),
    ])
    seen = set()
    versions = []
    for path in candidates:
        if not path or path in seen:
            continue
        seen.add(path)
        ver = _check_solc_binary(path)
        if ver is None:
            continue
        if ver.startswith(SOLC_COMMIT):
            return path, ver
        versions.append((path, ver))
    raise RuntimeError(
        f"solc {SOLC_COMMIT} not found (checked PATH and svm caches; saw {versions}). "
        f"Install solc {SOLC_VERSION} or set SOLC=/path/to/solc-{SOLC_VERSION}."
    )


def compile_yul(name, yul_src):
    """Compiles a Yul object directly with pinned `solc --standard-json` on stdin (no Foundry dependency)."""
    solc_bin, solc_full_ver = find_solc()
    std_input = {
        "language": "Yul",
        "sources": {f"{name}.yul": {"content": yul_src}},
        "settings": {
            "evmVersion": EVM_VERSION,
            "optimizer": {
                "enabled": True,
                "runs": OPTIMIZER_RUNS,
                "details": {"yul": True},
            },
            "metadata": {
                "appendCBOR": False,
                "bytecodeHash": "none",
            },
            "outputSelection": {
                "*": {"*": ["evm.bytecode.object"]}
            },
        },
    }
    run = subprocess.run([solc_bin, "--standard-json"], input=json.dumps(std_input),
                         capture_output=True, text=True)
    check(run.returncode == 0, f"solc failed: {run.stderr[-2000:]}")
    out = json.loads(run.stdout)
    errs = [e for e in out.get("errors", []) if e.get("severity") == "error"]
    check(not errs, f"solc errors compiling {name}: {errs}")
    obj = out["contracts"][f"{name}.yul"][name]["evm"]["bytecode"]["object"]
    check(bool(obj) and len(obj) % 2 == 0, f"empty or odd-length bytecode for {name}")
    return bytes.fromhex(obj), solc_full_ver


# ---------------------------------------------------------------- Yul sources & checked build-time linker

def core_yul_source():
    """The canonical Yul verifier (`yul/LeanXmssCore.yul`).

    Uses only legal Yul control flow: five inert JUMPDEST bytes at PC = 0..4 and ordinary `return(0, 32)` at exit.
    The build-time linker replaces the unique 4-byte `PUSH1 32; PUSH0; RETURN` epilogue at equal width with
    `PUSH2 (4 + len(V)); JUMP` and strips bytes 0..3 so `V` starts with `JUMPDEST` at PC = 4 and returns cleanly to
    the host continuation `JUMPDEST` immediately after `V` (PC = 4 + len(V)) with an empty stack.
    """
    FRAME = xmss.FRAME
    M_AT = 3 * N + len(FRAME)                               # 0x50
    shift_hash = 256 - 8 * N                                # 96
    shift_tail = 256 - 8 * TAIL                             # 192
    fold, total, py = digit_sum()
    check(all(py(x) == plain_sum(x) for x in digit_patterns()), "lane digit sum disagrees with plain sum")
    fold_str = "\n                ".join(fold)

    # Aligned-split ADRSc packing for N = 20:
    # word0 (0x00) = P (20) || 0^9 || typ (1) || BE16(e >> 16) (2)
    # word1 (0x20) = BE16(e & 0xffff) (2) || BE32(word2) (4) || BE32(word3) (4) || 0^22
    check(N == 20, "aligned-split ADRSc packing assumes N == 20")
    for e in (0, 1, 677, 0x12345678, 0x9abcdef0, 2**32 - 1):
        for typ in (xmss.CHAIN, xmss.WOTS_PK):
            w0 = (typ << 16) | (e >> 16)
            w1 = (e & 0xffff) << 240
            packed = w0.to_bytes(12, "big") + w1.to_bytes(32, "big")[:10]
            check(packed == xmss.adrs(typ, e), "chain/wots_pk address packing mismatch")
        check((xmss.TREE << 16).to_bytes(12, "big") + bytes(2) == xmss.adrs(xmss.TREE, 0)[:14], "tree head mismatch")
        parent = e >> 1
        for z in (1, 16, H):
            w_zp = ((z << 32) | parent) << 192
            check(w_zp.to_bytes(32, "big")[:8] == xmss.adrs(xmss.TREE, 0, z, parent)[14:], "tree word2/word3 mismatch")

    chains4 = ""
    for j in range(PER):
        off = N * j
        lo = 0x40 >> (DB * j)
        hi = 0x80 >> (DB * j)
        c_at = "cd" if j == 0 else f"add(cd, {off})"
        o_at = "out" if j == 0 else f"add(out, {off})"
        idx = "i" if j == 0 else f"add(i, {j})"
        chains4 += f"""                {{
                    let v := calldataload({c_at})
                    if and(n3, {lo:#x}) {{
                        mstore8({CHAIN_AT:#x}, {idx})
                        mstore({PL:#x}, v)
                        if and(nb, {hi:#x}) {{
                            if and(nb, {lo:#x}) {{ mstore8({STEP_AT:#x}, 0) mstore({PL:#x}, keccak256(0, {STEP:#x})) }}
                            mstore8({STEP_AT:#x}, 1) mstore({PL:#x}, keccak256(0, {STEP:#x}))
                        }}
                        mstore8({STEP_AT:#x}, {W - 2})
                        v := keccak256(0, {STEP:#x})
                    }}
                    mstore({o_at}, v)
                }}
"""

    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py. leanXMSS: {scheme.BITS} bits (hash values of {N} bytes), tree height {H};
// WOTS+C {V} chains of length {W}, target sum {T}.
//
// Embeddable position-anchored verifier subroutine (entry JUMPDEST at PC = {ENTRY_PC:#x}).
// Host layout:
//   [0x0000 .. 0x0003]        PUSH2 @dispatch ; JUMP          (4 bytes: 61 hi lo 56)
//   [0x0004 .. 0x0004+|V|-1]  evm/bytecode/leanxmss.hex       (verbatim, starts with 5b, jumps to 4 + |V|)
//   [0x0004+|V|]              JUMPDEST                        (host continuation; reads mem[0x00])
//   [dispatch .. end]         JUMPDEST ... PUSH1 4 ; JUMP
//
// Calling convention (stack [] on entry and exit; memory used [0x00, {MEMORY_END:#x})):
//   in  mem[0x20] = sig_offset (calldata offset of {SIG}-byte signature)
//   in  mem[0x40] = root       ({N} bytes left-aligned; low {32 - N} bytes masked internally)
//   in  mem[0x60] = P          ({N} bytes left-aligned; low {32 - N} bytes masked internally)
//   in  mem[0x80] = e          (uint32 leaf index in low 4 bytes; high 28 bytes masked internally)
//   in  mem[0xa0] = m0         (message bytes 0..31)
//   in  mem[0xc0] = m1         (message bytes 32..{xmss.MSG_LEN - 1} left-aligned; low {32 - TAIL} bytes masked internally)
//   out mem[0x00] = 1 if valid, 0 if invalid
//
// Build-time link (evm/gen.py): bytes 0..3 of the 5-byte inert JUMPDEST prefix are stripped, and the unique
// 4-byte `PUSH1 0x20; PUSH0; RETURN` epilogue is replaced at equal width with `PUSH2 (4 + |V|); JUMP`.
object "LeanXmssCore" {{
    code {{
        // 5 inert JUMPDEST bytes: no control flow crosses verbatim. Bytes 0..3 are stripped at link time.
        verbatim_0i_0o(hex"5b5b5b5b5b")

        mstore(0x00, verify(
            mload(0x20),
            shl({shift_hash}, shr({shift_hash}, mload(0x40))),
            shl({shift_hash}, shr({shift_hash}, mload(0x60))),
            and(mload(0x80), 0xffffffff),
            mload(0xa0),
            shl({shift_tail}, shr({shift_tail}, mload(0xc0)))
        ))
        // Linked at equal width (4 bytes) to `PUSH2 (4 + |V|); JUMP`.
        return(0, 32)

        function verify(sigOff, root, P, e, m0, m1) -> ok {{
            // Digest: Keccak-256(R | P | root | FRAME | m0 | m1[0:{TAIL}] | BE32(e))
            mstore(0x00, calldataload(sigOff))
            mstore({N:#x}, P)
            mstore({2 * N:#x}, root)
            mstore({3 * N:#x}, {int.from_bytes(FRAME.ljust(32, bytes(1)), "big"):#x})
            mstore({M_AT:#x}, m0)
            mstore({M_AT + 32:#x}, or(m1, shl({256 - 8 * TAIL - 32}, e)))
            let d := keccak256(0, {DIGEST:#x})

            // Codeword check: sum of the {V} 2-bit digits of the first {N} bytes of d equals {T}.
            {{
                {fold_str}
                if iszero(eq({total}, {T})) {{ leave }}
            }}

            // Chain scratch at 0x00..{STEP:#x} and one-time key input at {LEAF:#x}..{LEAF + LEAF_LEN:#x}.
            // word0 = P (20) || 0^9 || typ (1) || BE16(e >> 16) (2); word1 = BE16(e & 0xffff) (2) || BE32(word2) || BE32(word3).
            let peHi := or(P, shr(16, e))
            let eLo := shl(240, e)
            mstore(0x00, peHi)
            mstore(0x20, eLo)
            mstore({LEAF:#x}, or(peHi, {xmss.WOTS_PK << 16:#x}))
            mstore({LEAF + 0x20:#x}, eLo)

            let cd := add(sigOff, {N})
            let out := {LEAF_ENDS:#x}
            for {{ let i := 0 }} lt(i, {V}) {{ i := add(i, {PER}) }} {{
                let b := byte(shr(2, i), d)
                let n3 := not(and(b, shr(1, b)))
                let nb := not(b)
{chains4}                cd := add(cd, {N * PER})
                out := add(out, {N * PER})
            }}

            // One-time public key: Keccak-256(P | ADRSc(WOTS_PK, e) | the {V} ends)
            let h := keccak256({LEAF:#x}, {LEAF_LEN:#x})

            // Merkle path: {H} levels; cd now points at sigOff + {N + N * V} (the siblings).
            mstore(0x00, or(P, {xmss.TREE << 16:#x}))
            mstore(0x20, 0)
            for {{ let z := 1 }} lt(z, {H + 1}) {{ z := add(z, 1) }} {{
                let parent := shr(1, e)
                mstore({AD + 14:#x}, shl(192, or(shl(32, z), parent)))
                let s := mul(and(e, 1), {N})
                mstore(xor({PL:#x}, s), h)
                calldatacopy(xor({SECOND:#x}, s), cd, {N})
                h := keccak256(0, {PAIR:#x})
                e := parent
                cd := add(cd, {N})
            }}

            ok := iszero(shr({shift_hash}, xor(h, root)))
        }}
    }}
}}
"""


def standalone_yul_source(core_len):
    """Standalone ABI verifier (`yul/LeanXmssStandalone.yul`) using only legal inert Yul.

    Reserves `4 + core_len + 5 + 1` inert JUMPDEST bytes at entry (trampoline + V + 5-byte continuation + dispatch
    JUMPDEST) and ends with `return(0, 0xe0)` (which keeps all 6 input `mstore`s live). At build time, the linker
    fills bytes `0 .. 4 + core_len + 5` with `PUSH2 @dispatch; JUMP || V || JUMPDEST; PUSH1 32; PUSH0; RETURN` and
    replaces the unique 4-byte `PUSH1 0xe0; PUSH0; RETURN` epilogue at equal width with `PUSH2 0x0004; JUMP`.
    """
    cont_pc = ENTRY_PC + core_len
    dispatch_pc = cont_pc + len(STANDALONE_CONTINUATION)
    pad_len = dispatch_pc + 1
    check(dispatch_pc < 0x10000, "standalone dispatch pc overflow")
    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py. Standalone ABI wrapper linked around evm/bytecode/leanxmss.hex at PC = {ENTRY_PC:#x}.
// ABI: verify(bytes32 root, bytes32 P, uint32 e, bytes32 m0, bytes32 m1, bytes calldata sig) external pure returns (bool)
//
// Linked runtime layout:
//   [0x0000..0x0003]              PUSH2 {dispatch_pc:#06x}; JUMP
//   [0x0004..{cont_pc - 1:#06x}]  verbatim evm/bytecode/leanxmss.hex ({core_len} bytes)
//   [{cont_pc:#06x}..{dispatch_pc - 1:#06x}]  JUMPDEST; PUSH1 32; PUSH0; RETURN (fixed continuation)
//   [{dispatch_pc:#06x}]          JUMPDEST (ABI dispatcher below)
//
// Build-time link (evm/gen.py): fills the inert JUMPDEST prefix with trampoline || V || continuation || JUMPDEST,
// and replaces the unique 4-byte `PUSH1 0xe0; PUSH0; RETURN` at the end with `PUSH2 0x0004; JUMP`.
object "LeanXmssStandalone" {{
    code {{
        // {pad_len} inert JUMPDEST bytes: no control flow crosses verbatim.
        verbatim_0i_0o(hex"{"5b" * pad_len}")

        if callvalue() {{ revert(0, 0) }}
        if lt(calldatasize(), {SIG_AT:#x}) {{ revert(0, 0) }}
        if iszero(eq(shr(224, calldataload(0)), {SELECTOR:#010x})) {{ revert(0, 0) }}

        let root := calldataload(0x04)
        let P := calldataload(0x24)
        let e := calldataload(0x44)
        let m0 := calldataload(0x64)
        let m1 := calldataload(0x84)
        if or(or(shl({8 * N}, root), shl({8 * N}, P)), or(shr(32, e), shl({8 * TAIL}, m1))) {{ revert(0, 0) }}
        if iszero(eq(calldataload(0xa4), {SIG_AT - 4 - 32:#x})) {{ revert(0, 0) }}

        let sigLen := calldataload(0xc4)
        if gt(sigLen, 0xffffffffffffffff) {{ revert(0, 0) }}
        if lt(calldatasize(), add({SIG_AT:#x}, sigLen)) {{ revert(0, 0) }}
        if iszero(eq(sigLen, {SIG})) {{ mstore(0, 0) return(0, 32) }}

        mstore(0x20, {SIG_AT:#x})
        mstore(0x40, root)
        mstore(0x60, P)
        mstore(0x80, e)
        mstore(0xa0, m0)
        mstore(0xc0, m1)
        // Keeps mem[0x20..0xe0) live for the optimizer; linked at equal width (4 bytes) to `PUSH2 0x0004; JUMP`.
        return(0, 0xe0)
    }}
}}
"""


def disassemble(code, base_pc=0):
    """Decodes raw EVM bytecode starting at `base_pc` into [(pc, op, arg_int_or_None)]."""
    insns = []
    i = 0
    while i < len(code):
        op = code[i]
        pc = base_pc + i
        if 0x60 <= op <= 0x7f:
            width = op - 0x5f
            check(i + 1 + width <= len(code), f"truncated PUSH{width} at pc {pc:#x}")
            arg = int.from_bytes(code[i + 1:i + 1 + width], "big")
            insns.append((pc, op, arg))
            i += 1 + width
        else:
            insns.append((pc, op, None))
            i += 1
    return insns


def link_core_bytecode(raw):
    """Links compiled LeanXmssCore bytecode into the PC = 4 embeddable blob V with fixed continuation 4 + len(V)."""
    check(raw[:5] == b"\x5b" * 5, f"unexpected inert prologue {raw[:5].hex()}, expected 5b5b5b5b5b")
    insns = disassemble(raw, base_pc=0)
    returns = [i for i, (_, op, _) in enumerate(insns) if op == 0xf3]
    check(len(returns) == 1, f"expected exactly 1 RETURN in LeanXmssCore, found {len(returns)}")
    r = returns[0]
    check(r >= 2 and insns[r - 2][1:] == (0x60, 0x20) and insns[r - 1][1:] == (0x5f, None),
          f"unexpected epilogue before RETURN: {insns[max(0, r - 2):r + 1]}")
    patch_pc = insns[r - 2][0]
    check(raw[patch_pc:patch_pc + 4] == bytes.fromhex("60205ff3"), "epilogue byte mismatch")
    cont_pc = len(raw)
    check(cont_pc < 0x10000, f"continuation pc {cont_pc:#x} overflows PUSH2")
    patch = bytes([0x61]) + cont_pc.to_bytes(2, "big") + bytes([0x56])
    linked = raw[:patch_pc] + patch + raw[patch_pc + 4:]
    check(len(linked) == len(raw), "core link changed bytecode length")
    return linked[ENTRY_PC:]


def link_standalone_bytecode(sa_raw, core_blob):
    """Links compiled LeanXmssStandalone bytecode with trampoline, verbatim V, continuation, and JUMP to PC = 4."""
    cont_pc = ENTRY_PC + len(core_blob)
    dispatch_pc = cont_pc + len(STANDALONE_CONTINUATION)
    pad_len = dispatch_pc + 1
    check(sa_raw[:pad_len] == b"\x5b" * pad_len, "standalone inert JUMPDEST prefix mismatch")
    insns = disassemble(sa_raw, base_pc=0)
    call_sites = [
        insns[i][0]
        for i in range(len(insns) - 2)
        if insns[i][1:] == (0x60, 0xe0) and insns[i + 1][1:] == (0x5f, None) and insns[i + 2][1:] == (0xf3, None)
    ]
    check(len(call_sites) == 1, f"expected exactly 1 return(0, 0xe0) link site, found {call_sites}")
    call_pc = call_sites[0]
    check(call_pc >= pad_len and sa_raw[call_pc:call_pc + 4] == bytes.fromhex("60e05ff3"), "call site byte mismatch")
    prefix = (bytes([0x61]) + dispatch_pc.to_bytes(2, "big") + bytes([0x56])
              + core_blob + STANDALONE_CONTINUATION + bytes([0x5b]))
    check(len(prefix) == pad_len, "prefix length mismatch")
    linked = prefix + sa_raw[pad_len:call_pc] + bytes.fromhex("61000456") + sa_raw[call_pc + 4:]
    check(len(linked) == len(sa_raw), "standalone link changed bytecode length")
    return linked


def minimal_initcode(runtime_bytes):
    """Minimal 10-byte Prague initcode header + runtime_bytes: PUSH2 L; DUP1; PUSH1 10; PUSH0; CODECOPY; PUSH0; RETURN."""
    n = len(runtime_bytes)
    check(0 < n < 0x10000, f"runtime length {n} out of PUSH2 range")
    return bytes([0x61]) + n.to_bytes(2, "big") + bytes.fromhex("80600a5f395ff3") + runtime_bytes


# ---------------------------------------------------------------- static CFG verifier (core + standalone)

ALLOWED_CORE_OPS = (
    set(range(0x01, 0x0c))          # ADD..SIGNEXTEND
    | set(range(0x10, 0x1e))        # LT..SAR
    | {0x20}                        # KECCAK256
    | {0x35, 0x37}                  # CALLDATALOAD, CALLDATACOPY
    | {0x50, 0x51, 0x52, 0x53}      # POP, MLOAD, MSTORE, MSTORE8
    | {0x56, 0x57, 0x5b}            # JUMP, JUMPI, JUMPDEST
    | {0x5f}                        # PUSH0
    | set(range(0x60, 0x80))        # PUSH1..PUSH32
    | set(range(0x80, 0x90))        # DUP1..DUP16
    | set(range(0x90, 0xa0))        # SWAP1..SWAP16
    | {0x00}                        # STOP (only permitted if provably unreachable)
)

ALLOWED_STANDALONE_EXTRA_OPS = {0x34, 0x36, 0xf3, 0xfd}  # CALLVALUE, CALLDATASIZE, RETURN, REVERT


def _step_abstract(op, arg, st):
    """Abstract stack transition tracking constant integer stack items."""
    st = list(st)
    if op == 0x5f:
        st.append(0)
    elif 0x60 <= op <= 0x7f:
        st.append(arg)
    elif 0x80 <= op <= 0x8f:
        n = op - 0x7f
        check(len(st) >= n, f"stack underflow on DUP{n}")
        st.append(st[-n])
    elif 0x90 <= op <= 0x9f:
        n = op - 0x8f
        check(len(st) >= n + 1, f"stack underflow on SWAP{n}")
        st[-1], st[-1 - n] = st[-1 - n], st[-1]
    elif op == 0x50:
        check(bool(st), "stack underflow on POP")
        st.pop()
    elif op == 0x5b:
        pass
    elif op in (0x34, 0x36):  # CALLVALUE, CALLDATASIZE
        st.append(None)
    elif op in (0x15, 0x19, 0x35, 0x51):  # ISZERO, NOT, CALLDATALOAD, MLOAD
        check(bool(st), f"stack underflow on {op:#04x}")
        st.pop(); st.append(None)
    elif op in (0x52, 0x53):  # MSTORE, MSTORE8
        check(len(st) >= 2, f"stack underflow on {op:#04x}")
        st.pop(); st.pop()
    elif op == 0x37:  # CALLDATACOPY
        check(len(st) >= 3, "stack underflow on CALLDATACOPY")
        st.pop(); st.pop(); st.pop()
    elif op in (0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x0a, 0x0b,
                0x10, 0x11, 0x12, 0x13, 0x14, 0x16, 0x17, 0x18, 0x1a, 0x1b, 0x1c, 0x1d, 0x20):
        check(len(st) >= 2, f"stack underflow on {op:#04x}")
        st.pop(); st.pop(); st.append(None)
    elif op in (0x08, 0x09):  # ADDMOD, MULMOD
        check(len(st) >= 3, f"stack underflow on {op:#04x}")
        st.pop(); st.pop(); st.pop(); st.append(None)
    else:
        raise ValueError(f"unhandled opcode {op:#04x}")
    check(len(st) <= 1024, f"stack overflow: {len(st)}")
    return tuple(st)


def verify_core_bytecode(blob):
    """Statically proves purity, PC = 4 self-containment, zero dynamic jumps, and zero stack leak on exit to 4 + |V|."""
    cont_pc = ENTRY_PC + len(blob)
    insns = disassemble(blob, base_pc=ENTRY_PC)
    pc_to_idx = {pc: i for i, (pc, _, _) in enumerate(insns)}
    jumpdests = {pc for pc, op, _ in insns if op == 0x5b}
    check(ENTRY_PC in jumpdests, "entry PC = 4 is not a JUMPDEST")

    for pc, op, _ in insns:
        check(op in ALLOWED_CORE_OPS, f"forbidden opcode {op:#04x} at pc {pc:#x}")

    visited = {}
    work = [(ENTRY_PC, ())]
    external_exits = set()
    while work:
        pc, st = work.pop()
        if pc in visited:
            prev = visited[pc]
            check(len(prev) == len(st), f"stack depth mismatch at pc {pc:#x}: {len(prev)} vs {len(st)}")
            merged = tuple(a if a == b else None for a, b in zip(prev, st))
            if merged == prev:
                continue
            visited[pc] = merged
            st = merged
        else:
            visited[pc] = st

        idx = pc_to_idx[pc]
        _, op, arg = insns[idx]
        check(op != 0x00, f"reachable STOP at pc {pc:#x}")
        if op == 0x56:  # JUMP
            check(bool(st), f"stack underflow on JUMP at pc {pc:#x}")
            target, rest = st[-1], st[:-1]
            check(isinstance(target, int), f"dynamic JUMP target {target!r} at pc {pc:#x}")
            if target == cont_pc:
                check(len(rest) == 0, f"stack leak of {len(rest)} items on exit JUMP at pc {pc:#x}")
                external_exits.add(pc)
            else:
                check(target in jumpdests, f"out-of-range JUMP target {target:#x} at pc {pc:#x}")
                work.append((target, rest))
        elif op == 0x57:  # JUMPI
            check(len(st) >= 2, f"stack underflow on JUMPI at pc {pc:#x}")
            target, rest = st[-1], st[:-2]
            check(isinstance(target, int) and target in jumpdests,
                  f"non-local or non-constant JUMPI target {target!r} at pc {pc:#x}")
            work.append((target, rest))
            check(idx + 1 < len(insns), f"fallthrough past end of blob at pc {pc:#x}")
            work.append((insns[idx + 1][0], rest))
        else:
            nst = _step_abstract(op, arg, st)
            check(idx + 1 < len(insns), f"fallthrough past end of blob at pc {pc:#x}")
            work.append((insns[idx + 1][0], nst))

    check(len(external_exits) == 1, f"expected exactly 1 exit JUMP to {cont_pc:#x}, found {external_exits}")
    for pc, op, _ in insns:
        if pc not in visited:
            check(op == 0x00, f"unexpected unreachable non-STOP opcode {op:#04x} at pc {pc:#x}")
    return visited


def verify_standalone_bytecode(standalone_rt, core_blob):
    """Proves standalone runtime embeds V verbatim at PC = 4, fixed continuation at 4+|V|, no unintended region-crossing
    edges (JUMP, JUMPI, or fallthrough), no unreachable non-STOP opcodes, and stack depth 0 on entry/exit of V."""
    cont_pc = ENTRY_PC + len(core_blob)
    dispatch_pc = cont_pc + len(STANDALONE_CONTINUATION)
    check(standalone_rt[0] == 0x61 and standalone_rt[3] == 0x56, f"bad trampoline {standalone_rt[:4].hex()}")
    check(int.from_bytes(standalone_rt[1:3], "big") == dispatch_pc, "trampoline target mismatch")
    check(standalone_rt[ENTRY_PC:cont_pc] == core_blob, "standalone bytecode does not embed core_blob verbatim")
    check(standalone_rt[cont_pc:dispatch_pc] == STANDALONE_CONTINUATION, "standalone continuation mismatch")
    check(standalone_rt[dispatch_pc] == 0x5b, "standalone dispatch entry is not a JUMPDEST")

    def region(pc):
        if pc < ENTRY_PC:
            return "TRAMPOLINE"
        if pc < cont_pc:
            return "CORE"
        if pc < dispatch_pc:
            return "CONT"
        return "DISPATCH"

    insns = disassemble(standalone_rt, base_pc=0)
    pc_to_idx = {pc: i for i, (pc, _, _) in enumerate(insns)}
    jumpdests = {pc for pc, op, _ in insns if op == 0x5b}
    allowed = ALLOWED_CORE_OPS | ALLOWED_STANDALONE_EXTRA_OPS
    for pc, op, _ in insns:
        check(op in allowed, f"forbidden standalone opcode {op:#04x} at pc {pc:#x}")

    visited = {}  # (pc, depth) -> abstract stack (shared revert/return tails may be entered at different depths)
    work = [(0, ())]
    core_entries = set()
    cont_entries = set()
    cont_depths = set()

    def check_edge(src_pc, dst_pc, kind, rest_depth):
        src_r, dst_r = region(src_pc), region(dst_pc)
        if src_r == dst_r:
            return
        if src_r == "TRAMPOLINE" and dst_r == "DISPATCH":
            check(src_pc == 3 and dst_pc == dispatch_pc and kind == "JUMP" and rest_depth == 0,
                  f"unexpected trampoline edge {src_pc:#x} -> {dst_pc:#x} ({kind}, depth {rest_depth})")
        elif src_r == "DISPATCH" and dst_r == "CORE":
            check(kind == "JUMP" and dst_pc == ENTRY_PC and rest_depth == 0,
                  f"forbidden DISPATCH->CORE edge {src_pc:#x} -> {dst_pc:#x} ({kind}, depth {rest_depth})")
            core_entries.add(src_pc)
        elif src_r == "CORE" and dst_r == "CONT":
            check(kind == "JUMP" and dst_pc == cont_pc and rest_depth == 0,
                  f"forbidden CORE->CONT edge {src_pc:#x} -> {dst_pc:#x} ({kind}, depth {rest_depth})")
            cont_entries.add(src_pc)
        else:
            raise ValueError(f"forbidden cross-region edge {src_r}({src_pc:#x}) -> {dst_r}({dst_pc:#x}) via {kind}")

    while work:
        pc, st = work.pop()
        if pc == cont_pc:
            cont_depths.add(len(st))
        key = (pc, len(st))
        if key in visited:
            prev = visited[key]
            merged = tuple(a if a == b else None for a, b in zip(prev, st))
            if merged == prev:
                continue
            visited[key] = merged
            st = merged
        else:
            visited[key] = st

        idx = pc_to_idx[pc]
        _, op, arg = insns[idx]
        check(op != 0x00, f"reachable STOP in standalone at pc {pc:#x}")
        if op in (0xf3, 0xfd):  # RETURN, REVERT
            check(len(st) >= 2, f"stack underflow on {op:#04x} at pc {pc:#x}")
        elif op == 0x56:  # JUMP
            check(bool(st), f"stack underflow on JUMP at pc {pc:#x}")
            target, rest = st[-1], st[:-1]
            check(isinstance(target, int) and target in jumpdests, f"bad standalone JUMP target {target!r} at pc {pc:#x}")
            check_edge(pc, target, "JUMP", len(rest))
            work.append((target, rest))
        elif op == 0x57:  # JUMPI
            check(len(st) >= 2, f"stack underflow on JUMPI at pc {pc:#x}")
            target, rest = st[-1], st[:-2]
            check(isinstance(target, int) and target in jumpdests, f"bad standalone JUMPI target {target!r} at pc {pc:#x}")
            check_edge(pc, target, "JUMPI", len(rest))
            work.append((target, rest))
            check(idx + 1 < len(insns), f"fallthrough past end at pc {pc:#x}")
            nxt_pc = insns[idx + 1][0]
            check_edge(pc, nxt_pc, "FALL", len(rest))
            work.append((nxt_pc, rest))
        else:
            nst = _step_abstract(op, arg, st)
            check(idx + 1 < len(insns), f"fallthrough past end at pc {pc:#x}")
            nxt_pc = insns[idx + 1][0]
            check_edge(pc, nxt_pc, "FALL", len(nst))
            work.append((nxt_pc, nst))

    check(len(core_entries) == 1, f"expected 1 DISPATCH->CORE JUMP into PC = 4, found {core_entries}")
    check(len(cont_entries) == 1, f"expected 1 CORE->CONT JUMP into {cont_pc:#x}, found {cont_entries}")
    check(cont_depths == {0}, f"standalone continuation reached with depths {cont_depths}, expected {{0}}")
    visited_pcs = {pc for pc, _ in visited}
    for pc, op, _ in insns:
        if pc not in visited_pcs:
            check(op == 0x00, f"unreachable non-STOP opcode {op:#04x} in standalone at pc {pc:#x}")


# ---------------------------------------------------------------- exact Prague EVM tracer & static gas bound proof

MASK256 = (1 << 256) - 1


def _mem_cost(words):
    return words * 3 + (words * words) // 512


def _s256(x):
    return x - (1 << 256) if x >= (1 << 255) else x


def _build_raw_host_py(core_blob):
    """Python equivalent of LeanXmssEmbedTest's minimal raw PC = 4 host (with exact calldatasize == 2344 check)."""
    cont_pc = ENTRY_PC + len(core_blob)
    # continuation at cont_pc: JUMPDEST; PUSH1 32; PUSH0; RETURN (5 bytes)
    # dispatch at cont_pc + 5: JUMPDEST; CALLDATASIZE; PUSH2 2344; XOR; PUSH2 revert_pc; JUMPI; ...; PUSH1 4; JUMP; JUMPDEST; PUSH0; PUSH0; REVERT
    dispatch_pc = cont_pc + 5
    prefix = bytes([0x61]) + dispatch_pc.to_bytes(2, "big") + bytes([0x56]) + core_blob + STANDALONE_CONTINUATION
    # Body before revert_pc:
    # 5b (1) + 36 (1) + 61 0928 (3) + 18 (1) + 61 <rev> (3) + 57 (1) = 10 bytes
    # mem[0x20]=84: 60 54 60 20 52 (5)
    # mem[0x40]=calldataload(0): 5f 35 60 40 52 (5)
    # mem[0x60]=calldataload(20): 60 14 35 60 60 52 (6)
    # mem[0x80]=calldataload(40)>>224: 60 28 35 60 e0 1c 60 80 52 (9)
    # mem[0xa0]=calldataload(44): 60 2c 35 60 a0 52 (6)
    # mem[0xc0]=calldataload(76): 60 4c 35 60 c0 52 (6)
    # PUSH1 4; JUMP: 60 04 56 (3)
    # Total dispatch body before revert_pc = 10 + 5 + 5 + 6 + 9 + 6 + 6 + 3 = 50 bytes
    revert_pc = dispatch_pc + 50
    dispatch = (
        bytes.fromhex("5b3661") + RAW_CALLDATA.to_bytes(2, "big")
        + bytes.fromhex("1861") + revert_pc.to_bytes(2, "big") + bytes.fromhex("57")
        + bytes.fromhex("6054602052")
        + bytes.fromhex("5f35604052")
        + bytes.fromhex("601435606052")
        + bytes.fromhex("60283560e01c608052")
        + bytes.fromhex("602c3560a052")
        + bytes.fromhex("604c3560c052")
        + bytes.fromhex("600456")
        + bytes.fromhex("5b5f5ffd")
    )
    check(len(dispatch) == 50 + 4, f"raw host dispatch length mismatch: {len(dispatch)}")
    return prefix + dispatch


class PragueVM:
    """Minimal exact Prague EVM interpreter for the pure opcodes used by LeanXmssCore, raw host, and LeanXmssStandalone."""

    def __init__(self, code, calldata=b"", callvalue=0, mem=None, stack=None, pc=0,
                 override_keccak=None, stop_at_pcs=None):
        self.code = code
        decoded = disassemble(code)
        n = len(decoded)
        self.insns = {
            decoded[i][0]: (decoded[i][1], decoded[i][2], decoded[i + 1][0] if i + 1 < n else len(code))
            for i in range(n)
        }
        self.jumpdests = {p for p, op, _ in decoded if op == 0x5b}
        self.cd = calldata
        self.callvalue = callvalue
        if mem is not None:
            check(len(mem) % 32 == 0, f"PragueVM initial memory length {len(mem)} must be 32-byte aligned")
        self.mem = bytearray(mem) if mem is not None else bytearray()
        self.stack = list(stack) if stack is not None else []
        self.pc = pc
        self.gas = 0
        self.keccak_count = 0
        self.override_keccak = override_keccak  # dict {keccak_idx: bytes32}
        self.stop_at_pcs = set(stop_at_pcs) if stop_at_pcs else set()
        self.status = None
        self.ret = b""

    def _expand(self, off, size):
        if size == 0:
            return
        end = off + size
        old_w = len(self.mem) // 32
        new_w = (end + 31) // 32
        check(new_w <= 1024, f"PragueVM memory expansion cap exceeded: {new_w * 32:#x} bytes")
        if new_w > old_w:
            self.gas += _mem_cost(new_w) - _mem_cost(old_w)
            self.mem.extend(b"\x00" * ((new_w - old_w) * 32))

    def _cd_slice(self, off, size):
        if off >= len(self.cd):
            return b"\x00" * size
        chunk = self.cd[off:off + size]
        return chunk + b"\x00" * (size - len(chunk))

    def clone(self, stop_at_pcs=None):
        vm = object.__new__(PragueVM)
        vm.code = self.code
        vm.insns = self.insns
        vm.jumpdests = self.jumpdests
        vm.cd = self.cd
        vm.callvalue = self.callvalue
        vm.mem = bytearray(self.mem)
        vm.stack = list(self.stack)
        vm.pc = self.pc
        vm.gas = 0
        vm.keccak_count = self.keccak_count
        vm.override_keccak = self.override_keccak
        vm.stop_at_pcs = set(stop_at_pcs) if stop_at_pcs else set()
        vm.status = None
        vm.ret = b""
        return vm

    def step(self):
        op, arg, nxt = self.insns[self.pc]
        st = self.stack
        if op == 0x00:
            self.status = "STOP"; return False
        elif op == 0x01:
            a, b = st.pop(), st.pop(); st.append((a + b) & MASK256); self.gas += 3
        elif op == 0x02:
            a, b = st.pop(), st.pop(); st.append((a * b) & MASK256); self.gas += 5
        elif op == 0x03:
            a, b = st.pop(), st.pop(); st.append((a - b) & MASK256); self.gas += 3
        elif op == 0x04:
            a, b = st.pop(), st.pop(); st.append(0 if b == 0 else a // b); self.gas += 5
        elif op == 0x06:
            a, b = st.pop(), st.pop(); st.append(0 if b == 0 else a % b); self.gas += 5
        elif op == 0x10:
            a, b = st.pop(), st.pop(); st.append(int(a < b)); self.gas += 3
        elif op == 0x11:
            a, b = st.pop(), st.pop(); st.append(int(a > b)); self.gas += 3
        elif op == 0x12:
            a, b = st.pop(), st.pop(); st.append(int(_s256(a) < _s256(b))); self.gas += 3
        elif op == 0x13:
            a, b = st.pop(), st.pop(); st.append(int(_s256(a) > _s256(b))); self.gas += 3
        elif op == 0x14:
            a, b = st.pop(), st.pop(); st.append(int(a == b)); self.gas += 3
        elif op == 0x15:
            a = st.pop(); st.append(int(a == 0)); self.gas += 3
        elif op == 0x16:
            a, b = st.pop(), st.pop(); st.append(a & b); self.gas += 3
        elif op == 0x17:
            a, b = st.pop(), st.pop(); st.append(a | b); self.gas += 3
        elif op == 0x18:
            a, b = st.pop(), st.pop(); st.append(a ^ b); self.gas += 3
        elif op == 0x19:
            a = st.pop(); st.append(MASK256 ^ a); self.gas += 3
        elif op == 0x1a:
            i, x = st.pop(), st.pop()
            st.append(0 if i >= 32 else (x >> (248 - 8 * i)) & 0xff); self.gas += 3
        elif op == 0x1b:
            sh, v = st.pop(), st.pop(); st.append(0 if sh >= 256 else (v << sh) & MASK256); self.gas += 3
        elif op == 0x1c:
            sh, v = st.pop(), st.pop(); st.append(0 if sh >= 256 else v >> sh); self.gas += 3
        elif op == 0x20:
            off, sz = st.pop(), st.pop()
            self._expand(off, sz)
            self.gas += 30 + 6 * ((sz + 31) // 32)
            idx = self.keccak_count
            self.keccak_count += 1
            if self.override_keccak and idx in self.override_keccak:
                digest = self.override_keccak[idx]
            else:
                digest = K(bytes(self.mem[off:off + sz]))
            st.append(int.from_bytes(digest, "big"))
        elif op == 0x34:
            st.append(self.callvalue); self.gas += 2
        elif op == 0x35:
            off = st.pop(); st.append(int.from_bytes(self._cd_slice(off, 32), "big")); self.gas += 3
        elif op == 0x36:
            st.append(len(self.cd)); self.gas += 2
        elif op == 0x37:
            dst, src, sz = st.pop(), st.pop(), st.pop()
            self._expand(dst, sz)
            self.gas += 3 + 3 * ((sz + 31) // 32)
            if sz:
                self.mem[dst:dst + sz] = self._cd_slice(src, sz)
        elif op == 0x50:
            st.pop(); self.gas += 2
        elif op == 0x51:
            off = st.pop(); self._expand(off, 32)
            st.append(int.from_bytes(self.mem[off:off + 32], "big")); self.gas += 3
        elif op == 0x52:
            off, v = st.pop(), st.pop(); self._expand(off, 32)
            self.mem[off:off + 32] = v.to_bytes(32, "big"); self.gas += 3
        elif op == 0x53:
            off, v = st.pop(), st.pop(); self._expand(off, 1)
            self.mem[off] = v & 0xff; self.gas += 3
        elif op == 0x56:
            dst = st.pop(); check(dst in self.jumpdests, f"invalid JUMP to {dst:#x}")
            self.gas += 8; self.pc = dst; return True
        elif op == 0x57:
            dst, cond = st.pop(), st.pop()
            self.gas += 10
            if cond:
                check(dst in self.jumpdests, f"invalid JUMPI to {dst:#x}")
                self.pc = dst; return True
        elif op == 0x59:
            st.append(len(self.mem)); self.gas += 2
        elif op == 0x5b:
            self.gas += 1
        elif op == 0x5f:
            st.append(0); self.gas += 2
        elif 0x60 <= op <= 0x7f:
            st.append(arg); self.gas += 3
        elif 0x80 <= op <= 0x8f:
            st.append(st[-(op - 0x7f)]); self.gas += 3
        elif 0x90 <= op <= 0x9f:
            n = op - 0x8f; st[-1], st[-1 - n] = st[-1 - n], st[-1]; self.gas += 3
        elif op == 0xf3:
            off, sz = st.pop(), st.pop(); self._expand(off, sz)
            self.ret = bytes(self.mem[off:off + sz]); self.status = "RETURN"; return False
        elif op == 0xfd:
            off, sz = st.pop(), st.pop(); self._expand(off, sz)
            self.ret = bytes(self.mem[off:off + sz]); self.status = "REVERT"; return False
        else:
            raise ValueError(f"PragueVM: unhandled opcode {op:#04x} at pc {self.pc:#x}")
        self.pc = nxt
        return True

    def run(self, max_steps=100000):
        steps = 0
        while steps < max_steps:
            if not self.step():
                return self.status
            steps += 1
            if self.pc in self.stop_at_pcs:
                self.status = "STOP_PC"
                return self.status
        raise RuntimeError(f"PragueVM exceeded {max_steps} steps at pc {self.pc:#x}")


def verify_emitted_codeword_branch(core_blob):
    """Directly executes the emitted LeanXmssCore bytecode on synthetic digests to prove its codeword branch matches
    plain_sum(d) == T across every sum 0..240, every digit/value, equal digits, and 1,024 random digests."""
    raw_host = _build_raw_host_py(core_blob)
    cd = b"\x11" * RAW_CALLDATA
    template = PragueVM(raw_host, calldata=cd)

    def check_digest(d_int):
        vm = template.clone()
        vm.override_keccak = {0: d_int.to_bytes(32, "big")}
        status = vm.run()
        check(status == "RETURN" and len(vm.ret) == 32, f"unexpected vm status {status}")
        expected = (plain_sum(d_int) == T)
        if expected:
            check(vm.keccak_count == scheme.VERIFY_CALLS,
                  f"valid-codeword digest executed {vm.keccak_count} hashes, expected {scheme.VERIFY_CALLS}")
        else:
            check(vm.ret == bytes(32) and vm.keccak_count == 1,
                  f"off-sum digest (sum={plain_sum(d_int)}) did not exit early: ret={vm.ret.hex()}, keccaks={vm.keccak_count}")

    def digest_from_digits(ds):
        out = bytearray(32)
        for i, v in enumerate(ds):
            out[i // 4] |= v << (6 - 2 * (i % 4))
        return int.from_bytes(out, "big")

    def place_of(order, k):
        if order == 0:
            return k
        if order == 1:
            return V - 1 - k
        return (37 * k + 11) % V if order == 2 else (29 * k) % V

    for order in range(4):
        check(len({place_of(order, k) for k in range(V)}) == V,
              f"place_of order {order} is not a bijection on 0..{V - 1}")

    low_ff = (1 << (256 - 8 * N)) - 1

    def check_all_tails(d_hi):
        """Checks all 3 trailing-12-byte masks: 0x00, 0xff, and deterministic hash tail."""
        tail_hash = int.from_bytes(K(d_hi.to_bytes(32, "big")[:N])[:32 - N], "big")
        check_digest(d_hi)
        check_digest(d_hi | low_ff)
        check_digest(d_hi | tail_hash)

    # Every sum 0..240 across all 4 digit-placement orders x 2 shapes (8 shapes), all 3 trailing masks
    for s in range(V * (W - 1) + 1):
        for order in range(4):
            packed = [0] * V
            spread = [0] * V
            for k in range(s):
                packed[place_of(order, k // (W - 1))] += 1
                spread[place_of(order, k % V)] += 1
            check_all_tails(digest_from_digits(packed))
            check_all_tails(digest_from_digits(spread))

    # All 4 equal-digit digests (sums 0, 80, 160, 240; val = 2 hits T = 160) with all 3 trailing masks
    for val in range(W):
        check_all_tails(digest_from_digits([val] * V))

    # Each of the 80 digits at each value 0..3 with sum T, T-1, T+1 (plus all 3 trailing masks)
    for i in range(V):
        for val in range(W):
            ds = [0] * V
            ds[i] = val
            left = T - val
            k = 1
            while left > 0:
                take = min(W - 1, left)
                ds[(i + k) % V] = take
                left -= take
                k += 1
            check_all_tails(digest_from_digits(ds))
            if val < W - 1:
                ds[i] = val + 1
                check_all_tails(digest_from_digits(ds))
            if val > 0:
                ds[i] = val - 1
                check_all_tails(digest_from_digits(ds))

    # 1,024 random hashes
    for i in range(1024):
        check_digest(int.from_bytes(K(b"codeword_vm" + i.to_bytes(4, "big")), "big"))


def _locate_chain_loop_header(core_blob):
    """Finds the chain loop header JUMPDEST PC by locating the unique JUMPDEST visited V/PER + 1 times (i = 0,4,..,80)."""
    raw_host = _build_raw_host_py(core_blob)
    ds = _canonical_codeword_digits()
    d = bytearray(32)
    for i, v in enumerate(ds):
        d[i // 4] |= v << (6 - 2 * (i % 4))
    vm = PragueVM(raw_host, calldata=b"\x11" * RAW_CALLDATA, override_keccak={0: bytes(d)})
    counts = {}
    steps = 0
    while steps < 50000:
        if not vm.step():
            break
        steps += 1
        op = vm.insns[vm.pc][0]
        if op == 0x5b:
            counts[vm.pc] = counts.get(vm.pc, 0) + 1
    else:
        raise RuntimeError(f"_locate_chain_loop_header exceeded 50000 steps at pc {vm.pc:#x}")
    expected_visits = V // PER + 1
    headers = [pc for pc, c in counts.items() if c == expected_visits]
    check(len(headers) == 1, f"expected 1 chain loop header ({expected_visits} visits), found {headers}")
    return headers[0]


def _verify_core_gas_structure(core_blob, loop_header_pc, d_slot):
    """End-to-end CFG information-flow proof from PC = 4 to cont_pc proving pass independence and branchless Merkle:
    - Prefix (PC = 4 -> loop_header_pc): starts at PC = 4 with stack []; `mload` inputs get taint `IN`, literals `K`,
      1st `KECCAK256(0, DIGEST)` produces `D`, ops on `D` produce `D_DERIVED`; exactly 1 JUMPI (codeword check on
      `D_DERIVED`, never `IN`/`DATA`); at `loop_header_pc`, `stack[d_slot]` MUST be `D` and EVERY other slot MUST be
      `K` or `IN` (rejecting any compiler-hoisted digest predicate such as `eq(shr(240, d), 0x70de)`!).
    - Chain loop body (loop_header_pc -> back-edges): zero MLOAD/CALLDATACOPY/EXP, constant KECCAK256(0, STEP),
      exactly 1 BYTE(K, D) -> B (no other op may consume D), only K/B may enter JUMPI (no IN/DATA/D/D_DERIVED),
      MSTORE/MSTORE8 addresses strictly K, and every back-edge preserves D at d_slot with only K/IN elsewhere.
    - Suffix (chain-loop exit -> cont_pc): zero MLOAD/EXP, exactly 1 JUMPI on K (Merkle loop condition), constant
      KECCAK256 sizes (LEAF_LEN / PAIR), and constant CALLDATACOPY size (N)."""
    core_consts = verify_core_bytecode(core_blob)
    cont_pc = ENTRY_PC + len(core_blob)
    insns = disassemble(core_blob, base_pc=ENTRY_PC)
    pc_to_idx = {pc: i for i, (pc, _, _) in enumerate(insns)}
    check(loop_header_pc in core_consts, f"loop_header_pc {loop_header_pc:#x} not in core CFG")

    def reachable_within(start_pc, stop_pcs):
        seen = set()
        stack = [start_pc]
        jumpis = set()
        hits = set()
        while stack:
            pc = stack.pop()
            if pc in stop_pcs:
                hits.add(pc)
                continue
            if pc in seen:
                continue
            seen.add(pc)
            idx = pc_to_idx[pc]
            _, op, _ = insns[idx]
            st = core_consts[pc]
            if op == 0x56:
                stack.append(st[-1])
            elif op == 0x57:
                jumpis.add(pc)
                stack.append(st[-1])
                stack.append(insns[idx + 1][0])
            else:
                stack.append(insns[idx + 1][0])
        return seen, jumpis, hits

    # 1. End-to-end taint analysis of prefix: ENTRY_PC (stack []) -> {loop_header_pc, cont_pc}
    def _prefix_join_taint(ts):
        if "D" in ts or "D_DERIVED" in ts:
            return "D_DERIVED"
        if "DATA" in ts:
            return "DATA"
        if "IN" in ts:
            return "IN"
        return "K"

    def _merge_prefix_taint(t1, t2):
        if t1 == t2:
            return t1
        check(t1 != "D" and t2 != "D", f"prefix merged D with {t1}/{t2}")
        return _prefix_join_taint((t1, t2))

    prefix_visited = {}
    prefix_work = [(ENTRY_PC, (), False)]  # (pc, st_of_(const, taint), saw_digest_keccak)
    prefix_jumpis = set()
    loop_entry_stacks = []
    while prefix_work:
        ppc, st, saw_d = prefix_work.pop()
        if ppc == cont_pc:
            continue
        if ppc == loop_header_pc:
            check(saw_d, "reached chain loop header before digest KECCAK256")
            loop_entry_stacks.append(st)
            continue
        key = (ppc, saw_d)
        if key in prefix_visited:
            prev = prefix_visited[key]
            check(len(prev) == len(st), f"prefix stack depth mismatch at {ppc:#x}")
            merged = tuple((c1 if c1 == c2 else None, _merge_prefix_taint(t1, t2))
                           for (c1, t1), (c2, t2) in zip(prev, st))
            if merged == prev:
                continue
            prefix_visited[key] = merged
            st = merged
        else:
            prefix_visited[key] = st

        idx = pc_to_idx[ppc]
        _, op, arg = insns[idx]
        if op == 0x56:
            (dst_c, dst_t) = st[-1]
            check(isinstance(dst_c, int) and dst_t == "K", f"prefix non-K JUMP at {ppc:#x}")
            prefix_work.append((dst_c, st[:-1], saw_d))
        elif op == 0x57:
            (dst_c, dst_t), (_, cond_t) = st[-1], st[-2]
            check(isinstance(dst_c, int) and dst_t == "K", f"prefix non-K JUMPI at {ppc:#x}")
            check(cond_t == "D_DERIVED" and saw_d, f"unexpected prefix JUMPI taint {cond_t} at {ppc:#x}")
            prefix_jumpis.add(ppc)
            prefix_work.append((dst_c, st[:-2], saw_d))
            prefix_work.append((insns[idx + 1][0], st[:-2], saw_d))
        else:
            nst = list(st)
            nsaw_d = saw_d
            if op == 0x5f:
                nst.append((0, "K"))
            elif 0x60 <= op <= 0x7f:
                nst.append((arg, "K"))
            elif 0x80 <= op <= 0x8f:
                nst.append(nst[-(op - 0x7f)])
            elif 0x90 <= op <= 0x9f:
                n = op - 0x8f
                nst[-1], nst[-1 - n] = nst[-1 - n], nst[-1]
            elif op == 0x50:
                nst.pop()
            elif op == 0x5b:
                pass
            elif op == 0x51:  # MLOAD (inputs from host mem[0x20..0xc0])
                (_, at) = nst.pop()
                check(at == "K" and not saw_d, f"unexpected prefix MLOAD at {ppc:#x}")
                nst.append((None, "IN"))
            elif op == 0x35:  # CALLDATALOAD
                (_, ot) = nst.pop()
                check(ot in ("K", "IN"), f"prefix CALLDATALOAD offset taint {ot}")
                nst.append((None, "DATA"))
            elif op == 0x20:  # KECCAK256 (digest)
                (oc, ot), (sc, st_t) = nst.pop(), nst.pop()
                check(not saw_d and oc == 0 and sc == DIGEST and ot == "K" and st_t == "K",
                      f"unexpected prefix KECCAK256({oc}, {sc}) at {ppc:#x}")
                nsaw_d = True
                nst.append((None, "D"))
            elif op in (0x52, 0x53):  # MSTORE / MSTORE8
                (_, at), _ = nst.pop(), nst.pop()
                check(at == "K", f"prefix MSTORE addr taint {at} at {ppc:#x}")
            elif op in (0x15, 0x19):
                (_, t) = nst.pop()
                nst.append((None, _prefix_join_taint((t,))))
            elif op in (0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x0b,
                        0x10, 0x11, 0x12, 0x13, 0x14, 0x16, 0x17, 0x18, 0x1a, 0x1b, 0x1c, 0x1d):
                (_, t1), (_, t2) = nst.pop(), nst.pop()
                nst.append((None, _prefix_join_taint((t1, t2))))
            elif op in (0x08, 0x09):
                (_, t1), (_, t2), (_, t3) = nst.pop(), nst.pop(), nst.pop()
                nst.append((None, _prefix_join_taint((t1, t2, t3))))
            else:
                raise ValueError(f"forbidden prefix opcode {op:#04x} at {ppc:#x}")
            prefix_work.append((insns[idx + 1][0], tuple(nst), nsaw_d))

    check(len(prefix_jumpis) == 1, f"expected exactly 1 JUMPI in core prefix (codeword check), found {prefix_jumpis}")
    check(len(loop_entry_stacks) >= 1, "chain loop header unreachable from prefix")
    header_st = loop_entry_stacks[0]
    for est in loop_entry_stacks[1:]:
        check(len(est) == len(header_st), "inconsistent stack depth entering loop header")
        header_st = tuple((c1 if c1 == c2 else None, _merge_prefix_taint(t1, t2))
                          for (c1, t1), (c2, t2) in zip(header_st, est))
    loop_stack_len = len(header_st)
    check(d_slot < loop_stack_len and header_st[d_slot][1] == "D",
          f"loop header d_slot {d_slot} does not carry untouched digest D: {header_st}")
    for j, (_, tj) in enumerate(header_st):
        if j != d_slot:
            check(tj in ("K", "IN"),
                  f"loop header slot {j} carries forbidden taint {tj!r} (e.g. hoisted digest predicate!)")

    # 2. Split chain-loop header JUMPI into body_start (loops back to loop_header_pc) and suffix_start (exits to cont_pc)
    def _merge_body_taint(t1, t2):
        if t1 == t2:
            return t1
        check(t1 != "D" and t2 != "D", f"digest D taint merged with non-D taint ({t1} vs {t2})")
        if "DATA" in (t1, t2):
            return "DATA"
        if "B" in (t1, t2):
            return "B"
        if "IN" in (t1, t2):
            return "IN"
        return "K"

    def _step_body_taint(op, arg, st, digest_reads, allow_loop_ops):
        st = list(st)
        if op == 0x5f:
            st.append((0, "K"))
        elif 0x60 <= op <= 0x7f:
            st.append((arg, "K"))
        elif 0x80 <= op <= 0x8f:
            st.append(st[-(op - 0x7f)])
        elif 0x90 <= op <= 0x9f:
            n = op - 0x8f
            st[-1], st[-1 - n] = st[-1 - n], st[-1]
        elif op == 0x50:
            st.pop()
        elif op == 0x5b:
            pass
        elif op == 0x1a:  # BYTE(idx, val)
            (_, it), (_, vt) = st.pop(), st.pop()
            if vt == "D":
                check(allow_loop_ops, "unexpected digest BYTE outside chain loop")
                check(it == "K", f"digest BYTE index has non-K taint {it}")
                digest_reads.add(pc_cur[0])
                st.append((None, "B"))
            else:
                check(it in ("K", "B") and vt in ("K", "B"), f"forbidden BYTE taints ({it}, {vt})")
                st.append((None, "B" if "B" in (it, vt) else "K"))
        elif op == 0x35:  # CALLDATALOAD
            (_, ot) = st.pop()
            check(ot in ("K", "IN"), f"CALLDATALOAD offset has forbidden taint {ot}")
            st.append((None, "DATA"))
        elif op == 0x20:  # KECCAK256
            (oc, ot), (sc, st_t) = st.pop(), st.pop()
            check(ot == "K" and st_t == "K", f"KECCAK256 args have non-K taint ({ot}, {st_t})")
            check(oc == 0 and sc == STEP, f"chain loop KECCAK256 must be (0, {STEP:#x}), got ({oc}, {sc})")
            st.append((None, "DATA"))
        elif op == 0x52:  # MSTORE
            (_, at), (_, vt) = st.pop(), st.pop()
            check(at == "K", f"MSTORE address has non-K taint {at}")
            check(vt != "D", "MSTORE wrote full digest D inside chain loop")
        elif op == 0x53:  # MSTORE8
            (_, at), (_, vt) = st.pop(), st.pop()
            check(at == "K" and vt == "K", f"MSTORE8 has non-K taint ({at}, {vt})")
        elif op in (0x15, 0x19):  # ISZERO, NOT
            (_, t) = st.pop()
            check(t in ("K", "B"), f"unary op {op:#04x} consumed forbidden taint {t}")
            st.append((None, t))
        elif op in (0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x0b,
                    0x10, 0x11, 0x12, 0x13, 0x14, 0x16, 0x17, 0x18, 0x1b, 0x1c, 0x1d):
            (_, t1), (_, t2) = st.pop(), st.pop()
            if op == 0x01 and "IN" in (t1, t2) and all(t in ("K", "IN") for t in (t1, t2)):
                # Advancing calldata cursor `cd := add(cd, 4*N)`
                st.append((None, "IN"))
            else:
                check(t1 in ("K", "B") and t2 in ("K", "B"),
                      f"binary op {op:#04x} at pc {pc_cur[0]:#x} consumed forbidden taint ({t1}, {t2})")
                st.append((None, "B" if "B" in (t1, t2) else "K"))
        elif op in (0x08, 0x09):
            (_, t1), (_, t2), (_, t3) = st.pop(), st.pop(), st.pop()
            check(t1 in ("K", "B") and t2 in ("K", "B") and t3 in ("K", "B"),
                  f"ternary op {op:#04x} consumed forbidden taint ({t1}, {t2}, {t3})")
            st.append((None, "B" if "B" in (t1, t2, t3) else "K"))
        else:
            raise ValueError(f"forbidden opcode {op:#04x} inside chain loop at pc {pc_cur[0]:#x}")
        return tuple(st)

    pc = loop_header_pc
    pc_cur = [loop_header_pc]
    digest_reads = set()
    cur_h = header_st
    while True:
        idx = pc_to_idx[pc]
        _, op, arg = insns[idx]
        pc_cur[0] = pc
        if op == 0x57:
            (dst_c, dst_t), (_, cond_t) = cur_h[-1], cur_h[-2]
            check(isinstance(dst_c, int) and dst_t == "K" and cond_t == "K", "bad chain-loop header JUMPI")
            after_header = cur_h[:-2]
            taken_pc, fall_pc = dst_c, insns[idx + 1][0]
            break
        check(op not in (0x56, 0x51, 0x0a), f"unexpected op {op:#04x} in chain-loop header")
        cur_h = _step_body_taint(op, arg, cur_h, digest_reads, allow_loop_ops=False)
        pc = insns[idx + 1][0]

    _, _, taken_hits = reachable_within(taken_pc, {loop_header_pc, cont_pc})
    _, _, fall_hits = reachable_within(fall_pc, {loop_header_pc, cont_pc})
    if taken_hits == {loop_header_pc} and fall_hits == {cont_pc}:
        body_start, suffix_start = taken_pc, fall_pc
    elif fall_hits == {loop_header_pc} and taken_hits == {cont_pc}:
        body_start, suffix_start = fall_pc, taken_pc
    else:
        raise ValueError(f"chain-loop header does not cleanly split body vs suffix: taken={taken_hits}, fall={fall_hits}")

    # 3. Taint-analyze the entire chain loop body (body_start -> back-edges to loop_header_pc)
    body_visited = {}
    body_work = [(body_start, after_header)]
    back_edges = 0
    while body_work:
        bpc, st = body_work.pop()
        if bpc == loop_header_pc:
            check(len(st) == loop_stack_len, f"back-edge stack depth {len(st)} != {loop_stack_len}")
            check(st[d_slot][1] == "D", f"back-edge clobbered digest slot taint: {st[d_slot]}")
            check(all(st[j][1] in ("K", "IN") for j in range(loop_stack_len) if j != d_slot),
                  f"back-edge leaked non-(K/IN) taint into next pass: {[t for _, t in st]}")
            back_edges += 1
            continue
        if bpc in body_visited:
            prev = body_visited[bpc]
            check(len(prev) == len(st), f"body stack depth mismatch at {bpc:#x}")
            merged = tuple((c1 if c1 == c2 else None, _merge_body_taint(t1, t2)) for (c1, t1), (c2, t2) in zip(prev, st))
            if merged == prev:
                continue
            body_visited[bpc] = merged
            st = merged
        else:
            body_visited[bpc] = st

        idx = pc_to_idx[bpc]
        _, op, arg = insns[idx]
        pc_cur[0] = bpc
        if op == 0x56:
            (dst_c, dst_t) = st[-1]
            check(isinstance(dst_c, int) and dst_t == "K", f"non-constant JUMP in chain loop at {bpc:#x}")
            body_work.append((dst_c, st[:-1]))
        elif op == 0x57:
            (dst_c, dst_t), (_, cond_t) = st[-1], st[-2]
            check(isinstance(dst_c, int) and dst_t == "K", f"non-constant JUMPI in chain loop at {bpc:#x}")
            check(cond_t in ("K", "B"), f"JUMPI at {bpc:#x} depends on forbidden taint {cond_t}")
            body_work.append((dst_c, st[:-2]))
            body_work.append((insns[idx + 1][0], st[:-2]))
        else:
            nst = _step_body_taint(op, arg, st, digest_reads, allow_loop_ops=True)
            body_work.append((insns[idx + 1][0], nst))

    check(back_edges >= 1, "chain loop body has no back-edge to loop header")
    check(len(digest_reads) == 1, f"expected exactly 1 BYTE(i>>2, d) in chain loop, found {digest_reads}")

    # 4. Suffix (suffix_start -> cont_pc): zero MLOAD, zero EXP, exactly 1 JUMPI (Merkle loop), fixed hash/copy sizes
    suffix_pcs, suffix_jumpis, suffix_hits = reachable_within(suffix_start, {cont_pc})
    check(suffix_hits == {cont_pc}, f"unexpected suffix exit: {suffix_hits}")
    check(len(suffix_jumpis) == 1, f"expected exactly 1 JUMPI in core suffix (Merkle loop), found {suffix_jumpis}")
    for spc in suffix_pcs:
        _, op, _ = insns[pc_to_idx[spc]]
        check(op not in (0x51, 0x0a), f"forbidden op {op:#04x} in core suffix at {spc:#x}")
        st = core_consts[spc]
        if op == 0x20:  # KECCAK256(off, sz)
            off, sz = st[-1], st[-2]
            check((off, sz) in ((LEAF, LEAF_LEN), (0, PAIR)),
                  f"unexpected suffix KECCAK256({off}, {sz}) at {spc:#x}")
        elif op == 0x37:  # CALLDATACOPY(dst, src, sz)
            sz = st[-3]
            check(sz == N, f"unexpected suffix CALLDATACOPY size {sz} at {spc:#x}")

    return next(iter(digest_reads))


def static_gas_analysis(runtime_code, calldata, loop_header_pc, digest_byte_pc):
    """Proves exact worst-case and best-case Prague runtime gas bounds over all 80-digit codewords summing to T.

    Requires prior `_verify_core_gas_structure(...)` proof of pass independence and branchless Merkle execution.
    Traces all 256 possible 4-digit bytes at each of the 20 chain-loop passes, verifies exact digest-slot preservation,
    memory-size invariance, non-digest stack invariance, and exact 4-lane linear additivity in every pass, then runs
    exact 20-pass max/min DPs over sum == T and replays the attaining worst-case digest with 0-gas discrepancy.
    """
    base_ds = _canonical_codeword_digits()
    base_d = bytearray(32)
    for i, v in enumerate(base_ds):
        base_d[i // 4] |= v << (6 - 2 * (i % 4))
    base_d_int = int.from_bytes(base_d, "big")

    # 1. Run from PC = 0 until first arrival at chain loop header (pass 0)
    vm = PragueVM(runtime_code, calldata=calldata, override_keccak={0: bytes(base_d)}, stop_at_pcs={loop_header_pc})
    check(vm.run() == "STOP_PC", "did not reach chain loop header")
    prefix_gas = vm.gas

    d_slots = [idx for idx, val in enumerate(vm.stack) if val == base_d_int]
    check(len(d_slots) == 1, f"expected 1 stack slot holding digest d at loop header, found {d_slots}")
    d_slot = d_slots[0]

    # 2. For each pass k = 0..19, verify BYTE index == k and trace ALL 256 byte values b in 0..255 at position k
    byte_sums = [((b >> 6) & 3) + ((b >> 4) & 3) + ((b >> 2) & 3) + (b & 3) for b in range(256)]
    pass_costs = []
    lane_surcharges = []  # 80 entries of [0, delta_1, delta_2, delta_3] relative to digit 0
    cur = vm
    for k in range(N):
        # Verify the unique digest BYTE instruction reads byte index k in pass k
        probe = cur.clone(stop_at_pcs={digest_byte_pc})
        check(probe.run() == "STOP_PC" and probe.pc == digest_byte_pc, f"pass {k} did not hit digest BYTE")
        check(probe.stack[-1] == k, f"pass {k} digest BYTE read index {probe.stack[-1]} != {k}")

        shift = 248 - 8 * k
        clear_mask = MASK256 ^ (0xff << shift)
        costs_k = []
        ref_mem_len = None
        ref_stack_non_d = None
        next_cur = None
        for b in range(256):
            sub = cur.clone(stop_at_pcs={loop_header_pc})
            expected_d = (sub.stack[d_slot] & clear_mask) | (b << shift)
            sub.stack[d_slot] = expected_d
            check(sub.run() == "STOP_PC", f"pass {k} byte {b:#04x} did not return to loop header")
            costs_k.append(sub.gas)
            check(sub.stack[d_slot] == expected_d, f"pass {k} byte {b:#04x} mutated digest slot")
            non_d = tuple(v for idx, v in enumerate(sub.stack) if idx != d_slot)
            if ref_mem_len is None:
                ref_mem_len = len(sub.mem)
                ref_stack_non_d = non_d
            else:
                check(len(sub.mem) == ref_mem_len, f"pass {k} byte {b:#04x} msize drift: {len(sub.mem)} vs {ref_mem_len}")
                check(non_d == ref_stack_non_d, f"pass {k} byte {b:#04x} stack state drift")
            if b == base_d[k]:
                next_cur = sub

        # Verify exact 4-lane additivity across all 256 byte values in pass k
        g0 = costs_k[0]
        deltas = [[costs_k[d << (6 - 2 * j)] - g0 for d in range(W)] for j in range(PER)]
        for b in range(256):
            pred = g0 + sum(deltas[j][(b >> (6 - 2 * j)) & 3] for j in range(PER))
            check(costs_k[b] == pred, f"pass {k} byte {b:#04x} broke 4-lane additivity: {costs_k[b]} != {pred}")
        lane_surcharges.extend(deltas)
        pass_costs.append(costs_k)
        cur = next_cur

    check(len(cur.mem) == MEMORY_END, f"expected final memory size {MEMORY_END:#x}, got {len(cur.mem):#x}")

    # 3. Run suffix (exit loop, leaf hash, 32 Merkle levels, root comparison, host exit)
    suffix_vm = cur.clone(stop_at_pcs=set())
    check(suffix_vm.run() == "RETURN", "suffix did not RETURN")
    suffix_gas = suffix_vm.gas
    check(len(suffix_vm.mem) == MEMORY_END, f"suffix expanded memory past {MEMORY_END:#x}: {len(suffix_vm.mem):#x}")

    # 4. Exact 20-pass max and min DPs over all 256^20 digests summing to T = 160
    dp_max = {0: (0, [])}
    dp_min = {0: 0}
    for k in range(N):
        best_max = {}
        best_min = {}
        for b, g in enumerate(pass_costs[k]):
            s = byte_sums[b]
            if s not in best_max or g > best_max[s][0]:
                best_max[s] = (g, b)
            if s not in best_min or g < best_min[s]:
                best_min[s] = g
        nxt_max = {}
        for acc_s, (acc_g, chosen) in dp_max.items():
            for s, (g, b) in best_max.items():
                ns = acc_s + s
                if ns <= T and (ns not in nxt_max or acc_g + g > nxt_max[ns][0]):
                    nxt_max[ns] = (acc_g + g, chosen + [b])
        dp_max = nxt_max
        nxt_min = {}
        for acc_s, acc_g in dp_min.items():
            for s, g in best_min.items():
                ns = acc_s + s
                if ns <= T and (ns not in nxt_min or acc_g + g < nxt_min[ns]):
                    nxt_min[ns] = acc_g + g
        dp_min = nxt_min

    max_loop_gas, worst_bytes = dp_max[T]
    min_loop_gas = dp_min[T]
    worst_runtime_gas = prefix_gas + max_loop_gas + suffix_gas
    min_runtime_gas = prefix_gas + min_loop_gas + suffix_gas
    worst_d = bytes(worst_bytes) + bytes(32 - N)
    worst_digits = "".join(str((b >> (6 - 2 * j)) & 3) for b in worst_bytes for j in range(PER))
    check(sum(int(c) for c in worst_digits) == T, "worst_digits sum mismatch")

    # 5. Replay full runtime on worst_d and verify exact 0-gas match
    replay = PragueVM(runtime_code, calldata=calldata, override_keccak={0: worst_d})
    check(replay.run() == "RETURN", "worst-digest replay did not RETURN")
    check(replay.gas == worst_runtime_gas,
          f"static DP gas {worst_runtime_gas} != full replay gas {replay.gas}")

    # Verify early-exit codeword reject gas is strictly below worst_runtime_gas
    reject_vm = PragueVM(runtime_code, calldata=calldata, override_keccak={0: bytes(32)})
    check(reject_vm.run() == "RETURN" and reject_vm.ret == bytes(32), "codeword reject replay failed")
    check(reject_vm.gas < worst_runtime_gas, "codeword reject exceeded worst-case gas")

    base_all_zeros = prefix_gas + sum(costs_k[0] for costs_k in pass_costs) + suffix_gas + WARM_CALL_GAS
    return dict(
        runtime_gas=worst_runtime_gas,
        warm_call_gas=worst_runtime_gas + WARM_CALL_GAS,
        min_runtime_gas=min_runtime_gas,
        min_warm_call_gas=min_runtime_gas + WARM_CALL_GAS,
        prefix_gas=prefix_gas,
        max_loop_gas=max_loop_gas,
        suffix_gas=suffix_gas,
        codeword_reject_runtime_gas=reject_vm.gas,
        base_all_zeros_warm_gas=base_all_zeros,
        lane_surcharges=[dict(chains=[a, b], costs=c) for a, b, c in runs(lane_surcharges)],
        worst_digits=worst_digits,
    )


def static_core_only_gas(core_blob, worst_digits):
    """Exact in-frame gas of V alone (PC = 4 to PC = 4 + |V|) with mem[0x00..0xe0) already allocated by the host."""
    raw_host = _build_raw_host_py(core_blob)
    cd = b"\x11" * RAW_CALLDATA
    worst_d = bytearray(32)
    for i, c in enumerate(worst_digits):
        worst_d[i // 4] |= int(c) << (6 - 2 * (i % 4))

    cont_pc = ENTRY_PC + len(core_blob)
    vm = PragueVM(raw_host, calldata=cd, override_keccak={0: bytes(worst_d)}, stop_at_pcs={ENTRY_PC})
    check(vm.run() == "STOP_PC" and vm.pc == ENTRY_PC and len(vm.stack) == 0, "failed entering PC = 4")
    v_vm = vm.clone(stop_at_pcs={cont_pc})
    check(v_vm.run() == "STOP_PC" and v_vm.pc == cont_pc and len(v_vm.stack) == 0, "failed exiting to 4+|V|")
    return v_vm.gas


def verify_merkle_gas_invariance(runtime_code, calldata_fn):
    """Verifies runtime gas on a fixed digest is identical across leaf index bit patterns (0, all-1s, alternating)."""
    ds = _canonical_codeword_digits()
    d = bytearray(32)
    for i, v in enumerate(ds):
        d[i // 4] |= v << (6 - 2 * (i % 4))
    gases = set()
    for e in (0, 1, 0x55555555, 0xaaaaaaaa, 0xffffffff):
        vm = PragueVM(runtime_code, calldata=calldata_fn(e), override_keccak={0: bytes(d)})
        check(vm.run() == "RETURN", f"merkle invariance replay failed for e={e:#x}")
        gases.add(vm.gas)
    check(len(gases) == 1, f"runtime gas varied with leaf index e: {gases}")


def expand_runs(run_list):
    """Expands `[{"chains": [a, b], "costs": [c0, c1, c2, c3]}, ...]` into a V-entry table, checking contiguity."""
    check(isinstance(run_list, list) and len(run_list) > 0, "empty digit_costs runs")
    out = []
    expected = 0
    for item in run_list:
        a, b = item["chains"]
        c = item["costs"]
        check(isinstance(a, int) and isinstance(b, int) and a == expected and a <= b < V,
              f"non-contiguous chain run [{a}, {b}] (expected start {expected})")
        check(isinstance(c, list) and len(c) == W and all(isinstance(v, int) for v in c) and c[0] == 0,
              f"invalid cost vector {c}")
        for _ in range(a, b + 1):
            out.append(list(c))
        expected = b + 1
    check(expected == V, f"digit_costs covered {expected} chains, expected {V}")
    return out


def check_linear_model_equivalence(base1, cost1, base2, cost2):
    """Proves two linear models agree identically on EVERY V-digit codeword summing to T.
    Since c1[i][0] == c2[i][0] == 0 and sum(d_i) == T, equivalence holds iff c1[i][d] - c2[i][d] == beta * d
    for all i, d and base1 + T * beta == base2."""
    beta = cost1[V - 1][1] - cost2[V - 1][1]
    for i in range(V):
        for d in range(W):
            diff = cost1[i][d] - cost2[i][d]
            check(diff == beta * d, f"model mismatch at chain {i} digit {d}: diff={diff} != {beta * d}")
    check(base1 + T * beta == base2, f"model base mismatch: {base1} + {T}*{beta} != {base2}")


# ---------------------------------------------------------------- Solidity package (ILeanXmss, LeanXmss, LeanXmssDeployer)

def interface_solidity_source():
    """`evm/src/ILeanXmss.sol`: pure external interface (STATICCALL) for the standalone verifier runtime."""
    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py. leanXMSS: {scheme.BITS} bits (hash values of {N} bytes), tree height {H};
// WOTS+C {V} chains of length {W}, target sum {T}.
pragma solidity ^0.8.20;

/// @title ILeanXmss
/// @notice Interface of the standalone leanXMSS verifier runtime (evm/bytecode/leanxmss_standalone.hex).
/// @dev Calling `verify` executes a STATICCALL against the standalone runtime embedding evm/bytecode/leanxmss.hex
///      verbatim at PC = {ENTRY_PC:#x}. Public key `root || P` is two {N}-byte values left-aligned in `bytes32` (low
///      {32 - N} bytes must be zero); leaf index `e` is a canonical `uint32` (high 28 bytes must be zero); message
///      `m0 || m1[0:{TAIL}]` is {xmss.MSG_LEN} bytes (low {32 - TAIL} bytes of `m1` must be zero); the {SIG}-byte
///      signature must sit at canonical ABI offset {SIG_AT - 4 - 32:#x} (calldata byte {SIG_AT:#x}). Invalid
///      signatures (including wrong lengths) return `false`; malformed calldata or non-zero `callvalue` reverts.
interface ILeanXmss {{
    function verify(
        bytes32 root,
        bytes32 P,
        uint32 e,
        bytes32 m0,
        bytes32 m1,
        bytes calldata sig
    ) external pure returns (bool);
}}
"""


def library_solidity_source(core_blob, standalone_rt):
    """`evm/src/LeanXmss.sol`: typed internal library calling a codehash-pinned ILeanXmss via STATICCALL."""
    runtime_codehash = K(standalone_rt).hex()
    core_codehash = K(core_blob).hex()
    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py. leanXMSS: {scheme.BITS} bits (hash values of {N} bytes), tree height {H};
// WOTS+C {V} chains of length {W}, target sum {T}.
pragma solidity ^0.8.20;

import {{ILeanXmss}} from "./ILeanXmss.sol";

/// @title LeanXmss
/// @notice Typed internal library for verifying leanXMSS signatures against the canonical standalone verifier runtime.
/// @dev Executes the exact same verifier bytecode (`evm/bytecode/leanxmss.hex`, {len(core_blob)} bytes) embedded at
///      PC = {ENTRY_PC:#x} inside `evm/bytecode/leanxmss_standalone.hex` ({len(standalone_rt)} bytes). Callers should
///      validate the verifier address once at deployment via `requireValidVerifier` (or deploy via `LeanXmssDeployer`)
///      so `extcodehash` is pinned to `RUNTIME_CODEHASH`. Deployed bytecode uses PUSH0 (EIP-3855, Shanghai+).
library LeanXmss {{
    /// @notice Exact byte length of a leanXMSS signature: R ({N}) || {V} chain values ({V * N}) || {H} siblings ({H * N}).
    uint256 internal constant SIGNATURE_BYTES = {SIG};

    /// @notice Keccak-256 codehash of `evm/bytecode/leanxmss_standalone.hex` ({len(standalone_rt)} bytes).
    bytes32 internal constant RUNTIME_CODEHASH = 0x{runtime_codehash};

    /// @notice Keccak-256 hash of the embedded core blob `evm/bytecode/leanxmss.hex` ({len(core_blob)} bytes).
    bytes32 internal constant CORE_CODEHASH = 0x{core_codehash};

    /// @notice Thrown when a verifier address does not hold the exact expected standalone runtime bytecode.
    error InvalidVerifierCodehash(address verifier, bytes32 actual, bytes32 expected);

    /// @notice Returns true iff `verifier` holds the exact pinned standalone verifier runtime bytecode.
    function isValidVerifier(address verifier) internal view returns (bool) {{
        return verifier.codehash == RUNTIME_CODEHASH;
    }}

    /// @notice Validates that `verifier` holds the exact pinned standalone runtime and returns it typed as `ILeanXmss`.
    function requireValidVerifier(address verifier) internal view returns (ILeanXmss) {{
        bytes32 actual = verifier.codehash;
        if (actual != RUNTIME_CODEHASH) {{
            revert InvalidVerifierCodehash(verifier, actual, RUNTIME_CODEHASH);
        }}
        return ILeanXmss(verifier);
    }}

    /// @notice Verifies a {SIG}-byte signature in calldata at leaf index `e` for the {xmss.MSG_LEN}-byte message `m0 || m1`.
    /// @dev `verifier` MUST be trusted (checked once via `requireValidVerifier` or deployed via `LeanXmssDeployer`);
    ///      this pure helper does not check `verifier.codehash`. Widening `bytes{N}` / `bytes{TAIL}` to `bytes32`
    ///      right-pads with zeros as required by the standalone ABI.
    function verify(
        ILeanXmss verifier,
        bytes{N} root,
        bytes{N} P,
        uint32 e,
        bytes32 m0,
        bytes{TAIL} m1,
        bytes calldata sig
    ) internal pure returns (bool) {{
        if (sig.length != SIGNATURE_BYTES) return false;
        return verifier.verify(bytes32(root), bytes32(P), e, m0, bytes32(m1), sig);
    }}

    /// @notice Verifies `verifier.codehash == RUNTIME_CODEHASH` and then checks a {SIG}-byte calldata signature.
    /// @dev Convenience entry point when `verifier` is not a validated immutable; reverts with `InvalidVerifierCodehash`
    ///      if `verifier` does not hold the pinned standalone runtime bytecode.
    function verifyChecked(
        address verifier,
        bytes{N} root,
        bytes{N} P,
        uint32 e,
        bytes32 m0,
        bytes{TAIL} m1,
        bytes calldata sig
    ) internal view returns (bool) {{
        return verify(requireValidVerifier(verifier), root, P, e, m0, m1, sig);
    }}

    /// @notice Verifies a {SIG}-byte signature in memory at leaf index `e` for the {xmss.MSG_LEN}-byte message `m0 || m1`.
    /// @dev `verifier` MUST be trusted (checked once via `requireValidVerifier` or deployed via `LeanXmssDeployer`);
    ///      this pure helper does not check `verifier.codehash`. Widening `bytes{N}` / `bytes{TAIL}` to `bytes32`
    ///      right-pads with zeros as required by the standalone ABI.
    function verifyMemory(
        ILeanXmss verifier,
        bytes{N} root,
        bytes{N} P,
        uint32 e,
        bytes32 m0,
        bytes{TAIL} m1,
        bytes memory sig
    ) internal pure returns (bool) {{
        if (sig.length != SIGNATURE_BYTES) return false;
        return verifier.verify(bytes32(root), bytes32(P), e, m0, bytes32(m1), sig);
    }}
}}
"""


def deployer_solidity_source(standalone_rt):
    """`evm/src/LeanXmssDeployer.sol`: internal library deploying the minimal initcode for LeanXmssStandalone."""
    init = minimal_initcode(standalone_rt)
    init_hash = K(init).hex()
    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py.
pragma solidity ^0.8.20;

import {{ILeanXmss}} from "./ILeanXmss.sol";
import {{LeanXmss}} from "./LeanXmss.sol";

/// @title LeanXmssDeployer
/// @notice Minimal deployer for the canonical standalone leanXMSS verifier runtime (`evm/bytecode/leanxmss_standalone.hex`).
/// @dev Uses raw 10-byte Prague initcode + {len(standalone_rt)}-byte runtime ({len(init)} bytes total, requires PUSH0 /
///      EIP-3855), avoiding any dummy Solidity `deployedBytecode` artifact.
library LeanXmssDeployer {{
    /// @notice Keccak-256 hash of `initCode()` (for CREATE2 address derivation).
    bytes32 internal constant INIT_CODE_HASH = 0x{init_hash};

    /// @notice Thrown if deployment fails or produces an unexpected runtime codehash.
    error DeploymentFailed();

    /// @notice Returns the exact {len(init)}-byte creation code that deploys `evm/bytecode/leanxmss_standalone.hex`.
    function initCode() internal pure returns (bytes memory) {{
        return hex"{init.hex()}";
    }}

    /// @notice Deploys a fresh standalone verifier instance via CREATE and verifies its `extcodehash`.
    function deploy() internal returns (ILeanXmss verifier) {{
        bytes memory code = initCode();
        address addr;
        assembly {{
            addr := create(0, add(code, 32), mload(code))
        }}
        if (addr == address(0) || addr.codehash != LeanXmss.RUNTIME_CODEHASH) {{
            revert DeploymentFailed();
        }}
        verifier = ILeanXmss(addr);
    }}

    /// @notice Deploys a standalone verifier instance via CREATE2 with `salt` and verifies its `extcodehash`.
    function deployDeterministic(bytes32 salt) internal returns (ILeanXmss verifier) {{
        bytes memory code = initCode();
        address addr;
        assembly {{
            addr := create2(0, add(code, 32), mload(code), salt)
        }}
        if (addr == address(0) || addr.codehash != LeanXmss.RUNTIME_CODEHASH) {{
            revert DeploymentFailed();
        }}
        verifier = ILeanXmss(addr);
    }}

    /// @notice Computes the deterministic CREATE2 address for a given `deployer` and `salt`.
    function computeAddress(address deployer, bytes32 salt) internal pure returns (address) {{
        return address(uint160(uint256(keccak256(abi.encodePacked(bytes1(0xff), deployer, salt, INIT_CODE_HASH)))));
    }}
}}
"""


def bytecode_manifest(core_blob, core_yul, standalone_rt, standalone_yul):
    """JSON manifest (`bytecode/leanxmss.json`) describing the canonical embeddable and standalone artifacts."""
    init = minimal_initcode(standalone_rt)
    cont_pc = ENTRY_PC + len(core_blob)
    dispatch_pc = cont_pc + len(STANDALONE_CONTINUATION)
    return json.dumps({
        "verifier": "LeanXmssCore",
        "solc": SOLC_VERSION,
        "solc_commit": SOLC_COMMIT,
        "evm_version": EVM_VERSION,
        "optimizer_runs": OPTIMIZER_RUNS,
        "cbor_metadata": False,
        "bytecode_hash": "none",
        "entry_pc": ENTRY_PC,
        "continuation_pc": cont_pc,
        "standalone_dispatch_pc": dispatch_pc,
        "memory_end": MEMORY_END,
        "byte_length": len(core_blob),
        "sha256": hashlib.sha256(core_blob).hexdigest(),
        "keccak256": K(core_blob).hex(),
        "core_yul_sha256": hashlib.sha256(core_yul.encode()).hexdigest(),
        "standalone_byte_length": len(standalone_rt),
        "standalone_sha256": hashlib.sha256(standalone_rt).hexdigest(),
        "standalone_keccak256": K(standalone_rt).hex(),
        "standalone_yul_sha256": hashlib.sha256(standalone_yul.encode()).hexdigest(),
        "standalone_initcode_byte_length": len(init),
        "standalone_initcode_sha256": hashlib.sha256(init).hexdigest(),
        "standalone_initcode_keccak256": K(init).hex(),
        "selector": f"0x{SELECTOR:08x}",
        "abi": "verify(bytes32,bytes32,uint32,bytes32,bytes32,bytes)(bool)",
        "n": N,
        "height": H,
        "wots": [V, W, T],
        "public_key_bytes": 2 * N,
        "message_bytes": xmss.MSG_LEN,
        "signature_bytes": SIG,
    }, indent=1) + "\n"


# ---------------------------------------------------------------- Solidity test helpers & test suites

# Calibrated warm-call gas helper: subtracts a warm STATICCALL to a 1-byte STOP contract and adds 100 (EIP-2929 warm).
RUN = """    function rawStaticcall(address a, bytes memory cd) internal view returns (bool ok, uint256 rawGas) {
        assembly {
            let ptr := add(cd, 32)
            let len := mload(cd)
            mstore(0, 2)
            let g0 := gas()
            let success := staticcall(gas(), a, ptr, len, 0, 32)
            rawGas := sub(g0, gas())
            ok := and(and(success, eq(returndatasize(), 32)), eq(mload(0), 1))
        }
    }

    function run(address a, address stopAddr, bytes memory cd) internal view returns (bool ok, uint256 warmGas) {
        uint256 rawTarget;
        uint256 rawEmpty;
        (ok, rawTarget) = rawStaticcall(a, cd);
        (, rawEmpty) = rawStaticcall(stopAddr, cd);
        warmGas = rawTarget - rawEmpty + 100;
    }

    function deployStop() internal returns (address a) {
        // Minimal 1-byte runtime `0x00` (STOP): initcode `6001600a5f3960015ff300`
        bytes memory init = hex"6001600a5f3960015ff300";
        assembly {
            a := create(0, add(init, 32), mload(init))
        }
        require(a != address(0), "deployStop failed");
    }
"""

# Minimal PC = 4 host builder for the fixed-continuation blob (checks exact calldatasize == expectedLen!).
BUILD_HOST = f"""    // Builds a minimal PC = 4 fixed-continuation host around `core`:
    //   [0..3]                 PUSH2 dispatch ; JUMP
    //   [4..4+|core|)          `core` verbatim (jumps to 4 + |core| on return)
    //   [4+|core|..dispatch)   continuation JUMPDEST: optionally checks stack sentinel 0xcafebabe,
    //                          msize() == {MEMORY_END + 32:#x}, and guard word mem[{MEMORY_END:#x}] == ~0, then RETURN(0, 32)
    //   [dispatch..]           JUMPDEST: asserts calldatasize() == expectedLen, optionally fills mem[0..{MEMORY_END + 32:#x})
    //                          with 0xff, writes mem[0x20..0xc0] (with optional 0xff padding on root/P/e/m1), and jumps to PC = 4.
    function buildHost(
        bytes memory core,
        uint16 expectedLen,
        uint8 keyOff,
        uint8 eOff,
        uint8 sigOff,
        uint8 msgOff,
        bool dirtyMem,
        bool dirtyPadding
    ) internal pure returns (bytes memory) {{
        uint256 contPc = {ENTRY_PC} + core.length;
        bytes memory cont;
        if (dirtyMem) {{
            // JUMPDEST(1) + sentinel check(10) + msize check(9) + guard check(9) + return(4) + fail JUMPDEST..REVERT(10) = 43 B
            uint256 failPc = contPc + 1 + 32;
            cont = bytes.concat(
                hex"5b",
                hex"63cafebabe1861", bytes2(uint16(failPc)), hex"57",
                hex"5961", bytes2(uint16({MEMORY_END + 32})), hex"1861", bytes2(uint16(failPc)), hex"57",
                hex"61", bytes2(uint16({MEMORY_END})), hex"511961", bytes2(uint16(failPc)), hex"57",
                hex"60205ff3",
                hex"5b61dead5f5260205ffd"
            );
        }} else {{
            cont = hex"5b60205ff3";
        }}
        uint256 dispatchPc = contPc + cont.length;
        require(dispatchPc < 0x10000, "dispatch pc overflow");

        // Build body after length check first so we know exact revertPc
        bytes memory body;
        if (dirtyMem) {{
            // Fill mem[0x00 .. {MEMORY_END + 32:#x}) with 0xff
            // Offset from dispatchPc: JUMPDEST(1) + len-check(9) + PUSH0(1) = 11 -> loop JUMPDEST at dispatchPc + 11
            uint256 loopPc = dispatchPc + 11;
            body = bytes.concat(
                body,
                hex"5f5b5f1981526020018061",
                bytes2(uint16({MEMORY_END + 32})),
                hex"1861",
                bytes2(uint16(loopPc)),
                hex"5750"
            );
        }}
        // mem[0x20] = sigOff
        body = bytes.concat(body, hex"60", bytes1(sigOff), hex"602052");
        // mem[0x40] = calldataload(keyOff) [| low 12 bytes 0xff]
        if (keyOff == 0) body = bytes.concat(body, hex"5f35");
        else body = bytes.concat(body, hex"60", bytes1(keyOff), hex"35");
        if (dirtyPadding) body = bytes.concat(body, hex"6bffffffffffffffffffffffff17");
        body = bytes.concat(body, hex"604052");
        // mem[0x60] = calldataload(keyOff + 20) [| low 12 bytes 0xff]
        body = bytes.concat(body, hex"60", bytes1(keyOff + 20), hex"35");
        if (dirtyPadding) body = bytes.concat(body, hex"6bffffffffffffffffffffffff17");
        body = bytes.concat(body, hex"606052");
        // mem[0x80] = (calldataload(eOff) >> 224) [| high 28 bytes 0xff]
        body = bytes.concat(body, hex"60", bytes1(eOff), hex"3560e01c");
        if (dirtyPadding) body = bytes.concat(body, hex"7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000017");
        body = bytes.concat(body, hex"608052");
        // mem[0xa0] = calldataload(msgOff)
        if (msgOff == 0) body = bytes.concat(body, hex"5f3560a052");
        else body = bytes.concat(body, hex"60", bytes1(msgOff), hex"3560a052");
        // mem[0xc0] = calldataload(msgOff + 32) [| low 24 bytes 0xff]
        body = bytes.concat(body, hex"60", bytes1(msgOff + 32), hex"35");
        if (dirtyPadding) body = bytes.concat(body, hex"77ffffffffffffffffffffffffffffffffffffffffffffffff17");
        body = bytes.concat(body, hex"60c052");
        // Optional stack sentinel (0xcafebabe) + direct jump to PC = 4 (returns to contPc = 4 + |core|!)
        if (dirtyMem) body = bytes.concat(body, hex"63cafebabe");
        body = bytes.concat(body, hex"600456");

        // Header at dispatchPc: JUMPDEST(1) + CALLDATASIZE(1) + PUSH2 expectedLen(3) + XOR(1) + PUSH2 revertPc(3) + JUMPI(1) = 10 B
        uint256 revertPc = dispatchPc + 10 + body.length;
        require(revertPc < 0x10000, "revert pc overflow");
        bytes memory dispatch = bytes.concat(
            hex"5b3661", bytes2(expectedLen), hex"1861", bytes2(uint16(revertPc)), hex"57",
            body,
            hex"5b5f5ffd"
        );
        return bytes.concat(hex"61", bytes2(uint16(dispatchPc)), hex"56", core, cont, dispatch);
    }}
"""


def test_source(vectors, rejected):
    """The test of the standalone ABI verifier and Solidity library (`test/LeanXmss.t.sol`)."""
    at_len = SIG_AT - 32

    def args(pk, e, m):
        w = lambda x: "0x" + x.ljust(32, bytes(1)).hex()
        return f"{w(pk[:N])}, {w(pk[N:])}, {e}, {w(m[:32])}, {w(m[32:])}"

    cases = ""
    for label, pk, e, m, sig in vectors:
        cases += f"""
    function test_{label}() public {{
        check("{label}", {args(pk, e, m)},
            hex"{sig.hex()}");
    }}
"""
    for label, pk, e, m, sig in rejected:
        cases += f"""
    function test_{label}() public view {{
        refused(abi.encodeCall(v.verify, ({args(pk, e, m)},
            hex"{sig.hex()}")), "{label}: accepted");
        require(!LeanXmss.verifyMemory(v, bytes{N}(hex"{pk[:N].hex()}"), bytes{N}(hex"{pk[N:].hex()}"), {e},
            bytes32(hex"{m[:32].hex()}"), bytes{TAIL}(hex"{m[32:].hex()}"), hex"{sig.hex()}"),
            "{label}: library accepted");
    }}
"""
    fold, total, _ = digit_sum()
    fold = ("\n" + " " * 12).join(fold)
    v0_label, v0_pk, v0_e, v0_m, v0_sig = vectors[0]
    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py.
pragma solidity {SOLC_VERSION};

import {{ILeanXmss}} from "../src/ILeanXmss.sol";
import {{LeanXmss}} from "../src/LeanXmss.sol";
import {{LeanXmssDeployer}} from "../src/LeanXmssDeployer.sol";

contract LeanXmssTest {{
    event log_named_uint(string key, uint256 val);

    ILeanXmss v;
    address emptyStop;

    function setUp() public {{
        v = LeanXmssDeployer.deploy();
        emptyStop = deployStop();
        require(LeanXmss.isValidVerifier(address(v)), "deployed verifier codehash mismatch");
        require(address(LeanXmss.requireValidVerifier(address(v))) == address(v), "requireValidVerifier failed");
    }}

{RUN}
    /// The call returns false: it neither returns true nor reverts.
    function refused(bytes memory cd, string memory what) internal view {{
        address a = address(v);
        bool success;
        uint256 size;
        uint256 value;
        assembly {{
            mstore(0, 1)
            success := staticcall(gas(), a, add(cd, 32), mload(cd), 0, 32)
            size := returndatasize()
            value := mload(0)
        }}
        require(success, string.concat(what, " (the call reverts)"));
        require(size == 32 && value == 0, what);
    }}

    /// The call reverts.
    function reverts(bytes memory cd, string memory what) internal view {{
        (bool success,) = address(v).staticcall(cd);
        require(!success, what);
    }}

    /// External trampoline to exercise the `bytes calldata` overload of `LeanXmss.verify`.
    function verifyViaCalldataLib(
        bytes{N} root,
        bytes{N} P,
        uint32 e,
        bytes32 m0,
        bytes{TAIL} m1,
        bytes calldata sig
    ) external view returns (bool) {{
        return LeanXmss.verify(v, root, P, e, m0, m1, sig);
    }}

    /// The call with one bit of its calldata flipped (byte `pos`, bit `bit`) is rejected: it reverts if `revert_`,
    /// else it returns false.
    function flipped(bytes memory cd, uint256 pos, uint256 bit, bool revert_) internal view {{
        cd[pos] ^= bytes1(uint8(1 << bit));
        if (revert_) reverts(cd, "a call with an out-of-range head byte set does not revert");
        else refused(cd, "a tampered call is accepted");
        cd[pos] ^= bytes1(uint8(1 << bit));
    }}

    function check(string memory label, bytes32 root, bytes32 P, uint32 e, bytes32 m0, bytes32 m1, bytes memory sig) internal {{
        bytes memory cd = abi.encodeCall(v.verify, (root, P, e, m0, m1, sig));
        (bool ok,) = run(address(v), emptyStop, cd);           // warms both accounts
        require(ok, "a valid signature is rejected");
        uint256 used;
        (ok, used) = run(address(v), emptyStop, cd);
        require(ok);
        require(LeanXmss.verifyMemory(v, bytes{N}(root), bytes{N}(P), e, m0, bytes{TAIL}(m1), sig),
            "LeanXmss.verifyMemory rejected valid sig");
        require(this.verifyViaCalldataLib(bytes{N}(root), bytes{N}(P), e, m0, bytes{TAIL}(m1), sig),
            "LeanXmss.verify (calldata) rejected valid sig");
        uint256 zeros;
        for (uint256 i = 0; i < cd.length; i++) if (cd[i] == 0) zeros++;
        emit log_named_uint(string.concat(label, ": signature bytes"), sig.length);
        emit log_named_uint(string.concat(label, ": calldata bytes"), cd.length);
        emit log_named_uint(string.concat(label, ": calldata zero bytes"), zeros);
        emit log_named_uint(string.concat(label, ": execution gas (call, warm)"), used);
        // the calldata: selector, root at 4, P at 36, e at 68, m0 at 100, m1 at 132, offset at 164, length at {at_len},
        // the signature at {SIG_AT}
        for (uint256 i = 0; i < 1280; i++)
            flipped(cd, 4 + i / 8, i % 8,
                (i < 512 && (i / 8) % 32 >= {N}) ||
                (i >= 512 && i < 768 && (i / 8) % 32 < 28) ||
                (i >= 1024 && (i / 8) % 32 >= {TAIL}));
        reverts(abi.encodeCall(v.verify, (root | bytes32(uint256(type(uint{8 * (32 - N)}).max)), P, e, m0, m1, sig)),
            "a root with its low bytes set does not revert");
        reverts(abi.encodeCall(v.verify, (root, P | bytes32(uint256(type(uint{8 * (32 - N)}).max)), e, m0, m1, sig)),
            "a P with its low bytes set does not revert");
        reverts(abi.encodeCall(v.verify, (root, P, e, m0, m1 | bytes32(uint256(type(uint{8 * (32 - TAIL)}).max)), sig)),
            "an m1 with its low bytes set does not revert");
        for (uint256 i = 0; i < sig.length; i++) flipped(cd, {SIG_AT} + i, i % 8, false);
        (ok,) = run(address(v), emptyStop, cd);
        require(ok);
        // other lengths, the bytes of the call left as they are: the length word alone, one less and one more
        uint256 len = sig.length;
        assembly {{
            mstore(add(cd, {at_len + 32}), sub(len, 1))
        }}
        refused(cd, "a signature declared one byte shorter is accepted");
        assembly {{
            mstore(add(cd, {at_len + 32}), add(len, 1))
        }}
        refused(cd, "a signature declared one byte longer is accepted");
        assembly {{
            mstore(add(cd, {at_len + 32}), len)
        }}
        // the call cut short: the ABI decoder reverts
        uint256 size = cd.length;
        assembly {{
            mstore(cd, sub(size, 32))
        }}
        reverts(cd, "a call cut short does not revert");
        assembly {{
            mstore(cd, size)
        }}
        (ok,) = run(address(v), emptyStop, cd);
        require(ok);
        // the signature at another offset, a word after its place: valid ABI, but not the verifier's
        reverts(abi.encodePacked(v.verify.selector, root, P, uint256(e), m0, m1, uint256({SIG_AT - 4:#x}), uint256(0), len, sig),
            "a signature at another offset does not revert");
        // and re-encoded: one byte more, one byte less (both ABI and typed library)
        bytes memory longer = bytes.concat(sig, hex"00");
        refused(abi.encodeCall(v.verify, (root, P, e, m0, m1, longer)), "a longer signature is accepted");
        require(!LeanXmss.verifyMemory(v, bytes{N}(root), bytes{N}(P), e, m0, bytes{TAIL}(m1), longer),
            "library accepted longer signature");
        require(!this.verifyViaCalldataLib(bytes{N}(root), bytes{N}(P), e, m0, bytes{TAIL}(m1), longer),
            "calldata library accepted longer signature");
        assembly {{
            mstore(sig, sub(mload(sig), 1))
        }}
        refused(abi.encodeCall(v.verify, (root, P, e, m0, m1, sig)), "a shorter signature is accepted");
        require(!LeanXmss.verifyMemory(v, bytes{N}(root), bytes{N}(P), e, m0, bytes{TAIL}(m1), sig),
            "library accepted shorter signature");
    }}

    /// Tests standalone selector, non-zero callvalue, unpadded tail, extra trailing bytes, CREATE2 deployer, and codehash pinning.
    function test_standalone_header_tail_and_library_safety() public {{
        bytes memory cd = abi.encodeCall(v.verify, ({args(v0_pk, v0_e, v0_m)}, hex"{v0_sig.hex()}"));

        // Wrong selector reverts (flip each selector byte)
        for (uint256 i = 0; i < 4; i++) {{
            cd[i] ^= 0x01;
            reverts(cd, "wrong selector did not revert");
            cd[i] ^= 0x01;
        }}

        // Non-zero callvalue reverts
        (bool paidOk,) = address(v).call{{value: 1}}(cd);
        require(!paidOk, "non-zero callvalue did not revert");

        // Exact unpadded signature bytes (0xe4 + 2260 = 2488 B, omitting trailing 12 B ABI zero pad) are accepted
        bytes memory unpadded = abi.encodePacked(
            v.verify.selector,
            bytes32(0x{v0_pk[:N].ljust(32, bytes(1)).hex()}),
            bytes32(0x{v0_pk[N:].ljust(32, bytes(1)).hex()}),
            uint256({v0_e}),
            bytes32(0x{v0_m[:32].hex()}),
            bytes32(0x{v0_m[32:].ljust(32, bytes(1)).hex()}),
            uint256({SIG_AT - 36:#x}),
            uint256({SIG}),
            hex"{v0_sig.hex()}"
        );
        require(unpadded.length == {SIG_AT + SIG}, "unexpected unpadded length");
        (bool ok,) = run(address(v), emptyStop, unpadded);
        require(ok, "unpadded tail was rejected");

        // One byte shorter than declared sigLen reverts
        assembly {{ mstore(unpadded, sub(mload(unpadded), 1)) }}
        reverts(unpadded, "truncated declared signature did not revert");

        // Extra trailing bytes after the signature are tolerated (accepted)
        (ok,) = run(address(v), emptyStop, bytes.concat(cd, hex"deadbeef"));
        require(ok, "extra trailing bytes were rejected");

        // Deterministic CREATE2 deployment matches predicted address and RUNTIME_CODEHASH; duplicate salt reverts
        bytes32 salt = keccak256("leanXMSS-v1");
        address predicted = LeanXmssDeployer.computeAddress(address(this), salt);
        ILeanXmss det = LeanXmssDeployer.deployDeterministic(salt);
        require(address(det) == predicted, "CREATE2 address mismatch");
        require(LeanXmss.isValidVerifier(address(det)), "CREATE2 codehash mismatch");
        require(det.verify({args(v0_pk, v0_e, v0_m)}, hex"{v0_sig.hex()}"), "CREATE2 verifier failed");
        (bool dupOk, bytes memory dupErr) = address(this).call(abi.encodeCall(this.deployDetExternal, (salt)));
        require(!dupOk && dupErr.length == 4 && bytes4(dupErr) == LeanXmssDeployer.DeploymentFailed.selector,
            "duplicate CREATE2 salt did not revert with DeploymentFailed");

        // Exact-length cryptographically invalid signature rejected through calldata library & verifyChecked
        bytes memory badSig = hex"{v0_sig.hex()}";
        badSig[badSig.length - 1] ^= 0x01;
        require(!this.verifyViaCalldataLib(bytes{N}(hex"{v0_pk[:N].hex()}"), bytes{N}(hex"{v0_pk[N:].hex()}"),
            {v0_e}, bytes32(hex"{v0_m[:32].hex()}"), bytes{TAIL}(hex"{v0_m[32:].hex()}"), badSig),
            "calldata library accepted exact-length invalid sig");
        require(this.verifyCheckedExternal(address(v), bytes{N}(hex"{v0_pk[:N].hex()}"), bytes{N}(hex"{v0_pk[N:].hex()}"),
            {v0_e}, bytes32(hex"{v0_m[:32].hex()}"), bytes{TAIL}(hex"{v0_m[32:].hex()}"), hex"{v0_sig.hex()}"),
            "verifyChecked rejected valid sig");
        require(!this.verifyCheckedExternal(address(v), bytes{N}(hex"{v0_pk[:N].hex()}"), bytes{N}(hex"{v0_pk[N:].hex()}"),
            {v0_e}, bytes32(hex"{v0_m[:32].hex()}"), bytes{TAIL}(hex"{v0_m[32:].hex()}"), badSig),
            "verifyChecked accepted invalid sig");

        // Non-boolean return word (2) from a bad contract reverts on ABI bool decoding
        // Runtime: PUSH1 2; PUSH0; MSTORE; PUSH1 32; PUSH0; RETURN (60025f5260205ff3, 8 B)
        // Init (9 B header): PUSH1 8; DUP1; PUSH1 9; PUSH0; CODECOPY; PUSH0; RETURN + runtime
        bytes memory badBoolInit = hex"60088060095f395ff360025f5260205ff3";
        address badBoolAddr;
        assembly {{ badBoolAddr := create(0, add(badBoolInit, 32), mload(badBoolInit)) }}
        require(badBoolAddr != address(0), "badBool deploy failed");
        (bool probeOk, bytes memory probeRet) = badBoolAddr.staticcall("");
        require(probeOk && probeRet.length == 32 && abi.decode(probeRet, (uint256)) == 2, "badBool probe failed");
        (bool badBoolCallOk,) = address(this).staticcall(abi.encodeCall(this.verifyMemoryAgainst, (
            ILeanXmss(badBoolAddr), bytes{N}(hex"{v0_pk[:N].hex()}"), bytes{N}(hex"{v0_pk[N:].hex()}"),
            {v0_e}, bytes32(hex"{v0_m[:32].hex()}"), bytes{TAIL}(hex"{v0_m[32:].hex()}"), hex"{v0_sig.hex()}"
        )));
        require(!badBoolCallOk, "non-boolean returndata (2) did not revert");

        // Codehash check rejects arbitrary contracts / EOAs with exact InvalidVerifierCodehash selector
        require(!LeanXmss.isValidVerifier(address(this)), "accepted test contract as verifier");
        require(!LeanXmss.isValidVerifier(emptyStop), "accepted STOP contract as verifier");
        require(!LeanXmss.isValidVerifier(address(0xdead)), "accepted EOA as verifier");
        (bool checkOk, bytes memory checkErr) = address(this).staticcall(abi.encodeCall(this.checkRequireValid, (address(this))));
        require(!checkOk && checkErr.length >= 4 && bytes4(checkErr) == LeanXmss.InvalidVerifierCodehash.selector,
            "requireValidVerifier did not revert with InvalidVerifierCodehash");
        (bool checkedCallOk, bytes memory checkedErr) = address(this).staticcall(abi.encodeCall(
            this.verifyCheckedExternal, (address(this), bytes{N}(hex"{v0_pk[:N].hex()}"), bytes{N}(hex"{v0_pk[N:].hex()}"),
            {v0_e}, bytes32(hex"{v0_m[:32].hex()}"), bytes{TAIL}(hex"{v0_m[32:].hex()}"), hex"{v0_sig.hex()}")));
        require(!checkedCallOk && checkedErr.length >= 4 && bytes4(checkedErr) == LeanXmss.InvalidVerifierCodehash.selector,
            "verifyChecked did not revert with InvalidVerifierCodehash");
    }}

    function checkRequireValid(address candidate) external view returns (ILeanXmss) {{
        return LeanXmss.requireValidVerifier(candidate);
    }}

    function deployDetExternal(bytes32 salt) external returns (ILeanXmss) {{
        return LeanXmssDeployer.deployDeterministic(salt);
    }}

    function verifyCheckedExternal(
        address verifier,
        bytes{N} root,
        bytes{N} P,
        uint32 e,
        bytes32 m0,
        bytes{TAIL} m1,
        bytes calldata sig
    ) external view returns (bool) {{
        return LeanXmss.verifyChecked(verifier, root, P, e, m0, m1, sig);
    }}

    function verifyMemoryAgainst(
        ILeanXmss target,
        bytes{N} root,
        bytes{N} P,
        uint32 e,
        bytes32 m0,
        bytes{TAIL} m1,
        bytes memory sig
    ) external pure returns (bool) {{
        return LeanXmss.verifyMemory(target, root, P, e, m0, m1, sig);
    }}
{cases}
    /// The sum of the digits as the verifier takes it (evm/gen.py: digit_sum).
    function lanes(uint256 d) internal pure returns (uint256 total) {{
        assembly {{
            {fold}
            total := {total}
        }}
    }}

    /// The sum of the {V} digits of {DB} bits, the first {N} bytes of the word, {PER} per byte, the most significant first, one by one.
    function plain(uint256 d) internal pure returns (uint256 total) {{
        for (uint256 i = 0; i < {V}; i++) total += (d >> (256 - {DB} * (i + 1))) & {W - 1};
    }}

    /// For each byte of the code, its 256 values, the other digits all 0, all {W - 1}, alternately {W - 1} and 0, or those
    /// of two hashes, the {256 - 8 * N} bits past the code all 0 or all 1; and 4,096 words of hashes.
    function test_digit_sum() public pure {{
        uint256 code = ((uint256(1) << {8 * N}) - 1) << {256 - 8 * N};
        uint256 alternate;
        for (uint256 i = 0; i < 256; i += 4) alternate |= uint256(3) << i;
        uint256[5] memory bases = [uint256(0), code, alternate, uint256(keccak256("base0")), uint256(keccak256("base1"))];
        for (uint256 b = 0; b < bases.length; b++) {{
            for (uint256 tail = 0; tail < 2; tail++) {{
                uint256 word = (bases[b] & code) | (tail == 0 ? 0 : (uint256(1) << {256 - 8 * N}) - 1);
                for (uint256 k = 0; k < {N}; k++) {{
                    uint256 pos = 256 - 8 * (k + 1);
                    uint256 cleared = word & ~(uint256(255) << pos);
                    for (uint256 x = 0; x < 256; x++) {{
                        uint256 w = cleared | (x << pos);
                        require(lanes(w) == plain(w), "the sum of the digits in lanes differs");
                    }}
                }}
            }}
        }}
        for (uint256 i = 0; i < 4096; i++) {{
            uint256 w = uint256(keccak256(abi.encode(i)));
            require(lanes(w) == plain(w), "the sum of the digits in lanes differs");
        }}
    }}
}}
"""


def embed_test_source(vectors, rejected):
    """Tests for the embeddable PC = 4 fixed-continuation verifier blob (`test/LeanXmssEmbed.t.sol`)."""
    fold, total, _ = digit_sum()
    fold_str = ("\n" + " " * 12).join(fold)

    valid_checks = ""
    for label, pk, e, m, sig in vectors:
        valid_checks += f"""
    function test_embed_{label}() public {{
        checkEmbedded("{label}", hex"{pk.hex()}", {e}, hex"{m.hex()}",
            hex"{sig.hex()}");
    }}
"""
    rejected_checks = ""
    for label, pk, e, m, sig in rejected:
        rejected_checks += f"""
    function test_embed_{label}() public view {{
        checkRejectedEmbedded(hex"{pk.hex()}", {e}, hex"{m.hex()}",
            hex"{sig.hex()}", "{label}");
    }}
"""
    v0_label, v0_pk, v0_e, v0_m, v0_sig = vectors[0]
    below = next(r for r in rejected if r[0] == "python_sum_below")
    above = next(r for r in rejected if r[0] == "python_sum_above")

    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py.
pragma solidity {SOLC_VERSION};

import {{ILeanXmss}} from "../src/ILeanXmss.sol";
import {{LeanXmss}} from "../src/LeanXmss.sol";
import {{LeanXmssDeployer}} from "../src/LeanXmssDeployer.sol";
import {{EmbeddedHostHashes}} from "./helpers/EmbeddedHostHashes.sol";

interface Vm {{
    function readFile(string calldata path) external view returns (string memory);
    function parseBytes(string calldata s) external pure returns (bytes memory);
    function etch(address who, bytes calldata code) external;
}}

contract LeanXmssEmbedTest {{
    event log_named_uint(string key, uint256 val);

    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    address constant HOST_RAW       = address(0xc001);
    address constant HOST_BUILDER   = address(0xc002);
    address constant HOST_VALIDATOR = address(0xc003);
    address constant HOST_DIRTY_PAD = address(0xc004);

    uint16 constant RAW_LEN       = {RAW_CALLDATA};
    uint16 constant BUILDER_LEN   = {xmss.MSG_LEN + 4 + 4 + 2 * N + SIG};
    uint16 constant VALIDATOR_LEN = {xmss.MSG_LEN + 4 + 4 + 2 * N + 36 + SIG};

    bytes blob;
    address emptyStop;

{RUN}
{BUILD_HOST}
    function setUp() public {{
        blob = vm.parseBytes(vm.readFile("bytecode/leanxmss.hex"));
        require(blob.length > 0 && blob[0] == 0x5b, "blob must start with JUMPDEST");
        require(keccak256(blob) == LeanXmss.CORE_CODEHASH, "core blob hash mismatch");
        emptyStop = deployStop();
        // Raw host: key@0 (40), e@40 (4 BE), msg@44 (40), sig@84 (2260) -> 2,344 B
        bytes memory rawRt = buildHost(blob, RAW_LEN, 0, 40, 84, 44, false, false);
        require(rawRt.length == EmbeddedHostHashes.RAW_HOST_BYTES && keccak256(rawRt) == EmbeddedHostHashes.RAW_HOST_HASH, "raw host hash mismatch");
        vm.etch(HOST_RAW, rawRt);
        // Builder host: msg@0 (40), e@40 (4 BE), filler@44 (4), key@48 (40), sig@88 (2260) -> 2,348 B; dirty mem + ceiling 0x6e0
        bytes memory builderRt = buildHost(blob, BUILDER_LEN, 48, 40, 88, 0, true, false);
        require(builderRt.length == EmbeddedHostHashes.BUILDER_HOST_BYTES && keccak256(builderRt) == EmbeddedHostHashes.BUILDER_HOST_HASH, "builder host hash mismatch");
        vm.etch(HOST_BUILDER, builderRt);
        // Validator host: msg@0 (40), e@40 (4 BE), filler@44 (4), key@48 (40), filler@88 (36), sig@124 (2260) -> 2,384 B
        bytes memory validatorRt = buildHost(blob, VALIDATOR_LEN, 48, 40, 124, 0, true, false);
        require(validatorRt.length == EmbeddedHostHashes.VALIDATOR_HOST_BYTES && keccak256(validatorRt) == EmbeddedHostHashes.VALIDATOR_HOST_HASH, "validator host hash mismatch");
        vm.etch(HOST_VALIDATOR, validatorRt);
        // Dirty-padding host: sets all unused padding bytes of root, P, e (high 28 B), and m1 to 0xff + dirty mem
        bytes memory dirtyPadRt = buildHost(blob, RAW_LEN, 0, 40, 84, 44, true, true);
        require(dirtyPadRt.length == EmbeddedHostHashes.DIRTY_PAD_HOST_BYTES && keccak256(dirtyPadRt) == EmbeddedHostHashes.DIRTY_PAD_HOST_HASH, "dirty_pad host hash mismatch");
        vm.etch(HOST_DIRTY_PAD, dirtyPadRt);
    }}

    /// Standalone runtime embeds evm/bytecode/leanxmss.hex verbatim at PC = {ENTRY_PC:#x} with fixed continuation at 4 + |V|.
    function test_standalone_embeds_verbatim_blob() public {{
        ILeanXmss standalone = LeanXmssDeployer.deploy();
        bytes memory rt = address(standalone).code;
        bytes memory expectedRt = vm.parseBytes(vm.readFile("bytecode/leanxmss_standalone.hex"));
        bytes memory expectedInit = vm.parseBytes(vm.readFile("bytecode/leanxmss_standalone_initcode.hex"));
        require(keccak256(LeanXmssDeployer.initCode()) == keccak256(expectedInit),
            "LeanXmssDeployer.initCode differs from leanxmss_standalone_initcode.hex");
        require(keccak256(rt) == keccak256(expectedRt), "deployed runtime differs from leanxmss_standalone.hex");
        require(keccak256(rt) == LeanXmss.RUNTIME_CODEHASH, "deployed runtime differs from RUNTIME_CODEHASH");

        uint256 contPc = {ENTRY_PC} + blob.length;
        uint256 dispatchPc = contPc + 5;
        require(rt.length > dispatchPc, "standalone runtime too short");
        require(rt[0] == 0x61 && rt[3] == 0x56, "missing PUSH2; JUMP trampoline");
        require((uint256(uint8(rt[1])) << 8) | uint256(uint8(rt[2])) == dispatchPc, "trampoline target mismatch");
        bytes memory embedded = new bytes(blob.length);
        for (uint256 i = 0; i < blob.length; i++) embedded[i] = rt[{ENTRY_PC} + i];
        require(keccak256(embedded) == keccak256(blob), "standalone bytecode does not match leanxmss.hex verbatim");
        require(
            rt[contPc] == 0x5b && rt[contPc + 1] == 0x60 && rt[contPc + 2] == 0x20
                && rt[contPc + 3] == 0x5f && rt[contPc + 4] == 0xf3,
            "missing 5-byte fixed continuation at 4 + |V|"
        );
        require(rt[dispatchPc] == 0x5b, "standalone dispatch entry is not JUMPDEST");
    }}

    /// Embedded hosts enforce exact calldata lengths (rejecting truncated or oversized payloads).
    function test_embed_hosts_reject_wrong_length() public view {{
        bytes memory raw = bytes.concat(hex"{v0_pk.hex()}", bytes4(uint32({v0_e})), hex"{v0_m.hex()}", hex"{v0_sig.hex()}");
        bytes memory builder = bytes.concat(hex"{v0_m.hex()}", bytes4(uint32({v0_e})), filled(4, 0x00), hex"{v0_pk.hex()}", hex"{v0_sig.hex()}");
        bytes memory validator = bytes.concat(hex"{v0_m.hex()}", bytes4(uint32({v0_e})), filled(4, 0x00), hex"{v0_pk.hex()}", filled(36, 0x00), hex"{v0_sig.hex()}");

        require(callHost(HOST_RAW, raw), "valid raw failed");
        require(callHost(HOST_BUILDER, builder), "valid builder failed");
        require(callHost(HOST_VALIDATOR, validator), "valid validator failed");

        // 1 byte longer reverts
        (bool s1,) = HOST_RAW.staticcall(bytes.concat(raw, hex"00"));
        require(!s1, "raw host accepted 1 extra byte");
        (bool s2,) = HOST_BUILDER.staticcall(bytes.concat(builder, hex"00"));
        require(!s2, "builder host accepted 1 extra byte");
        (bool s3,) = HOST_VALIDATOR.staticcall(bytes.concat(validator, hex"00"));
        require(!s3, "validator host accepted 1 extra byte");

        // 1 byte shorter (e.g. truncated sibling) reverts
        assembly {{ mstore(raw, sub(mload(raw), 1)) }}
        (bool s4,) = HOST_RAW.staticcall(raw);
        require(!s4, "raw host accepted 1 missing byte");
        assembly {{ mstore(builder, sub(mload(builder), 1)) }}
        (bool s5,) = HOST_BUILDER.staticcall(builder);
        require(!s5, "builder host accepted 1 missing byte");
        assembly {{ mstore(validator, sub(mload(validator), 1)) }}
        (bool s6,) = HOST_VALIDATOR.staticcall(validator);
        require(!s6, "validator host accepted 1 missing byte");
    }}

    /// Verifies the emitted blob's actual codeword branch rejects off-sum digests early (< 2,000 gas) while a
    /// valid-codeword sibling flip runs the full chain+Merkle path (> 18,000 gas) before failing root equality.
    function test_emitted_blob_codeword_branch() public view {{
        bytes memory belowCd = bytes.concat(hex"{below[1].hex()}", bytes4(uint32({below[2]})), hex"{below[3].hex()}", hex"{below[4].hex()}");
        bytes memory aboveCd = bytes.concat(hex"{above[1].hex()}", bytes4(uint32({above[2]})), hex"{above[3].hex()}", hex"{above[4].hex()}");
        bytes memory sibCd = bytes.concat(hex"{v0_pk.hex()}", bytes4(uint32({v0_e})), hex"{v0_m.hex()}", hex"{v0_sig.hex()}");
        sibCd[sibCd.length - 1] ^= 0x01; // flip last sibling bit: digest & codeword unchanged, root differs

        // Warm
        run(HOST_RAW, emptyStop, belowCd);
        (bool okBelow, uint256 gasBelow) = run(HOST_RAW, emptyStop, belowCd);
        (bool okAbove, uint256 gasAbove) = run(HOST_RAW, emptyStop, aboveCd);
        (bool okSib, uint256 gasSib) = run(HOST_RAW, emptyStop, sibCd);
        require(!okBelow && !okAbove && !okSib, "bad sig accepted");
        require(gasBelow < 2000 && gasAbove < 2000, "off-sum digest did not exit at emitted codeword branch");
        require(gasSib > 18000, "sibling flip exited before Merkle root check");
    }}

    function filled(uint256 n, bytes1 val) internal pure returns (bytes memory out) {{
        out = new bytes(n);
        for (uint256 i = 0; i < n; i++) out[i] = val;
    }}

    function callHost(address host, bytes memory cd) internal view returns (bool ok) {{
        bool success;
        uint256 size;
        uint256 word;
        assembly {{
            mstore(0, 2)
            success := staticcall(gas(), host, add(cd, 32), mload(cd), 0, 32)
            size := returndatasize()
            word := mload(0)
        }}
        require(success, "host reverted (memory overrun, length error, or bad jump)");
        require(size == 32 && (word == 0 || word == 1), "unexpected host return");
        ok = word == 1;
    }}

    function checkEmbedded(string memory label, bytes memory pk, uint32 e, bytes memory m, bytes memory sig) internal {{
        bytes memory raw = bytes.concat(pk, bytes4(e), m, sig);
        (bool ok,) = run(HOST_RAW, emptyStop, raw);            // warms accounts
        require(ok, "raw host rejected valid sig");
        uint256 used;
        (ok, used) = run(HOST_RAW, emptyStop, raw);
        require(ok);
        emit log_named_uint(string.concat(label, ": embedded execution gas (raw host, warm)"), used);

        // Builder & validator offset hosts with dirty 0xff memory, memory-ceiling {MEMORY_END:#x} checks, and varying unread fillers
        bytes1[3] memory fillers = [bytes1(0x00), bytes1(0xff), bytes1(0x5a)];
        for (uint256 f = 0; f < fillers.length; f++) {{
            bytes memory builderCd = bytes.concat(m, bytes4(e), filled(4, fillers[f]), pk, sig);
            bytes memory validatorCd = bytes.concat(m, bytes4(e), filled(4, fillers[f]), pk, filled(36, fillers[f]), sig);
            require(callHost(HOST_BUILDER, builderCd), "builder host rejected valid sig");
            require(callHost(HOST_VALIDATOR, validatorCd), "validator host rejected valid sig");
        }}

        // Dirty padding bytes of root, P, e (high 28 B), and m1 are sanitized internally
        require(callHost(HOST_DIRTY_PAD, raw), "dirty-padding host rejected valid sig");

        // Single-bit flips across message, every bit of leaf index e, key, and every signature byte reject cleanly
        bytes memory vCd = bytes.concat(m, bytes4(e), filled(4, 0xff), pk, filled(36, 0xff), sig);
        for (uint256 i = 0; i < {xmss.MSG_LEN}; i++) {{
            vCd[i] ^= bytes1(uint8(1 << (i % 8)));
            require(!callHost(HOST_VALIDATOR, vCd), "validator host accepted tampered message");
            vCd[i] ^= bytes1(uint8(1 << (i % 8)));
        }}
        for (uint256 i = 0; i < 32; i++) {{
            vCd[{xmss.MSG_LEN} + i / 8] ^= bytes1(uint8(1 << (i % 8)));
            require(!callHost(HOST_VALIDATOR, vCd), "validator host accepted tampered leaf index");
            vCd[{xmss.MSG_LEN} + i / 8] ^= bytes1(uint8(1 << (i % 8)));
        }}
        for (uint256 i = 0; i < {2 * N}; i++) {{
            vCd[{xmss.MSG_LEN + 4 + 4} + i] ^= bytes1(uint8(1 << (i % 8)));
            require(!callHost(HOST_VALIDATOR, vCd), "validator host accepted tampered key");
            vCd[{xmss.MSG_LEN + 4 + 4} + i] ^= bytes1(uint8(1 << (i % 8)));
        }}
        for (uint256 i = 0; i < sig.length; i++) {{
            vCd[{xmss.MSG_LEN + 4 + 4 + 2 * N + 36} + i] ^= bytes1(uint8(1 << (i % 8)));
            require(!callHost(HOST_VALIDATOR, vCd), "validator host accepted tampered signature byte");
            vCd[{xmss.MSG_LEN + 4 + 4 + 2 * N + 36} + i] ^= bytes1(uint8(1 << (i % 8)));
        }}
    }}

    function checkRejectedEmbedded(bytes memory pk, uint32 e, bytes memory m, bytes memory sig, string memory label) internal view {{
        bytes memory raw = bytes.concat(pk, bytes4(e), m, sig);
        bytes memory builderCd = bytes.concat(m, bytes4(e), filled(4, 0xff), pk, sig);
        bytes memory validatorCd = bytes.concat(m, bytes4(e), filled(4, 0xff), pk, filled(36, 0xff), sig);
        require(!callHost(HOST_RAW, raw), string.concat(label, ": raw host accepted"));
        require(!callHost(HOST_BUILDER, builderCd), string.concat(label, ": builder host accepted"));
        require(!callHost(HOST_VALIDATOR, validatorCd), string.concat(label, ": validator host accepted"));
        require(!callHost(HOST_DIRTY_PAD, raw), string.concat(label, ": dirty-padding host accepted"));
    }}
{valid_checks}{rejected_checks}
    // ------------------------------------------------------------------------
    // Exhaustive codeword check tests (ported from sys-asm LeanXmssCodewordTest)
    // ------------------------------------------------------------------------

    function isCodeword(bytes32 hash) internal pure returns (bool ok) {{
        uint256 d = uint256(hash);
        uint256 s;
        assembly {{
            {fold_str}
            s := {total}
        }}
        ok = (s == {T});
    }}

    function digestOf(uint8[{V}] memory digits) internal pure returns (bytes32) {{
        bytes memory out = new bytes(32);
        for (uint256 i = 0; i < {V}; i++) {{
            out[i / 4] |= bytes1(uint8(uint256(digits[i]) << (6 - 2 * (i % 4))));
        }}
        return bytes32(out);
    }}

    function digitsOf(bytes32 hash) internal pure returns (uint8[{V}] memory digits) {{
        for (uint256 i = 0; i < {V}; i++) {{
            digits[i] = uint8((uint256(hash) >> (256 - {DB} * (i + 1))) & {W - 1});
        }}
    }}

    function sumOf(uint8[{V}] memory digits) internal pure returns (uint256 s) {{
        for (uint256 i = 0; i < {V}; i++) s += digits[i];
    }}

    function placeOf(uint256 order, uint256 k) internal pure returns (uint256) {{
        if (order == 0) return k;
        if (order == 1) return {V - 1} - k;
        if (order == 2) return (k * 4) % {V} + (k * 4) / {V};
        return (k * 29) % {V};
    }}

    function test_codeword_every_sum() public pure {{
        for (uint256 s = 0; s <= {V * (W - 1)}; s++) {{
            for (uint256 order = 0; order < 4; order++) {{
                uint8[{V}] memory packed;
                uint8[{V}] memory spread;
                for (uint256 k = 0; k < s; k++) {{
                    packed[placeOf(order, k / {W - 1})]++;
                    spread[placeOf(order, k % {V})]++;
                }}
                require(isCodeword(digestOf(packed)) == (s == {T}), "packed codeword mismatch");
                require(isCodeword(digestOf(spread)) == (s == {T}), "spread codeword mismatch");
            }}
        }}
    }}

    function test_codeword_each_digit_at_each_value() public pure {{
        for (uint256 i = 0; i < {V}; i++) {{
            for (uint8 val = 0; val < {W}; val++) {{
                uint8[{V}] memory digits;
                digits[i] = val;
                uint256 left = {T} - val;
                for (uint256 k = 1; left > 0; k++) {{
                    uint8 take = left >= {W - 1} ? {W - 1} : uint8(left);
                    digits[(i + k) % {V}] = take;
                    left -= take;
                }}
                require(isCodeword(digestOf(digits)), "expected codeword");
                if (val < {W - 1}) {{
                    digits[i] = val + 1;
                    require(!isCodeword(digestOf(digits)), "expected sum T+1 rejected");
                }}
                if (val > 0) {{
                    digits[i] = val - 1;
                    require(!isCodeword(digestOf(digits)), "expected sum T-1 rejected");
                }}
            }}
        }}
    }}

    function test_codeword_equal_digits() public pure {{
        for (uint8 val = 0; val < {W}; val++) {{
            uint8[{V}] memory digits;
            for (uint256 i = 0; i < {V}; i++) digits[i] = val;
            require(isCodeword(digestOf(digits)) == (uint256(val) * {V} == {T}), "equal-digits codeword mismatch");
        }}
    }}

    function test_codeword_fuzz(bytes32 hash, uint256 seed) public pure {{
        uint8[{V}] memory digits = digitsOf(hash);
        uint256 s = sumOf(digits);
        require(isCodeword(hash) == (s == {T}), "fuzz codeword mismatch");
        for (uint256 i = seed % {V}; s != {T}; i = (i + 1) % {V}) {{
            if (s < {T} && digits[i] < {W - 1}) {{
                digits[i]++;
                s++;
            }} else if (s > {T} && digits[i] > 0) {{
                digits[i]--;
                s--;
            }}
        }}
        require(isCodeword(digestOf(digits)), "adjusted fuzz codeword rejected");
    }}
}}
"""


def message(tag, j):
    """Message `j` (bytes) of the series `tag`: the 40 first bytes of two hashes."""
    return (K(tag + j) + K(tag + j + b"+"))[:xmss.MSG_LEN]


KEYS = [(bytes([9]) * 32, 0, 1023, (0, 677)),
        (bytes([7]) * 32, 2**H - 1024, 2**H - 1, (2**H - 1, 2**H - 1024 + 345))]


def make_vectors():
    """Signs the test vectors: accepted and rejected (label, pk, e, m, sig)."""
    vectors = []
    for key, (seed, first, last, indices) in enumerate(KEYS):
        pk, sk = xmss.keygen_range(seed, first, last)
        for j, e in zip((2 * key, 2 * key + 1), indices):
            m = message(b"message", bytes([j]))
            sig = xmss.sign(sk, e, m)
            before = calls
            check(xmss.verify(pk, e, m, sig) and calls - before == scheme.VERIFY_CALLS, "vector verify failed")
            vectors.append(("python_key%d_%d" % (key, j), pk, e, m, sig))

    S, P, prf = sk[:3]
    root = pk[:N]
    rejected = []
    R0 = int.from_bytes(xmss.keccak256(prf + P + xmss.FRAME + m + xmss.be32(e))[:N], "big")
    starts = xmss.wots_secrets(P, S, e)
    at_path = N + V * N

    def resigned(total, c):
        while sum(x := xmss.digits(P, root, e, m, R := ((R0 + c) % 2**(8 * N)).to_bytes(N, "big"))) != total:
            c += 1
        return R + b"".join(xmss.chain(P, e, i, starts[i], 0, x[i]) for i in range(V)) + sig[at_path:]

    check(resigned(T, 0) == sig, "resigned(T, 0) != sig")
    second = resigned(T, (int.from_bytes(sig[:N], "big") - R0) % 2**(8 * N) + 1)
    before = calls
    check(second != sig and xmss.verify(pk, e, m, second) and calls - before == scheme.VERIFY_CALLS, "second randomizer failed")
    vectors.append(("python_second_randomizer", pk, e, m, second))

    for name, total in (("below", T - 1), ("above", T + 1)):
        off_sum = resigned(total, 0)
        check(len(off_sum) == SIG and not xmss.verify(pk, e, m, off_sum), f"off_sum {name} accepted")
        x = xmss.digits(P, root, e, m, off_sum[:N])
        ends = [xmss.chain(P, e, i, off_sum[N + N * i:N + N * (i + 1)], x[i], W - 1) for i in range(V)]
        path = [off_sum[at_path + N * z:at_path + N * (z + 1)] for z in range(H)]
        check(xmss.climb(P, xmss.th(P, xmss.adrs(xmss.WOTS_PK, e), b"".join(ends)), e, path) == root,
              f"off_sum {name} did not reach root")
        rejected.append(("python_sum_" + name, pk, e, m, off_sum))

    for bit in sorted({8 * byte + byte % 8 for byte in range(N)} | {8 * N - 1}):
        other = (int.from_bytes(root, "big") ^ (1 << bit)).to_bytes(N, "big")
        check(not xmss.verify(other + P, e, m, sig), f"root bit {bit} accepted")
        rejected.append(("python_root_bit%d" % bit, other + P, e, m, sig))

    return vectors, rejected


def compute_static_gas_bounds(core_blob, standalone_rt):
    """Structurally verifies pass independence and branchless Merkle execution, then proves exact worst-case and
    best-case gas bounds over all 80-digit codewords summing to T for core, raw host, and standalone runtime."""
    loop_header_pc = _locate_chain_loop_header(core_blob)
    raw_host = _build_raw_host_py(core_blob)
    dummy_pk = b"\x11" * (2 * N)
    dummy_m = b"\x22" * xmss.MSG_LEN
    dummy_sig = b"\x33" * SIG

    # Locate digest slot at loop_header_pc and structurally verify V's prefix, chain-loop, and Merkle-loop CFG
    base_ds = _canonical_codeword_digits()
    base_d = bytearray(32)
    for i, v in enumerate(base_ds):
        base_d[i // 4] |= v << (6 - 2 * (i % 4))
    probe = PragueVM(raw_host, calldata=raw_call(dummy_pk, 0, dummy_m, dummy_sig),
                     override_keccak={0: bytes(base_d)}, stop_at_pcs={loop_header_pc})
    check(probe.run() == "STOP_PC", "failed probing loop_header_pc")
    d_slots = [idx for idx, val in enumerate(probe.stack) if val == int.from_bytes(base_d, "big")]
    check(len(d_slots) == 1, f"expected 1 digest slot at loop header, found {d_slots}")
    digest_byte_pc = _verify_core_gas_structure(core_blob, loop_header_pc, d_slots[0])

    em = static_gas_analysis(raw_host, raw_call(dummy_pk, 0, dummy_m, dummy_sig), loop_header_pc, digest_byte_pc)
    sa = static_gas_analysis(standalone_rt, call(dummy_pk, 0, dummy_m, dummy_sig), loop_header_pc, digest_byte_pc)
    verify_merkle_gas_invariance(raw_host, lambda e: raw_call(dummy_pk, e, dummy_m, dummy_sig))
    verify_merkle_gas_invariance(standalone_rt, lambda e: call(dummy_pk, e, dummy_m, dummy_sig))
    core_only = static_core_only_gas(core_blob, em["worst_digits"])
    return dict(core_only=core_only, embedded=em, standalone=sa)


def artifacts_and_vectors():
    """Generates, compiles directly with pinned solc, links, statically verifies, and returns (files_dict, vectors)."""
    foundry_settings()
    core_yul = core_yul_source()
    core_raw, solc_full_ver = compile_yul("LeanXmssCore", core_yul)
    core_blob = link_core_bytecode(core_raw)
    verify_core_bytecode(core_blob)
    verify_emitted_codeword_branch(core_blob)

    standalone_yul = standalone_yul_source(len(core_blob))
    sa_raw, solc_full_ver_sa = compile_yul("LeanXmssStandalone", standalone_yul)
    check(solc_full_ver_sa == solc_full_ver, "solc version changed between compilations")
    standalone_rt = link_standalone_bytecode(sa_raw, core_blob)
    verify_standalone_bytecode(standalone_rt, core_blob)
    standalone_init = minimal_initcode(standalone_rt)

    iface_sol = interface_solidity_source()
    lib_sol = library_solidity_source(core_blob, standalone_rt)
    deployer_sol = deployer_solidity_source(standalone_rt)
    manifest = bytecode_manifest(core_blob, core_yul, standalone_rt, standalone_yul)
    vectors, rejected = make_vectors()
    test_sol = test_source(vectors, rejected)
    embed_test_sol = embed_test_source(vectors, rejected)

    files = {
        "evm/yul/LeanXmssCore.yul": core_yul,
        "evm/bytecode/leanxmss.hex": core_blob.hex(),
        "evm/bytecode/leanxmss_standalone.hex": standalone_rt.hex(),
        "evm/bytecode/leanxmss_standalone_initcode.hex": standalone_init.hex(),
        "evm/bytecode/leanxmss.json": manifest,
        "evm/yul/LeanXmssStandalone.yul": standalone_yul,
        "evm/src/ILeanXmss.sol": iface_sol,
        "evm/src/LeanXmss.sol": lib_sol,
        "evm/src/LeanXmssDeployer.sol": deployer_sol,
        "evm/test/LeanXmss.t.sol": test_sol,
        "evm/test/LeanXmssEmbed.t.sol": embed_test_sol,
    }
    return files, vectors


def artifacts():
    """Generates, compiles directly with pinned solc, links, statically verifies, and returns all EVM files."""
    return artifacts_and_vectors()[0]


def write():
    """Writes all generated EVM sources, bytecode artifacts, and tests."""
    root = os.path.dirname(HERE)
    arts = artifacts()
    for rel, text in arts.items():
        full = os.path.join(root, rel)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        open(full, "w").write(text)
        print("written:", rel)
    bounds = compute_static_gas_bounds(
        bytes.fromhex(arts["evm/bytecode/leanxmss.hex"]),
        bytes.fromhex(arts["evm/bytecode/leanxmss_standalone.hex"]),
    )
    print(f"static bounds: core {bounds['core_only']} gas; "
          f"embedded raw host <= {bounds['embedded']['warm_call_gas']} warm ({bounds['embedded']['runtime_gas']} runtime); "
          f"standalone <= {bounds['standalone']['warm_call_gas']} warm ({bounds['standalone']['runtime_gas']} runtime)")


# ---------------------------------------------------------------- empirical Foundry measurement & cross-check

GAS_SAMPLE = 1024       # signatures the gas is measured on: 8 keys of 128 leaf indices, each signed once
SAMPLE_TEST = """// SPDX-License-Identifier: MIT OR Apache-2.0
// Written and removed by evm/gen.py --measure: measures both standalone LeanXmss and raw PC=4 embedded host.
pragma solidity SOLC;

import {ILeanXmss} from "../src/ILeanXmss.sol";
import {LeanXmssDeployer} from "../src/LeanXmssDeployer.sol";

interface Vm {
    function readFile(string calldata path) external view returns (string memory);
    function readFileBinary(string calldata path) external view returns (bytes memory);
    function parseBytes(string calldata s) external pure returns (bytes memory);
    function etch(address who, bytes calldata code) external;
}

contract GasSampleTest {
    event log_named_uint(string key, uint256 val);

    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address constant HOST_RAW = address(0xc001);
    ILeanXmss v;
    address emptyStop;

RUN
BUILD_HOST
    function setUp() public {
        v = LeanXmssDeployer.deploy();
        emptyStop = deployStop();
        bytes memory blob = vm.parseBytes(vm.readFile("bytecode/leanxmss.hex"));
        vm.etch(HOST_RAW, buildHost(blob, SIZE_RAW, 0, 40, 84, 44, false, false));
    }

    function test_sample() public {
        bytes memory allAbi = vm.readFileBinary("cache/gas_sample_abi.bin");
        bytes memory allRaw = vm.readFileBinary("cache/gas_sample_raw.bin");
        bytes memory cdAbi = new bytes(SIZE_ABI);
        bytes memory cdRaw = new bytes(SIZE_RAW);
        uint256 n = allAbi.length / SIZE_ABI;
        for (uint256 k = 0; k < n; k++) {
            uint256 atAbi = k * SIZE_ABI;
            uint256 atRaw = k * SIZE_RAW;
            assembly {
                mcopy(add(cdAbi, 32), add(add(allAbi, 32), atAbi), SIZE_ABI)
                mcopy(add(cdRaw, 32), add(add(allRaw, 32), atRaw), SIZE_RAW)
            }
            (bool ok,) = run(address(v), emptyStop, cdAbi);
            require(ok, "standalone: valid signature rejected");
            uint256 used;
            (ok, used) = run(address(v), emptyStop, cdAbi);
            require(ok);
            emit log_named_uint("sample_standalone: gas", used);

            (ok,) = run(HOST_RAW, emptyStop, cdRaw);
            require(ok, "embedded: valid signature rejected");
            (ok, used) = run(HOST_RAW, emptyStop, cdRaw);
            require(ok);
            emit log_named_uint("sample_embedded: gas", used);
        }
    }

    function test_rejected() public {
        bytes memory allAbi = vm.readFileBinary("cache/gas_rejected_abi.bin");
        bytes memory allRaw = vm.readFileBinary("cache/gas_rejected_raw.bin");
        bytes memory cdAbi = new bytes(SIZE_ABI);
        bytes memory cdRaw = new bytes(SIZE_RAW);
        uint256 n = allAbi.length / SIZE_ABI;
        for (uint256 k = 0; k < n; k++) {
            uint256 atAbi = k * SIZE_ABI;
            uint256 atRaw = k * SIZE_RAW;
            assembly {
                mcopy(add(cdAbi, 32), add(add(allAbi, 32), atAbi), SIZE_ABI)
                mcopy(add(cdRaw, 32), add(add(allRaw, 32), atRaw), SIZE_RAW)
            }
            run(address(v), emptyStop, cdAbi);
            (bool ok, uint256 used) = run(address(v), emptyStop, cdAbi);
            require(!ok, "standalone: bad signature accepted");
            emit log_named_uint("rejected_standalone: gas", used);

            run(HOST_RAW, emptyStop, cdRaw);
            (ok, used) = run(HOST_RAW, emptyStop, cdRaw);
            require(!ok, "embedded: bad signature accepted");
            emit log_named_uint("rejected_embedded: gas", used);
        }
    }
}
"""


def call(pk, e, m, sig):
    """The call verify(root, P, e, m0, m1, sig), ABI-encoded."""
    word = lambda x: x.ljust(32, bytes(1))
    return (K(b"verify(bytes32,bytes32,uint32,bytes32,bytes32,bytes)")[:4] + word(pk[:N]) + word(pk[N:])
            + e.to_bytes(32, "big") + m[:32] + word(m[32:]) + (SIG_AT - 36).to_bytes(32, "big")
            + len(sig).to_bytes(32, "big") + sig.ljust(-(-len(sig) // 32) * 32, bytes(1)))


def raw_call(pk, e, m, sig):
    """Raw calldata for the minimal PC = 4 host: key (40) || BE32(e) (4) || message (40) || signature (2,260)."""
    return pk + xmss.be32(e) + m + sig


def sample_calls(job):
    """ABI and raw calls of the signatures at `indices` of the key of `seed` over first..last, plus their digits."""
    seed, first, last, indices = job
    pk, sk = xmss.keygen_range(seed, first, last)
    out_abi, out_raw, digits = b"", b"", []
    for e in indices:
        m = message(b"gas", e.to_bytes(4, "big"))
        sig = xmss.sign(sk, e, m)
        check(xmss.verify(pk, e, m, sig), "sample signature verify failed")
        out_abi += call(pk, e, m, sig)
        out_raw += raw_call(pk, e, m, sig)
        digits.append(xmss.digits(pk[N:], pk[:N], e, m, sig[:N]))
    return out_abi, out_raw, digits


REJECTED_RANDOMIZERS = 2**16    # the randomizers searched for the least digit sum


def rejected_calls(seed):
    """Two calls the verifier rejects: least digit sum among REJECTED_RANDOMIZERS, and bit-flipped chain value 0."""
    e = 500
    pk, sk = xmss.keygen_range(seed, 0, 1023)
    S, P, prf, root = sk[:4]
    m = message(b"rejected", bytes(1))
    sig = xmss.sign(sk, e, m)
    R0 = int.from_bytes(xmss.keccak256(prf + P + xmss.FRAME + m + xmss.be32(e))[:N], "big")
    total = lambda R: sum(xmss.digits(P, root, e, m, R))
    least = min((((R0 + c) % 2**(8 * N)).to_bytes(N, "big") for c in range(REJECTED_RANDOMIZERS)), key=total)
    check(total(least) < T, "least digit sum >= T")
    bad = [least + sig[N:], sig[:N] + bytes([sig[N] ^ 1]) + sig[N + 1:]]
    check(not any(xmss.verify(pk, e, m, x) for x in bad), "rejected call accepted")
    return (b"".join(call(pk, e, m, x) for x in bad),
            b"".join(raw_call(pk, e, m, x) for x in bad),
            total(least), xmss.digits(P, root, e, m, sig[:N]))


def measure_sample(forge, abi_size, raw_size):
    """Measures both standalone and embedded verifier gas on GAS_SAMPLE signatures and 2 rejected calls."""
    import multiprocessing
    per, chunk = GAS_SAMPLE // 8, 32
    jobs = []
    for k in range(8):
        first = k * 2**(H - 3) + 1000 * k
        last = first + per - 1
        jobs += [(bytes([32 + k]) * 32, first, last, range(at, at + chunk)) for at in range(first, last + 1, chunk)]
    with multiprocessing.Pool() as pool:
        rejected = pool.apply_async(rejected_calls, (bytes([40]) * 32,))
        parts = pool.map(sample_calls, jobs)
        bad_abi, bad_raw, least_sum, at_root = rejected.get()
    sample_abi = b"".join(p[0] for p in parts)
    sample_raw = b"".join(p[1] for p in parts)
    digits = [x for p in parts for x in p[2]]
    check(len(sample_abi) == GAS_SAMPLE * abi_size and len(sample_raw) == GAS_SAMPLE * raw_size, "sample size mismatch")
    check(len(digits) == GAS_SAMPLE and len(bad_abi) == 2 * abi_size and len(bad_raw) == 2 * raw_size, "bad size mismatch")

    os.makedirs(os.path.join(HERE, "cache"), exist_ok=True)
    paths = [
        os.path.join(HERE, "cache", "gas_sample_abi.bin"),
        os.path.join(HERE, "cache", "gas_sample_raw.bin"),
        os.path.join(HERE, "cache", "gas_rejected_abi.bin"),
        os.path.join(HERE, "cache", "gas_rejected_raw.bin"),
        os.path.join(HERE, "test", "GasSample.t.sol"),
    ]
    created = []
    try:
        for p, data in zip(paths[:4], (sample_abi, sample_raw, bad_abi, bad_raw)):
            with open(p, "xb") as fh:
                created.append(p)
                fh.write(data)
        src = (SAMPLE_TEST.replace("SOLC", SOLC_VERSION).replace("RUN", RUN).replace("BUILD_HOST", BUILD_HOST)
               .replace("SIZE_ABI", str(abi_size)).replace("SIZE_RAW", str(raw_size)))
        with open(paths[4], "x") as fh:
            created.append(paths[4])
            fh.write(src)
        run = subprocess.run([forge, "test", "-vv", "--match-path", "test/GasSample.t.sol"],
                             cwd=HERE, capture_output=True, text=True)
    finally:
        for p in created:
            if os.path.exists(p):
                os.remove(p)
    check(run.returncode == 0, run.stdout[-3000:] + run.stderr[-3000:])

    def parse(tag):
        return [int(x) for x in re.findall(rf"{re.escape(tag)}: (\d+)", run.stdout)]

    gas_sa = parse("sample_standalone: gas")
    gas_em = parse("sample_embedded: gas")
    bad_sa = parse("rejected_standalone: gas")
    bad_em = parse("rejected_embedded: gas")
    check(len(gas_sa) == GAS_SAMPLE and len(gas_em) == GAS_SAMPLE and len(bad_sa) == 2 and len(bad_em) == 2,
          "incomplete gas measurement output")
    return gas_sa, gas_em, digits, bad_sa, bad_em, least_sum, at_root


def features(x):
    return [1] + [int(x[i] == k) for i in range(V) for k in range(1, W) if (i, k) != (V - 1, 1)]


def gas_model(digits, gas):
    """Exact rational linear model `base + sum_i cost[i][d_i]` over all V chains of digit d_i summing to T."""
    n = len(features(digits[0]))
    basis = {}
    for x, g in zip(digits, gas):
        check(sum(x) == T, "sample digit sum != T")
        if len(basis) == n:
            break
        row = [Fraction(f) for f in features(x)] + [Fraction(g)]
        for p, b in basis.items():
            f = row[p]
            if f:
                row = [a - f * c for a, c in zip(row, b)]
        p = next((j for j in range(n) if row[j]), None)
        if p is not None:
            inv = row[p]
            row = [a / inv for a in row]
            for q in basis:
                f = basis[q][p]
                if f:
                    basis[q] = [a - f * c for a, c in zip(basis[q], row)]
            basis[p] = row
    check(len(basis) == n, f"the calls fix {len(basis)} of the {n} terms of the gas model")
    solution = [basis[j][n] for j in range(n)]
    check(all(s.denominator == 1 for s in solution), f"non-integer gas coefficients: {solution}")
    base, rest = int(solution[0]), iter(int(s) for s in solution[1:])
    cost = [[0] + [0 if (i, k) == (V - 1, 1) else next(rest) for k in range(1, W)] for i in range(V)]
    for x, g in zip(digits, gas):
        check(predicted(base, cost, x) == g, f"residual mismatch: {g} vs {predicted(base, cost, x)}")
    return base, cost


def predicted(base, cost, x):
    return base + sum(cost[i][d] for i, d in enumerate(x))


def gas_bound(base, cost):
    """Maximum gas of the model over all V digits in [0, W) summing to T."""
    best = {0: (0, [])}
    for i in range(V):
        step = {}
        for s, (g, x) in best.items():
            for d in range(W):
                if s + d <= T and (s + d not in step or g + cost[i][d] > step[s + d][0]):
                    step[s + d] = (g + cost[i][d], x + [d])
        best = step
    return base + best[T][0], best[T][1]


def runs(cost):
    out = []
    for i, c in enumerate(cost):
        if out and out[-1][2] == c:
            out[-1][1] = i
        else:
            out.append([i, i, c])
    return out


def file_sha256(*path):
    return hashlib.sha256(open(os.path.join(HERE, *path), "rb").read()).hexdigest()


def fit_section(vectors_gas, sample_gas, rejected_gas, digits, least_sum, at_root, static_info):
    base, cost = gas_model(digits, sample_gas)
    bound, worst = gas_bound(base, cost)
    check(bound == static_info["warm_call_gas"],
          f"empirical fitted bound {bound} != static bytecode bound {static_info['warm_call_gas']}")
    static_lanes = expand_runs(static_info["lane_surcharges"])
    check_linear_model_equivalence(base, cost, static_info["base_all_zeros_warm_gas"], static_lanes)
    check(rejected_gas[0] == static_info["codeword_reject_runtime_gas"] + WARM_CALL_GAS,
          f"empirical codeword reject {rejected_gas[0]} != static {static_info['codeword_reject_runtime_gas'] + WARM_CALL_GAS}")
    check(min(sample_gas) >= static_info["min_warm_call_gas"] and max(vectors_gas + sample_gas + rejected_gas) <= bound,
          f"observed gas out of proven range [{static_info['min_warm_call_gas']}, {bound}]")
    check(rejected_gas[1] == predicted(base, cost, at_root),
          f"root reject {rejected_gas[1]} != predicted {predicted(base, cost, at_root)}")
    return dict(
        execution_gas=bound,
        runtime_gas=static_info["runtime_gas"],
        static_proof=static_info,
        execution_gas_model=dict(
            base=base,
            digit_costs=[dict(chains=[a, b], costs=c) for a, b, c in runs(cost)],
            worst_digits="".join(map(str, worst)),
        ),
        execution_gas_of_each_vector=vectors_gas,
        execution_gas_sample=dict(
            signatures=GAS_SAMPLE,
            least=min(sample_gas),
            mean=round(sum(sample_gas) / len(sample_gas)),
            largest=max(sample_gas),
        ),
        execution_gas_rejected=dict(
            randomizers=REJECTED_RANDOMIZERS,
            least_digit_sum=least_sum,
            at_the_least_digit_sum=rejected_gas[0],
            at_the_root=rejected_gas[1],
        ),
    )


def measure():
    """Runs Foundry tests for standalone and embedded verifiers, cross-checks against the static bytecode gas proof,
    and writes evm/gas.json."""
    forge = os.environ.get("FORGE", "forge")
    version = subprocess.run([forge, "--version"], capture_output=True, text=True, check=True).stdout.split("\n")[0].split()[-1]
    foundry_settings()

    core_blob = bytes.fromhex(open(os.path.join(HERE, "bytecode", "leanxmss.hex")).read().strip())
    standalone_rt = bytes.fromhex(open(os.path.join(HERE, "bytecode", "leanxmss_standalone.hex")).read().strip())
    static_bounds = compute_static_gas_bounds(core_blob, standalone_rt)

    run_sa = subprocess.run([forge, "test", "-vv", "--match-path", "test/LeanXmss.t.sol"],
                            cwd=HERE, capture_output=True, text=True)
    check(run_sa.returncode == 0, run_sa.stdout[-3000:] + run_sa.stderr[-3000:])
    log = {key: [int(x) for x in re.findall(r"\w+: %s: (\d+)" % re.escape(key), run_sa.stdout)]
           for key in ("signature bytes", "calldata bytes", "calldata zero bytes", "execution gas (call, warm)")}
    gas_sa_vec = log["execution gas (call, warm)"]
    check(len(gas_sa_vec) >= 3 and set(log["signature bytes"]) == {SIG} and set(log["calldata bytes"]) == {scheme.CALLDATA},
          f"unexpected LeanXmss.t.sol logs: {log}")

    run_em = subprocess.run([forge, "test", "-vv", "--match-path", "test/LeanXmssEmbed.t.sol"],
                            cwd=HERE, capture_output=True, text=True)
    check(run_em.returncode == 0, run_em.stdout[-3000:] + run_em.stderr[-3000:])
    gas_em_vec = [int(x) for x in re.findall(r"\w+: embedded execution gas \(raw host, warm\): (\d+)", run_em.stdout)]
    check(len(gas_em_vec) == len(gas_sa_vec), f"vector count mismatch: {len(gas_em_vec)} vs {len(gas_sa_vec)}")

    sample_sa, sample_em, digits, bad_sa, bad_em, least_sum, at_root = measure_sample(forge, scheme.CALLDATA, RAW_CALLDATA)
    sa = fit_section(gas_sa_vec, sample_sa, bad_sa, digits, least_sum, at_root, static_bounds["standalone"])
    em = fit_section(gas_em_vec, sample_em, bad_em, digits, least_sum, at_root, static_bounds["embedded"])

    manifest = json.loads(open(os.path.join(HERE, "bytecode", "leanxmss.json")).read())
    out = dict(
        forge=version,
        solc=SOLC_VERSION,
        solc_commit=manifest["solc_commit"],
        evm_version=EVM_VERSION,
        verifier="LeanXmss",
        n=N,
        height=H,
        wots=[V, W, T],
        signature_bytes=SIG,
        calldata_bytes=scheme.CALLDATA,
        raw_calldata_bytes=RAW_CALLDATA,
        hash_calls=scheme.VERIFY_CALLS,
        permutations=scheme.VERIFY,
        bytecode_bytes=manifest["byte_length"],
        standalone_bytecode_bytes=manifest["standalone_byte_length"],
        standalone_initcode_bytes=manifest["standalone_initcode_byte_length"],
        memory_end=MEMORY_END,
        core_execution_gas=static_bounds["core_only"],
        embedded_runtime_gas=static_bounds["embedded"]["runtime_gas"],
        standalone_runtime_gas=static_bounds["standalone"]["runtime_gas"],
        execution_gas=sa["execution_gas"],
        embedded_execution_gas=em["execution_gas"],
        standalone=sa,
        embedded=em,
        core_yul_sha256=file_sha256("yul", "LeanXmssCore.yul"),
        core_bytecode_sha256=manifest["sha256"],
        standalone_yul_sha256=file_sha256("yul", "LeanXmssStandalone.yul"),
        standalone_bytecode_sha256=manifest["standalone_sha256"],
        standalone_initcode_sha256=manifest["standalone_initcode_sha256"],
        interface_sha256=file_sha256("src", "ILeanXmss.sol"),
        library_sha256=file_sha256("src", "LeanXmss.sol"),
        deployer_sha256=file_sha256("src", "LeanXmssDeployer.sol"),
        test_sha256=file_sha256("test", "LeanXmss.t.sol"),
        embed_test_sha256=file_sha256("test", "LeanXmssEmbed.t.sol"),
        gen_sha256=file_sha256("gen.py"),
        foundry_toml_sha256=file_sha256("foundry.toml"),
        calldata_zero_bytes_of_each_vector=log["calldata zero bytes"],
    )
    print(f"LeanXmssCore (V alone, {manifest['byte_length']} B): at most {static_bounds['core_only']} in-frame gas")
    print(f"LeanXmssCore (embedded raw host): at most {em['execution_gas']} warm gas "
          f"({em['runtime_gas']} runtime; sample {em['execution_gas_sample']['least']}..{em['execution_gas_sample']['largest']}, "
          f"mean {em['execution_gas_sample']['mean']}; rejected sum {least_sum}: {bad_em[0]}, root: {bad_em[1]})")
    print(f"LeanXmssStandalone ({manifest['standalone_byte_length']} B): at most {sa['execution_gas']} warm gas "
          f"({sa['runtime_gas']} runtime; sample {sa['execution_gas_sample']['least']}..{sa['execution_gas_sample']['largest']}, "
          f"mean {sa['execution_gas_sample']['mean']}; rejected sum {least_sum}: {bad_sa[0]}, root: {bad_sa[1]})")
    open(os.path.join(HERE, "gas.json"), "w").write(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    measure() if sys.argv[1:] == ["--measure"] else write() if not sys.argv[1:] else print(__doc__)
