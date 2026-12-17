#!/usr/bin/env python3
"""Checks that the repository is consistent. Exits 1 and lists what differs.

    python3 scripts/check.py            (needs Go or GEAS for `make -C evm check`, no pip deps)
    python3 scripts/check.py --write    writes formal/StatementsCheck.lean
    python3 scripts/check.py --built    records the Lean sources as built: run it after `lake build` succeeds

Checks:
- formal/BUILT matches the current Lean sources, toolchain, lakefile, and manifest;
- the message context is the same in formal/Scheme/Spec.lean, evm/xmss.py, and scripts/scheme.py;
- formal/StatementsCheck.lean matches scripts/scheme.py;
- evm/xmss.py, evm/asm/main.eas, and evm/src/LeanXmss.sol parameters match scripts/scheme.py;
- evm/xmss.py verifies the shared KAT vector in evm/test/LeanXmss.t.sol;
- `make -C evm check` passes (geas formatting, zero stack-comment warnings, bytecode/*.hex match asm/*.eas);
- evm/src/LeanXmss.sol (RUNTIME_CODEHASH) matches evm/bytecode/leanxmss.hex;
- vectors/ SHA256SUMS, JSONL suites, corpus.bin, and trace/mixed_index.json are in sync;
- evm/scripts/semantic_mutants.py pinned runtime hash and mutation PCs match evm/bytecode/leanxmss.hex.
"""

import glob
import hashlib
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
EVM = os.path.join(ROOT, "evm")
sys.path[:0] = [HERE, EVM]
import scheme as S
import xmss

errors = []


def check(ok, what):
    if not ok:
        errors.append(what)


def read(*path):
    return open(os.path.join(ROOT, *path)).read()


# ---------------------------------------------------------------- formal/BUILT: the Lean sources of the last build

FORMAL = os.path.join(ROOT, "formal")
lean_sources = sorted(
    p for p in glob.glob(os.path.join(FORMAL, "**", "*.lean"), recursive=True) if "/.lake/" not in p
)
config_sources = [
    os.path.join(FORMAL, name)
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
    if os.path.exists(os.path.join(FORMAL, name))
]
h_built = hashlib.sha256()
for p in sorted(config_sources + lean_sources):
    rel = os.path.relpath(p, FORMAL).replace(os.sep, "/").encode("utf-8")
    data = open(p, "rb").read()
    h_built.update(rel + b"\x00" + str(len(data)).encode("ascii") + b"\x00" + data)
built = h_built.hexdigest() + "\n"
if "--built" in sys.argv:
    open(os.path.join(FORMAL, "BUILT"), "w").write(built)
    sys.exit(0)
check(os.path.exists(os.path.join(FORMAL, "BUILT")) and read("formal", "BUILT") == built,
      "formal/ changed since the build that formal/BUILT records: build it, then `scripts/check.py --built`")

# ---------------------------------------------------------------- the message context

context = re.search(
    r'^def CONTEXT : Bytes := "([^"]*)"\.toUTF8\.toList(?: \+\+ List\.replicate (\d+) 0)?$',
    read("formal", "Scheme", "Spec.lean"), re.M,
)
spec_context = (context.group(1).encode() + bytes(int(context.group(2) or 0))) if context else None
check(spec_context is not None and xmss.CONTEXT == spec_context
      and xmss.FRAME == bytes([0, len(xmss.CONTEXT)]) + xmss.CONTEXT and len(xmss.FRAME) == S.FRAME,
      "the context of formal/Scheme/Spec.lean, evm/xmss.py and scripts/scheme.py differ")

# ---------------------------------------------------------------- formal/StatementsCheck.lean

parameters = dict(N=S.N, V=S.CHAINS, W=S.CHAIN_LENGTH, T=S.TARGET_SUM, H=S.H, CACHED=S.CACHED,
                  MSG_LEN=S.MESSAGE, SIG=S.SIZE, ATTEMPTS=S.ATTEMPTS)
ctx_text = xmss.CONTEXT.rstrip(b"\x00").decode()
ctx_pad = len(xmss.CONTEXT) - len(ctx_text)
check(xmss.CONTEXT == ctx_text.encode() + bytes(ctx_pad), "CONTEXT has non-trailing NUL bytes")
ctx_expr = f'"{ctx_text}".toUTF8.toList' + (f" ++ List.replicate {ctx_pad} 0" if ctx_pad else "")
figures = {
    "BITS": S.BITS, "KEYGEN": S.keygen(), "VERIFY": S.VERIFY,
    "SIGN_WITHIN": S.sign_within(160),
    "PARAMETERS": "".join(f"example : leanXMSS.Spec.{f} = {v} := rfl\n" for f, v in parameters.items())
    + f"example : leanXMSS.Spec.CONTEXT = {ctx_expr} := rfl\n"
    + "example : leanXMSS.Spec.FRAME =\n    [%s] := by\n  decide +kernel\n"
    % ", ".join("0x%02x" % b for b in xmss.FRAME),
}
statements = read("scripts", "StatementsCheck.lean.in")
for name, value in figures.items():
    statements = statements.replace("@%s@" % name, str(value))

if "--write" in sys.argv:
    full = os.path.join(ROOT, "formal", "StatementsCheck.lean")
    if not os.path.exists(full) or read("formal", "StatementsCheck.lean") != statements:
        open(full, "w").write(statements)
        print("written: formal/StatementsCheck.lean")
    sys.exit(0)

now = read("formal", "StatementsCheck.lean") if os.path.exists(os.path.join(ROOT, "formal", "StatementsCheck.lean")) else ""
if now != statements:
    check(False, "formal/StatementsCheck.lean is stale: run `python3 scripts/check.py --write`")

# ---------------------------------------------------------------- evm/ parameters, KAT, assembly, bytecode & wrapper

check(xmss.N == S.N
      and xmss.H == S.H
      and (xmss.V, xmss.W, xmss.T) == (S.CHAINS, S.CHAIN_LENGTH, S.TARGET_SUM)
      and xmss.MSG_LEN == S.MESSAGE
      and xmss.SIG == S.SIZE
      and xmss.ATTEMPTS == S.ATTEMPTS
      and len(xmss.FRAME) == S.FRAME,
      "evm/xmss.py parameters do not match scripts/scheme.py")

asm_src = read("evm", "asm", "main.eas")
asm_expected = {
    "N": str(S.N),
    "ADRS_BYTES": str(S.ADRS),
    "H": str(S.H),
    "WOTS_V": str(S.CHAINS),
    "WOTS_TARGET_SUM": str(S.TARGET_SUM),
    "MSG_BYTES": str(S.MESSAGE),
    "FRAME_WORD": "0x" + xmss.FRAME.hex() + "00" * (32 - len(xmss.FRAME)),
}
for name, want in asm_expected.items():
    m = re.search(rf"^#define\s+{name}\s*=\s*([^;\n]+?)\s*(?:;.*)?$", asm_src, re.M)
    check(m is not None and m.group(1).strip().lower() == want.lower(),
          f"evm/asm/main.eas #define {name} does not match {want}")

test_src = read("evm", "test", "LeanXmss.t.sol")
m_kat = re.search(
    r'function pythonKey0_0\(\).*?pk = hex"([0-9a-fA-F]+)";\s*message = hex"([0-9a-fA-F]+)";\s*sig = hex"([0-9a-fA-F]+)";',
    test_src,
    re.S,
)
check(m_kat is not None, "could not locate pythonKey0_0() KAT in evm/test/LeanXmss.t.sol")
if m_kat is not None:
    kat_pk, kat_msg, kat_sig = (bytes.fromhex(g) for g in m_kat.groups())
    check(xmss.verify(kat_pk, kat_msg, kat_sig),
          "evm/xmss.py rejected pythonKey0_0() KAT from evm/test/LeanXmss.t.sol")
    check(not xmss.verify(kat_pk, kat_msg, kat_sig[:-1] + bytes([kat_sig[-1] ^ 1])),
          "evm/xmss.py accepted tampered pythonKey0_0() KAT")

make_check = subprocess.run(["make", "-C", EVM, "check"], capture_output=True, text=True)
check(make_check.returncode == 0, f"`make -C evm check` failed:\n{make_check.stdout}{make_check.stderr}")

runtime = bytes.fromhex(read("evm", "bytecode", "leanxmss.hex"))
runtime_codehash = "0x" + xmss.keccak256(runtime).hex()
lib_src = read("evm", "src", "LeanXmss.sol")
for name, want in [("PUBLIC_KEY_BYTES", S.PUBLIC_KEY), ("MESSAGE_BYTES", S.MESSAGE), ("SIGNATURE_BYTES", S.SIZE)]:
    m = re.search(rf"\b{name}\s*=\s*(\d+)\s*;", lib_src)
    check(m is not None and int(m.group(1)) == want,
          f"evm/src/LeanXmss.sol {name} does not match {want}")
m_hash = re.search(r"RUNTIME_CODEHASH\s*=\s*(0x[0-9a-fA-F]{64})\s*;", lib_src)
check(m_hash is not None and m_hash.group(1).lower() == runtime_codehash,
      f"evm/src/LeanXmss.sol RUNTIME_CODEHASH does not match evm/bytecode/leanxmss.hex ({runtime_codehash})")

# ---------------------------------------------------------------- canonical vectors & semantic mutation controls

try:
    import gen_vectors
    gen_vectors.verify_committed()
except Exception as exc:
    check(False, f"vectors verification failed: {exc}")

try:
    sys.path.insert(0, os.path.join(EVM, "scripts"))
    import semantic_mutants
    raw_sha = hashlib.sha256(runtime).hexdigest()
    check(
        semantic_mutants.PINNED_RUNTIME_SHA256 == raw_sha and semantic_mutants.PINNED_RUNTIME_LEN == len(runtime),
        f"evm/scripts/semantic_mutants.py pin mismatch (hex sha256={raw_sha}, len={len(runtime)})",
    )
    semantic_mutants.build_mutants(runtime)
except Exception as exc:
    check(False, f"semantic_mutants validation failed: {exc}")

if errors:
    print("\n".join("DIFFERS: " + e for e in errors))
    sys.exit(1)
print("ok: evm/ bytecode, wrapper, vectors, mutants, and formal/ are current")
