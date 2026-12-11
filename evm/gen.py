#!/usr/bin/env python3
"""The EVM verifier of leanXMSS, its test vectors and its measured gas.

    python3 evm/gen.py                 writes src/LeanXmss.sol and test/LeanXmss.t.sol (needs pycryptodome)
    python3 evm/gen.py --measure       runs `forge test` and writes gas.json

The scheme is xmss.py's: hash values, the public parameter P and the randomizer R of 20 bytes; every tweakable hash
is Keccak-256(P || ADRSc || payload) truncated to 20 bytes, ADRSc FIPS 205's 22-byte compressed address; one tree of
height 32 over WOTS+C one-time keys of 80 chains of length 4 whose digits sum to 160; messages of 40 bytes, signatures
of 2,260 bytes. Every key and signature here is made and checked by xmss.py, run with pycryptodome's Keccak-256 and
hashlib's SHAKE256 in place of its pure-Python sponge. The keys are pruned (xmss.keygen_range: the reference
signer's key over a range of leaf indices, the subtrees outside replaced by surrogate nodes): a verifier does not
depend on the range, and the specification's key, over every leaf index, hashes 2^32 one-time keys.

src/LeanXmss.sol is the verifier, `verify(bytes32 root, bytes32 P, uint32 e, bytes32 m0, bytes32 m1, bytes sig)`, in
inline assembly, the parameters as literals and the loops unrolled (`verifier_source` explains its memory and its code).
The public key root || P is two words, each value at the start of its word, whose 12 low bytes must be zero; the leaf
index e is a uint32; the message is two words, m0 its bytes 0 to 31 and m1 its bytes 32 to 39 at the start of its word,
whose 24 low bytes must be zero: a key, an index and a message have one encoding. The signature must be where the ABI
encoder puts it, the offset word 0xc0 (it starts at byte 0xe4 of the calldata). A bad signature, one of another length
included, gives false; bad calldata (low bytes of the key or of m1 that are not zero, high bytes of e that are not
zero, another offset, an encoding the ABI decoder refuses) reverts.

    calldata: selector (4) | root (32) | P (32) | e (32) | m0 (32) | m1 (32) | 0xc0 (32) | 2,260 (32) | signature, zero-padded (2,272)
    signature: R (20) | 80 chain values (20 each) | 32 siblings (20 each, bottom first)

test/LeanXmss.t.sol is a Foundry test. It checks valid signatures, of two keys and two messages each (one key over
the leaf indices 0 to 1023, the other over the last 1,024, below 2^32), and one at the second randomizer whose digits
sum to the target (the signer takes the first; a verifier accepts any), logs the gas of one verification, and checks
that tampered calls are rejected: a bit of every byte of the signature, every bit of the key, of the leaf index and of
the message (a bit of the low bytes of the key or of m1, or of the high bytes of e, reverts), other lengths, another
offset, a call cut short; signatures whose digest has digits of sum one below and one above the target, which only the sum
check rejects; and the valid signature against a key whose root differs in one bit, a bit in each of its bytes (the
root enters the digest, so the sum check rejects these too; a bit of a sibling of the path, above, is rejected only
by the comparison with the root). It also checks the verifier's sum of the digits against a plain sum, on edge
patterns.

The gas of the verifier is that of a call to it from a contract, the account warm (a cold account adds 2,500). A
call whose digits sum to the target costs a base plus a cost for the digit of each chain (`gas_model`), whether it
is accepted or rejected at the root: `--measure` runs the verifier on GAS_SAMPLE signatures, fits those costs
exactly (integers, no residual on any call) and takes their largest sum over every V digits of sum T
(`gas_bound`), the bound gas.json gives. Any other call stops earlier: at once for bad calldata or another length,
and after the digest, before any chain, for another sum; so the bound holds for every input. `--measure` asserts
that no call it runs exceeds it: the vectors, the sample, and rejected calls (`rejected_calls`).
"""

from fractions import Fraction
import hashlib
import json
import os
import re
import subprocess
import sys

from Crypto.Hash import keccak

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, "..", "scripts")]
import scheme
import xmss

calls = 0       # the Keccak-256 calls xmss.py has made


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
assert (N, V, W, T, H, xmss.MSG_LEN, SIG) == (scheme.N, scheme.CHAINS, scheme.CHAIN_LENGTH, scheme.TARGET_SUM,
                                               scheme.H, scheme.MESSAGE, scheme.SIZE)
DB = W.bit_length() - 1             # bits of a digit
PER = 8 // DB                       # digits per byte
assert W == 1 << DB and V * DB == 8 * N and 32 < xmss.MSG_LEN <= 64
TAIL = xmss.MSG_LEN - 32           # 8: the bytes of the message in m1

SIG_AT = scheme.CALLDATA_HEAD       # 0xe4: the signature in the calldata, where the ABI encoder puts it
MASK = ((1 << 8 * N) - 1) << (256 - 8 * N)          # the 20 bytes of a value at the start of its word


def digit(d, i):
    """Digit i of the word d, as xmss.digits reads the digest: two bits, the most significant digit of a byte first."""
    return (d >> (256 - DB * (i + 1))) & (W - 1)


def ones(lane, count, at=0):
    """`count` ones, one at the bottom of each lane of `lane` bits, from bit `at` up."""
    return sum(1 << (at + lane * i) for i in range(count))


def digit_sum():
    """The sum of the V digits of DB bits, the first N bytes of the word `d`, in lanes: the Yul statements that
    set `x`, the Yul expression of the sum, and the same computation in Python, over 256-bit words.

    No lane carries, for any word. A first fold adds the two digits of each lane of 4 bits, at most 6 < 2^4; a
    second adds the two 4-bit lanes of each byte (four digits), at most 12 < 2^8. Both keep only the first N bytes
    (their masks are zero below). The product by the sum of 2^(8 j), j < N, holds in its byte k the sum of the
    bytes k to k + N - 1 below it in the word, at most 20 x 12 = 240 < 2^8, so no partial sum reaches the byte above,
    and its top byte, the sum of all the bytes of the code, is the sum of the digits; the product is taken mod 2^256,
    which drops only bits above it, so `shr(248, ...)` reads it whole."""
    assert DB == 2 and N * 4 * (W - 1) < 256
    m2, m4, one, low = ones(8, N, 256 - 8 * N) * 0x33, ones(8, N, 256 - 8 * N) * 0x0f, ones(8, N), 256 - 8 * N
    fold = ["let x := add(and(d, 0x%064x), and(shr(2, d), 0x%064x))" % (m2, m2),
            "x := add(and(x, 0x%064x), and(shr(4, x), 0x%064x))" % (m4, m4)]

    def py(d):
        word = (1 << 256) - 1
        x = ((d & m2) + ((d >> 2) & m2)) & word
        x = ((x & m4) + ((x >> 4) & m4)) & word
        return ((x * one) & word) >> 248
    return fold, "shr(248, mul(x, %#x))" % one, py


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
            for at in range(248, 248 - 8 * N, -8):          # the byte at bit `at`
                for x in range(256):
                    yield (word & ~(255 << at)) | (x << at)
    for i in range(4096):
        yield int.from_bytes(K(b"digits" + i.to_bytes(4, "big")), "big")


def places(left, right):
    """The Yul expression of Q from `e` (the leaf index, a number below 2^32) and the same in Python: byte k of Q
    from the bottom, `byte(31 - k, Q)`, is `left` + (right - left) (bit k of e), the place of the value at level
    k + 1 of the path. One multiplication puts copies of e 56 bits apart (they do not overlap) and the mask keeps
    byte g of e in the low byte of region g, the bits 64g to 64g + 63; a second fills the region with it (no region
    overflows); the mask 0x8040201008040201 keeps in its byte r, from the bottom, bit r of byte g, which is bit
    8g + r = k of e; adding 0x7f to each byte (no carry) moves it to the byte's top bit, the shift by 7 to its
    bottom bit, the product by right - left (no carry) makes it 0 or right - left, to which `left` is added (no
    carry)."""
    word = (1 << 256) - 1
    spread, regions = sum(1 << (56 * g) for g in range(4)), sum(0xff << (64 * g) for g in range(4))
    fill, select = 0x0101010101010101, int("8040201008040201" * 4, 16)
    b7f, b80, base = int("7f" * 32, 16), int("80" * 32, 16), int("%02x" % left * 32, 16)
    assert 0 < right - left and right < 256
    expr = ("add(mul(shr(7, and(add(and(mul(and(mul(e, %#x), %#x), %#x), %#x), %#x), %#x)), %#x), %#x)"
            % (spread, regions, fill, select, b7f, b80, right - left, base))

    def py(e):
        x = ((e * spread) & word & regions) * fill & word & select
        return ((((x + b7f) & word & b80) >> 7) * (right - left) + base) & word
    return expr, py


def address_word(typ, keypair=0, word2=0, word3=0):
    """xmss.adrs as the top 22 bytes of a word."""
    return int.from_bytes(xmss.adrs(typ, keypair, word2, word3), "big") << 80


def verifier_source():
    """The Solidity source of the verifier: inline assembly, loops unrolled.

    Memory: every tweakable hash input is P | ADRSc | payload, P (20 bytes) at 0x00, the 22-byte address at 0x14
    and the payload from 0x2a: a chain step hashes 0x3e bytes (one value), a node 0x52 (two). P is the word of the
    calldata, its low bytes zero, stored at 0. An address is written whole as the top 22 bytes of a word at 0x14,
    whose 10 low bytes fall on the payload's first bytes: it is written before its payload. Its fields (xmss.adrs,
    big-endian) are the type at bits 176 to 183, the key pair at 144 to 175, word 2 at 112 to 143 and word 3 at 80
    to 111; the layer and the tree are zero. A chain's index is its word 2, set by `mstore8` at 0x25, and a step
    its word 3, set by `mstore8` at 0x29: the address of the chains, (CHAIN, e) with zero words, is written once,
    and nothing else writes the bytes 0x22 to 0x29 before the path.

    A hash value stays a 32-byte word whose first 20 bytes count: `mstore(0x2a, h)` puts it where the next hash
    reads it (the 12 bytes after it are past the hashed length), so no value is shifted or masked. A value of the
    calldata (a chain value) is loaded as a word, its 12 bytes after it the next bytes of the signature, which
    no hash reads either.

    The digest input is R | P | root | FRAME | m | BE32(e) at 0x00, 0x14, 0x28, 0x3c, 0x50 and 0x78, 0x7c bytes: R
    (a word of the signature), P and the root are words written in that order, each over the tail of the one
    before, then FRAME (20 bytes, a constant word), m0 at 0x50 over the frame's 12 zero bytes, and m1 with e after
    its 8 bytes, one word at 0x70. Its digits are the first 160 bits of the Keccak-256 output, 4 per byte, the most
    significant first in the byte; their sum is taken in lanes over the whole code (`digit_sum`), which the test
    checks against a plain sum. P is then written back at 0, over R.

    The one-time key's input, P | ADRSc(WOTS_PK, e) | the 80 chain ends, is a buffer at LEAF (after the scratch
    space up to 0x5f; the digest input reaches into it, but the buffer is written after the digest): P, then its
    address as a word at LEAF + 0x14, then the ends as words at LEAF + 0x2a + 20 i, in the order of i, each over
    the tail of the one before (the last one's tail is past the hashed length).

    The chains: the digit of chain i is two bits of the digest, tested one at a time with a constant, in words
    where a set bit sends the test to its `if` or `default`: n3 = ~(d & (d >> 1)) has the low bit of a digit clear
    iff the digit is 3 (the commonest, 42%), whose chain stores its value as its end after one test; another chain
    writes its index and its value to the payload, tests the high bit of the digit in nd = ~d (a digit of 0 or 1
    runs the step 1, the test of the low bit before it the step 0), and runs the last step, 2, whose hash is its
    end: 1.88 tests per chain on average, the digits weighted by their law in a codeword (their entropy is 1.85
    bits). A step writes its byte of the address, hashes and stores the hash at 0x2a.

    The path: at level z (1 to 32) the address (TREE, 0, z, e >> z) is written first, the constant of the level
    or-ed with e << (80 - z), whose bits below z fall on the payload; then the value goes to 0x2a or 0x3e, byte
    32 - z of Q (`places`: 0x2a + 0x14 times bit z - 1 of e), and the sibling, 20 bytes copied from the calldata,
    to the other place (the place xor 0x14): on the right it overwrites the tail of the value, on the left the
    value's tail is past the hashed length.

    The 12 low bytes of root and P and the 24 low bytes of m1 must be zero, else the call reverts: none enters a
    hash (those of P and the root are written over by the next field of the digest, m1's by e and past the hashed
    length, P's at 0 by an address) and the computed root, masked, is compared with the whole word root."""
    AD, PL = N, N + 22                                      # the address and the payload
    SECOND = PL + N                                         # the payload's second value
    STEP, PAIR = PL + N, PL + 2 * N                         # the bytes hashed by a chain step, by a node
    CHAIN_AT, STEP_AT = AD + 17, AD + 21                    # the low bytes of word 2 and word 3
    LEAF = 0x60                                             # the one-time key's input
    END = lambda i: LEAF + PL + N * i                       # the end of chain i in it
    LEAF_LEN = PL + N * V
    FRAME = xmss.FRAME
    M_AT = 3 * N + len(FRAME)                               # the message in the digest input
    DIGEST = M_AT + xmss.MSG_LEN + 4
    assert AD + 32 > PL and LEAF >= PAIR - N + 32 and LEAF >= PL + 32 and W == 4 and PER == 4 and V <= 256
    # FRAME is written as one word at 3 N; m0, written after it at M_AT = 3 N + len(FRAME), overwrites its zero tail
    assert len(FRAME) <= 32 and TAIL == 8 and DIGEST == 124 and H == 32
    assert max(xmss.CHAIN, xmss.WOTS_PK, xmss.TREE) < 256
    at_r, at_v, at_path = SIG_AT, SIG_AT + N, SIG_AT + N + N * V
    assert at_path + N * H == SIG_AT + SIG
    fail = "{ mstore(0, 0) return(0, 32) }"
    samples = (0, 1, 677, 0x12345678, 0x9abcdef0, 2**31 + 5, 2**32 - 1, 2**32 - 1024 + 345)
    word = (1 << 256) - 1
    for e in samples:
        assert address_word(xmss.CHAIN, e) == e << 144
        assert address_word(xmss.WOTS_PK, e) == xmss.WOTS_PK << 176 | e << 144
        for i in (0, 1, V - 1):
            for j in range(W - 1):
                assert address_word(xmss.CHAIN, e, i, j) == e << 144 | i << 112 | j << 80

    def hashed(length):
        return "keccak256(0, %#x)" % length

    def step(j):
        return "mstore8(%#x, %d) mstore(%#x, %s)" % (STEP_AT, j, PL, hashed(STEP))

    def chain_code(i):
        lo = 1 << (256 - DB * (i + 1))                      # the low bit of digit i in the digest
        assert all(digit(lo, k) == (k == i) for k in range(V))
        index = "" if i == 0 else "mstore8(%#x, %d) " % (CHAIN_AT, i)
        return f"""            switch and(n3, {lo:#x})
            case 0 {{ mstore({END(i):#x}, calldataload({at_v + N * i:#x})) }}
            default {{
                {index}mstore({PL:#x}, calldataload({at_v + N * i:#x}))
                if and(nd, {lo << 1:#x}) {{
                    if and(nd, {lo:#x}) {{ {step(0)} }}
                    {step(1)}
                }}
                mstore8({STEP_AT:#x}, {W - 2}) mstore({END(i):#x}, {hashed(STEP)})
            }}
"""
    chains = "".join(chain_code(i) for i in range(V))

    fold, total, py = digit_sum()
    fold = ("\n" + " " * 16).join(fold)
    assert all(py(x) == plain_sum(x) for x in digit_patterns())

    q_expr, q_py = places(PL, SECOND)
    levels = ""
    for z in range(1, H + 1):
        level = address_word(xmss.TREE, 0, z, 0)
        for e in samples:
            assert (q_py(e) >> 8 * (z - 1)) & 255 == (SECOND if e >> (z - 1) & 1 else PL)
            assert (level | e << (80 - z)) >> 80 == address_word(xmss.TREE, 0, z, e >> z) >> 80
        levels += f"""            mstore({AD:#x}, or({level:#x}, shl({80 - z}, e)))
            {{
                let b := byte({32 - z}, Q)
                mstore(b, h)
                calldatacopy(xor(b, {PL ^ SECOND:#x}), {at_path + N * (z - 1):#x}, {N})
            }}
            h := {hashed(PAIR)}
"""
    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py. leanXMSS: {scheme.BITS} bits (hash values of {N} bytes), a tree of height {H}; WOTS+C {V} chains of length {W}, target sum {T}.
pragma solidity 0.8.39;

/// Verifies a {SIG}-byte signature at leaf index `e` of the {xmss.MSG_LEN}-byte message m0 || m1[0:{TAIL}]. `root` and `P`
/// are the halves of the public key, {N} bytes each, at the start of their words: the {32 - N} bytes after them must be
/// zero, or the call reverts; so must the {32 - TAIL} bytes of `m1` after the message. The signature must be at the place
/// the ABI encoder gives it, the offset word {SIG_AT - 4 - 32:#x}, or the call reverts.
contract LeanXmss {{
    function verify(bytes32 root, bytes32 P, uint32 e, bytes32 m0, bytes32 m1, bytes calldata sig) external pure returns (bool) {{
        assembly {{
            // Memory: P at 0x00, the address at {AD:#x}, the payload from {PL:#x}; the one-time key's input at {LEAF:#x}
            // (see evm/gen.py). The block uses memory from 0 without allocating, free-memory pointer included, and
            // always ends in `return`: not to be inlined.
            if or(or(shl({8 * N}, root), shl({8 * N}, P)), shl({8 * TAIL}, m1)) {{ revert(0, 0) }}
            if iszero(eq(sig.offset, {SIG_AT:#x})) {{ revert(0, 0) }}
            if iszero(eq(sig.length, {SIG})) {fail}
            // the digest: Keccak-256(R | P | root | FRAME | m | BE32(e))
            mstore(0x00, calldataload({at_r:#x}))
            mstore({N:#x}, P)
            mstore({2 * N:#x}, root)
            mstore({3 * N:#x}, {int.from_bytes(FRAME.ljust(32, bytes(1)), "big"):#x})
            mstore({M_AT:#x}, m0)
            mstore({M_AT + 32:#x}, or(m1, shl({256 - 8 * TAIL - 32}, e)))
            let d := keccak256(0, {DIGEST:#x})
            {{
                {fold}
                if iszero(eq({total}, {T})) {fail}
            }}
            // the chains: P | ADRSc(CHAIN, e, i, step) | value; the ends at {END(0):#x} + {N} i
            mstore(0x00, P)
            mstore({AD:#x}, shl(144, e))
            mstore({LEAF:#x}, P)
            mstore({LEAF + AD:#x}, or({xmss.WOTS_PK << 176:#x}, shl(144, e)))
            let n3 := not(and(d, shr(1, d)))
            let nd := not(d)
{chains}            // the one-time key: P | ADRSc(WOTS_PK, e) | the {V} ends
            let h := keccak256({LEAF:#x}, {LEAF_LEN:#x})
            // the path: P | ADRSc(TREE, 0, z, e >> z) | left | right
            let Q := {q_expr}
{levels}            mstore(0, eq(and(h, {MASK:#x}), root))
            return(0, 32)
        }}
    }}
}}
"""


# Solidity, in a test contract whose verifier is `v`: a call to it, its answer and its gas.
RUN = """    function run(bytes memory cd) internal view returns (bool ok, uint256 used) {
        address a = address(v);
        uint256 g = gasleft();
        assembly {
            let success := staticcall(gas(), a, add(cd, 32), mload(cd), 0, 32)
            ok := and(success, mload(0))
        }
        used = g - gasleft();
    }
"""


def test_source(vectors, rejected):
    """The test of the verifier. `vectors` (accepted) and `rejected`: (label, pk, e, m, signature), pk being root || P
    and m 40 bytes."""
    at_len = SIG_AT - 32                        # the length word of the signature in the calldata

    def args(pk, e, m):                         # root, P, e, m0, m1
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
    }}
"""
    fold, total, _ = digit_sum()
    fold = ("\n" + " " * 12).join(fold)
    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py.
pragma solidity 0.8.39;

import {{LeanXmss}} from "../src/LeanXmss.sol";

contract LeanXmssTest {{
    event log_named_uint(string key, uint256 val);

    LeanXmss v = new LeanXmss();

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

    /// The call with one bit of its calldata flipped (byte `at`, bit `bit`) is rejected: it reverts if `revert`,
    /// else it returns false.
    function flipped(bytes memory cd, uint256 at, uint256 bit, bool revert_) internal view {{
        cd[at] ^= bytes1(uint8(1 << bit));
        if (revert_) reverts(cd, "a call with an out-of-range head byte set does not revert");
        else refused(cd, "a tampered call is accepted");
        cd[at] ^= bytes1(uint8(1 << bit));
    }}

    function check(string memory label, bytes32 root, bytes32 P, uint32 e, bytes32 m0, bytes32 m1, bytes memory sig) internal {{
        bytes memory cd = abi.encodeCall(v.verify, (root, P, e, m0, m1, sig));
        (bool ok,) = run(cd);                      // warms the account
        require(ok, "a valid signature is rejected");
        uint256 used;
        (ok, used) = run(cd);
        require(ok);
        uint256 zeros;
        for (uint256 i = 0; i < cd.length; i++) if (cd[i] == 0) zeros++;
        emit log_named_uint(string.concat(label, ": signature bytes"), sig.length);
        emit log_named_uint(string.concat(label, ": calldata bytes"), cd.length);
        emit log_named_uint(string.concat(label, ": calldata zero bytes"), zeros);
        emit log_named_uint(string.concat(label, ": execution gas (call, warm)"), used);
        // the calldata: selector, root at 4, P at 36, e at 68, m0 at 100, m1 at 132, offset at 164, length at {at_len},
        // the signature at {SIG_AT}
        // every bit of root, P, e, m0 and m1: of the {N} bytes of root and P, of the 4 bytes of e, of m0 and of the
        // {TAIL} bytes of m1, false; of the {32 - N} low bytes of root and P, the 28 high bytes of e and the {32 - TAIL}
        // low bytes of m1, a revert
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
        for (uint256 i = 0; i < sig.length; i++) flipped(cd, {SIG_AT} + i, i % 8, false);     // a bit of every byte
        (ok,) = run(cd);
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
        (ok,) = run(cd);
        require(ok);
        // the signature at another offset, a word after its place: valid ABI, but not the verifier's
        reverts(abi.encodePacked(v.verify.selector, root, P, uint256(e), m0, m1, uint256({SIG_AT - 4:#x}), uint256(0), len, sig),
            "a signature at another offset does not revert");
        // and re-encoded: one byte more, one byte less
        refused(abi.encodeCall(v.verify, (root, P, e, m0, m1, bytes.concat(sig, hex"00"))), "a longer signature is accepted");
        assembly {{
            mstore(sig, sub(mload(sig), 1))
        }}
        refused(abi.encodeCall(v.verify, (root, P, e, m0, m1, sig)), "a shorter signature is accepted");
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
                    uint256 at = 256 - 8 * (k + 1);
                    uint256 cleared = word & ~(uint256(255) << at);
                    for (uint256 x = 0; x < 256; x++) {{
                        uint256 w = cleared | (x << at);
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


def message(tag, j):
    """Message `j` (bytes) of the series `tag`: the 40 first bytes of two hashes."""
    return (K(tag + j) + K(tag + j + b"+"))[:xmss.MSG_LEN]


# The two keys of the vectors: their seeds, their ranges of leaf indices and the leaf indices they sign at.
KEYS = [(bytes([9]) * 32, 0, 1023, (0, 677)),
        (bytes([7]) * 32, 2**H - 1024, 2**H - 1, (2**H - 1, 2**H - 1024 + 345))]


def sources():
    """Signs the vectors: the sources of the verifier and of its test."""
    # Accepted: signatures of two keys, two messages each.
    vectors = []
    for key, (seed, first, last, indices) in enumerate(KEYS):
        pk, sk = xmss.keygen_range(seed, first, last)
        for j, e in zip((2 * key, 2 * key + 1), indices):
            m = message(b"message", bytes([j]))
            sig = xmss.sign(sk, e, m)
            before = calls
            assert xmss.verify(pk, e, m, sig) and calls - before == scheme.VERIFY_CALLS
            vectors.append(("python_key%d_%d" % (key, j), pk, e, m, sig))

    # Of the second key and its last message.
    S, P, prf = sk[:3]
    root = pk[:N]
    rejected = []
    R0 = int.from_bytes(xmss.keccak256(prf + P + xmss.FRAME + m + xmss.be32(e))[:N], "big")
    starts = xmss.wots_secrets(P, S, e)
    at_path = N + V * N

    def resigned(total, c):
        """The valid signature with another randomizer, the first from R0 + c on (big-endian modulo 2^(8 N)) whose
        digest has digits of sum `total`, and its chains opened at those digits."""
        while sum(x := xmss.digits(P, root, e, m, R := ((R0 + c) % 2**(8 * N)).to_bytes(N, "big"))) != total:
            c += 1
        return R + b"".join(xmss.chain(P, e, i, starts[i], 0, x[i]) for i in range(V)) + sig[at_path:]

    assert resigned(T, 0) == sig                # the signer's randomizer is the least from R0 that reaches the target
    # Accepted: the signature at the next randomizer after the signer's whose digits sum to the target. The signer
    # takes the least such randomizer, but the verifier checks only the sum: a verifier that demands the least
    # rejects a valid signature.
    second = resigned(T, (int.from_bytes(sig[:N], "big") - R0) % 2**(8 * N) + 1)
    before = calls
    assert second != sig and xmss.verify(pk, e, m, second) and calls - before == scheme.VERIFY_CALLS
    vectors.append(("python_second_randomizer", pk, e, m, second))
    # Rejected: digits of a sum next to the target (one above is the direction of a forgery), which only the sum
    # check rejects: the valid signature with another randomizer, whose digest has digits of that sum, and its chains
    # opened at them; without the sum check they would verify.
    for name, total in (("below", T - 1), ("above", T + 1)):
        off_sum = resigned(total, 0)
        assert len(off_sum) == SIG and not xmss.verify(pk, e, m, off_sum)
        x = xmss.digits(P, root, e, m, off_sum[:N])
        ends = [xmss.chain(P, e, i, off_sum[N + N * i:N + N * (i + 1)], x[i], W - 1) for i in range(V)]
        path = [off_sum[at_path + N * z:at_path + N * (z + 1)] for z in range(H)]
        assert xmss.climb(P, xmss.th(P, xmss.adrs(xmss.WOTS_PK, e), b"".join(ends)), e, path) == root
        rejected.append(("python_sum_" + name, pk, e, m, off_sum))
    # The key with its root one bit away, with the valid signature: a bit in every byte of the root, and its last.
    for bit in sorted({8 * byte + byte % 8 for byte in range(N)} | {8 * N - 1}):
        other = (int.from_bytes(root, "big") ^ (1 << bit)).to_bytes(N, "big")
        assert not xmss.verify(other + P, e, m, sig)
        rejected.append(("python_root_bit%d" % bit, other + P, e, m, sig))

    return verifier_source(), test_source(vectors, rejected)


def write():
    """Writes the sources of the verifier and of its test."""
    verifier, test = sources()
    for path, text in ((("src", "LeanXmss.sol"), verifier), (("test", "LeanXmss.t.sol"), test)):
        open(os.path.join(HERE, *path), "w").write(text)
        print("written:", os.path.join("evm", *path))


GAS_SAMPLE = 1024       # signatures the gas is measured on: 8 keys of 128 leaf indices, each signed once
SAMPLE_TEST = """// SPDX-License-Identifier: MIT OR Apache-2.0
// Written and removed by evm/gen.py --measure: the gas of the verifier on the calls of cache/gas_sample.bin.
pragma solidity 0.8.39;

import {LeanXmss} from "../src/LeanXmss.sol";

interface Vm {
    function readFileBinary(string calldata path) external view returns (bytes memory);
}

contract GasSampleTest {
    event log_named_uint(string key, uint256 val);

    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    LeanXmss v = new LeanXmss();

RUN
    function test_sample() public {
        bytes memory all = vm.readFileBinary("cache/gas_sample.bin");
        bytes memory cd = new bytes(SIZE);
        for (uint256 at = 0; at < all.length; at += SIZE) {
            assembly {
                mcopy(add(cd, 32), add(add(all, 32), at), SIZE)
            }
            (bool ok,) = run(cd);                      // warms the account
            require(ok, "a valid signature is rejected");
            uint256 used;
            (ok, used) = run(cd);
            require(ok);
            emit log_named_uint("sample: execution gas (call, warm)", used);
        }
    }

    function test_rejected() public {
        bytes memory all = vm.readFileBinary("cache/gas_rejected.bin");
        bytes memory cd = new bytes(SIZE);
        for (uint256 at = 0; at < all.length; at += SIZE) {
            assembly {
                mcopy(add(cd, 32), add(add(all, 32), at), SIZE)
            }
            run(cd);                                   // warms the account
            (bool ok, uint256 used) = run(cd);
            require(!ok, "a bad signature is accepted");
            emit log_named_uint("rejected: execution gas (call, warm)", used);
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


def sample_calls(job):
    """The calls verify(root, P, e, m0, m1, sig) of the signatures at the leaf indices `indices` of the key of seed `seed`
    over first..last, ABI-encoded, and the digits of each."""
    seed, first, last, indices = job
    pk, sk = xmss.keygen_range(seed, first, last)
    out, digits = b"", []
    for e in indices:
        m = message(b"gas", e.to_bytes(4, "big"))
        sig = xmss.sign(sk, e, m)
        assert xmss.verify(pk, e, m, sig)
        out += call(pk, e, m, sig)
        digits.append(xmss.digits(pk[N:], pk[:N], e, m, sig[:N]))
    return out, digits


REJECTED_RANDOMIZERS = 2**16    # the randomizers searched for the least digit sum


def rejected_calls(seed):
    """Two calls the verifier rejects, of a valid signature at leaf index 500 of the key of seed `seed` over 0..1023:
    with its randomizer replaced by the one of the first REJECTED_RANDOMIZERS from R0 whose digits sum least (the
    verifier returns false after the digest; were the chains run first, a sum s would run 240 - s steps, a
    codeword's 80), and with a bit of its first chain value flipped, which keeps its digits (the verifier runs to
    the end and returns false at the root). The calls, the least sum, and the digits of the second call."""
    e = 500
    pk, sk = xmss.keygen_range(seed, 0, 1023)
    S, P, prf, root = sk[:4]
    m = message(b"rejected", bytes(1))
    sig = xmss.sign(sk, e, m)
    R0 = int.from_bytes(xmss.keccak256(prf + P + xmss.FRAME + m + xmss.be32(e))[:N], "big")
    total = lambda R: sum(xmss.digits(P, root, e, m, R))
    least = min((((R0 + c) % 2**(8 * N)).to_bytes(N, "big") for c in range(REJECTED_RANDOMIZERS)), key=total)
    assert total(least) < T
    bad = [least + sig[N:], sig[:N] + bytes([sig[N] ^ 1]) + sig[N + 1:]]
    assert not any(xmss.verify(pk, e, m, x) for x in bad)
    return b"".join(call(pk, e, m, x) for x in bad), total(least), xmss.digits(P, root, e, m, sig[:N])


def measure_sample(forge, calldata):
    """The gas of the verifier on GAS_SAMPLE signatures, of 8 keys, each over 128 leaf indices spread over the tree,
    and on the calls of `rejected_calls`: the gas and the digits of each signature, the gas of each rejected call,
    and what `rejected_calls` gives besides the calls."""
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
        bad, least_sum, at_root = rejected.get()
    sample = b"".join(p[0] for p in parts)
    digits = [x for p in parts for x in p[1]]
    assert len(sample) == GAS_SAMPLE * calldata and len(digits) == GAS_SAMPLE and len(bad) == 2 * calldata
    os.makedirs(os.path.join(HERE, "cache"), exist_ok=True)
    data, data_bad = os.path.join(HERE, "cache", "gas_sample.bin"), os.path.join(HERE, "cache", "gas_rejected.bin")
    test = os.path.join(HERE, "test", "GasSample.t.sol")
    try:
        open(data, "wb").write(sample)
        open(data_bad, "wb").write(bad)
        open(test, "w").write(SAMPLE_TEST.replace("RUN", RUN).replace("SIZE", str(calldata)))
        run = subprocess.run([forge, "test", "-vv", "--match-path", "test/GasSample.t.sol"], cwd=HERE, capture_output=True, text=True)
    finally:
        for path in (data, data_bad, test):
            if os.path.exists(path):
                os.remove(path)
    assert run.returncode == 0, run.stdout[-3000:] + run.stderr[-3000:]
    gas = [int(x) for x in re.findall(r"sample: execution gas \(call, warm\): (\d+)", run.stdout)]
    gas_bad = [int(x) for x in re.findall(r"rejected: execution gas \(call, warm\): (\d+)", run.stdout)]
    assert len(gas) == GAS_SAMPLE and len(gas_bad) == 2, (len(gas), len(gas_bad))
    return gas, digits, gas_bad, least_sum, at_root


def features(x):
    """The terms of the gas model of a call whose digits are x: 1, then for each chain i and each digit k from 1 to
    W - 1, whether chain i's digit is k, but for the last chain's digit 1."""
    return [1] + [int(x[i] == k) for i in range(V) for k in range(1, W) if (i, k) != (V - 1, 1)]


def gas_model(digits, gas):
    """The gas of a call whose digits sum to T, fitted exactly on calls of digits `digits` and gas `gas`: base, plus
    cost[i][d] for each chain i of digit d.

    Every input reaching the chains runs the same code but for the chains: the digest, the sum check, the one-time
    key and the path hash inputs of fixed lengths, compute addresses and places with the same operations whatever
    the leaf index, write memory already grown, and the comparison with the root ends the call, so its gas depends
    on the digits alone. Chain i runs a code of its own, which reads only its digit and leaves the stack and the
    size of memory as it found them but for its end, which every digit writes: its gas depends on its digit alone.
    (The chains differ: chain 0 leaves out the write of its index, 0, already in the address, and the compiler
    lays out the last one's branches otherwise.) The digits sum to T, so cost[i][0] and cost[V - 1][1] are taken 0
    (base and the others absorb them). The model is solved in exact rationals on independent calls, must give
    integers and must give the gas of every call exactly; returns (base, cost)."""
    n = len(features(digits[0]))
    basis = {}                                  # pivot column: a row with 1 there and 0 in the other pivots' columns
    for x, g in zip(digits, gas):
        assert sum(x) == T
        row = [Fraction(f) for f in features(x)] + [Fraction(g)]
        for p, b in basis.items():
            row = [a - row[p] * c for a, c in zip(row, b)]
        p = next((j for j in range(n) if row[j]), None)
        if p is not None:
            row = [a / row[p] for a in row]
            for q in basis:
                basis[q] = [a - basis[q][p] * c for a, c in zip(basis[q], row)]
            basis[p] = row
    assert len(basis) == n, f"the calls fix {len(basis)} of the {n} terms of the gas model"
    solution = [basis[j][n] for j in range(n)]
    assert all(s.denominator == 1 for s in solution), solution
    base, rest = int(solution[0]), iter(int(s) for s in solution[1:])
    cost = [[0] + [0 if (i, k) == (V - 1, 1) else next(rest) for k in range(1, W)] for i in range(V)]
    for x, g in zip(digits, gas):
        assert predicted(base, cost, x) == g, (x, g, predicted(base, cost, x))
    return base, cost


def predicted(base, cost, x):
    """The gas of a call of digits x by the model."""
    return base + sum(cost[i][d] for i, d in enumerate(x))


def gas_bound(base, cost):
    """The largest gas of the model over every V digits of W positions that sum to T, and digits that take it: for
    each sum of the digits of the chains so far, the most they can cost."""
    best = {0: (0, [])}                         # a sum of the digits so far: the most they cost, digits that do
    for i in range(V):
        step = {}
        for s, (g, x) in best.items():
            for d in range(W):
                if s + d <= T and (s + d not in step or g + cost[i][d] > step[s + d][0]):
                    step[s + d] = (g + cost[i][d], x + [d])
        best = step
    return base + best[T][0], best[T][1]


def runs(cost):
    """The costs of the chains, chains of equal costs in a row together: [first chain, last chain, costs]."""
    out = []
    for i, c in enumerate(cost):
        if out and out[-1][2] == c:
            out[-1][1] = i
        else:
            out.append([i, i, c])
    return out


def file_sha256(*path):
    return hashlib.sha256(open(os.path.join(HERE, *path), "rb").read()).hexdigest()


def measure():
    """Runs the tests of the verifier and writes gas.json: the verifier's parameters, the gas model fitted on
    GAS_SAMPLE signatures and the bound it gives for every input, the gas of the test vectors, of the sample and
    of rejected calls, each of which must not exceed the bound."""
    forge = os.environ.get("FORGE", "forge")
    version = subprocess.run([forge, "--version"], capture_output=True, text=True, check=True).stdout.split("\n")[0].split()[-1]
    run = subprocess.run([forge, "test", "-vv", "--match-path", "test/LeanXmss.t.sol"], cwd=HERE, capture_output=True, text=True)
    assert run.returncode == 0, run.stdout[-3000:] + run.stderr[-3000:]
    solc = re.search(r'^solc *= *"(.*)"', open(os.path.join(HERE, "foundry.toml")).read(), re.M).group(1)
    log = {key: [int(x) for x in re.findall(r"\w+: %s: (\d+)" % re.escape(key), run.stdout)]
           for key in ("signature bytes", "calldata bytes", "calldata zero bytes", "execution gas (call, warm)")}
    gas = log["execution gas (call, warm)"]             # one per accepted vector
    assert len(gas) >= 3 and set(log["signature bytes"]) == {SIG} and set(log["calldata bytes"]) == {scheme.CALLDATA}, log
    sample, digits, rejected, least_sum, at_root = measure_sample(forge, scheme.CALLDATA)
    base, cost = gas_model(digits, sample)
    bound, worst = gas_bound(base, cost)
    assert max(gas + sample + rejected) <= bound, (max(gas + sample + rejected), bound)
    assert rejected[1] == predicted(base, cost, at_root), (rejected[1], predicted(base, cost, at_root))
    least, mean, largest = min(sample), round(sum(sample) / len(sample)), max(sample)
    out = dict(forge=version, solc=solc, verifier="LeanXmss", n=N, height=H, wots=[V, W, T],
               signature_bytes=SIG, calldata_bytes=scheme.CALLDATA, hash_calls=scheme.VERIFY_CALLS,
               permutations=scheme.VERIFY, execution_gas=bound,
               execution_gas_model=dict(base=base, digit_costs=[dict(chains=[a, b], costs=c) for a, b, c in runs(cost)],
                                        worst_digits="".join(map(str, worst))),
               execution_gas_of_each_vector=gas,
               execution_gas_sample=dict(signatures=GAS_SAMPLE, least=least, mean=mean, largest=largest),
               execution_gas_rejected=dict(randomizers=REJECTED_RANDOMIZERS, least_digit_sum=least_sum,
                                           at_the_least_digit_sum=rejected[0], at_the_root=rejected[1]),
               verifier_sha256=file_sha256("src", "LeanXmss.sol"), test_sha256=file_sha256("test", "LeanXmss.t.sol"),
               calldata_zero_bytes_of_each_vector=log["calldata zero bytes"])
    print(f"LeanXmss: at most {bound} gas for any input (warm call; vectors {' '.join(map(str, gas))}; {GAS_SAMPLE} "
          f"signatures: {least} to {largest}, mean {mean}; rejected at digit sum {least_sum}: {rejected[0]}, at the "
          f"root: {rejected[1]}), {SIG} bytes, {scheme.VERIFY_CALLS} hash calls")
    open(os.path.join(HERE, "gas.json"), "w").write(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    measure() if sys.argv[1:] == ["--measure"] else write() if not sys.argv[1:] else print(__doc__)
