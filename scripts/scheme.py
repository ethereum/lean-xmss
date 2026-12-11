#!/usr/bin/env python3
"""The cost model of leanXMSS: the size of a signature and what key generation, signing and verification cost,
for the parameters of formal/Scheme/Spec.lean.

    python3 scripts/scheme.py            prints them

The unit of every cost is the Keccak-f permutation: a call of l bytes to Keccak-256 costs floor(l / 136) + 1 of
them, and a call to SHAKE256 absorbs the same way and then one more permutation for each block of 136 output bytes
after the first. Every tweakable hash is P || ADRS || payload (18 + 22 bytes before its payload), truncated to 18
bytes; the secrets are read from SHAKE256(P || ADRS || S), the seed S last.

The scheme is stateful: a key signs once at each leaf index in its range `first..=last` (up to 2^H leaves). Key
generation hashes all active one-time keys and derives surrogate nodes for pruned subtrees; a signature grinds its
randomizer until the digits of the digest sum to the target (CODEWORD is the chance of one attempt, exact), opens
the chains and rebuilds the active one-time keys in the 2^CACHED-leaf block under the signed leaf for the lower
levels of its path (the key keeps the active levels from CACHED up).
"""

import json
import math
import os
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))

# ---------------------------------------------------------------- the parameters, which formal/Scheme/Spec.lean defines

N = 18            # bytes of a hash value, of the public parameter P and of the randomizer R
BITS = 143        # the security level that formal/Statements/ states
ADRS = 22         # bytes of FIPS 205's compressed address (ADRSc)
H = 32            # the height of the tree: 2^H one-time keys, one per leaf index
CACHED = 10       # the key keeps the levels of the tree from CACHED up; a signature rebuilds those below
CHAINS, CHAIN_LENGTH, TARGET_SUM = 72, 4, 147   # WOTS+C: V chains of W positions (2-bit digits), digits of sum T
MESSAGE = 36      # bytes of a message
ATTEMPTS = 2**H   # the signer's search for a randomizer stops after this many
SEED, TAG = 32, 8  # bytes of the key's seed S and of the tag hashed before it ("leanXMSS")
FRAME = 2 + 26    # 0x00, the length of the context, the context: FIPS 205's framing of the message
# the digits are the first 144 bits of the digest, all of its N bytes
assert CHAINS * (CHAIN_LENGTH.bit_length() - 1) == 8 * N

SIZE = N + CHAINS * N + H * N       # bytes of a signature: randomizer, chain values, path
PUBLIC_KEY = 2 * N                  # root || P
RATE = 136                          # bytes Keccak-256 and SHAKE256 absorb per Keccak-f permutation

# ---------------------------------------------------------------- hash calls


def cost(length):
    """Keccak-f permutations of a hash of `length` bytes."""
    return length // RATE + 1


def call(payload):
    """Keccak-f permutations of a tweakable hash: P || ADRS || payload."""
    return cost(N + ADRS + payload)


DERIVE = cost(N + ADRS + SEED)      # SHAKE256(P || ADRS || S) absorbs 72 bytes in one permutation
assert DERIVE == 1


def derive(count):
    """Permutations of one SHAKE256 call that gives `count` secrets of N bytes."""
    return DERIVE + -(-count * N // RATE) - 1


def n_sum(v, q, s):
    """Number of v-tuples in [0, q - 1] with sum s."""
    poly = [1]
    for _ in range(v):
        new = [0] * (len(poly) + q - 1)
        for i, c in enumerate(poly):
            for d in range(q):
                new[i + d] += c
        poly = new
    return poly[s] if 0 <= s < len(poly) else 0


KEYS = cost(TAG + 2 + 4 + 4 + ADRS + SEED)  # P and SK.prf: SHAKE256(tag || 0^2 || first || last || ADRS || S), 50 bytes
SECRETS = derive(CHAINS)                   # the chain starts of a one-time key: one SHAKE256 call, 1,296 bytes
SURROGATE = derive(1)                      # one surrogate node: one SHAKE256 call, 18 bytes
STEP = call(N)                             # a chain step
LEAF = call(CHAINS * N)                    # a one-time public key, from its chain ends
NODE = call(2 * N)                         # a node, from its two children
RANDOMIZER = cost(32 + N + FRAME + MESSAGE + 4)    # R0: Keccak-256(SK.prf || P || FRAME || M || e), 118 bytes
DIGEST = cost(3 * N + FRAME + MESSAGE + 4)         # the digest: Keccak-256(R || P || root || FRAME || M || e), 122 bytes
assert (KEYS, SECRETS, SURROGATE, STEP, LEAF, NODE, RANDOMIZER, DIGEST) == (1, 10, 1, 1, 10, 1, 1, 1)

WOTS_KEY = SECRETS + CHAINS * (CHAIN_LENGTH - 1) * STEP + LEAF   # one leaf: 236 permutations
WOTS_KEY_CALLS = 1 + CHAINS * (CHAIN_LENGTH - 1) + 1
VERIFY_STEPS = CHAINS * (CHAIN_LENGTH - 1) - TARGET_SUM   # the chain steps left to the verifier: 69

CODEWORD = Fraction(n_sum(CHAINS, CHAIN_LENGTH, TARGET_SUM), CHAIN_LENGTH**CHAINS)   # an attempt's digits sum to T
TRIES = 1 / CODEWORD   # the expected attempts of a search that never stops, ~2^16.99
# The expected attempts of the signer's search, which stops after ATTEMPTS: sum over k < ATTEMPTS of (1 - p)^k,
# TRIES less TRIES (1 - p)^ATTEMPTS, a term below 2^-40000: TRIES to every printed digit.
assert ATTEMPTS * -math.log2(1 - float(CODEWORD)) > 40000


def keygen():
    """Permutations of key generation: P and SK.prf, the 2^H one-time keys, the 2^H - 1 nodes above them."""
    return KEYS + 2**H * WOTS_KEY + (2**H - 1) * NODE


def keygen_calls():
    """Hash calls of key generation."""
    return 1 + 2**H * WOTS_KEY_CALLS + 2**H - 1


# What a signature costs besides its search (worst case over any leaf range): R0, the chains opened at the digits
# (the starts and T steps), at most 2^CACHED one-time keys and 2^CACHED - 1 nodes below the cached level, and at most
# H - CACHED surrogate siblings from the cached level up.
SIGN_FIXED = (RANDOMIZER + SECRETS + TARGET_SUM * STEP + 2**CACHED * WOTS_KEY + (2**CACHED - 1) * NODE
              + (H - CACHED) * SURROGATE)


def sign_worst():
    """Permutations of a signature whose search runs to its limit: ATTEMPTS digests."""
    return SIGN_FIXED + ATTEMPTS * DIGEST


def sign_expected():
    """Expected permutations of a signature: TRIES digests (see TRIES)."""
    return SIGN_FIXED + TRIES * DIGEST


def search_within(bits):
    """The fewest attempts k with exp(-p k) <= 2^-bits, so (1 - p)^k <= 2^-bits: the search takes more than k attempts
    with probability at most 2^-bits. formal/Statements/Costs.lean proves this k (it bounds (1 - p)^k by
    exp(-p k)); the least k with (1 - p)^k <= 2^-144 is 50 smaller. Floating point: k is far from a boundary."""
    return math.ceil(bits * math.log(2) / float(CODEWORD))


def sign_within(bits):
    """Permutations a signature exceeds with probability at most 2^-bits."""
    return SIGN_FIXED + search_within(bits) * DIGEST


VERIFY = DIGEST + VERIFY_STEPS * STEP + LEAF + H * NODE        # 112 permutations, those of an accepting verification
VERIFY_CALLS = 1 + VERIFY_STEPS + 1 + H                        # 103 hash calls
assert (keygen(), SIGN_FIXED, VERIFY) == (237 * 2**32, 242_867, 112)

# ---------------------------------------------------------------- the EVM

# verify(bytes32 root, bytes32 P, uint32 e, bytes32 m0, bytes32 m1, bytes sig): selector, root, P, leaf index,
# the message as two words, offset, length; then the signature, padded to 32 bytes
CALLDATA_HEAD = 4 + 32 + 32 + 32 + 32 + 32 + 32 + 32
CALLDATA = CALLDATA_HEAD + -(-SIZE // 32) * 32


def execution_gas():
    """The most gas one verification takes, for any input, called from a contract with the account warm (add 2,500
    for a cold call): the bound `evm/gen.py --measure` computes from the gas model it fits and checks on the test
    vectors, a sample of signatures and rejected calls (evm/gas.json)."""
    return json.load(open(os.path.join(HERE, "..", "evm", "gas.json")))["execution_gas"]


# ---------------------------------------------------------------- output


def main():
    print(f"leanXMSS: {BITS} bits, hash values of {N} bytes; tree of height {H} (2^{H} signatures), WOTS+C {CHAINS} "
          f"chains of length {CHAIN_LENGTH}, T = {TARGET_SUM} (codeword probability 2^{math.log2(CODEWORD):.3f}, "
          f"{float(TRIES):,.2f} attempts expected)")
    print(f"public key {PUBLIC_KEY} bytes, signature {SIZE:,} bytes; verification {VERIFY} Keccak-f permutations "
          f"in {VERIFY_CALLS} hash calls")
    print(f"key generation {keygen():,} permutations (237 * 2^32) in {keygen_calls():,} hash calls")
    print(f"signing: {float(sign_expected()):,.0f} expected ({SIGN_FIXED:,} besides the search), at most "
          f"{sign_worst():,} (2^32 + {sign_worst() - 2**32:,}), more than {sign_within(144):,} with probability at most "
          f"2^-144")
    print(f"EVM: calldata {CALLDATA:,} bytes, execution at most {execution_gas():,} gas for any input "
          "(warm call; add 2,500 for a cold one)")


if __name__ == "__main__":
    main()
