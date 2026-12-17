#!/usr/bin/env python3
"""Canonical test vector generator and verifier for leanXMSS (`formal/Scheme/Spec.lean`).

    python3 scripts/gen_vectors.py                                  # generate vectors/verify/*.jsonl, corpus.bin, trace, SHA256SUMS
    python3 scripts/gen_vectors.py --verify                         # fast PR check: SHA256SUMS, outcomes, fails, witness predicates, coverage
    python3 scripts/gen_vectors.py --regenerate-check               # verify committed vectors match pinned-counter deterministic generation
    python3 scripts/gen_vectors.py --regenerate-check --from-scratch  # exhaustive from-scratch search determinism check
    python3 scripts/gen_vectors.py --check-pure-python              # verify evm/xmss.py pure-Python Keccak-256 & SHAKE256 (no pycryptodome)

Scheme layout (matching `formal/Scheme/Spec.lean`):
  - `public_key` (40 B): `P (20) || root (20)` (FIPS 205 order)
  - `message`    (40 B)
  - `signature` (2264 B): `BE_32(e) (4) || R (20) || 80 chain values (1600) || 32 siblings (640)`

All invariants use explicit runtime checks (`check()`) so `python3 -O` enforces every check.
"""

import argparse
import hashlib
import json
import multiprocessing
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
VECTORS_DIR = os.path.join(ROOT, "vectors")
VERIFY_DIR = os.path.join(VECTORS_DIR, "verify")
TRACE_DIR = os.path.join(VECTORS_DIR, "trace")
SUMS_PATH = os.path.join(VECTORS_DIR, "SHA256SUMS")
CORPUS_BIN = os.path.join(VERIFY_DIR, "corpus.bin")

sys.path[:0] = [HERE, os.path.join(ROOT, "evm")]
import replay_encode  # noqa: E402
import scheme  # noqa: E402
import xmss  # noqa: E402

try:
    from Crypto.Hash import keccak as _crypto_keccak
except ImportError:
    _crypto_keccak = None

N, V, W, T, H, MSG_LEN, SIG = xmss.N, xmss.V, xmss.W, xmss.T, xmss.H, xmss.MSG_LEN, xmss.SIG
SCHEMA_VERSION = 1

# Signature byte offsets: e (4) || R (20) || 80 chains (1600) || 32 siblings (640).
OFF_R = 4
OFF_CHAINS = 4 + N
OFF_SIBS = 4 + N + V * N

# Fast precomputed sum of four 2-bit digits per byte.
BYTE_SUM = tuple(((b >> 6) & 3) + ((b >> 4) & 3) + ((b >> 2) & 3) + (b & 3) for b in range(256))

SUITES_ORDER = replay_encode.SUITES_ORDER
VALID_KEY_KINDS = {"lean_spec", "pruned", "range", "built"}
FOLD_MASKS = {
    "same_in_2_halves": bytes(1 if i in (0, 10) else 0 for i in range(N)),
    "same_in_4_quarters": bytes(1 if i in (0, 5, 10, 15) else 0 for i in range(N)),
    "same_in_5_fifths": bytes(1 if i in (0, 4, 8, 12, 16) else 0 for i in range(N)),
    "same_in_10_pairs": bytes(1 if i % 2 == 0 else 0 for i in range(N)),
    "same_in_all_20_bytes": b"\x01" * N,
}


def check(cond, msg="gen_vectors invariant failed"):
    if not cond:
        raise RuntimeError(msg)


def fast_keccak256(data):
    if _crypto_keccak is not None:
        return _crypto_keccak.new(digest_bits=256, data=data).digest()
    return xmss.keccak256(data)


def fast_shake256(data, length):
    return hashlib.shake_256(data).digest(length)


def enable_fast_hashes():
    xmss.keccak256 = fast_keccak256
    xmss.shake256 = fast_shake256


def h_hex(b):
    return "0x" + b.hex()


def unhex(s):
    return replay_encode.unhex(s)


def sig_leaf(sig):
    check(len(sig) >= 4, "signature too short for leaf index")
    return int.from_bytes(sig[:4], "big")


def label_bytes(label, length):
    return fast_shake256(b"leanXMSS:vectors:v2:" + label.encode("utf-8"), length)


def digest_sum_fast(d20):
    t = BYTE_SUM
    return (
        t[d20[0]] + t[d20[1]] + t[d20[2]] + t[d20[3]] + t[d20[4]]
        + t[d20[5]] + t[d20[6]] + t[d20[7]] + t[d20[8]] + t[d20[9]]
        + t[d20[10]] + t[d20[11]] + t[d20[12]] + t[d20[13]] + t[d20[14]]
        + t[d20[15]] + t[d20[16]] + t[d20[17]] + t[d20[18]] + t[d20[19]]
    )


def digest_digits(d32):
    return [(d32[i // 4] >> (6 - 2 * (i % 4))) & 3 for i in range(V)]


def search_randomizer(P, root, e, m, r0_int, target_sum, start_c=0, max_attempts=2_000_000,
                      require_d0_zero_ends=False, pinned_counter=None):
    """Finds the smallest counter c >= start_c (within max_attempts) whose digest hits target_sum."""
    check(len(P) == N and len(root) == N and len(m) == MSG_LEN and 0 <= e < (1 << H),
          "invalid search_randomizer inputs")
    suffix = P + root + xmss.FRAME + m + xmss.be32(e)
    mod = 1 << (8 * N)
    buf = bytearray(N + len(suffix))
    buf[N:] = suffix

    def check_c(c):
        buf[:N] = ((r0_int + c) % mod).to_bytes(N, "big")
        d = fast_keccak256(buf)
        if digest_sum_fast(d) != target_sum:
            return None
        if require_d0_zero_ends and ((d[0] >> 6) != 0 or (d[19] & 3) != 0):
            return None
        return bytes(buf[:N]), d, c

    if pinned_counter is not None:
        check(
            type(pinned_counter) is int and start_c <= pinned_counter < start_c + max_attempts,
            f"pinned counter {pinned_counter!r} out of [{start_c}, {start_c + max_attempts})",
        )
        hit = check_c(pinned_counter)
        check(hit is not None, f"pinned counter {pinned_counter} did not hit target_sum={target_sum}")
        return hit

    for c in range(start_c, start_c + max_attempts):
        hit = check_c(c)
        if hit is not None:
            return hit
    raise RuntimeError(f"search_randomizer exceeded max_attempts={max_attempts} for target_sum={target_sum}")


def search_message_tail(P, root, e, R, m_prefix32, target_sum, max_attempts=4_000_000,
                        require_d0_zero_ends=False, pinned_counter=None):
    """Finds the smallest 8-byte big-endian message tail counter hitting target_sum with fixed R."""
    check(len(P) == N and len(root) == N and len(R) == N and len(m_prefix32) == 32 and 0 <= e < (1 << H),
          "invalid search_message_tail inputs")
    head = R + P + root + xmss.FRAME + m_prefix32
    tail_e = xmss.be32(e)
    buf = bytearray(len(head) + 8 + 4)
    buf[:len(head)] = head
    buf[len(head) + 8:] = tail_e
    off = len(head)

    def check_c(c):
        buf[off:off + 8] = c.to_bytes(8, "big")
        d = fast_keccak256(buf)
        if digest_sum_fast(d) != target_sum:
            return None
        if require_d0_zero_ends and ((d[0] >> 6) != 0 or (d[19] & 3) != 0):
            return None
        return m_prefix32 + bytes(buf[off:off + 8]), d, c

    if pinned_counter is not None:
        check(
            type(pinned_counter) is int and 0 <= pinned_counter < max_attempts,
            f"pinned message counter {pinned_counter!r} out of [0, {max_attempts})",
        )
        hit = check_c(pinned_counter)
        check(hit is not None, f"pinned message counter {pinned_counter} did not hit target_sum={target_sum}")
        return hit

    for c in range(max_attempts):
        hit = check_c(c)
        if hit is not None:
            return hit
    raise RuntimeError(f"search_message_tail exceeded max_attempts={max_attempts} for target_sum={target_sum}")


# ---------------------------------------------------------------- Keyless One-Time Key & Pruned Helpers

def build_otk(P, e, starts):
    """Builds all W=4 chain positions and the WOTS leaf hash from explicit starts."""
    check(len(P) == N and 0 <= e < (1 << H) and len(starts) == V and all(len(s) == N for s in starts),
          "invalid build_otk inputs")
    chains = []
    ends = []
    for i, val in enumerate(starts):
        row = [val]
        cur = val
        for pos in range(W - 1):
            cur = xmss.th(P, xmss.adrs(xmss.CHAIN, e, i, pos), cur)
            row.append(cur)
        chains.append(row)
        ends.append(cur)
    leaf = xmss.th(P, xmss.adrs(xmss.WOTS_PK, e), b"".join(ends))
    return chains, leaf


def climb_with_nodes(P, leaf, e, siblings):
    """Returns `(nodes[0..H], root)` where `nodes[0] == leaf` and `nodes[H] == root`."""
    check(len(siblings) == H and all(len(s) == N for s in siblings), "bad siblings")
    nodes = [leaf]
    cur = leaf
    for z, sib in enumerate(siblings, 1):
        pair = cur + sib if ((e >> (z - 1)) & 1) == 0 else sib + cur
        cur = xmss.node(P, z, e >> z, pair)
        nodes.append(cur)
    return nodes, cur


def open_otk(chains, digits):
    return b"".join(chains[i][digits[i]] for i in range(V))


def pack_sig(e, R, chains_bytes, siblings_bytes):
    return xmss.be32(e) + R + chains_bytes + siblings_bytes


def safe_keygen_range(seed, first, last):
    check(len(seed) == 32 and 0 <= first <= last < (1 << H),
          f"invalid keygen_range inputs: first={first}, last={last}")
    return xmss.keygen_range(seed, first, last)


def safe_sign_with_counter(sk, e, m, pinned_counter=None, max_attempts=2_000_000):
    """Equivalent to `xmss.sign`, using fast bounded search and returning `(sig, counter)`."""
    S, P, prf, root, first, last, levels, surrogate = sk
    check(len(m) == MSG_LEN and first <= e <= last, f"invalid sign inputs for e={e}")
    r0_int = int.from_bytes(fast_keccak256(prf + P + xmss.FRAME + m + xmss.be32(e))[:N], "big")
    R, d, counter = search_randomizer(P, root, e, m, r0_int, T, max_attempts=max_attempts,
                                      pinned_counter=pinned_counter)
    x = digest_digits(d)
    starts = xmss.wots_secrets(P, S, e)
    values = [xmss.chain(P, e, i, starts[i], 0, x[i]) for i in range(V)]
    path = [
        levels[z][(e >> z ^ 1) - (first >> z)]
        if 0 <= (e >> z ^ 1) - (first >> z) < len(levels[z])
        else surrogate(z, e >> z ^ 1)
        for z in range(H)
    ]
    return pack_sig(e, R, b"".join(values), b"".join(path)), counter


# ---------------------------------------------------------------- Counterfactual Diagnostic

def evaluate_python(pk, m, sig):
    """Returns `(expected, fails, digit_sum, reached_root)` matching `Tools.VerifyVectors`."""
    ok = xmss.verify(pk, m, sig)
    if len(pk) != 2 * N or len(m) != MSG_LEN or len(sig) != SIG:
        check(not ok, "size failure unexpectedly verified")
        return False, ["size"], None, None
    P, root = pk[:N], pk[N:]
    e = int.from_bytes(sig[:4], "big")
    R = sig[OFF_R:OFF_CHAINS]
    x = xmss.digits(P, root, e, m, R)
    d_sum = sum(x)
    values = xmss.chunks(sig[OFF_CHAINS:OFF_SIBS], N)
    ends = [xmss.chain(P, e, i, values[i], x[i], W - 1) for i in range(V)]
    leaf = xmss.th(P, xmss.adrs(xmss.WOTS_PK, e), b"".join(ends))
    reached = xmss.climb(P, leaf, e, xmss.chunks(sig[OFF_SIBS:], N))
    fails = []
    if d_sum != T:
        fails.append("codeword")
    if reached != root:
        fails.append("root")
    check((len(fails) == 0) == ok, f"counterfactual mismatch: ok={ok}, fails={fails}")
    return ok, fails, d_sum, reached


def make_case(suite, name, family, key_kind, pk, m, sig, *,
              base=None, expected_digit_sum=None, expected_root_xor=None,
              expected_reached_root=None, counter=None):
    ok, fails, d_sum, reached = evaluate_python(pk, m, sig)
    if expected_digit_sum is not None:
        check(d_sum == expected_digit_sum, f"{suite}/{name}: digit_sum {d_sum} != {expected_digit_sum}")
    if expected_reached_root is not None:
        check(reached == expected_reached_root, f"{suite}/{name}: reached_root mismatch")
    if expected_root_xor is not None:
        check(reached is not None and len(expected_root_xor) == N, f"{suite}/{name}: missing reached_root for xor")
        got_xor = bytes(a ^ b for a, b in zip(pk[N:], reached))
        check(got_xor == expected_root_xor, f"{suite}/{name}: root xor {got_xor.hex()} != {expected_root_xor.hex()}")

    rec = {
        "schema_version": SCHEMA_VERSION,
        "id": f"{suite}/{name}",
        "suite": suite,
        "family": family,
        "key_kind": key_kind,
        "public_key": h_hex(pk),
        "message": h_hex(m),
        "signature": h_hex(sig),
        "expected": ok,
        "fails": fails,
    }
    if base is not None:
        rec["base"] = base
    if expected_digit_sum is not None:
        rec["expected_digit_sum"] = expected_digit_sum
    if expected_root_xor is not None:
        rec["expected_root_xor"] = h_hex(expected_root_xor)
    if expected_reached_root is not None:
        rec["expected_reached_root"] = h_hex(expected_reached_root)
    if counter is not None:
        rec["counter"] = counter
    return rec


# ---------------------------------------------------------------- Worker Jobs (Parallel Grinding)

def _job_pruned_valid(job):
    enable_fast_hashes()
    name, family, e, pinned = job
    seed = label_bytes(f"valid:{name}:seed", 32)
    m = label_bytes(f"valid:{name}:msg", MSG_LEN)
    pk, sk = safe_keygen_range(seed, e, e)
    sig, counter = safe_sign_with_counter(sk, e, m, pinned_counter=pinned)
    rec = make_case("valid", name, family, "pruned", pk, m, sig, counter=counter)
    check(rec["expected"] is True and rec["fails"] == [], f"pruned valid failed: {name}")
    return rec


def _job_built_codeword(job):
    enable_fast_hashes()
    name, family, e, target_sum, max_attempts, pinned = job
    P = label_bytes(f"codeword:{name}:P", N)
    starts = [label_bytes(f"codeword:{name}:s:{i}", N) for i in range(V)]
    siblings = [label_bytes(f"codeword:{name}:sib:{z}", N) for z in range(H)]
    m = label_bytes(f"codeword:{name}:msg", MSG_LEN)
    chains, leaf = build_otk(P, e, starts)
    _, root = climb_with_nodes(P, leaf, e, siblings)
    r0 = int.from_bytes(label_bytes(f"codeword:{name}:r0", N), "big")
    R, d, counter = search_randomizer(P, root, e, m, r0, target_sum,
                                      max_attempts=max_attempts, pinned_counter=pinned)
    sig = pack_sig(e, R, open_otk(chains, digest_digits(d)), b"".join(siblings))
    rec = make_case(
        "codeword", name, family, "built", P + root, m, sig,
        expected_digit_sum=target_sum, expected_reached_root=root, counter=counter,
    )
    check(rec["expected"] is False and rec["fails"] == ["codeword"], f"codeword case bad fails: {name}")
    return rec


def _job_built_root_only(job):
    enable_fast_hashes()
    name, family, e, wrong_root_mode, mode_arg, pinned = job
    P = bytes(N) if wrong_root_mode == "zero_key" else label_bytes(f"root:{name}:P", N)
    starts = [label_bytes(f"root:{name}:s:{i}", N) for i in range(V)]
    siblings = [label_bytes(f"root:{name}:sib:{z}", N) for z in range(H)]
    m = label_bytes(f"root:{name}:msg", MSG_LEN)
    chains, leaf = build_otk(P, e, starts)
    nodes, reached = climb_with_nodes(P, leaf, e, siblings)

    expected_xor = None
    if wrong_root_mode == "xor_mask":
        mask = mode_arg
        wrong_root = bytes(a ^ b for a, b in zip(reached, mask))
        expected_xor = mask
    elif wrong_root_mode in ("zero_root", "zero_key"):
        wrong_root = bytes(N)
        check(reached != wrong_root, f"{name}: reached accidentally zero")
    elif wrong_root_mode == "node_at":
        wrong_root = nodes[mode_arg]
        check(wrong_root != reached, f"{name}: intermediate node equaled root")
    elif wrong_root_mode == "last_sibling":
        wrong_root = siblings[H - 1]
        check(wrong_root != reached, f"{name}: last sibling equaled root")
    elif wrong_root_mode == "swapped_level":
        swap_lvl = mode_arg  # 1..32
        cur = leaf
        for z, sib in enumerate(siblings, 1):
            is_right = ((e >> (z - 1)) & 1) == 1
            if z == swap_lvl:
                is_right = not is_right
            pair = sib + cur if is_right else cur + sib
            cur = xmss.node(P, z, e >> z, pair)
        wrong_root = cur
        check(wrong_root != reached, f"{name}: swapped child gave same root")
    else:
        raise RuntimeError(f"unknown wrong_root_mode: {wrong_root_mode}")

    r0 = int.from_bytes(label_bytes(f"root:{name}:r0", N), "big")
    R, d, counter = search_randomizer(P, wrong_root, e, m, r0, T,
                                      max_attempts=2_000_000, pinned_counter=pinned)
    sig = pack_sig(e, R, open_otk(chains, digest_digits(d)), b"".join(siblings))
    rec = make_case(
        "root", name, family, "built", P + wrong_root, m, sig,
        expected_digit_sum=T, expected_root_xor=expected_xor,
        expected_reached_root=reached, counter=counter,
    )
    check(rec["expected"] is False and rec["fails"] == ["root"], f"root-only case bad fails: {name} -> {rec['fails']}")
    return rec


# ---------------------------------------------------------------- Suite Builders

def build_lean_spec_suite():
    """Reproduces the exact 6 fixtures from `formal/Tests/Spec.lean`."""
    seed = bytes(range(0x80, 0xA0))
    m = bytes(range(0x21, 0x49))

    # 1. Low pruned key 0..1023 at leaf 235 (matches Spec.sign in formal/Tests/Spec.lean)
    low_pk, low_sk = safe_keygen_range(seed, 0, 1023)
    check(low_pk.hex() == "249b3f5c33cb7304617e77b817102e1ce1ee13220e61665e8237e574498b7d1612dcaaa81ca3b79e",
          "lowPublicKey mismatch against formal/Tests/Spec.lean")
    low_sig, low_c = safe_sign_with_counter(low_sk, 235, m)
    check(low_c == 84 and low_sig[:4].hex() == "000000eb"
          and low_sig[OFF_R:OFF_CHAINS].hex() == "af3ac3ab6d0d350d502f220f925a039fb5ec108c",
          "lowSignature mismatch against formal/Tests/Spec.lean")

    # 2. High pruned key (2^32 - 3)..(2^32 - 1) at leaf 2^32 - 1
    hi_e = (1 << H) - 1
    hi_pk, hi_sk = safe_keygen_range(seed, hi_e - 2, hi_e)
    check(hi_pk.hex() == "14bfbfbd68dd8b9c2a6a7742a8e607be430b851451f2156e879d5ccadff172e9e3eada9d0b6e1d4d",
          "highPublicKey mismatch against formal/Tests/Spec.lean")
    hi_sig, hi_c = safe_sign_with_counter(hi_sk, hi_e, m)

    # 3. Mid pruned key 0x04030200..0x04030202 at leaf 0x04030201 (big-endian leaf index pin)
    mid_e = 0x04030201
    mid_pk, mid_sk = safe_keygen_range(seed, 0x04030200, 0x04030202)
    check(mid_pk.hex() == "d4ff70e8036cc3abd0672fe66760c173364ac48217e2dd1941b15e128c51208b7ddede3ce7ca42c6",
          "midPublicKey mismatch against formal/Tests/Spec.lean")
    mid_sig, mid_c = safe_sign_with_counter(mid_sk, mid_e, m)

    # 4-6. Isolated negatives from formal/Tests/Spec.lean
    hi_P, hi_root = hi_pk[:N], hi_pk[N:]
    starts = xmss.wots_secrets(hi_P, seed, hi_e)
    chains, _ = build_otk(hi_P, hi_e, starts)
    hi_path = hi_sig[OFF_SIBS:]

    def open_at_r(root_for_d, r_nat):
        R = r_nat.to_bytes(N, "big")
        x = xmss.digits(hi_P, root_for_d, hi_e, m, R)
        return pack_sig(hi_e, R, open_otk(chains, x), hi_path)

    sig_159 = open_at_r(hi_root, 51648)
    sig_161 = open_at_r(hi_root, 124375)
    root_bit_root = hi_root[:N - 1] + bytes([hi_root[N - 1] ^ 1])
    root_bit_pk = hi_P + root_bit_root
    check(root_bit_pk.hex() == "14bfbfbd68dd8b9c2a6a7742a8e607be430b851451f2156e879d5ccadff172e9e3eada9d0b6e1d4c",
          "rootBitPublicKey mismatch against formal/Tests/Spec.lean")
    sig_root_bit = open_at_r(root_bit_root, 337569)

    xor_lsb = bytes(N - 1) + b"\x01"
    return [
        make_case("lean_spec", "low_leaf_235", "lean_spec_valid", "lean_spec",
                  low_pk, m, low_sig, counter=low_c),
        make_case("lean_spec", "high_leaf_ffffffff", "lean_spec_valid", "lean_spec",
                  hi_pk, m, hi_sig, counter=hi_c),
        make_case("lean_spec", "mid_leaf_04030201", "lean_spec_valid", "lean_spec",
                  mid_pk, m, mid_sig, counter=mid_c),
        make_case("lean_spec", "sum_159_leaf_ffffffff", "lean_spec_codeword", "lean_spec",
                  hi_pk, m, sig_159, base="lean_spec/high_leaf_ffffffff",
                  expected_digit_sum=159, expected_reached_root=hi_root, counter=51648),
        make_case("lean_spec", "sum_161_leaf_ffffffff", "lean_spec_codeword", "lean_spec",
                  hi_pk, m, sig_161, base="lean_spec/high_leaf_ffffffff",
                  expected_digit_sum=161, expected_reached_root=hi_root, counter=124375),
        make_case("lean_spec", "root_bit0_leaf_ffffffff", "lean_spec_root", "lean_spec",
                  root_bit_pk, m, sig_root_bit, base="lean_spec/high_leaf_ffffffff",
                  expected_digit_sum=T, expected_root_xor=xor_lsb,
                  expected_reached_root=hi_root, counter=337569),
    ]


def build_valid_suite(pool, pinned_map):
    """Builds deduplicated pruned, range, top_split, second_randomizer, unusual_bytes, and from_starts cases."""
    used_single_leaves = set()
    pruned_jobs = []

    for k in range(32):
        e = 1 << k
        used_single_leaves.add(e)
        name = f"bit_{k:02d}"
        pruned_jobs.append((name, "bit", e, pinned_map.get(f"valid/{name}")))

    for k in range(32):
        e = (~(1 << k)) & 0xFFFFFFFF
        check(e not in used_single_leaves, f"duplicate leaf {e:#x}")
        used_single_leaves.add(e)
        name = f"all_but_bit_{k:02d}"
        pruned_jobs.append((name, "all_but_bit", e, pinned_map.get(f"valid/{name}")))

    named_leaves = [
        0x00000000, 0xFFFFFFFF, 0x0000FFFF,
        0x55555555, 0xAAAAAAAA, 0x5A5A5A5A, 0xA5A5A5A5,
        0x00FF00FF, 0xFF00FF00, 0x01020304, 0x01020305,
        0x12345678, 0xDEADBEEF, 0x89ABCDEF,
        0x000000FF, 0x00FFFFFF, 0xFF000000, 0xFFFFFF00,
        0x00000003, 0xFFFFFFFC,
    ]
    for e in named_leaves:
        check(e not in used_single_leaves, f"named leaf {e:#010x} duplicates bit/all_but_bit")
        used_single_leaves.add(e)
        name = f"leaf_{e:08x}"
        pruned_jobs.append((name, "named", e, pinned_map.get(f"valid/{name}")))

    cases = list(pool.map(_job_pruned_valid, pruned_jobs))

    # Shared-tree range key (0..15): adjacent leaves 0, 1 + leaf 15 + second_randomizer on leaf 15
    range_seed = label_bytes("valid:range:seed", 32)
    range_pk, range_sk = safe_keygen_range(range_seed, 0, 15)
    range_info = {}
    for e in (0, 1, 15):
        name = f"range_{e:02d}"
        m = label_bytes(f"valid:{name}:msg", MSG_LEN)
        sig, c = safe_sign_with_counter(range_sk, e, m, pinned_counter=pinned_map.get(f"valid/{name}"))
        cases.append(make_case("valid", name, "range", "range", range_pk, m, sig, counter=c))
        range_info[e] = (range_pk, e, m, sig, c)

    # Second valid randomizer for range_15 (intentional OTS reuse fixture)
    _, e15, m15, sig15, c15 = range_info[15]
    S_r, P_r, prf_r, root_r, _, _, _, _ = range_sk
    r0_15 = int.from_bytes(fast_keccak256(prf_r + P_r + xmss.FRAME + m15 + xmss.be32(e15))[:N], "big")
    R2, d2, c2 = search_randomizer(
        P_r, root_r, e15, m15, r0_15, T, start_c=c15 + 1,
        pinned_counter=pinned_map.get("valid/second_randomizer"),
    )
    starts15 = xmss.wots_secrets(P_r, S_r, e15)
    chains15, _ = build_otk(P_r, e15, starts15)
    sig15_second = pack_sig(e15, R2, open_otk(chains15, digest_digits(d2)), sig15[OFF_SIBS:])
    check(sig15_second != sig15, "second_randomizer identical to first")
    cases.append(make_case(
        "valid", "second_randomizer", "second_randomizer", "range",
        range_pk, m15, sig15_second, base="valid/range_15", counter=c2,
    ))

    # Top split key: 0x7fffffff and 0x80000000 (share 0 siblings)
    ts_seed = label_bytes("valid:top_split:seed", 32)
    ts_pk, ts_sk = safe_keygen_range(ts_seed, 0x7FFFFFFF, 0x80000000)
    top_split_info = {}
    for idx, e in enumerate((0x7FFFFFFF, 0x80000000)):
        name = f"top_split_{idx}"
        m = label_bytes(f"valid:{name}:msg", MSG_LEN)
        sig, c = safe_sign_with_counter(ts_sk, e, m, pinned_counter=pinned_map.get(f"valid/{name}"))
        cases.append(make_case("valid", name, "top_split", "range", ts_pk, m, sig, counter=c))
        top_split_info[idx] = (ts_pk, e, m, sig)

    # Unusual built bytes
    def built_valid(name, e, P, starts, siblings, m=None, fixed_R=None,
                    require_d0_zero_ends=False, root_pred=None):
        chains, leaf = build_otk(P, e, starts)
        sibs = list(siblings)
        if root_pred is not None:
            for k in range(10_000):
                sibs[H - 1] = label_bytes(f"valid:{name}:lastsib:{k}", N)
                _, root = climb_with_nodes(P, leaf, e, sibs)
                if root_pred(root):
                    break
            else:
                raise RuntimeError(f"{name}: root_pred not met")
        else:
            _, root = climb_with_nodes(P, leaf, e, sibs)

        cap = 12_000_000 if require_d0_zero_ends else 2_000_000
        pinned = pinned_map.get(f"valid/{name}")
        if fixed_R is not None:
            m_prefix = label_bytes(f"valid:{name}:mprefix", 32) if m is None else m[:32]
            m_out, d, counter = search_message_tail(
                P, root, e, fixed_R, m_prefix, T, max_attempts=cap,
                require_d0_zero_ends=require_d0_zero_ends, pinned_counter=pinned,
            )
            R = fixed_R
            m_final = m_out
        else:
            m_final = label_bytes(f"valid:{name}:msg", MSG_LEN) if m is None else m
            r0 = int.from_bytes(label_bytes(f"valid:{name}:r0", N), "big")
            R, d, counter = search_randomizer(
                P, root, e, m_final, r0, T, max_attempts=cap,
                require_d0_zero_ends=require_d0_zero_ends, pinned_counter=pinned,
            )
        ds = digest_digits(d)
        sig = pack_sig(e, R, open_otk(chains, ds), b"".join(sibs))
        return make_case("valid", name, "unusual_bytes", "built", P + root, m_final, sig, counter=counter), ds

    def std_starts(tag):
        return [label_bytes(f"valid:{tag}:s:{i}", N) for i in range(V)]

    def std_sibs(tag):
        return [label_bytes(f"valid:{tag}:sib:{z}", N) for z in range(H)]

    unusual_specs = [
        ("randomizer_zeros", 0, label_bytes("valid:rz:P", N), std_starts("rz"), std_sibs("rz"), None, bytes(N), False, None),
        ("randomizer_ones", 0xFFFFFFFF, label_bytes("valid:ro:P", N), std_starts("ro"), std_sibs("ro"), None, b"\xff" * N, False, None),
        ("message_zeros", 0, label_bytes("valid:mz:P", N), std_starts("mz"), std_sibs("mz"), bytes(MSG_LEN), None, False, None),
        ("message_ones", 0xFFFFFFFF, label_bytes("valid:mo:P", N), std_starts("mo"), std_sibs("mo"), b"\xff" * MSG_LEN, None, False, None),
        ("parameter_zeros", 0, bytes(N), std_starts("pz"), std_sibs("pz"), None, None, False, None),
        ("parameter_ones", 0xFFFFFFFF, b"\xff" * N, std_starts("po"), std_sibs("po"), None, None, False, None),
        ("chain_values_zeros", 0, label_bytes("valid:cvz:P", N), [bytes(N)] * V, std_sibs("cvz"), None, None, True, None),
        ("siblings_zeros", 0, label_bytes("valid:sz:P", N), std_starts("sz"), [bytes(N)] * H, None, None, False, None),
        ("last_sibling_zeros", 0, label_bytes("valid:lsz:P", N), std_starts("lsz"), std_sibs("lsz")[:-1] + [bytes(N)], None, None, False, None),
        ("all_ones", 0xFFFFFFFF, b"\xff" * N, [b"\xff" * N] * V, [b"\xff" * N] * H, b"\xff" * 32, b"\xff" * N, True, None),
        ("root_first_byte_zero", 0, label_bytes("valid:rfz:P", N), std_starts("rfz"), std_sibs("rfz"), None, None, False, lambda r: r[0] == 0),
        ("root_last_byte_zero", 0, label_bytes("valid:rlz:P", N), std_starts("rlz"), std_sibs("rlz"), None, None, False, lambda r: r[N - 1] == 0),
    ]
    for name, e, P, starts, sibs, m_opt, fixed_R, req_ends, rpred in unusual_specs:
        rec, ds = built_valid(name, e, P, starts, sibs, m=m_opt, fixed_R=fixed_R,
                              require_d0_zero_ends=req_ends, root_pred=rpred)
        if name == "chain_values_zeros":
            sig_b = unhex(rec["signature"])
            check(ds[0] == 0 and ds[V - 1] == 0, "chain_values_zeros endpoints not digit 0")
            for i, d_i in enumerate(ds):
                if d_i == 0:
                    check(sig_b[OFF_CHAINS + i * N:OFF_CHAINS + (i + 1) * N] == bytes(N), f"digit-0 chain {i} not zero")
        if name == "all_ones":
            sig_b = unhex(rec["signature"])
            check(ds[0] == 0 and ds[V - 1] == 0, "all_ones endpoints not digit 0")
            check(sig_b[OFF_CHAINS:OFF_CHAINS + N] == b"\xff" * N
                  and sig_b[OFF_CHAINS + (V - 1) * N:OFF_CHAINS + V * N] == b"\xff" * N,
                  "all_ones endpoint chain values not 0xff")
        cases.append(rec)

    # siblings_equal_to_nodes: at each level z, sibling == node_z
    sen_e = 0x89ABCDEF
    sen_P = label_bytes("valid:sen:P", N)
    sen_starts = std_starts("sen")
    sen_chains, sen_leaf = build_otk(sen_P, sen_e, sen_starts)
    sen_sibs = []
    cur = sen_leaf
    for z in range(1, H + 1):
        sen_sibs.append(cur)
        cur = xmss.node(sen_P, z, sen_e >> z, cur + cur)
    sen_root = cur
    sen_m = label_bytes("valid:sen:msg", MSG_LEN)
    sen_r0 = int.from_bytes(label_bytes("valid:sen:r0", N), "big")
    sen_R, sen_d, sen_c = search_randomizer(
        sen_P, sen_root, sen_e, sen_m, sen_r0, T,
        pinned_counter=pinned_map.get("valid/siblings_equal_to_nodes"),
    )
    sen_sig = pack_sig(sen_e, sen_R, open_otk(sen_chains, digest_digits(sen_d)), b"".join(sen_sibs))
    cases.append(make_case(
        "valid", "siblings_equal_to_nodes", "unusual_bytes", "built",
        sen_P + sen_root, sen_m, sen_sig, counter=sen_c,
    ))

    # from_starts: 3 built cases retaining all 4 chain values per chain for transplant/walked_chain
    from_starts_ctx = {}
    for e in (0x00000000, 0xFFFFFFFF, 0x89ABCDEF):
        name = f"from_starts_{e:08x}"
        P = label_bytes(f"valid:{name}:P", N)
        starts = [label_bytes(f"valid:{name}:s:{i}", N) for i in range(V)]
        sibs = [label_bytes(f"valid:{name}:sib:{z}", N) for z in range(H)]
        m = label_bytes(f"valid:{name}:msg", MSG_LEN)
        chains, leaf = build_otk(P, e, starts)
        _, root = climb_with_nodes(P, leaf, e, sibs)
        r0 = int.from_bytes(label_bytes(f"valid:{name}:r0", N), "big")
        R, d, c = search_randomizer(P, root, e, m, r0, T, pinned_counter=pinned_map.get(f"valid/{name}"))
        ds = digest_digits(d)
        sig = pack_sig(e, R, open_otk(chains, ds), b"".join(sibs))
        rec = make_case("valid", name, "from_starts", "built", P + root, m, sig, counter=c)
        cases.append(rec)
        from_starts_ctx[e] = (P + root, e, m, sig, chains, ds, sibs)

    return cases, range_info, top_split_info, from_starts_ctx


def build_codeword_suite(pool, pinned_map):
    jobs = []
    # Off-by-one on 3 base leaves
    for s in (159, 161):
        for e in (0x00000000, 0xFFFFFFFF, 0x89ABCDEF):
            name = f"sum_{s}_leaf_{e:08x}"
            jobs.append((name, "off_by_one", e, s, 2_000_000, pinned_map.get(f"codeword/{name}")))
    # Bit flips & modulo sums of T=160 (0b1010_0000)
    for s, cap in ((162, 3_000_000), (164, 6_000_000), (168, 30_000_000),
                   (152, 500_000), (144, 100_000), (128, 10_000), (96, 100_000)):
        e = 0x89ABCDEF
        name = f"sum_{s}_leaf_{e:08x}"
        jobs.append((name, "bit_and_mod_of_sum", e, s, cap, pinned_map.get(f"codeword/{name}")))
    # Steps (80) & wrong decimal constant (100) on 2 leaves
    for s, cap in ((80, 2_000_000), (100, 100_000)):
        for e in (0x00000000, 0x89ABCDEF):
            name = f"sum_{s}_leaf_{e:08x}"
            jobs.append((name, "steps_and_wrong_constant", e, s, cap, pinned_map.get(f"codeword/{name}")))
    return list(pool.map(_job_built_codeword, jobs))


def build_root_suite(pool, pinned_map, valid_by_name):
    jobs = []
    e_mix = 0x89ABCDEF

    # 1. changed_bit across all 20 bytes of root (bit i%8 of byte i) + msb/lsb on leaf 0
    for byte_idx in range(N):
        bit_in_byte = byte_idx % 8
        mask = bytearray(N)
        mask[byte_idx] = 1 << bit_in_byte
        name = f"changed_byte_{byte_idx:02d}_bit_{bit_in_byte}_leaf_{e_mix:08x}"
        jobs.append((name, "changed_bit", e_mix, "xor_mask", bytes(mask), pinned_map.get(f"root/{name}")))
    for label, byte_idx, bit_in_byte in (("msb", 0, 7), ("lsb", N - 1, 0)):
        mask = bytearray(N)
        mask[byte_idx] = 1 << bit_in_byte
        name = f"changed_{label}_leaf_00000000"
        jobs.append((name, "changed_bit", 0, "xor_mask", bytes(mask), pinned_map.get(f"root/{name}")))

    # 2. folded_slices (factors of 20: 2x10, 4x5, 5x4, 10x2, 20x1)
    for name, mask in FOLD_MASKS.items():
        jobs.append((name, "folded_slices", e_mix, "xor_mask", mask, pinned_map.get(f"root/{name}")))

    # 3. zero_root & zero_key
    for e in (0, e_mix):
        name = f"zero_root_leaf_{e:08x}"
        jobs.append((name, "zero_root", e, "zero_root", None, pinned_map.get(f"root/{name}")))
    jobs.append(("zero_key_leaf_00000000", "zero_key", 0, "zero_key", None,
                 pinned_map.get("root/zero_key_leaf_00000000")))

    # 4. value_on_the_way: leaf_hash, nodes 1..31, last_sibling
    jobs.append((f"leaf_hash_leaf_{e_mix:08x}", "value_on_the_way", e_mix, "node_at", 0,
                 pinned_map.get(f"root/leaf_hash_leaf_{e_mix:08x}")))
    for lvl in range(1, H):
        name = f"node_{lvl:02d}_leaf_{e_mix:08x}"
        jobs.append((name, "value_on_the_way", e_mix, "node_at", lvl, pinned_map.get(f"root/{name}")))
    jobs.append((f"last_sibling_leaf_{e_mix:08x}", "value_on_the_way", e_mix, "last_sibling", None,
                 pinned_map.get(f"root/last_sibling_leaf_{e_mix:08x}")))

    # 5. swapped_children at levels 1, 16, 17, 32 on mixed leaf + levels 1, 32 on leaf 0
    for lvl in (1, 16, 17, 32):
        name = f"swapped_children_lvl_{lvl:02d}_leaf_{e_mix:08x}"
        jobs.append((name, "swapped_children", e_mix, "swapped_level", lvl, pinned_map.get(f"root/{name}")))
    for lvl in (1, 32):
        name = f"swapped_children_lvl_{lvl:02d}_leaf_00000000"
        jobs.append((name, "swapped_children", 0, "swapped_level", lvl, pinned_map.get(f"root/{name}")))

    cases = list(pool.map(_job_built_root_only, jobs))

    # 6. zero_root_early_exit (4 cases: off-sum 159, 0B, 2263B, 2265B)
    P_z = label_bytes("root:zree:P", N)
    starts_z = [label_bytes(f"root:zree:s:{i}", N) for i in range(V)]
    sibs_z = [label_bytes(f"root:zree:sib:{z}", N) for z in range(H)]
    m_z = label_bytes("root:zree:msg", MSG_LEN)
    chains_z, leaf_z = build_otk(P_z, 0, starts_z)
    _, reached_z = climb_with_nodes(P_z, leaf_z, 0, sibs_z)
    r0_z = int.from_bytes(label_bytes("root:zree:r0", N), "big")
    R_z, d_z, c_z = search_randomizer(
        P_z, bytes(N), 0, m_z, r0_z, 159,
        pinned_counter=pinned_map.get("root/zero_root_early_exit_sum_159"),
    )
    sig_z = pack_sig(0, R_z, open_otk(chains_z, digest_digits(d_z)), b"".join(sibs_z))
    cases.append(make_case(
        "root", "zero_root_early_exit_sum_159", "zero_root_early_exit", "built",
        P_z + bytes(N), m_z, sig_z, expected_digit_sum=159,
        expected_reached_root=reached_z, counter=c_z,
    ))

    base0 = valid_by_name["leaf_00000000"]
    pk0 = unhex(base0["public_key"])
    m0 = unhex(base0["message"])
    sig0 = unhex(base0["signature"])
    z_pk0 = pk0[:N] + bytes(N)
    for suffix, mod_sig in (
        ("sig_0000", b""),
        ("sig_2263", sig0[:-1]),
        ("sig_2265", sig0 + b"\x00"),
    ):
        cases.append(make_case(
            "root", f"zero_root_early_exit_{suffix}", "zero_root_early_exit", "pruned",
            z_pk0, m0, mod_sig, base="valid/leaf_00000000",
        ))

    # 7. swapped_halves_of_key (2 cases: root || P instead of P || root)
    for bname in ("leaf_00000000", "leaf_89abcdef"):
        b = valid_by_name[bname]
        b_pk = unhex(b["public_key"])
        swapped = b_pk[N:] + b_pk[:N]
        cases.append(make_case(
            "root", f"swapped_halves_{bname}", "swapped_halves_of_key", "pruned",
            swapped, unhex(b["message"]), unhex(b["signature"]),
            base=f"valid/{bname}",
        ))
    return cases


def build_leaf_index_suite(valid_by_name, pinned_map):
    cases = []
    bmix = valid_by_name["leaf_89abcdef"]
    pk_mix, m_mix, sig_mix = unhex(bmix["public_key"]), unhex(bmix["message"]), unhex(bmix["signature"])
    e_mix = sig_leaf(sig_mix)
    for bit in range(32):
        mod_sig = xmss.be32(e_mix ^ (1 << bit)) + sig_mix[4:]
        cases.append(make_case(
            "leaf_index", f"bit_{bit:02d}_leaf_89abcdef", "changed_bit", "pruned",
            pk_mix, m_mix, mod_sig, base="valid/leaf_89abcdef",
        ))
    brev = valid_by_name["leaf_01020304"]
    sig_rev = unhex(brev["signature"])
    cases.append(make_case(
        "leaf_index", "reversed_leaf_01020304", "reversed_bytes", "pruned",
        unhex(brev["public_key"]), unhex(brev["message"]), xmss.be32(0x04030201) + sig_rev[4:],
        base="valid/leaf_01020304",
    ))
    # Isolated on-sum wrong-index root reject: passes codeword gate under claimed index e_claimed,
    # then fails ONLY in WOTS chain / Merkle climb (independent of digest codeword check).
    e_real = 0x89ABCDEF
    e_claimed = e_real ^ 1
    P_li = label_bytes("leaf_index:on_sum_wrong_index:P", N)
    starts_li = [label_bytes(f"leaf_index:on_sum_wrong_index:s:{i}", N) for i in range(V)]
    sibs_li = [label_bytes(f"leaf_index:on_sum_wrong_index:sib:{z}", N) for z in range(H)]
    m_li = label_bytes("leaf_index:on_sum_wrong_index:msg", MSG_LEN)
    chains_li, leaf_li = build_otk(P_li, e_real, starts_li)
    _, root_li = climb_with_nodes(P_li, leaf_li, e_real, sibs_li)
    r0_li = int.from_bytes(label_bytes("leaf_index:on_sum_wrong_index:r0", N), "big")
    R_li, d_li, c_li = search_randomizer(
        P_li, root_li, e_claimed, m_li, r0_li, T,
        pinned_counter=pinned_map.get("leaf_index/on_sum_wrong_index_bit0"),
    )
    sig_li = pack_sig(e_claimed, R_li, open_otk(chains_li, digest_digits(d_li)), b"".join(sibs_li))
    ok_li, fails_li, dsum_li, reached_li = evaluate_python(P_li + root_li, m_li, sig_li)
    check(not ok_li and fails_li == ["root"] and dsum_li == T and reached_li != root_li,
          f"on_sum_wrong_index_bit0 failed isolation: ok={ok_li}, fails={fails_li}, sum={dsum_li}")
    cases.append(make_case(
        "leaf_index", "on_sum_wrong_index_bit0", "on_sum_wrong_index", "built",
        P_li + root_li, m_li, sig_li,
        expected_digit_sum=T, expected_reached_root=reached_li, counter=c_li,
    ))
    return cases


def flip_byte(data, pos, mask):
    out = bytearray(data)
    out[pos] ^= mask
    return bytes(out)


def build_tampered_suite(valid_by_name, pinned_map):
    cases = []
    b = valid_by_name["leaf_89abcdef"]
    pk, m, sig = unhex(b["public_key"]), unhex(b["message"]), unhex(b["signature"])
    e = sig_leaf(sig)
    base_id = "valid/leaf_89abcdef"

    # Randomizer first/last byte (bytes 4..23 of sig)
    cases.append(make_case("tampered", "randomizer_first_byte", "randomizer_bit", "pruned",
                           pk, m, flip_byte(sig, OFF_R, 0x01), base=base_id))
    cases.append(make_case("tampered", "randomizer_last_byte", "randomizer_bit", "pruned",
                           pk, m, flip_byte(sig, OFF_R + N - 1, 0x80), base=base_id))
    # Parameter P first/last byte (bytes 0..19 of pk = P || root)
    cases.append(make_case("tampered", "parameter_first_byte", "parameter_bit", "pruned",
                           flip_byte(pk, 0, 0x01), m, sig, base=base_id))
    cases.append(make_case("tampered", "parameter_last_byte", "parameter_bit", "pruned",
                           flip_byte(pk, N - 1, 0x80), m, sig, base=base_id))
    # Message m0 (0, 31) and m1 (32, 39) boundaries
    for name, pos, mask in (
        ("m0_first_byte", 0, 0x01), ("m0_last_byte", 31, 0x80),
        ("m1_first_byte", 32, 0x01), ("m1_last_byte", MSG_LEN - 1, 0x80),
    ):
        cases.append(make_case("tampered", name, "message_bit", "pruned",
                               pk, flip_byte(m, pos, mask), sig, base=base_id))
    # Boundary chain values (all 4 lanes, pass boundaries, mid, end)
    for ci in (0, 1, 2, 3, 4, 39, 40, 75, 76, 78, 79):
        off = OFF_CHAINS + ci * N
        cases.append(make_case("tampered", f"chain_{ci:02d}_first_byte", "chain_value_bit", "pruned",
                               pk, m, flip_byte(sig, off, 0x01), base=base_id))
        cases.append(make_case("tampered", f"chain_{ci:02d}_last_byte", "chain_value_bit", "pruned",
                               pk, m, flip_byte(sig, off + N - 1, 0x80), base=base_id))
    # Boundary siblings
    for lvl in (1, 2, 16, 17, 31, 32):
        off = OFF_SIBS + (lvl - 1) * N
        cases.append(make_case("tampered", f"sibling_{lvl:02d}_first_byte", "sibling_bit", "pruned",
                               pk, m, flip_byte(sig, off, 0x01), base=base_id))
        cases.append(make_case("tampered", f"sibling_{lvl:02d}_last_byte", "sibling_bit", "pruned",
                               pk, m, flip_byte(sig, off + N - 1, 0x80), base=base_id))
    # Zero out last sibling on non-zero-sibling base
    cases.append(make_case("tampered", "last_sibling_zeros", "sibling_bit", "pruned",
                           pk, m, sig[:-N] + bytes(N), base=base_id))

    # other_codeword: 2nd sum-160 randomizer with 1st signature's chain values (fails root only!)
    P, root = pk[:N], pk[N:]
    r_int = int.from_bytes(sig[OFF_R:OFF_CHAINS], "big")
    R_alt, _, c_alt = search_randomizer(
        P, root, e, m, r_int, T, start_c=1,
        pinned_counter=pinned_map.get("tampered/other_codeword"),
    )
    cases.append(make_case(
        "tampered", "other_codeword", "other_codeword", "pruned",
        pk, m, sig[:4] + R_alt + sig[OFF_CHAINS:], base=base_id, expected_digit_sum=T, counter=c_alt,
    ))

    # other_key & other_message
    other_pk, _ = safe_keygen_range(label_bytes("tampered:other_key:seed", 32), e, e)
    cases.append(make_case("tampered", "other_key", "other_key", "pruned",
                           other_pk, m, sig, base=base_id))
    cases.append(make_case("tampered", "other_message", "other_message", "pruned",
                           pk, label_bytes("tampered:other_msg", MSG_LEN), sig, base=base_id))
    return cases


def swap_chunks(sig, idx_a, idx_b):
    """Swaps 20-byte chunks `idx_a` and `idx_b` after the 4-byte leaf index (0 = R, 1..80 = chains, 81..112 = siblings)."""
    out = bytearray(sig)
    a, b = OFF_R + idx_a * N, OFF_R + idx_b * N
    out[a:a + N], out[b:b + N] = out[b:b + N], out[a:a + N]
    return bytes(out)


def build_transplant_suite(valid_by_name, range_info, top_split_info, from_starts_ctx):
    cases = []

    # 1. walked_chain: next_step (d=0,1,2), end (d=0,1), step_before (d=1,2,3) across 2 leaves
    for e in (0x00000000, 0x89ABCDEF):
        pk, _, m, sig, chains, ds, _ = from_starts_ctx[e]
        base_id = f"valid/from_starts_{e:08x}"
        for d in (0, 1, 2):
            ci = next(i for i, v in enumerate(ds) if v == d)
            mod = bytearray(sig)
            mod[OFF_CHAINS + ci * N:OFF_CHAINS + (ci + 1) * N] = chains[ci][d + 1]
            cases.append(make_case(
                "transplant", f"next_step_digit_{d}_leaf_{e:08x}", "walked_chain", "built",
                pk, m, bytes(mod), base=base_id, expected_digit_sum=T,
            ))
        for d in (0, 1):
            ci = next(i for i, v in enumerate(ds) if v == d)
            mod = bytearray(sig)
            mod[OFF_CHAINS + ci * N:OFF_CHAINS + (ci + 1) * N] = chains[ci][W - 1]
            cases.append(make_case(
                "transplant", f"end_digit_{d}_leaf_{e:08x}", "walked_chain", "built",
                pk, m, bytes(mod), base=base_id, expected_digit_sum=T,
            ))
        for d in (1, 2, 3):
            ci = next(i for i, v in enumerate(ds) if v == d)
            mod = bytearray(sig)
            mod[OFF_CHAINS + ci * N:OFF_CHAINS + (ci + 1) * N] = chains[ci][d - 1]
            cases.append(make_case(
                "transplant", f"step_before_digit_{d}_leaf_{e:08x}", "walked_chain", "built",
                pk, m, bytes(mod), base=base_id, expected_digit_sum=T,
            ))

    # 2. swapped_chain_values & swapped_siblings on named leaf 0x89abcdef
    bmix = valid_by_name["leaf_89abcdef"]
    pk, m, sig = unhex(bmix["public_key"]), unhex(bmix["message"]), unhex(bmix["signature"])
    for a, b in ((0, 1), (3, 4), (39, 40), (0, 79)):
        cases.append(make_case(
            "transplant", f"swapped_chains_{a:02d}_{b:02d}", "swapped_chain_values", "pruned",
            pk, m, swap_chunks(sig, 1 + a, 1 + b), base="valid/leaf_89abcdef", expected_digit_sum=T,
        ))
    for a, b in ((1, 2), (16, 17), (31, 32)):
        cases.append(make_case(
            "transplant", f"swapped_siblings_{a:02d}_{b:02d}", "swapped_siblings", "pruned",
            pk, m, swap_chunks(sig, 1 + V + (a - 1), 1 + V + (b - 1)),
            base="valid/leaf_89abcdef", expected_digit_sum=T,
        ))

    # 3. two_signatures under one key: adjacent (range_00 -> range_01) and disjoint (top_split_0 -> top_split_1)
    pairs = [
        ("range_00", range_info[0][:4], "range_01", range_info[1][:4]),
        ("top_split_0", top_split_info[0], "top_split_1", top_split_info[1]),
    ]
    for src_name, (_, e_src, _, sig_src), dst_name, (pk_dst, _e_dst, m_dst, sig_dst) in pairs:
        base_id = f"valid/{dst_name}"
        cases.append(make_case(
            "transplant", f"path_of_{src_name}_in_{dst_name}", "two_signatures", "range",
            pk_dst, m_dst, sig_dst[:OFF_SIBS] + sig_src[OFF_SIBS:], base=base_id,
            expected_digit_sum=T,
        ))
        cases.append(make_case(
            "transplant", f"chains_of_{src_name}_in_{dst_name}", "two_signatures", "range",
            pk_dst, m_dst, sig_dst[:OFF_CHAINS] + sig_src[OFF_CHAINS:OFF_SIBS] + sig_dst[OFF_SIBS:], base=base_id,
            expected_digit_sum=T,
        ))
        cases.append(make_case(
            "transplant", f"randomizer_of_{src_name}_in_{dst_name}", "two_signatures", "range",
            pk_dst, m_dst, sig_dst[:4] + sig_src[OFF_R:OFF_CHAINS] + sig_dst[OFF_CHAINS:], base=base_id,
        ))
        cases.append(make_case(
            "transplant", f"index_of_{src_name}_in_{dst_name}", "two_signatures", "range",
            pk_dst, m_dst, xmss.be32(e_src) + sig_dst[4:], base=base_id,
        ))
    return cases


def build_length_suite(valid_by_name):
    cases = []
    blsz = valid_by_name["last_sibling_zeros"]
    pk_z, m_z, sig_z = unhex(blsz["public_key"]), unhex(blsz["message"]), unhex(blsz["signature"])
    cases.append(make_case("length", "without_last_byte", "shorter", "built",
                           pk_z, m_z, sig_z[:-1], base="valid/last_sibling_zeros"))
    cases.append(make_case("length", "without_last_sibling", "shorter", "built",
                           pk_z, m_z, sig_z[:-N], base="valid/last_sibling_zeros"))
    cases.append(make_case("length", "empty_signature", "shorter", "built",
                           pk_z, m_z, b"", base="valid/last_sibling_zeros"))

    b0 = valid_by_name["leaf_00000000"]
    pk0, m0, sig0 = unhex(b0["public_key"]), unhex(b0["message"]), unhex(b0["signature"])
    for name, extra in (
        ("more_1_zero", b"\x00"),
        ("more_20_ones", b"\xff" * 20),
        ("more_32_zeros", b"\x00" * 32),
        ("more_256_zeros", b"\x00" * 256),
        ("signature_twice", sig0),
    ):
        cases.append(make_case("length", name, "longer", "pruned",
                               pk0, m0, sig0 + extra, base="valid/leaf_00000000"))

    # Wrong key / message widths (all representable in verify(bytes,bytes,bytes) ABI too!)
    for name, mod_pk, mod_m in (
        ("pk_00_bytes", b"", m0),
        ("pk_36_bytes", pk0[:36], m0),
        ("pk_39_bytes", pk0[:39], m0),
        ("pk_41_bytes", pk0 + b"\x00", m0),
        ("msg_00_bytes", pk0, b""),
        ("msg_32_bytes", pk0, m0[:32]),
        ("msg_39_bytes", pk0, m0[:39]),
        ("msg_41_bytes", pk0, m0 + b"\x00"),
    ):
        cases.append(make_case("length", name, "key_or_message", "pruned",
                               mod_pk, mod_m, sig0, base="valid/leaf_00000000"))
    return cases


def build_degenerate_suite():
    return [
        make_case("degenerate", "all_zeros", "same_byte", "built",
                  bytes(2 * N), bytes(MSG_LEN), bytes(SIG)),
        make_case("degenerate", "all_ones", "same_byte", "built",
                  b"\xff" * (2 * N), b"\xff" * MSG_LEN, b"\xff" * SIG),
    ]


# ---------------------------------------------------------------- Diagnostic 114-KECCAK Trace

def build_keccak_trace(case_obj):
    """Builds the exact ordered list of 114 KECCAK256 preimages & digests for an accepted vector."""
    pk = unhex(case_obj["public_key"])
    m = unhex(case_obj["message"])
    sig = unhex(case_obj["signature"])
    P, root = pk[:N], pk[N:]
    e = sig_leaf(sig)
    R = sig[OFF_R:OFF_CHAINS]
    values = xmss.chunks(sig[OFF_CHAINS:OFF_SIBS], N)
    siblings = xmss.chunks(sig[OFF_SIBS:], N)

    calls = []

    def record(kind, preimage, meta=None):
        full = fast_keccak256(preimage)
        entry = {
            "index": len(calls),
            "kind": kind,
            "input_len": len(preimage),
            "input": h_hex(preimage),
            "digest_32": h_hex(full),
            "digest_20": h_hex(full[:N]),
        }
        if meta:
            entry["meta"] = meta
        calls.append(entry)
        return full

    # 1. Message digest (124 B)
    d_full = record("digest", R + P + root + xmss.FRAME + m + xmss.be32(e), {"leaf_index": e})
    digits = digest_digits(d_full)
    check(sum(digits) == T, "trace vector is not a codeword")

    # 2. 80 chain steps (62 B each), in exact chain order 0..79, pos digits[i]..2
    ends = []
    for i in range(V):
        val = values[i]
        for pos in range(digits[i], W - 1):
            pre = P + xmss.adrs(xmss.CHAIN, e, i, pos) + val
            val = record("chain_step", pre, {"chain": i, "pos": pos})[:N]
        ends.append(val)

    # 3. WOTS leaf (1642 B)
    leaf_full = record("wots_leaf", P + xmss.adrs(xmss.WOTS_PK, e) + b"".join(ends), {"leaf_index": e})
    node = leaf_full[:N]

    # 4. 32 Merkle path nodes (82 B each)
    for z in range(1, H + 1):
        sib = siblings[z - 1]
        is_right = ((e >> (z - 1)) & 1) == 1
        pair = (sib + node) if is_right else (node + sib)
        pre = P + xmss.adrs(xmss.TREE, 0, z, e >> z) + pair
        node_full = record("tree_node", pre, {"level": z, "parent": e >> z, "is_right": is_right})
        node = node_full[:N]

    check(node == root and len(calls) == scheme.VERIFY_CALLS,
          f"trace verification failed: calls={len(calls)}")
    return {
        "schema_version": SCHEMA_VERSION,
        "id": case_obj["id"],
        "leaf_index": e,
        "public_key": case_obj["public_key"],
        "message": case_obj["message"],
        "signature": case_obj["signature"],
        "final_hash_32": calls[-1]["digest_32"],
        "final_low_96_nonzero": any(b != 0 for b in unhex(calls[-1]["digest_32"])[N:]),
        "keccak_calls": calls,
    }


# ---------------------------------------------------------------- Invariants, Serialization, SHA256SUMS

def _reconstruct_nodes(pk, m, sig):
    """Reconstructs `(digits, nodes[0..H], siblings)` for a well-shaped signature."""
    P, root = pk[:N], pk[N:]
    e = sig_leaf(sig)
    R = sig[OFF_R:OFF_CHAINS]
    d = fast_keccak256(R + P + root + xmss.FRAME + m + xmss.be32(e))
    ds = digest_digits(d)
    ends = [xmss.chain(P, e, i, sig[OFF_CHAINS + i * N:OFF_CHAINS + (i + 1) * N], ds[i], W - 1) for i in range(V)]
    leaf = xmss.th(P, xmss.adrs(xmss.WOTS_PK, e), b"".join(ends))
    sibs = xmss.chunks(sig[OFF_SIBS:], N)
    nodes, _ = climb_with_nodes(P, leaf, e, sibs)
    return ds, nodes, sibs


def _verify_witness_predicate(rec, by_id, pk, m, sig, ok, fails, d_sum, reached):
    """Independently verifies each witness's advertised structural property from its name/family."""
    cid = rec["id"]
    suite = rec["suite"]
    fam = rec["family"]
    name = cid.split("/", 1)[1]

    if suite == "codeword":
        check(not ok and fails == ["codeword"], f"{cid}: codeword case must fail codeword only")
        check("expected_digit_sum" in rec and "expected_reached_root" in rec, f"{cid}: missing codeword metadata")
        check(reached == pk[N:], f"{cid}: codeword witness did not reach pk.root")
        m_sum = re.match(r"^sum_(\d+)_", name)
        check(m_sum is not None and d_sum == int(m_sum.group(1)), f"{cid}: digit sum {d_sum} != name")
        return

    if suite == "valid" and fam == "unusual_bytes":
        ds, nodes, sibs = _reconstruct_nodes(pk, m, sig)
        e = sig_leaf(sig)
        if name == "randomizer_zeros":
            check(sig[OFF_R:OFF_CHAINS] == bytes(N), f"{cid}: randomizer not zero")
        elif name == "randomizer_ones":
            check(sig[OFF_R:OFF_CHAINS] == b"\xff" * N, f"{cid}: randomizer not 0xff")
        elif name == "message_zeros":
            check(m == bytes(MSG_LEN), f"{cid}: message not zero")
        elif name == "message_ones":
            check(m == b"\xff" * MSG_LEN, f"{cid}: message not 0xff")
        elif name == "parameter_zeros":
            check(pk[:N] == bytes(N), f"{cid}: parameter not zero")
        elif name == "parameter_ones":
            check(pk[:N] == b"\xff" * N, f"{cid}: parameter not 0xff")
        elif name == "chain_values_zeros":
            check(ds[0] == 0 and ds[V - 1] == 0, f"{cid}: endpoints not digit 0")
            for i, d_i in enumerate(ds):
                if d_i == 0:
                    check(sig[OFF_CHAINS + i * N:OFF_CHAINS + (i + 1) * N] == bytes(N), f"{cid}: digit-0 chain {i} not zero")
        elif name == "siblings_zeros":
            check(sig[OFF_SIBS:] == bytes(H * N), f"{cid}: siblings not zero")
        elif name == "last_sibling_zeros":
            check(sig[-N:] == bytes(N), f"{cid}: last sibling not zero")
        elif name == "siblings_equal_to_nodes":
            check(all(sibs[z] == nodes[z] for z in range(H)), f"{cid}: sibling != node at some level")
        elif name == "all_ones":
            check(e == 0xFFFFFFFF and pk[:N] == b"\xff" * N and sig[OFF_R:OFF_CHAINS] == b"\xff" * N
                  and m[:32] == b"\xff" * 32 and sig[OFF_SIBS:] == b"\xff" * (H * N)
                  and ds[0] == 0 and ds[V - 1] == 0
                  and sig[OFF_CHAINS:OFF_CHAINS + N] == b"\xff" * N
                  and sig[OFF_CHAINS + (V - 1) * N:OFF_CHAINS + V * N] == b"\xff" * N,
                  f"{cid}: all_ones predicate failed")
        elif name == "root_first_byte_zero":
            check(pk[N] == 0, f"{cid}: root[0] != 0")
        elif name == "root_last_byte_zero":
            check(pk[2 * N - 1] == 0, f"{cid}: root[19] != 0")
        else:
            check(False, f"{cid}: unhandled unusual_bytes witness")
        return

    if cid == "valid/second_randomizer":
        base = by_id.get("valid/range_15")
        check(base is not None, f"{cid}: missing base valid/range_15")
        base_sig = unhex(base["signature"])
        check(rec["public_key"] == base["public_key"] and sig[:4] == base_sig[:4] and rec["message"] == base["message"],
              f"{cid}: must share (pk, e, m) with valid/range_15")
        check(sig[OFF_R:OFF_CHAINS] != base_sig[OFF_R:OFF_CHAINS], f"{cid}: randomizer identical to base")
        return

    if suite == "root":
        P, root = pk[:N], pk[N:]
        if fam == "changed_bit":
            check(not ok and fails == ["root"] and d_sum == T, f"{cid}: changed_bit must be root-only")
            check("expected_root_xor" in rec and "expected_reached_root" in rec, f"{cid}: missing root metadata")
            got_xor = bytes(a ^ b for a, b in zip(root, reached))
            m_byte = re.match(r"^changed_byte_(\d+)_bit_(\d+)_", name)
            if m_byte:
                want = bytearray(N)
                want[int(m_byte.group(1))] = 1 << int(m_byte.group(2))
            elif name.startswith("changed_msb_"):
                want = bytearray(N)
                want[0] = 0x80
            elif name.startswith("changed_lsb_"):
                want = bytearray(N)
                want[N - 1] = 0x01
            else:
                check(False, f"{cid}: unrecognized changed_bit name")
            check(got_xor == bytes(want), f"{cid}: XOR mask {got_xor.hex()} != {bytes(want).hex()}")
        elif fam == "folded_slices":
            check(not ok and fails == ["root"] and d_sum == T, f"{cid}: folded_slices must be root-only")
            check("expected_root_xor" in rec and "expected_reached_root" in rec, f"{cid}: missing folded metadata")
            check(name in FOLD_MASKS, f"{cid}: unknown folded_slices name")
            got_xor = bytes(a ^ b for a, b in zip(root, reached))
            check(got_xor == FOLD_MASKS[name], f"{cid}: folded mask mismatch")
        elif fam in ("zero_root", "zero_key"):
            check(not ok and fails == ["root"] and d_sum == T and root == bytes(N), f"{cid}: zero_root/key failed")
            if fam == "zero_key":
                check(P == bytes(N), f"{cid}: zero_key P != 0")
        elif fam == "value_on_the_way":
            check(not ok and fails == ["root"] and d_sum == T, f"{cid}: value_on_the_way must be root-only")
            _, nodes, sibs = _reconstruct_nodes(pk, m, sig)
            if name.startswith("leaf_hash_"):
                want_node = nodes[0]
            elif name.startswith("last_sibling_"):
                want_node = sibs[H - 1]
            else:
                m_node = re.match(r"^node_(\d+)_", name)
                check(m_node is not None, f"{cid}: unrecognized value_on_the_way name")
                want_node = nodes[int(m_node.group(1))]
            check(root == want_node and reached != root, f"{cid}: pk.root != advertised intermediate node")
        elif fam == "swapped_children":
            check(not ok and fails == ["root"] and d_sum == T, f"{cid}: swapped_children must be root-only")
            m_lvl = re.match(r"^swapped_children_lvl_(\d+)_", name)
            check(m_lvl is not None, f"{cid}: unrecognized swapped_children name")
            swap_lvl = int(m_lvl.group(1))
            e = sig_leaf(sig)
            _, nodes, sibs = _reconstruct_nodes(pk, m, sig)
            cur = nodes[0]
            for z, sib in enumerate(sibs, 1):
                bit = (e >> (z - 1)) & 1
                if z == swap_lvl:
                    bit ^= 1
                pair = cur + sib if bit == 0 else sib + cur
                cur = xmss.node(P, z, e >> z, pair)
            check(root == cur and reached != root, f"{cid}: pk.root != swapped level-{swap_lvl} root")
        elif fam == "swapped_halves_of_key":
            base_id = rec.get("base")
            check(base_id in by_id, f"{cid}: missing base {base_id}")
            bpk = unhex(by_id[base_id]["public_key"])
            check(pk == bpk[N:] + bpk[:N], f"{cid}: pk halves not swapped from {base_id}")
        return

    if cid == "leaf_index/on_sum_wrong_index_bit0":
        check(not ok and fails == ["root"] and d_sum == T and reached != pk[N:],
              f"{cid}: must fail root-only with on-sum codeword")


def _list_vector_tree_files():
    """Lists all files relative to `vectors/` under `verify/` and `trace/`."""
    found = set()
    for sub in ("verify", "trace"):
        d = os.path.join(VECTORS_DIR, sub)
        if not os.path.isdir(d):
            continue
        for root_dir, _dirs, filenames in os.walk(d):
            for fn in filenames:
                rel = os.path.relpath(os.path.join(root_dir, fn), VECTORS_DIR).replace(os.sep, "/")
                found.add(rel)
    return found


def verify_corpus_invariants(suites_dict):
    """Checks all cross-suite invariants: uniqueness, schema, witness predicates, OTS non-reuse, arm/lane/bit coverage."""
    seen_ids = set()
    by_id = {}
    valid_arm = [[False] * W for _ in range(V)]
    lane_arm = [[False] * W for _ in range(4)]
    leaf_bit_zero = [False] * 32
    leaf_bit_one = [False] * 32
    ots_openings = {}
    has_nonzero_final_tail = False

    for suite in SUITES_ORDER:
        cases = suites_dict[suite]
        check(len(cases) > 0, f"suite {suite} is empty")
        for rec in cases:
            cid = rec.get("id")
            check(isinstance(cid, str) and bool(cid), f"missing/empty id in suite {suite}")
            check(cid not in seen_ids, f"duplicate case id: {cid}")
            seen_ids.add(cid)
            by_id[cid] = rec

    for suite in SUITES_ORDER:
        for rec in suites_dict[suite]:
            cid = rec["id"]
            check(rec.get("schema_version") == SCHEMA_VERSION and rec.get("suite") == suite, f"bad header: {cid}")
            check(isinstance(rec.get("family"), str) and bool(rec["family"]), f"missing family: {cid}")
            check(rec.get("key_kind") in VALID_KEY_KINDS, f"bad key_kind: {cid}")
            pk = unhex(rec["public_key"])
            m = unhex(rec["message"])
            sig = unhex(rec["signature"])
            ok, fails, d_sum, reached = evaluate_python(pk, m, sig)
            check(ok == rec["expected"] and fails == rec["fails"], f"{cid}: verify mismatch")
            if "expected_digit_sum" in rec:
                check(type(rec["expected_digit_sum"]) is int and d_sum == rec["expected_digit_sum"],
                      f"{cid}: expected_digit_sum mismatch")
            if "expected_reached_root" in rec:
                check(reached == unhex(rec["expected_reached_root"]), f"{cid}: expected_reached_root mismatch")
            if "expected_root_xor" in rec:
                got_xor = bytes(a ^ b for a, b in zip(pk[N:], reached))
                check(got_xor == unhex(rec["expected_root_xor"]), f"{cid}: expected_root_xor mismatch")

            _verify_witness_predicate(rec, by_id, pk, m, sig, ok, fails, d_sum, reached)

            if ok:
                e = sig_leaf(sig)
                if cid != "valid/second_randomizer":
                    key_leaf = (rec["public_key"], e)
                    prev = ots_openings.get(key_leaf)
                    check(prev is None, f"accidental OTS reuse at {key_leaf}: {cid} vs {prev}")
                    ots_openings[key_leaf] = cid

                P, root = pk[:N], pk[N:]
                R = sig[OFF_R:OFF_CHAINS]
                d = fast_keccak256(R + P + root + xmss.FRAME + m + xmss.be32(e))
                ds = digest_digits(d)
                for i, dig in enumerate(ds):
                    valid_arm[i][dig] = True
                    lane_arm[i % 4][dig] = True
                for b in range(32):
                    if (e >> b) & 1:
                        leaf_bit_one[b] = True
                    else:
                        leaf_bit_zero[b] = True
                if not has_nonzero_final_tail:
                    ends = [xmss.chain(P, e, i, sig[OFF_CHAINS + i * N:OFF_CHAINS + (i + 1) * N], ds[i], W - 1) for i in range(V)]
                    node = xmss.th(P, xmss.adrs(xmss.WOTS_PK, e), b"".join(ends))
                    sibs = xmss.chunks(sig[OFF_SIBS:], N)
                    for z in range(1, H):
                        pair = (sibs[z - 1] + node) if ((e >> (z - 1)) & 1) else (node + sibs[z - 1])
                        node = xmss.node(P, z, e >> z, pair)
                    pair = (sibs[H - 1] + node) if ((e >> (H - 1)) & 1) else (node + sibs[H - 1])
                    final32 = fast_keccak256(P + xmss.adrs(xmss.TREE, 0, H, 0) + pair)
                    if any(byte != 0 for byte in final32[N:]):
                        has_nonzero_final_tail = True

    missing_arms = [(i, d) for i in range(V) for d in range(W) if not valid_arm[i][d]]
    check(not missing_arms, f"valid cases missing (chain, digit) arms: {missing_arms[:10]}")
    check(all(all(row) for row in lane_arm), "missing emitted 4x4 lane/digit arm")
    check(all(leaf_bit_zero) and all(leaf_bit_one), "missing leaf index bit polarity")
    check(has_nonzero_final_tail, "no valid case had nonzero low 96 bits in final root hash")
    return len(seen_ids)


def load_pinned_counters():
    """Reads `counter` values from existing committed `vectors/verify/*.jsonl` if present."""
    pinned = {}
    if not os.path.isdir(VERIFY_DIR):
        return pinned
    for name in sorted(os.listdir(VERIFY_DIR)):
        if not name.endswith(".jsonl"):
            continue
        with open(os.path.join(VERIFY_DIR, name)) as f:
            for raw in f:
                raw = raw.strip()
                if not raw:
                    continue
                obj = replay_encode.strict_json_loads(raw)
                if "counter" in obj:
                    pinned[obj["id"]] = obj["counter"]
    return pinned


def generate_all(from_scratch=False):
    enable_fast_hashes()
    pinned_map = {} if from_scratch else load_pinned_counters()

    lean_spec = build_lean_spec_suite()
    with multiprocessing.Pool() as pool:
        valid, range_info, top_split_info, from_starts_ctx = build_valid_suite(pool, pinned_map)
        valid_by_name = {c["id"].split("/", 1)[1]: c for c in valid}
        codeword = build_codeword_suite(pool, pinned_map)
        root = build_root_suite(pool, pinned_map, valid_by_name)

    leaf_index = build_leaf_index_suite(valid_by_name, pinned_map)
    tampered = build_tampered_suite(valid_by_name, pinned_map)
    transplant = build_transplant_suite(valid_by_name, range_info, top_split_info, from_starts_ctx)
    length = build_length_suite(valid_by_name)
    degenerate = build_degenerate_suite()

    suites = {
        "lean_spec": lean_spec,
        "valid": valid,
        "codeword": codeword,
        "root": root,
        "leaf_index": leaf_index,
        "tampered": tampered,
        "transplant": transplant,
        "length": length,
        "degenerate": degenerate,
    }
    total = verify_corpus_invariants(suites)

    # Trace for mixed index 0x01020304 + opposite-parity 0x01020305
    trace_doc = {
        "schema_version": SCHEMA_VERSION,
        "traces": [
            build_keccak_trace(valid_by_name["leaf_01020304"]),
            build_keccak_trace(valid_by_name["leaf_01020305"]),
        ],
    }
    check(any(t["final_low_96_nonzero"] for t in trace_doc["traces"]), "trace final low 96 bits all zero")

    # Serialize files
    files = {}
    for s in SUITES_ORDER:
        lines = [json.dumps(rec, separators=(",", ":")) for rec in suites[s]]
        files[f"verify/{s}.jsonl"] = ("\n".join(lines) + "\n").encode("utf-8")
    files["trace/mixed_index.json"] = (json.dumps(trace_doc, indent=1) + "\n").encode("utf-8")

    # Build corpus.bin (100% of cases are EVM-representable under verify(bytes,bytes,bytes))
    evm_recs = [replay_encode.case_to_evm_record(obj) for s in SUITES_ORDER for obj in suites[s]]
    files["verify/corpus.bin"] = replay_encode.pack_batch(evm_recs)

    # Build SHA256SUMS over all generated data files
    sum_lines = []
    for rel in sorted(files):
        digest = hashlib.sha256(files[rel]).hexdigest()
        sum_lines.append(f"{digest}  {rel}")
    files["SHA256SUMS"] = ("\n".join(sum_lines) + "\n").encode("utf-8")

    return files, total, len(evm_recs), suites


def verify_committed():
    """Fast PR check: checks exact directory inventory, SHA256SUMS, corpus.bin parity, outcomes, fails, and invariants."""
    enable_fast_hashes()
    check(os.path.isfile(SUMS_PATH), f"missing {SUMS_PATH}")
    with open(SUMS_PATH) as f:
        lines = [ln.strip() for ln in f if ln.strip()]

    canonical_files = {f"verify/{s}.jsonl" for s in SUITES_ORDER} | {"verify/corpus.bin", "trace/mixed_index.json"}
    disk_files = _list_vector_tree_files()
    check(
        disk_files == canonical_files,
        f"vectors/ inventory mismatch: extra={sorted(disk_files - canonical_files)}, "
        f"missing={sorted(canonical_files - disk_files)}",
    )

    sums_files = set()
    for ln in lines:
        check("  " in ln, f"malformed SHA256SUMS line: {ln!r}")
        want_hash, rel = ln.split("  ", 1)
        check(rel not in sums_files, f"duplicate SHA256SUMS entry: {rel}")
        full = os.path.join(VECTORS_DIR, rel)
        check(os.path.isfile(full), f"missing vector file: {rel}")
        got_hash = hashlib.sha256(open(full, "rb").read()).hexdigest()
        check(got_hash == want_hash, f"SHA256SUMS mismatch for {rel}: {got_hash} != {want_hash}")
        sums_files.add(rel)
    check(
        sums_files == canonical_files,
        f"SHA256SUMS inventory mismatch: extra={sorted(sums_files - canonical_files)}, "
        f"missing={sorted(canonical_files - sums_files)}",
    )

    suites = {}
    for s in SUITES_ORDER:
        rel = f"verify/{s}.jsonl"
        suites[s] = replay_encode.load_jsonl_cases([os.path.join(VECTORS_DIR, rel)])
    total = verify_corpus_invariants(suites)

    # Check corpus.bin matches JSONL byte-for-byte
    evm_recs = [replay_encode.case_to_evm_record(obj) for s in SUITES_ORDER for obj in suites[s]]
    want_bin = replay_encode.pack_batch(evm_recs)
    got_bin = open(CORPUS_BIN, "rb").read()
    check(got_bin == want_bin, "vectors/verify/corpus.bin is out of sync with JSONL")

    # Check trace file has exact intended pair of opposite-parity trace IDs
    trace_doc = replay_encode.strict_json_loads(open(os.path.join(TRACE_DIR, "mixed_index.json")).read())
    valid_by_id = {c["id"]: c for c in suites["valid"]}
    got_trace_ids = [tr["id"] for tr in trace_doc["traces"]]
    check(got_trace_ids == ["valid/leaf_01020304", "valid/leaf_01020305"],
          f"unexpected trace IDs in mixed_index.json: {got_trace_ids}")
    for tr in trace_doc["traces"]:
        rebuilt = build_keccak_trace(valid_by_id[tr["id"]])
        check(rebuilt == tr, f"trace mismatch for {tr['id']}")

    print(f"ok: verified {total} cases (all {len(evm_recs)} EVM-representable), trace, corpus.bin, and SHA256SUMS")


def check_pure_python_sponges():
    """Runs pure-Python Keccak-256 and SHAKE256 known-answer checks in a fresh subprocess (no pycryptodome)."""
    code = (
        "import sys; sys.path.insert(0, 'evm'); import xmss\n"
        "def chk(c, m):\n"
        "    if not c: raise RuntimeError(m)\n"
        "chk(xmss.keccak256(b'').hex() == 'c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470', 'keccak empty')\n"
        "chk(xmss.keccak256(b'abc').hex() == '4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45', 'keccak abc')\n"
        "chk(xmss.keccak256(bytes(range(136))).hex() == '7ce759f1ab7f9ce437719970c26b0a66ff11fe3e38e17df89cf5d29c7d7f807e', 'keccak 136')\n"
        "chk(xmss.shake256(b'', 4).hex() == '46b9dd2b', 'shake empty 4')\n"
        "chk(xmss.shake256(bytes(range(74)), 52).hex() == "
        "'611b9e9cd1ba6dfca3119bab36a2eb5cdb1f41b3088e432d783b72bec02da47c8951f9dbe7c93d5b2180e74bb7d1366fd5767e0c', 'shake 74->52')\n"
        "chk(xmss.shake256(bytes(range(74)), 1600)[-20:].hex() == '5aa5b1babc8e479a092083fbe6149f8e86cec66c', 'shake 74->1600')\n"
        "print('ok: pure-Python xmss.py Keccak-256 and SHAKE256 known answers verified')\n"
    )
    cmd = [sys.executable] + (["-O"] if sys.flags.optimize else []) + ["-c", code]
    run = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    if run.returncode != 0:
        raise RuntimeError(f"pure-Python sponge check failed:\n{run.stdout}{run.stderr}")
    print(run.stdout.strip())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--verify", action="store_true", help="Fast verification of committed vectors and SHA256SUMS")
    p.add_argument("--regenerate-check", action="store_true", help="Regenerate and diff byte-for-byte against committed files")
    p.add_argument("--from-scratch", action="store_true", help="Ignore pinned counters and search from scratch")
    p.add_argument("--check-pure-python", action="store_true", help="Check pure-Python Keccak-256 and SHAKE256 in a fresh process")
    args = p.parse_args()

    if args.check_pure_python:
        check_pure_python_sponges()
        return
    if args.verify:
        verify_committed()
        return

    files, total, n_evm, suites = generate_all(from_scratch=args.from_scratch)
    if args.regenerate_check:
        expected_tree = {rel for rel in files if rel != "SHA256SUMS"}
        disk_tree = _list_vector_tree_files()
        check(
            disk_tree == expected_tree,
            f"vectors/ inventory mismatch: extra={sorted(disk_tree - expected_tree)}, "
            f"missing={sorted(expected_tree - disk_tree)}",
        )
        diffs = []
        for rel, want in sorted(files.items()):
            full = os.path.join(VECTORS_DIR, rel)
            got = open(full, "rb").read() if os.path.exists(full) else None
            if got != want:
                diffs.append(rel)
        if diffs:
            raise RuntimeError("stale vector files: " + ", ".join(diffs))
        print(f"ok: regenerated {total} cases (all {n_evm} EVM-representable) match committed vectors byte-for-byte")
        return

    for rel, content in sorted(files.items()):
        full = os.path.join(VECTORS_DIR, rel)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        with open(full, "wb") as f:
            f.write(content)
    counts = ", ".join(f"{s}={len(suites[s])}" for s in SUITES_ORDER)
    print(f"wrote {total} cases (all {n_evm} EVM-representable) [{counts}]")


if __name__ == "__main__":
    main()
