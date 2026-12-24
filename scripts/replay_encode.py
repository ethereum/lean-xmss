#!/usr/bin/env python3
"""Shared length-framed binary replay encoder (`LXRV` v2) and runtime-hash helper.

Binary format (`LXRV` v2, big-endian):
  Header (12 bytes): "LXRV" (4) | version=2 (uint32) | count (uint32)
  Record (repeated `count` times):
    id_len (uint16) | id (UTF-8) | outcome (uint8) | path_class (uint8) |
    callvalue (uint64) | cd_len (uint32) | calldata
"""

import json
import os
import re
import struct
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path[:0] = [HERE, os.path.join(ROOT, "evm")]
import scheme  # noqa: E402
import xmss  # noqa: E402

_PURE_KECCAK256 = xmss.keccak256
try:
    from Crypto.Hash import keccak as _crypto_keccak

    def keccak256(data):
        return _crypto_keccak.new(digest_bits=256, data=data).digest()
except ImportError:
    keccak256 = _PURE_KECCAK256

MAGIC = b"LXRV"
VERSION = 2

SUITES_ORDER = [
    "lean_spec",
    "valid",
    "codeword",
    "root",
    "leaf_index",
    "tampered",
    "transplant",
    "length",
    "degenerate",
]

_LOWER_HEX_RE = re.compile(r"^0x(?:[0-9a-f]{2})*$")

OUTCOME_TRUE = 1
OUTCOME_FALSE = 2
OUTCOME_REVERT_EMPTY = 3

PATH_ANY = 0
PATH_EARLY_EXIT = 1
PATH_FULL_PATH = 2

N = scheme.N
ABI_SIGNATURE = "verify(bytes,bytes,bytes)"
SELECTOR = keccak256(ABI_SIGNATURE.encode())[:4]


def _check(cond, msg="replay_encode invariant failed"):
    if not cond:
        raise RuntimeError(msg)


_check(SELECTOR == bytes.fromhex("de8f50a1"), f"unexpected verify selector: {SELECTOR.hex()}")


def load_verified_runtime():
    """Loads `evm/bytecode/leanxmss.hex` and verifies its Keccak-256 against `evm/src/LeanXmss.sol`."""
    runtime_hex = open(os.path.join(ROOT, "evm", "bytecode", "leanxmss.hex")).read().strip()
    runtime = bytes.fromhex(runtime_hex)
    lib_src = open(os.path.join(ROOT, "evm", "src", "LeanXmss.sol")).read()
    m = re.search(r"RUNTIME_CODEHASH\s*=\s*(0x[0-9a-fA-F]{64})\s*;", lib_src)
    _check(m is not None, "RUNTIME_CODEHASH not found in evm/src/LeanXmss.sol")
    codehash = "0x" + keccak256(runtime).hex()
    _check(
        codehash == m.group(1).lower(),
        f"evm/bytecode/leanxmss.hex codehash {codehash} != LeanXmss.sol {m.group(1)}",
    )
    return runtime, runtime_hex, codehash


def _reject_duplicate_keys(pairs):
    obj = {}
    for k, v in pairs:
        _check(k not in obj, f"duplicate JSON key: {k!r}")
        obj[k] = v
    return obj


def strict_json_loads(raw):
    return json.loads(raw, object_pairs_hook=_reject_duplicate_keys)


def unhex(s):
    _check(isinstance(s, str) and bool(_LOWER_HEX_RE.match(s)), f"invalid lowercase hex: {s!r}")
    return bytes.fromhex(s[2:])


def _pad32(data):
    rem = len(data) % 32
    return data if rem == 0 else data + bytes(32 - rem)


def encode_calldata(pk, m, sig):
    """Encodes canonical Solidity ABI calldata for `verify(bytes pk, bytes message, bytes sig)`."""
    pk_block = len(pk).to_bytes(32, "big") + _pad32(pk)
    msg_block = len(m).to_bytes(32, "big") + _pad32(m)
    sig_block = len(sig).to_bytes(32, "big") + _pad32(sig)
    pk_off = 0x60
    msg_off = pk_off + len(pk_block)
    sig_off = msg_off + len(msg_block)
    head = (
        SELECTOR
        + pk_off.to_bytes(32, "big")
        + msg_off.to_bytes(32, "big")
        + sig_off.to_bytes(32, "big")
    )
    return head + pk_block + msg_block + sig_block


def pack_record(case_id, outcome, path_class, callvalue, calldata):
    id_bytes = case_id.encode("utf-8")
    _check(0 < len(id_bytes) <= 0xFFFF, f"bad case_id length: {case_id!r}")
    _check(outcome in (OUTCOME_TRUE, OUTCOME_FALSE, OUTCOME_REVERT_EMPTY), f"bad outcome: {outcome}")
    _check(path_class in (PATH_ANY, PATH_EARLY_EXIT, PATH_FULL_PATH), f"bad path_class: {path_class}")
    _check(0 <= callvalue <= 0xFFFFFFFFFFFFFFFF, f"bad callvalue: {callvalue}")
    return (
        struct.pack(">H", len(id_bytes))
        + id_bytes
        + struct.pack(">BBQI", outcome, path_class, callvalue, len(calldata))
        + calldata
    )


def pack_batch(records):
    """Packs an iterable of `(case_id, outcome, path_class, callvalue, calldata)` tuples."""
    recs = list(records)
    _check(len(recs) > 0, "cannot pack an empty replay batch")
    seen = set()
    body = bytearray()
    for cid, outcome, path_class, callvalue, calldata in recs:
        _check(cid not in seen, f"duplicate case id in replay batch: {cid}")
        seen.add(cid)
        body.extend(pack_record(cid, outcome, path_class, callvalue, calldata))
    return MAGIC + struct.pack(">II", VERSION, len(recs)) + bytes(body)


def case_to_evm_record(obj):
    """Converts a canonical JSONL case dict into an EVM replay record."""
    cid = obj["id"]
    pk = unhex(obj["public_key"])
    m = unhex(obj["message"])
    sig = unhex(obj["signature"])
    expected = obj["expected"]
    fails = obj["fails"]

    _check(type(expected) is bool, f"{cid}: expected must be bool")
    _check(isinstance(fails, list) and all(isinstance(x, str) for x in fails), f"{cid}: malformed fails")

    cd = encode_calldata(pk, m, sig)
    if len(pk) != 2 * N or len(m) != scheme.MESSAGE or len(sig) != scheme.SIZE:
        _check(expected is False and fails == ["size"], f"{cid}: inconsistent size case: {expected}, {fails}")
        # The specification rejects a wrong length; the verifier reverts on it.
        return (cid, OUTCOME_REVERT_EMPTY, PATH_ANY, 0, cd)

    _check(expected == (len(fails) == 0), f"{cid}: expected != (fails == [])")
    if expected:
        return (cid, OUTCOME_TRUE, PATH_ANY, 0, cd)
    if "codeword" in fails:
        return (cid, OUTCOME_FALSE, PATH_EARLY_EXIT, 0, cd)
    path_class = PATH_FULL_PATH if fails == ["root"] else PATH_ANY
    return (cid, OUTCOME_FALSE, path_class, 0, cd)


def _canonical_jsonl_files(dir_path, strict_suites=False):
    found = sorted(name for name in os.listdir(dir_path) if name.endswith(".jsonl"))
    canonical = [f"{s}.jsonl" for s in SUITES_ORDER]
    if strict_suites:
        _check(found == sorted(canonical),
               f"{dir_path}: JSONL suite mismatch: found={found}, expected={sorted(canonical)}")
        return [os.path.join(dir_path, name) for name in canonical]
    if set(found) == set(canonical):
        return [os.path.join(dir_path, name) for name in canonical]
    return [os.path.join(dir_path, name) for name in found]


def load_jsonl_cases(paths, strict_suites=False):
    """Loads all JSONL case objects in canonical suite order, rejecting duplicate JSON keys."""
    files = []
    for p in paths:
        files.extend(_canonical_jsonl_files(p, strict_suites=strict_suites) if os.path.isdir(p) else [p])
    cases = []
    for fp in files:
        with open(fp) as f:
            for lineno, raw in enumerate(f, 1):
                line = raw.strip()
                if not line:
                    continue
                try:
                    cases.append(strict_json_loads(line))
                except (json.JSONDecodeError, RuntimeError) as exc:
                    raise RuntimeError(f"{fp}:{lineno}: invalid JSON: {exc}") from exc
    return cases


def encode_jsonl_to_bin(in_paths, out_path):
    records = [case_to_evm_record(obj) for obj in load_jsonl_cases(in_paths)]
    blob = pack_batch(records)
    os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
    with open(out_path, "wb") as f:
        f.write(blob)
    return len(records), len(blob)


if __name__ == "__main__":
    if len(sys.argv) < 3:
        print("usage: replay_encode.py <out.bin> <in.jsonl|dir>...", file=sys.stderr)
        sys.exit(2)
    n_evm, n_bytes = encode_jsonl_to_bin(sys.argv[2:], sys.argv[1])
    print(f"encoded {n_evm} EVM records -> {sys.argv[1]} ({n_bytes:,} bytes)")
