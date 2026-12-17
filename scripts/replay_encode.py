#!/usr/bin/env python3
"""Shared length-framed binary replay encoder (`LXRV` v1) for leanXMSS EVM tests.

Encodes canonical JSONL verification cases (and optional raw wire-level ABI cases)
into a compact binary file consumed by `evm/test/helpers/ReplayRunner.sol`.

Binary format (`LXRV` v1, big-endian):
  Header (12 bytes):
    magic:    4 bytes  "LXRV"
    version:  uint32   1
    count:    uint32   number of records

  Record (repeated `count` times):
    id_len:       uint16
    id:           id_len UTF-8 bytes
    outcome:      uint8   1=RETURNS_TRUE, 2=RETURNS_FALSE, 3=REVERTS_EMPTY
    flags:        uint8   bit0=VALID_TYPED, bit1=EARLY_EXIT, bit2=FULL_PATH, bit3=USE_CALL_VALUE
    expected_gas: uint32  0 (bound-checked by WORST_CASE_WARM_GAS and path-depth flags)
    callvalue:    uint64  wei to send when USE_CALL_VALUE is set
    cd_len:       uint32
    calldata:     cd_len bytes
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

try:
    from Crypto.Hash import keccak as _crypto_keccak

    def _keccak256(data):
        return _crypto_keccak.new(digest_bits=256, data=data).digest()
except ImportError:
    _keccak256 = xmss.keccak256

MAGIC = b"LXRV"
VERSION = 1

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

FLAG_VALID_TYPED = 0x01
FLAG_EARLY_EXIT = 0x02
FLAG_FULL_PATH = 0x04
FLAG_USE_CALL_VALUE = 0x08

N = scheme.N
ABI_SIGNATURE = "verify(bytes,bytes,bytes)"
SELECTOR = _keccak256(ABI_SIGNATURE.encode())[:4]


def _check(cond, msg="replay_encode invariant failed"):
    if not cond:
        raise RuntimeError(msg)


_check(SELECTOR == bytes.fromhex("de8f50a1"), f"unexpected verify selector: {SELECTOR.hex()}")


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


def encode_calldata(pk, m, sig, pad_sig=True):
    """Encodes canonical Solidity ABI calldata for `verify(bytes pk, bytes message, bytes sig)`."""
    pk_block = len(pk).to_bytes(32, "big") + _pad32(pk)
    msg_block = len(m).to_bytes(32, "big") + _pad32(m)
    sig_body = _pad32(sig) if pad_sig else sig
    sig_block = len(sig).to_bytes(32, "big") + sig_body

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


def pack_record(case_id, outcome, flags, expected_gas, callvalue, calldata):
    id_bytes = case_id.encode("utf-8")
    _check(0 < len(id_bytes) <= 0xFFFF, f"bad case_id length: {case_id!r}")
    _check(outcome in (OUTCOME_TRUE, OUTCOME_FALSE, OUTCOME_REVERT_EMPTY), f"bad outcome: {outcome}")
    _check(0 <= flags <= 0xFF, f"bad flags: {flags}")
    _check(0 <= expected_gas <= 0xFFFFFFFF, f"bad expected_gas: {expected_gas}")
    _check(0 <= callvalue <= 0xFFFFFFFFFFFFFFFF, f"bad callvalue: {callvalue}")
    return (
        struct.pack(">H", len(id_bytes))
        + id_bytes
        + struct.pack(">BBIQI", outcome, flags, expected_gas, callvalue, len(calldata))
        + calldata
    )


def pack_batch(records):
    """Packs an iterable of `(case_id, outcome, flags, expected_gas, callvalue, calldata)` tuples."""
    recs = list(records)
    _check(len(recs) > 0, "cannot pack an empty replay batch")
    seen = set()
    body = bytearray()
    for cid, outcome, flags, expected_gas, callvalue, calldata in recs:
        _check(cid not in seen, f"duplicate case id in replay batch: {cid}")
        seen.add(cid)
        body.extend(pack_record(cid, outcome, flags, expected_gas, callvalue, calldata))
    return MAGIC + struct.pack(">II", VERSION, len(recs)) + bytes(body)


def case_to_evm_record(obj):
    """Converts a canonical JSONL case dict into an EVM replay record.

    Under `verify(bytes,bytes,bytes)`, every `(pk, message, sig)` byte-string triple is
    representable directly as canonical Solidity ABI calldata:
      - Any wrong length (`pk != 40B`, `m != 40B`, or `sig != 2264B`): RETURNS_FALSE (valid typed).
      - Well-shaped inputs: RETURNS_TRUE or RETURNS_FALSE (valid typed), with path-depth flags.
    """
    cid = obj["id"]
    pk = unhex(obj["public_key"])
    m = unhex(obj["message"])
    sig = unhex(obj["signature"])
    expected = obj["expected"]
    fails = obj["fails"]

    _check(type(expected) is bool, f"{cid}: expected must be bool")
    _check(isinstance(fails, list) and all(isinstance(x, str) for x in fails), f"{cid}: malformed fails")

    if len(pk) != 2 * N or len(m) != scheme.MESSAGE or len(sig) != scheme.SIZE:
        _check(expected is False and fails == ["size"], f"{cid}: inconsistent size case: {expected}, {fails}")
        cd = encode_calldata(pk, m, sig, pad_sig=True)
        return (cid, OUTCOME_FALSE, FLAG_VALID_TYPED, 0, 0, cd)

    _check(expected == (len(fails) == 0), f"{cid}: expected != (fails == [])")
    cd = encode_calldata(pk, m, sig, pad_sig=True)

    if expected:
        return (cid, OUTCOME_TRUE, FLAG_VALID_TYPED, 0, 0, cd)

    flags = FLAG_VALID_TYPED
    if "codeword" in fails:
        flags |= FLAG_EARLY_EXIT
    elif fails == ["root"]:
        flags |= FLAG_FULL_PATH
    return (cid, OUTCOME_FALSE, flags, 0, 0, cd)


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
        if os.path.isdir(p):
            files.extend(_canonical_jsonl_files(p, strict_suites=strict_suites))
        else:
            files.append(p)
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
    cases = load_jsonl_cases(in_paths)
    records = [case_to_evm_record(obj) for obj in cases]
    blob = pack_batch(records)
    os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
    with open(out_path, "wb") as f:
        f.write(blob)
    return len(records), len(blob)


if __name__ == "__main__":
    if len(sys.argv) < 3:
        print("usage: replay_encode.py <out.bin> <in.jsonl|dir>...", file=sys.stderr)
        sys.exit(2)
    out_file = sys.argv[1]
    n_evm, n_bytes = encode_jsonl_to_bin(sys.argv[2:], out_file)
    print(f"encoded {n_evm} EVM records -> {out_file} ({n_bytes:,} bytes)")
