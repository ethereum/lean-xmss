#!/usr/bin/env python3
"""Deterministic Python builder for the four PC = 4 test hosts around `evm/bytecode/leanxmss.hex`.

    python3 evm/scripts/hosts.py --write   writes evm/test/helpers/EmbeddedHostHashes.sol
    python3 evm/scripts/hosts.py --check   verifies raw parity, generated Solidity hashes, and PragueVM smoke

Single Python source of truth for the four PC = 4 fixed-continuation test hosts (`raw`,
`builder`, `validator`, `dirty_pad`), matching `BUILD_HOST` in `evm/gen.py` and both Solidity
test builders byte-for-byte.
"""

from dataclasses import dataclass
import hashlib
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
EVM = os.path.dirname(HERE)
ROOT = os.path.dirname(EVM)
HASHES_SOL = os.path.join(EVM, "test", "helpers", "EmbeddedHostHashes.sol")

ENTRY_PC = 4
MEMORY_END = 0x6E0
KEY_LENGTH = 40
MESSAGE_LENGTH = 40
SIGNATURE_LENGTH = 2260
RAW_CALLDATA = KEY_LENGTH + 4 + MESSAGE_LENGTH + SIGNATURE_LENGTH  # 2344
BUILDER_CALLDATA = MESSAGE_LENGTH + 4 + 4 + KEY_LENGTH + SIGNATURE_LENGTH  # 2348
VALIDATOR_CALLDATA = MESSAGE_LENGTH + 4 + 4 + KEY_LENGTH + 36 + SIGNATURE_LENGTH  # 2384


@dataclass(frozen=True)
class HostSpec:
    name: str
    const_prefix: str
    expected_len: int
    key_off: int
    e_off: int
    sig_off: int
    msg_off: int
    dirty_mem: bool
    dirty_padding: bool
    # Fixed frame gas delta over `raw` host (0 for raw; verified across all 235 valid cases).
    gas_overhead: int


HOSTS = {
    "raw": HostSpec("raw", "RAW", RAW_CALLDATA, 0, 40, 84, 44, False, False, 0),
    "builder": HostSpec("builder", "BUILDER", BUILDER_CALLDATA, 48, 40, 88, 0, True, False, 2313),
    "validator": HostSpec("validator", "VALIDATOR", VALIDATOR_CALLDATA, 48, 40, 124, 0, True, False, 2313),
    "dirty_pad": HostSpec("dirty_pad", "DIRTY_PAD", RAW_CALLDATA, 0, 40, 84, 44, True, True, 2337),
}
HOST_ORDER = ("raw", "builder", "validator", "dirty_pad")


def load_core_blob():
    path = os.path.join(EVM, "bytecode", "leanxmss.hex")
    blob = bytes.fromhex(open(path, "r", encoding="utf-8").read().strip())
    if not blob or blob[0] != 0x5B:
        raise ValueError(f"{path}: core blob must start with JUMPDEST (0x5b)")
    return blob


def build_host_bytes(core_blob, expected_len, key_off, e_off, sig_off, msg_off, dirty_mem, dirty_padding):
    """Exact Python counterpart of Solidity `buildHost` (`evm/gen.py:BUILD_HOST`)."""
    cont_pc = ENTRY_PC + len(core_blob)
    if dirty_mem:
        fail_pc = cont_pc + 1 + 32
        cont = (
            b"\x5b"
            + bytes.fromhex("63cafebabe1861") + fail_pc.to_bytes(2, "big") + b"\x57"
            + bytes.fromhex("5961") + (MEMORY_END + 32).to_bytes(2, "big")
            + bytes.fromhex("1861") + fail_pc.to_bytes(2, "big") + b"\x57"
            + b"\x61" + MEMORY_END.to_bytes(2, "big")
            + bytes.fromhex("511961") + fail_pc.to_bytes(2, "big") + b"\x57"
            + bytes.fromhex("60205ff3")
            + bytes.fromhex("5b61dead5f5260205ffd")
        )
        if len(cont) != 43:
            raise AssertionError(f"dirty continuation length mismatch: {len(cont)}")
    else:
        cont = bytes.fromhex("5b60205ff3")

    dispatch_pc = cont_pc + len(cont)
    if dispatch_pc >= 0x10000:
        raise ValueError("dispatch pc overflow")

    body = bytearray()
    if dirty_mem:
        loop_pc = dispatch_pc + 11
        body += (
            bytes.fromhex("5f5b5f1981526020018061")
            + (MEMORY_END + 32).to_bytes(2, "big")
            + bytes.fromhex("1861")
            + loop_pc.to_bytes(2, "big")
            + bytes.fromhex("5750")
        )

    # mem[0x20] = sig_off
    body += b"\x60" + bytes([sig_off]) + bytes.fromhex("602052")

    # mem[0x40] = calldataload(key_off) [| low 12 bytes 0xff]
    body += bytes.fromhex("5f35") if key_off == 0 else (b"\x60" + bytes([key_off]) + b"\x35")
    if dirty_padding:
        body += bytes.fromhex("6bffffffffffffffffffffffff17")
    body += bytes.fromhex("604052")

    # mem[0x60] = calldataload(key_off + 20) [| low 12 bytes 0xff]
    body += b"\x60" + bytes([key_off + 20]) + b"\x35"
    if dirty_padding:
        body += bytes.fromhex("6bffffffffffffffffffffffff17")
    body += bytes.fromhex("606052")

    # mem[0x80] = (calldataload(e_off) >> 224) [| high 28 bytes 0xff]
    body += b"\x60" + bytes([e_off]) + bytes.fromhex("3560e01c")
    if dirty_padding:
        body += bytes.fromhex("7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000017")
    body += bytes.fromhex("608052")

    # mem[0xa0] = calldataload(msg_off)
    body += bytes.fromhex("5f3560a052") if msg_off == 0 else (b"\x60" + bytes([msg_off]) + bytes.fromhex("3560a052"))

    # mem[0xc0] = calldataload(msg_off + 32) [| low 24 bytes 0xff]
    body += b"\x60" + bytes([msg_off + 32]) + b"\x35"
    if dirty_padding:
        body += bytes.fromhex("77ffffffffffffffffffffffffffffffffffffffffffffffff17")
    body += bytes.fromhex("60c052")

    if dirty_mem:
        body += bytes.fromhex("63cafebabe")
    body += bytes.fromhex("600456")

    revert_pc = dispatch_pc + 10 + len(body)
    if revert_pc >= 0x10000:
        raise ValueError("revert pc overflow")

    dispatch = (
        bytes.fromhex("5b3661") + expected_len.to_bytes(2, "big")
        + bytes.fromhex("1861") + revert_pc.to_bytes(2, "big") + b"\x57"
        + bytes(body)
        + bytes.fromhex("5b5f5ffd")
    )
    return b"\x61" + dispatch_pc.to_bytes(2, "big") + b"\x56" + core_blob + cont + dispatch


def build_host(name, core_blob=None):
    spec = HOSTS[name]
    if core_blob is None:
        core_blob = load_core_blob()
    return build_host_bytes(
        core_blob,
        spec.expected_len,
        spec.key_off,
        spec.e_off,
        spec.sig_off,
        spec.msg_off,
        spec.dirty_mem,
        spec.dirty_padding,
    )


def build_calldata(name, pk, leaf, msg, sig, filler_byte=None):
    """Builds calldata for host `name` matching the embedded host layouts."""
    e_be = leaf.to_bytes(4, "big")
    if name in ("raw", "dirty_pad"):
        return pk + e_be + msg + sig
    if filler_byte is not None:
        f4 = bytes([filler_byte]) * 4
        f36 = bytes([filler_byte]) * 36
    else:
        seed = hashlib.sha256(pk + e_be + msg + sig).digest()
        f4 = seed[:4]
        f36 = hashlib.sha256(seed + b"\x01").digest() + hashlib.sha256(seed + b"\x02").digest()[:4]
    if name == "builder":
        return msg + e_be + f4 + pk + sig
    if name == "validator":
        return msg + e_be + f4 + pk + f36 + sig
    raise KeyError(f"unknown host {name!r}")


def _keccak256_hex(data):
    from Crypto.Hash import keccak as _keccak
    h = _keccak.new(digest_bits=256)
    h.update(data)
    return h.digest().hex()


def render_host_hashes_sol(core_blob=None):
    if core_blob is None:
        core_blob = load_core_blob()
    lines = [
        "// SPDX-License-Identifier: MIT OR Apache-2.0",
        "// Generated by evm/scripts/hosts.py. Do not edit manually.",
        "pragma solidity 0.8.39;",
        "",
        "/// @notice Pinned byte lengths and `keccak256` digests of the four `PC = 4` test hosts",
        "///         built around `evm/bytecode/leanxmss.hex`. Verified automatically against Python",
        "///         by `evm/scripts/hosts.py --check` and against Solidity by Forge tests.",
        "library EmbeddedHostHashes {",
    ]
    for name in HOST_ORDER:
        spec = HOSTS[name]
        code = build_host(name, core_blob)
        lines.append(f"    uint256 internal constant {spec.const_prefix}_HOST_BYTES = {len(code)};")
        lines.append(f"    bytes32 internal constant {spec.const_prefix}_HOST_HASH = 0x{_keccak256_hex(code)};")
    lines.append("}")
    lines.append("")
    return "\n".join(lines)


def write_host_hashes():
    text = render_host_hashes_sol()
    os.makedirs(os.path.dirname(HASHES_SOL), exist_ok=True)
    with open(HASHES_SOL, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
    print(f"written: {os.path.relpath(HASHES_SOL, ROOT)}")


def check_hosts():
    sys.path.insert(0, EVM)
    import gen

    core_blob = load_core_blob()
    raw_from_gen = gen._build_raw_host_py(core_blob)
    raw_here = build_host("raw", core_blob)
    if raw_here != raw_from_gen:
        raise ValueError("hosts.py raw host differs from evm/gen.py _build_raw_host_py")

    expected_sol = render_host_hashes_sol(core_blob)
    if not os.path.isfile(HASHES_SOL):
        raise ValueError(f"missing {HASHES_SOL}: run `python3 evm/scripts/hosts.py --write`")
    actual_sol = open(HASHES_SOL, "r", encoding="utf-8", newline="").read()
    if actual_sol != expected_sol:
        raise ValueError(f"{HASHES_SOL} is stale: run `python3 evm/scripts/hosts.py --write`")

    # Smoke-test all 4 hosts in PragueVM on verify_valid and verify_reject_last_path_node.
    sys.path.insert(0, os.path.join(ROOT, "scripts"))
    import verify_vectors as vv

    valid_path = os.path.join(ROOT, "vectors", "verify", "known_answer", "verify_valid", "data.yaml")
    rej_path = os.path.join(ROOT, "vectors", "verify", "known_answer", "verify_reject_last_path_node", "data.yaml")
    pk_v, e_v, msg_v, sig_v, out_v = vv.parse_data_yaml(open(valid_path, encoding="utf-8", newline="").read(), valid_path)
    pk_r, e_r, msg_r, sig_r, out_r = vv.parse_data_yaml(open(rej_path, encoding="utf-8", newline="").read(), rej_path)
    if not out_v or out_r:
        raise ValueError("unexpected KAT vector outputs")

    raw_gas = None
    summary = []
    for name in HOST_ORDER:
        spec = HOSTS[name]
        code = build_host(name, core_blob)
        vm_v = gen.PragueVM(code, calldata=build_calldata(name, pk_v, e_v, msg_v, sig_v))
        st_v = vm_v.run()
        if st_v != "RETURN" or vm_v.ret != (1).to_bytes(32, "big"):
            raise ValueError(f"host {name} rejected verify_valid: {st_v} {vm_v.ret.hex()}")

        vm_r = gen.PragueVM(code, calldata=build_calldata(name, pk_r, e_r, msg_r, sig_r))
        st_r = vm_r.run()
        if st_r != "RETURN" or vm_r.ret != (0).to_bytes(32, "big"):
            raise ValueError(f"host {name} failed on verify_reject_last_path_node: {st_r} {vm_r.ret.hex()}")

        if name == "raw":
            raw_gas = vm_v.gas
        else:
            delta = vm_v.gas - raw_gas
            if delta != spec.gas_overhead:
                raise ValueError(f"host {name} gas overhead {delta} != expected {spec.gas_overhead}")

        summary.append(f"{name}({len(code)}B, keccak256=0x{_keccak256_hex(code)}, +{spec.gas_overhead}g)")

    print("ok: 4 PC=4 hosts and EmbeddedHostHashes.sol verified:", ", ".join(summary))


if __name__ == "__main__":
    if sys.argv[1:] == ["--write"]:
        write_host_hashes()
    elif sys.argv[1:] == ["--check"]:
        check_hosts()
    else:
        print("usage: evm/scripts/hosts.py --write | --check", file=sys.stderr)
        sys.exit(2)
