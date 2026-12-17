#!/usr/bin/env python3
"""Verifies every KECCAK256 preimage and 32-byte digest executed by the canonical runtime
(`evm/bytecode/leanxmss.hex`, 908 B) against the spec-derived 114-call traces in
`vectors/trace/mixed_index.json`.

Uses `anvil` (bundled with pinned Foundry v1.9.0) and `debug_traceCall` with memory enabled:
zero extra dependencies and zero modification of the production bytecode.
"""

import json
import os
import re
import shutil
import socket
import subprocess
import sys
import time
import urllib.request

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path[:0] = [HERE, os.path.join(ROOT, "evm")]
import replay_encode  # noqa: E402
import scheme  # noqa: E402


def check(cond, msg="trace_check invariant failed"):
    if not cond:
        raise RuntimeError(msg)


def find_free_port():
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def rpc(url, method, params):
    payload = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode("utf-8")
    req = urllib.request.Request(url, data=payload, headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=30) as resp:
        body = json.loads(resp.read().decode("utf-8"))
    if "error" in body:
        raise RuntimeError(f"RPC {method} error: {body['error']}")
    return body["result"]


def wait_rpc(url, timeout=15.0):
    deadline = time.time() + timeout
    while time.time() < deadline:
        try:
            rpc(url, "eth_chainId", [])
            return
        except Exception:
            time.sleep(0.05)
    raise RuntimeError("timed out waiting for anvil RPC")


def extract_keccak_calls(trace_result):
    """Extracts ordered `(preimage_bytes, output_32bytes)` for every KECCAK256 opcode in a structLog trace."""
    logs = trace_result.get("structLogs", [])
    calls = []
    for idx, step in enumerate(logs):
        if step.get("op") != "KECCAK256":
            continue
        stack = step["stack"]
        mem_words = step.get("memory", [])
        check(len(stack) >= 2, "KECCAK256 stack underflow in trace")
        offset = int(stack[-1], 16)
        size = int(stack[-2], 16)
        mem = bytes.fromhex("".join(w[2:] if w.startswith("0x") else w for w in mem_words))
        if offset + size > len(mem):
            mem = mem + bytes(offset + size - len(mem))
        check(idx + 1 < len(logs) and len(logs[idx + 1].get("stack", [])) >= 1, "missing post-KECCAK256 stack")
        out_word = int(logs[idx + 1]["stack"][-1], 16).to_bytes(32, "big")
        calls.append((mem[offset:offset + size], out_word))
    return calls


def main():
    anvil = os.environ.get("ANVIL") or shutil.which("anvil")
    check(bool(anvil), "anvil not found on PATH (install Foundry)")

    runtime_hex = open(os.path.join(ROOT, "evm", "bytecode", "leanxmss.hex")).read().strip()
    runtime = bytes.fromhex(runtime_hex)
    lib_src = open(os.path.join(ROOT, "evm", "src", "LeanXmss.sol")).read()
    m_hash = re.search(r"RUNTIME_CODEHASH\s*=\s*(0x[0-9a-fA-F]{64})\s*;", lib_src)
    check(m_hash is not None, "RUNTIME_CODEHASH not found in evm/src/LeanXmss.sol")
    got_codehash = "0x" + replay_encode._keccak256(runtime).hex()
    check(got_codehash == m_hash.group(1).lower(),
          f"evm/bytecode/leanxmss.hex codehash {got_codehash} != LeanXmss.sol {m_hash.group(1)}")

    trace_doc = json.load(open(os.path.join(ROOT, "vectors", "trace", "mixed_index.json")))
    traces = trace_doc["traces"]
    check(len(traces) == 2, f"expected 2 traces, found {len(traces)}")

    port = find_free_port()
    url = f"http://127.0.0.1:{port}"
    proc = subprocess.Popen(
        [anvil, "--port", str(port), "--hardfork", "prague", "--silent"],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.PIPE,
    )
    try:
        wait_rpc(url)
        target = "0x000000000000000000000000000000000001ea11"
        rpc(url, "anvil_setCode", [target, "0x" + runtime_hex])

        for tr in traces:
            cid = tr["id"]
            pk = replay_encode.unhex(tr["public_key"])
            m = replay_encode.unhex(tr["message"])
            sig = replay_encode.unhex(tr["signature"])
            e = int.from_bytes(sig[:4], "big")
            cd = replay_encode.encode_calldata(pk, m, sig, pad_sig=True)

            # Confirm canonical eth_call returns 32-byte true (0x...01).
            ret = rpc(url, "eth_call", [{"to": target, "data": "0x" + cd.hex()}, "latest"])
            check(ret == "0x" + "00" * 31 + "01", f"{cid}: eth_call did not return canonical true: {ret}")

            # Trace every KECCAK256 preimage & digest executed by the canonical runtime.
            tr_res = rpc(
                url,
                "debug_traceCall",
                [
                    {"to": target, "data": "0x" + cd.hex(), "gas": hex(500_000)},
                    "latest",
                    {"disableStorage": True, "disableStack": False, "enableMemory": True},
                ],
            )
            check(not tr_res.get("failed", True), f"{cid}: debug_traceCall failed")
            got_calls = extract_keccak_calls(tr_res)
            want_calls = tr["keccak_calls"]
            check(
                len(got_calls) == len(want_calls) == scheme.VERIFY_CALLS,
                f"{cid}: expected {scheme.VERIFY_CALLS} KECCAK256 calls, observed {len(got_calls)}",
            )
            for idx, ((got_in, got_out), want_entry) in enumerate(zip(got_calls, want_calls)):
                want_in = replay_encode.unhex(want_entry["input"])
                want_out = replay_encode.unhex(want_entry["digest_32"])
                check(
                    got_in == want_in,
                    f"{cid}: KECCAK256 #{idx} ({want_entry['kind']}) preimage mismatch:\n"
                    f"  got ({len(got_in)}B):  {got_in.hex()}\n"
                    f"  want ({len(want_in)}B): {want_in.hex()}",
                )
                check(
                    got_out == want_out,
                    f"{cid}: KECCAK256 #{idx} ({want_entry['kind']}) digest mismatch:\n"
                    f"  got:  {got_out.hex()}\n"
                    f"  want: {want_out.hex()}",
                )
            check(got_calls[-1][1][:scheme.N] == pk[scheme.N:], f"{cid}: final KECCAK256 prefix != pk.root")
            print(f"ok: {cid} (leaf={e:#010x}) matched all {len(got_calls)} canonical runtime KECCAK256 preimages & digests")
    finally:
        proc.terminate()
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()


if __name__ == "__main__":
    main()
