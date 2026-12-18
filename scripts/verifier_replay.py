"""Construct and replay Hedgehog cases through Lean, Python and Forge."""

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
EVM_DIR = os.path.join(ROOT, "evm")
sys.path[:0] = [HERE, EVM_DIR]

import gen_vectors as gv  # noqa: E402
import replay_encode  # noqa: E402
import xmss  # noqa: E402

N, V, W, T, H = xmss.N, xmss.V, xmss.W, xmss.T, xmss.H


def check(cond, msg="diff_fuzz invariant failed"):
    if not cond:
        raise RuntimeError(msg)


def inputs(case):
    return tuple(gv.unhex(case[k]) for k in ("public_key", "message", "signature"))


def build_cases(seed, leaf, message, param, target, root_bit, sig_bit,
                chain, first, offset, key_bit, msg_bit):
    """Expand one Hedgehog draw into all verifier families."""
    cases = []

    def add(family, pk, msg, sig, **extra):
        cases.append(dict(id=f"fuzz/{family}_{len(cases):04d}", family=family,
                          public_key=gv.h_hex(pk), message=gv.h_hex(msg),
                          signature=gv.h_hex(sig), **extra))

    def flip(data, bit):
        out = bytearray(data)
        out[bit // 8] ^= 1 << (bit % 8)
        return bytes(out)

    pk, sk = gv.safe_keygen_range(seed, leaf, leaf)
    sig, _ = gv.safe_sign_with_counter(sk, leaf, message)
    add("pruned_valid", pk, message, sig)

    # Expand the test seed into independent chain starts and siblings.
    blocks = gv.fast_shake256(seed, (V + H + 1) * N)
    parts = xmss.chunks(blocks, N)
    starts, siblings = parts[:V], parts[V:V + H]
    chains, node = gv.build_otk(param, leaf, starts)
    nodes, _ = gv.climb_with_nodes(param, node, leaf, siblings)
    root = nodes[H]
    r0 = int.from_bytes(parts[-1], "big")

    def opened(claim, total):
        r, digest, _ = gv.search_randomizer(
            param, claim, leaf, message, r0, total)
        digits = gv.digest_digits(digest)
        values = gv.open_otk(chains, digits)
        return gv.pack_sig(leaf, r, values, b"".join(siblings)), digits

    pk = param + root
    sig, digits = opened(root, T)
    add("built_valid", pk, message, sig)
    invalid, _ = opened(root, target)
    add("codeword_only", pk, message, invalid, target=target)
    changed = flip(root, root_bit)
    invalid, _ = opened(changed, T)
    add("root_only", param + changed, message, invalid,
        expected_root_xor=gv.h_hex(flip(bytes(N), root_bit)))

    # Chain and sibling edits leave the digest input intact.
    add("signature_bit", pk, message, flip(sig, sig_bit),
        full_path=sig_bit >= 8 * gv.OFF_CHAINS)
    pos = gv.OFF_CHAINS + chain * N
    value = chains[chain][(digits[chain] + 1) % W]
    add("chain_step", pk, message, sig[:pos] + value + sig[pos + N:])
    second = (first + offset) % (1 + V + H)
    add("swap", pk, message, gv.swap_chunks(sig, first, second),
        full_path=first != 0 and second != 0)
    add("key_bit", flip(pk, key_bit), message, sig)
    add("message_bit", pk, flip(message, msg_bit), sig)

    # Check the emitted changes independently of the edit helpers.
    def toggled(data, bit):
        n = int.from_bytes(data, "little") ^ (1 << bit)
        return n.to_bytes(len(data), "little")

    parts = xmss.chunks(sig[gv.OFF_R:], N)
    parts[first], parts[second] = parts[second], parts[first]
    stepped = bytearray(sig)
    stepped[pos:pos + N] = value
    edits = {c["family"]: inputs(c) for c in cases}
    check({"pruned_valid", "built_valid", "codeword_only", "root_only"} <= edits.keys(),
          "missing differential family")
    check(edits["signature_bit"] == (pk, message, toggled(sig, sig_bit)),
          "wrong signature bit")
    check(edits["key_bit"] == (toggled(pk, key_bit), message, sig),
          "wrong key bit")
    check(edits["message_bit"] == (pk, toggled(message, msg_bit), sig),
          "wrong message bit")
    check(edits["swap"] == (pk, message, sig[:gv.OFF_R] + b"".join(parts)),
          "wrong chunk swap")
    check(edits["chain_step"] == (pk, message, stepped), "wrong chain edit")

    for bad in (b"", sig[:-1], sig + seed[:1], sig + blocks[:256]):
        add("boundary_invalid", pk, message, bad)
    for bad in (pk[:-1], pk + b"\x00"):
        add("boundary_invalid", bad, message, sig)
    for bad in (message[:32], message + b"\x00"):
        add("boundary_invalid", pk, bad, sig)
    add("boundary_invalid", b"", b"", b"")
    widths = {tuple(map(len, inputs(c))) for c in cases
              if c["family"] == "boundary_invalid"}
    k, m, n = 2 * N, xmss.MSG_LEN, xmss.SIG
    check(widths == {
        (k, m, 0), (k, m, n - 1), (k, m, n + 1), (k, m, n + 256),
        (k - 1, m, n), (k + 1, m, n), (k, 32, n), (k, m + 1, n), (0, 0, 0),
    }, "missing length boundary")
    return cases


def build_window_cases(seed_int):
    """Signs short consecutive-leaf windows crossing key tree boundaries (0, 2^16, 2^31, 2^32-1)."""
    cases = []
    for wname, first, last in (
        ("win_zero", 0, 7),
        ("win_u16", 0x0000FFFC, 0x00010003),
        ("win_top", 0x7FFFFFFC, 0x80000003),
        ("win_max", 0xFFFFFFF8, 0xFFFFFFFF),
    ):
        seed = hashlib.sha256(f"diff_fuzz:{seed_int}:{wname}:seed".encode()).digest()
        pk, sk = gv.safe_keygen_range(seed, first, last)
        for e in range(first, last + 1):
            m = gv.fast_shake256(f"diff_fuzz:{seed_int}:{wname}:{e}".encode(), xmss.MSG_LEN)
            sig, _ = gv.safe_sign_with_counter(sk, e, m)
            cases.append({"id": f"fuzz/{wname}_{e:08x}", "family": "window",
                          "public_key": gv.h_hex(pk), "message": gv.h_hex(m), "signature": gv.h_hex(sig)})
    return cases


def _tool_meta(forge):
    def _cap(cmd):
        try:
            r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=5)
            return r.stdout.strip().splitlines()[0] if r.returncode == 0 and r.stdout.strip() else "unknown"
        except Exception:
            return "unknown"
    return {"git_commit": _cap(["git", "rev-parse", "HEAD"]), "python": sys.version.split()[0],
            "forge": _cap([forge, "--version"])}


def write_failure_artifact(out_dir, info, forge="forge", extra_files=None):
    if not out_dir:
        return
    group = "windows" if info["request"].startswith("windows ") else "differential"
    out_dir = os.path.join(out_dir, group)
    try:
        os.makedirs(out_dir)
    except FileExistsError:
        # Keep the original batch when Hedgehog tries smaller inputs.
        return
    path = os.path.join(out_dir, "diff_fuzz_failure.json")
    with open(path, "w") as f:
        json.dump(dict(_tool_meta(forge), **info), f, indent=2)
    for dst_name, src_path in (extra_files or {}).items():
        if src_path and os.path.exists(src_path):
            shutil.copyfile(src_path, os.path.join(out_dir, dst_name))
    print(f"wrote failure artifact: {path}", file=sys.stderr)


def check_family_obligation(case_obj, ok, fails):
    fam, cid = case_obj["family"], case_obj["id"]
    if fam in ("pruned_valid", "built_valid", "window"):
        return None if (ok is True and fails == []) else f"{cid}: valid family {fam} rejected ({ok}, {fails})"
    if fam == "codeword_only":
        return None if (ok is False and fails == ["codeword"]) else f"{cid}: expected codeword-only ({ok}, {fails})"
    if fam in ("root_only", "chain_step") or case_obj.get("full_path"):
        return None if (ok is False and fails == ["root"]) else f"{cid}: expected root-only ({ok}, {fails})"
    if fam in ("signature_bit", "key_bit", "message_bit", "swap"):
        return None if (ok is False and fails and "size" not in fails) else f"{cid}: perturbed case verified ({ok}, {fails})"
    if fam == "boundary_invalid":
        return None if (ok is False and fails == ["size"]) else f"{cid}: expected size fail ({ok}, {fails})"
    return f"{cid}: unknown family {fam}"


class StageError(RuntimeError):
    def __init__(self, stage, message, **details):
        super().__init__(message)
        self.stage = stage
        self.details = details


class ToolError(StageError):
    """The runner failed without identifying a failing case."""


def replay(cases, request, out_dir):
    """Check witness details and gas bounds for each shrink candidate."""
    lean_bin = os.path.join(ROOT, "formal", ".lake", "build", "bin",
                            "verify-vectors")
    forge = os.environ.get("FORGE", "forge")
    ctx = {"stage": "lean_oracle", "request": request}
    extra_files = {}
    full_bin = None
    with tempfile.TemporaryDirectory() as tmp:
        try:
            in_jsonl = os.path.join(tmp, "batch_in.jsonl")
            lean_out_jsonl = os.path.join(tmp, "lean_out.jsonl")
            with open(in_jsonl, "w") as f:
                for c in cases:
                    f.write(json.dumps(c, separators=(",", ":")) + "\n")
            extra_files["batch_in.jsonl"] = in_jsonl

            lean_cmd = [lean_bin, "--eval", in_jsonl, lean_out_jsonl]
            run_lean = subprocess.run(lean_cmd, capture_output=True, text=True)
            if run_lean.returncode != 0:
                raise ToolError("lean_oracle", f"Lean oracle failed:\n{run_lean.stdout}{run_lean.stderr}",
                                 command=lean_cmd, returncode=run_lean.returncode,
                                 stdout=run_lean.stdout[-4000:], stderr=run_lean.stderr[-4000:])
            extra_files["lean_out.jsonl"] = lean_out_jsonl

            ctx["stage"] = "lean_parse"
            lean_rows = [replay_encode.strict_json_loads(ln) for ln in open(lean_out_jsonl) if ln.strip()]
            if len(lean_rows) != len(cases):
                raise StageError("lean_row_count", f"Lean row count {len(lean_rows)} != {len(cases)}",
                                 expected_count=len(cases), observed_count=len(lean_rows))

            # Compare the witnesses before packing the EVM batch.
            ctx["stage"] = "lean_vs_python"
            evm_records, evm_meta = [], {}
            for c, lr in zip(cases, lean_rows):
                if lr["id"] != c["id"]:
                    raise StageError("lean_id_order", f"Lean id order mismatch: {lr['id']} vs {c['id']}",
                                     expected_id=c["id"], observed_id=lr["id"])
                pk, m, sig = inputs(c)
                py_ok, py_fails, py_sum, py_reached = gv.evaluate_python(pk, m, sig)
                lean_ok, lean_fails, lean_sum = lr["expected"], lr["fails"], lr.get("digit_sum")
                lean_reached = gv.unhex(lr["reached_root"]) if "reached_root" in lr else None

                if (py_ok, py_fails, py_sum, py_reached) != (lean_ok, lean_fails, lean_sum, lean_reached):
                    raise StageError(
                        "lean_vs_python", f"Lean vs Python mismatch on {c['id']}",
                        case_id=c["id"], case=c, lean=lr,
                        python={"expected": py_ok, "fails": py_fails, "digit_sum": py_sum,
                                "reached_root": gv.h_hex(py_reached) if py_reached is not None else None},
                    )
                if "target" in c and c["target"] != lean_sum:
                    raise StageError("digit_sum", "wrong digit sum", case=c, lean=lr)
                c.update(expected=lean_ok, fails=lean_fails)
                fam_err = check_family_obligation(c, lean_ok, lean_fails)
                if fam_err is not None:
                    raise StageError("family_obligation", fam_err, case_id=c["id"], case=c, lean=lr)
                if "expected_root_xor" in c:
                    got_xor = bytes(a ^ b for a, b in zip(pk[N:], lean_reached))
                    if got_xor != gv.unhex(c["expected_root_xor"]):
                        raise StageError("root_only_xor", f"{c['id']}: root_only XOR mismatch", case_id=c["id"],
                                         expected_root_xor=c["expected_root_xor"],
                                         observed_root_xor=gv.h_hex(got_xor), case=c)

                rec = replay_encode.case_to_evm_record(c)
                evm_records.append(rec)
                evm_meta[c["id"]] = (c, lr, rec)

            ctx["stage"] = "evm_replay"
            os.makedirs(os.path.join(EVM_DIR, "cache"), exist_ok=True)
            rel_bin = f"cache/diff_fuzz_{os.getpid()}.bin"
            full_bin = os.path.join(EVM_DIR, rel_bin)
            with open(full_bin, "wb") as f:
                f.write(replay_encode.pack_batch(evm_records))
            extra_files["diff_fuzz.bin"] = full_bin

            forge_cmd = [forge, "test", "-vv", "--match-path", "test/DiffFuzzReplay.t.sol"]
            run_forge = subprocess.run(forge_cmd, cwd=EVM_DIR,
                                       env=dict(os.environ, LEANXMSS_DIFF_BATCH=rel_bin),
                                       capture_output=True, text=True)
            if run_forge.returncode != 0:
                m_id = re.search(r"case=(fuzz/[^\s\]]+)", run_forge.stdout + run_forge.stderr)
                fail_id = m_id.group(1) if (m_id and m_id.group(1) in evm_meta) else None
                details = {"command": forge_cmd, "case_id": fail_id,
                           "forge_stdout": run_forge.stdout[-4000:], "forge_stderr": run_forge.stderr[-4000:]}
                if fail_id:
                    fc, flr, frec = evm_meta[fail_id]
                    details.update(case=fc, lean_and_python=flr, raw_calldata="0x" + frec[4].hex(),
                                   expected_evm_outcome=frec[1])
                error = StageError if fail_id else ToolError
                raise error(
                    "evm_replay",
                    f"EVM diff_fuzz replay failed:\n{run_forge.stdout[-3000:]}{run_forge.stderr[-3000:]}",
                    **details,
                )
            m_log = re.search(r"diff_fuzz_replayed:\s*(\d+)", run_forge.stdout)
            if m_log is None or int(m_log.group(1)) != len(evm_records):
                raise ToolError(
                    "evm_replay_count",
                    f"Forge diff_fuzz_replayed count missing/mismatch (want {len(evm_records)}):\n{run_forge.stdout[-2000:]}",
                    expected_replayed=len(evm_records),
                    observed_replayed=int(m_log.group(1)) if m_log else None,
                    forge_stdout=run_forge.stdout[-4000:],
                )
        except Exception as exc:
            info = dict(ctx, error=str(exc))
            if isinstance(exc, StageError):
                info["stage"] = exc.stage
                info.update(exc.details)
            write_failure_artifact(out_dir, info, forge=forge, extra_files=extra_files)
            raise
        finally:
            if full_bin and os.path.exists(full_bin):
                os.remove(full_bin)
