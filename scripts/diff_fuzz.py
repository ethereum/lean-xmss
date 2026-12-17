#!/usr/bin/env python3
"""Host-side seeded 3-way differential fuzzer: Lean 4 `Spec.verify` == Python `xmss.py` == EVM `main.eas`.

    python3 scripts/diff_fuzz.py --seed 0x1234 --count 32
    python3 scripts/diff_fuzz.py --seed 0xdeadbeef --count 256 --include-windows

Generates a bounded, reproducible, multi-family batch of fresh verification cases (pruned valid,
keyless built valid, consecutive-leaf windows, off-sum codeword rejects, 1-bit root-only rejects,
tampered/walked/swapped negatives, and wrong pk/message/signature lengths), evaluates every case
with:
  1. Compiled native Lean 4 oracle (`formal/.lake/build/bin/verify-vectors --eval`)
  2. Python reference (`evm/xmss.py`)
  3. Live EVM runtime (`evm/bytecode/leanxmss.hex` via Foundry `DiffFuzzReplay.t.sol`, no FFI)

Asserts 100% agreement across all 3 oracles, per-family verdict obligations, and EVM gas bounds.
"""

import argparse
import hashlib
import json
import multiprocessing
import os
import random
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

N, V, W, T, H, MSG_LEN, SIG = xmss.N, xmss.V, xmss.W, xmss.T, xmss.H, xmss.MSG_LEN, xmss.SIG
OFF_R, OFF_CHAINS = gv.OFF_R, gv.OFF_CHAINS


def check(cond, msg="diff_fuzz invariant failed"):
    if not cond:
        raise RuntimeError(msg)


def parse_seed(raw):
    raw = raw.strip()
    if raw.startswith(("0x", "0X")):
        val = int(raw, 16)
    else:
        val = int(raw, 10)
    check(0 <= val < (1 << 256), f"seed out of 256-bit range: {raw!r}")
    return val


def shaped_leaf(rng):
    kind = rng.randrange(8)
    if kind == 0:
        return 0
    if kind == 1:
        return 1 << rng.randrange(32)
    if kind == 2:
        return (~(1 << rng.randrange(32))) & 0xFFFFFFFF
    if kind == 3:
        return rng.choice([0x0000FFFF, 0x00010000, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF])
    if kind == 4:
        return (1 << (1 + rng.randrange(31))) - 1
    return rng.getrandbits(32)


def shaped_param(rng):
    k = rng.randrange(16)
    if k == 0:
        return bytes(N)
    if k == 1:
        return b"\xff" * N
    return rng.randbytes(N)


def _worker_build_case(job):
    gv.enable_fast_hashes()
    idx, family, seed_bytes, max_attempts = job
    rng = random.Random(seed_bytes)
    cid = f"fuzz/{family}_{idx:04d}"

    if family == "pruned_valid":
        e = shaped_leaf(rng)
        seed = rng.randbytes(32)
        m = rng.randbytes(MSG_LEN)
        pk, sk = gv.safe_keygen_range(seed, e, e)
        sig, _ = gv.safe_sign_with_counter(sk, e, m, max_attempts=max_attempts)
        return {"id": cid, "family": family, "public_key": gv.h_hex(pk),
                "message": gv.h_hex(m), "signature": gv.h_hex(sig)}

    if family == "built_valid":
        e = shaped_leaf(rng)
        P = shaped_param(rng)
        starts = [rng.randbytes(N) for _ in range(V)]
        sibs = [rng.randbytes(N) for _ in range(H)]
        m = rng.randbytes(MSG_LEN)
        chains, leaf = gv.build_otk(P, e, starts)
        _, root = gv.climb_with_nodes(P, leaf, e, sibs)
        r0 = int.from_bytes(rng.randbytes(N), "big")
        R, d, _ = gv.search_randomizer(P, root, e, m, r0, T, max_attempts=max_attempts)
        sig = gv.pack_sig(e, R, gv.open_otk(chains, gv.digest_digits(d)), b"".join(sibs))
        return {"id": cid, "family": family, "public_key": gv.h_hex(P + root),
                "message": gv.h_hex(m), "signature": gv.h_hex(sig)}

    if family == "codeword_only":
        e = shaped_leaf(rng)
        P = shaped_param(rng)
        starts = [rng.randbytes(N) for _ in range(V)]
        sibs = [rng.randbytes(N) for _ in range(H)]
        m = rng.randbytes(MSG_LEN)
        chains, leaf = gv.build_otk(P, e, starts)
        _, root = gv.climb_with_nodes(P, leaf, e, sibs)
        target = rng.choice([159, 161, 128, 144, 152, 96, 80, 100])
        r0 = int.from_bytes(rng.randbytes(N), "big")
        R, d, _ = gv.search_randomizer(P, root, e, m, r0, target, max_attempts=max_attempts)
        sig = gv.pack_sig(e, R, gv.open_otk(chains, gv.digest_digits(d)), b"".join(sibs))
        return {"id": cid, "family": family, "public_key": gv.h_hex(P + root),
                "message": gv.h_hex(m), "signature": gv.h_hex(sig)}

    if family == "root_only":
        e = shaped_leaf(rng)
        P = shaped_param(rng)
        starts = [rng.randbytes(N) for _ in range(V)]
        sibs = [rng.randbytes(N) for _ in range(H)]
        m = rng.randbytes(MSG_LEN)
        chains, leaf = gv.build_otk(P, e, starts)
        _, reached = gv.climb_with_nodes(P, leaf, e, sibs)
        bit = rng.randrange(8 * N)
        mask = (1 << bit).to_bytes(N, "big")
        wrong_root = bytes(a ^ b for a, b in zip(reached, mask))
        r0 = int.from_bytes(rng.randbytes(N), "big")
        R, d, _ = gv.search_randomizer(P, wrong_root, e, m, r0, T, max_attempts=max_attempts)
        sig = gv.pack_sig(e, R, gv.open_otk(chains, gv.digest_digits(d)), b"".join(sibs))
        return {"id": cid, "family": family, "public_key": gv.h_hex(P + wrong_root),
                "message": gv.h_hex(m), "signature": gv.h_hex(sig),
                "expected_root_xor": gv.h_hex(mask)}

    if family == "perturbed":
        e = shaped_leaf(rng)
        P = shaped_param(rng)
        starts = [rng.randbytes(N) for _ in range(V)]
        sibs = [rng.randbytes(N) for _ in range(H)]
        m = rng.randbytes(MSG_LEN)
        chains, leaf = gv.build_otk(P, e, starts)
        _, root = gv.climb_with_nodes(P, leaf, e, sibs)
        r0 = int.from_bytes(rng.randbytes(N), "big")
        R, d, _ = gv.search_randomizer(P, root, e, m, r0, T, max_attempts=max_attempts)
        ds = gv.digest_digits(d)
        sig = bytearray(gv.pack_sig(e, R, gv.open_otk(chains, ds), b"".join(sibs)))
        pk = bytearray(P + root)
        m_ba = bytearray(m)
        mode = rng.randrange(4)
        if mode == 0:
            pos = rng.randrange(SIG)
            sig[pos] ^= 1 << rng.randrange(8)
        elif mode == 1:
            ci = rng.randrange(V)
            alt_pos = (ds[ci] + 1) % W
            sig[OFF_CHAINS + ci * N:OFF_CHAINS + (ci + 1) * N] = chains[ci][alt_pos]
        elif mode == 2:
            a = rng.randrange(1 + V + H)
            b = (a + 1 + rng.randrange(V + H)) % (1 + V + H)
            while bytes(sig[OFF_R + a * N:OFF_R + (a + 1) * N]) == bytes(sig[OFF_R + b * N:OFF_R + (b + 1) * N]):
                b = (b + 1) % (1 + V + H)
            sig = bytearray(gv.swap_chunks(bytes(sig), a, b))
        else:
            if rng.randrange(2) == 0:
                pos = rng.randrange(2 * N)
                pk[pos] ^= 1 << rng.randrange(8)
            else:
                pos = rng.randrange(MSG_LEN)
                m_ba[pos] ^= 1 << rng.randrange(8)
        return {"id": cid, "family": family, "public_key": gv.h_hex(bytes(pk)),
                "message": gv.h_hex(bytes(m_ba)), "signature": gv.h_hex(bytes(sig))}

    if family == "boundary_invalid":
        kind = (idx // 6) % 7
        pk = rng.randbytes(2 * N)
        m = rng.randbytes(MSG_LEN)
        sig = rng.randbytes(SIG)
        if kind == 0:
            sig = b""
        elif kind == 1:
            sig = sig[:-1]
        elif kind == 2:
            sig = sig + rng.randbytes(1)
        elif kind == 3:
            sig = sig + rng.randbytes(256)
        elif kind == 4:
            pk = pk[:39] if rng.randrange(2) == 0 else pk + b"\x00"
        elif kind == 5:
            m = m[:32] if rng.randrange(2) == 0 else m + b"\x00"
        else:
            pk, m, sig = b"", b"", b""
        return {"id": cid, "family": family, "public_key": gv.h_hex(pk),
                "message": gv.h_hex(m), "signature": gv.h_hex(sig)}

    raise RuntimeError(f"unknown family: {family}")


def build_window_cases(seed_int, max_attempts):
    """Signs short consecutive-leaf windows crossing key tree boundaries (0, 2^16, 2^31, 2^32-1)."""
    gv.enable_fast_hashes()
    windows = [
        ("win_zero", 0, 7),
        ("win_u16", 0x0000FFFC, 0x00010003),
        ("win_top", 0x7FFFFFFC, 0x80000003),
        ("win_max", 0xFFFFFFF8, 0xFFFFFFFF),
    ]
    cases = []
    for wname, first, last in windows:
        seed = hashlib.sha256(f"diff_fuzz:{seed_int}:{wname}:seed".encode()).digest()
        pk, sk = gv.safe_keygen_range(seed, first, last)
        for e in range(first, last + 1):
            m = gv.fast_shake256(f"diff_fuzz:{seed_int}:{wname}:{e}".encode(), MSG_LEN)
            sig, _ = gv.safe_sign_with_counter(sk, e, m, max_attempts=max_attempts)
            cases.append({
                "id": f"fuzz/{wname}_{e:08x}",
                "family": "window",
                "public_key": gv.h_hex(pk),
                "message": gv.h_hex(m),
                "signature": gv.h_hex(sig),
            })
    return cases


def _tool_meta(forge):
    def _cap(cmd):
        try:
            r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=5)
            return r.stdout.strip().splitlines()[0] if r.returncode == 0 and r.stdout.strip() else "unknown"
        except Exception:
            return "unknown"
    return {
        "git_commit": _cap(["git", "rev-parse", "HEAD"]),
        "python": sys.version.split()[0],
        "forge": _cap([forge, "--version"]),
    }


def write_failure_artifact(out_dir, info, forge="forge", extra_files=None):
    if not out_dir:
        return
    os.makedirs(out_dir, exist_ok=True)
    payload = dict(_tool_meta(forge), **info)
    path = os.path.join(out_dir, "diff_fuzz_failure.json")
    with open(path, "w") as f:
        json.dump(payload, f, indent=2)
    for dst_name, src_path in (extra_files or {}).items():
        if src_path and os.path.exists(src_path):
            shutil.copyfile(src_path, os.path.join(out_dir, dst_name))
    print(f"wrote failure artifact: {path}", file=sys.stderr)


def check_family_obligation(case_obj, ok, fails):
    """Verifies each generated fuzz family produced its intended verdict and failure gate."""
    fam = case_obj["family"]
    cid = case_obj["id"]
    if fam in ("pruned_valid", "built_valid", "window"):
        if not (ok is True and fails == []):
            return f"{cid}: valid family {fam} unexpectedly rejected (ok={ok}, fails={fails})"
    elif fam == "codeword_only":
        if not (ok is False and fails == ["codeword"]):
            return f"{cid}: codeword_only did not fail codeword-only (ok={ok}, fails={fails})"
    elif fam == "root_only":
        if not (ok is False and fails == ["root"]):
            return f"{cid}: root_only did not fail root-only (ok={ok}, fails={fails})"
    elif fam == "perturbed":
        if not (ok is False and len(fails) >= 1):
            return f"{cid}: perturbed case unexpectedly verified (ok={ok}, fails={fails})"
    elif fam == "boundary_invalid":
        if not (ok is False and fails == ["size"]):
            return f"{cid}: boundary_invalid unexpected verdict (ok={ok}, fails={fails})"
    return None


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed", required=True, help="Seed in decimal or 0x hex (up to 256 bits)")
    p.add_argument("--count", type=int, default=32, help="Number of fuzzed cases (>= 12)")
    p.add_argument("--max-attempts", type=int, default=2_000_000, help="Per-search grind cap")
    p.add_argument("--include-windows", action="store_true", help="Also run consecutive-leaf boundary windows (32 sigs)")
    p.add_argument("--lean-bin", default=os.path.join(ROOT, "formal", ".lake", "build", "bin", "verify-vectors"),
                   help="Path to compiled Lean 4 verify-vectors binary")
    p.add_argument("--out-artifact", default="", help="Directory to write replayable failure artifact on mismatch")
    args = p.parse_args()

    check(args.count >= 12, "--count must be >= 12 so every family gets non-empty coverage")
    check(os.path.isfile(args.lean_bin) and os.access(args.lean_bin, os.X_OK),
          f"Lean oracle binary not found/executable: {args.lean_bin} (run `cd formal && lake build verify-vectors`)")

    seed_int = parse_seed(args.seed)
    gv.enable_fast_hashes()

    families = [
        "pruned_valid", "built_valid", "codeword_only", "root_only", "perturbed", "boundary_invalid",
    ]
    jobs = []
    for i in range(args.count):
        fam = families[i % len(families)]
        sub_seed = hashlib.sha256(f"diff_fuzz:{seed_int}:{i}:{fam}".encode()).digest()
        jobs.append((i, fam, sub_seed, args.max_attempts))

    with multiprocessing.Pool() as pool:
        cases = list(pool.map(_worker_build_case, jobs))

    if args.include_windows:
        cases.extend(build_window_cases(seed_int, args.max_attempts))

    family_counts = {}
    for c in cases:
        family_counts[c["family"]] = family_counts.get(c["family"], 0) + 1
    for fam in families:
        check(family_counts.get(fam, 0) > 0, f"empty family in diff_fuzz batch: {fam}")

    forge = os.environ.get("FORGE", "forge")
    # 1. Evaluate entire batch with authoritative Lean 4 oracle (single process).
    with tempfile.TemporaryDirectory() as tmp:
        in_jsonl = os.path.join(tmp, "batch_in.jsonl")
        lean_out_jsonl = os.path.join(tmp, "lean_out.jsonl")
        with open(in_jsonl, "w") as f:
            for c in cases:
                f.write(json.dumps(c, separators=(",", ":")) + "\n")
        run_lean = subprocess.run([args.lean_bin, "--eval", in_jsonl, lean_out_jsonl], capture_output=True, text=True)
        if run_lean.returncode != 0:
            write_failure_artifact(
                args.out_artifact,
                {
                    "stage": "lean_oracle",
                    "seed": hex(seed_int),
                    "returncode": run_lean.returncode,
                    "stdout": run_lean.stdout[-4000:],
                    "stderr": run_lean.stderr[-4000:],
                },
                forge=forge,
                extra_files={"batch_in.jsonl": in_jsonl},
            )
            raise RuntimeError(f"Lean oracle failed:\n{run_lean.stdout}{run_lean.stderr}")
        lean_rows = [replay_encode.strict_json_loads(ln) for ln in open(lean_out_jsonl) if ln.strip()]

        if len(lean_rows) != len(cases):
            write_failure_artifact(
                args.out_artifact,
                {
                    "stage": "lean_row_count",
                    "seed": hex(seed_int),
                    "expected_count": len(cases),
                    "observed_count": len(lean_rows),
                },
                forge=forge,
                extra_files={"batch_in.jsonl": in_jsonl, "lean_out.jsonl": lean_out_jsonl},
            )
            raise RuntimeError(f"Lean row count {len(lean_rows)} != {len(cases)}")

        # 2. Cross-check Lean 4 == Python xmss.py, verify family obligations, and assemble EVM replay records.
        evm_records = []
        evm_meta = {}
        for c, lr in zip(cases, lean_rows):
            if lr["id"] != c["id"]:
                write_failure_artifact(
                    args.out_artifact,
                    {"stage": "lean_id_order", "seed": hex(seed_int), "expected_id": c["id"], "observed_id": lr["id"]},
                    forge=forge,
                    extra_files={"batch_in.jsonl": in_jsonl, "lean_out.jsonl": lean_out_jsonl},
                )
                raise RuntimeError(f"Lean output id order mismatch: {lr['id']} vs {c['id']}")
            pk = gv.unhex(c["public_key"])
            m = gv.unhex(c["message"])
            sig = gv.unhex(c["signature"])
            py_ok, py_fails, py_sum, py_reached = gv.evaluate_python(pk, m, sig)

            lean_ok = lr["expected"]
            lean_fails = lr["fails"]
            lean_sum = lr.get("digit_sum")
            lean_reached = gv.unhex(lr["reached_root"]) if "reached_root" in lr else None

            if (py_ok, py_fails, py_sum, py_reached) != (lean_ok, lean_fails, lean_sum, lean_reached):
                write_failure_artifact(
                    args.out_artifact,
                    {
                        "stage": "lean_vs_python",
                        "seed": hex(seed_int),
                        "case_id": c["id"],
                        "case": c,
                        "lean": lr,
                        "python": {
                            "expected": py_ok,
                            "fails": py_fails,
                            "digit_sum": py_sum,
                            "reached_root": gv.h_hex(py_reached) if py_reached is not None else None,
                        },
                    },
                    forge=forge,
                    extra_files={"batch_in.jsonl": in_jsonl, "lean_out.jsonl": lean_out_jsonl},
                )
                raise RuntimeError(f"Lean vs Python mismatch on {c['id']} (seed={hex(seed_int)})")

            fam_err = check_family_obligation(c, lean_ok, lean_fails)
            if fam_err is not None:
                write_failure_artifact(
                    args.out_artifact,
                    {"stage": "family_obligation", "seed": hex(seed_int), "case_id": c["id"], "error": fam_err, "case": c, "lean": lr},
                    forge=forge,
                    extra_files={"batch_in.jsonl": in_jsonl},
                )
                raise RuntimeError(fam_err)

            if "expected_root_xor" in c:
                got_xor = bytes(a ^ b for a, b in zip(pk[N:], lean_reached))
                if got_xor != gv.unhex(c["expected_root_xor"]):
                    write_failure_artifact(
                        args.out_artifact,
                        {
                            "stage": "root_only_xor",
                            "seed": hex(seed_int),
                            "case_id": c["id"],
                            "expected_root_xor": c["expected_root_xor"],
                            "observed_root_xor": gv.h_hex(got_xor),
                            "case": c,
                        },
                        forge=forge,
                        extra_files={"batch_in.jsonl": in_jsonl},
                    )
                    raise RuntimeError(f"{c['id']}: root_only XOR mismatch")

            labeled = dict(c, expected=lean_ok, fails=lean_fails)
            rec = replay_encode.case_to_evm_record(labeled)
            evm_records.append(rec)
            evm_meta[c["id"]] = (c, lr, rec)

        # 3. Replay ALL cases against live `evm/bytecode/leanxmss.hex` via Forge.
        os.makedirs(os.path.join(EVM_DIR, "cache"), exist_ok=True)
        rel_bin = f"cache/diff_fuzz_{os.getpid()}_{seed_int & 0xffffffff:08x}.bin"
        full_bin = os.path.join(EVM_DIR, rel_bin)
        try:
            with open(full_bin, "wb") as f:
                f.write(replay_encode.pack_batch(evm_records))
            env = dict(os.environ, LEANXMSS_DIFF_BATCH=rel_bin)
            run_forge = subprocess.run(
                [forge, "test", "-vv", "--match-path", "test/DiffFuzzReplay.t.sol"],
                cwd=EVM_DIR, env=env, capture_output=True, text=True,
            )
            if run_forge.returncode != 0:
                fail_id = None
                m_id = re.search(r"case=(fuzz/[^\s\]]+)", run_forge.stdout + run_forge.stderr)
                if m_id and m_id.group(1) in evm_meta:
                    fail_id = m_id.group(1)
                fail_info = {
                    "stage": "evm_replay",
                    "seed": hex(seed_int),
                    "case_id": fail_id,
                    "forge_stdout": run_forge.stdout[-4000:],
                    "forge_stderr": run_forge.stderr[-4000:],
                }
                if fail_id:
                    fc, flr, frec = evm_meta[fail_id]
                    fail_info["case"] = fc
                    fail_info["lean_and_python"] = flr
                    fail_info["raw_calldata"] = "0x" + frec[5].hex()
                    fail_info["expected_evm_outcome"] = frec[1]
                write_failure_artifact(
                    args.out_artifact,
                    fail_info,
                    forge=forge,
                    extra_files={"batch_in.jsonl": in_jsonl, "diff_fuzz.bin": full_bin},
                )
                raise RuntimeError(f"EVM diff_fuzz replay failed (seed={hex(seed_int)}):\n{run_forge.stdout[-3000:]}{run_forge.stderr[-3000:]}")
            m_log = re.search(r"diff_fuzz_replayed:\s*(\d+)", run_forge.stdout)
            if m_log is None or int(m_log.group(1)) != len(evm_records):
                write_failure_artifact(
                    args.out_artifact,
                    {
                        "stage": "evm_replay_count",
                        "seed": hex(seed_int),
                        "expected_replayed": len(evm_records),
                        "observed_replayed": int(m_log.group(1)) if m_log else None,
                        "forge_stdout": run_forge.stdout[-4000:],
                    },
                    forge=forge,
                    extra_files={"batch_in.jsonl": in_jsonl, "diff_fuzz.bin": full_bin},
                )
                raise RuntimeError(f"Forge diff_fuzz_replayed count missing/mismatch (want {len(evm_records)}):\n{run_forge.stdout[-2000:]}")
        finally:
            if os.path.exists(full_bin):
                os.remove(full_bin)

    fam_summary = ", ".join(f"{k}={v}" for k, v in sorted(family_counts.items()))
    print(f"ok: 3-way diff_fuzz passed (seed={hex(seed_int)}, total={len(cases)}, evm={len(evm_records)}) [{fam_summary}]")


if __name__ == "__main__":
    main()
