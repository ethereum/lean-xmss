#!/usr/bin/env python3
"""Independent Python and PragueVM oracle for the committed leanXMSS verification vectors.

    python3 scripts/verify_vectors.py
    python3 -O scripts/verify_vectors.py

Requires Python >= 3.11 and pycryptodome (no Foundry, Cargo, or Lake).
Run after `scripts/check.py` has validated that the disk bytecode artifacts match `evm/gen.py`.

Checks performed:
1. `vectors/SHA256SUMS`: sorted unique relative paths, no symlinks/special files/traversals/extras,
   exact SHA-256 match of every file under `vectors/`.
2. `vectors/cases.json` (version 1) and all 760 `data.yaml` files: strict JSON (no duplicate keys,
   no floats/exponents/negative zero, exact allowed keys), strict v1 YAML, exact suite order and
   frozen counts (235 true, 525 false, 23 size), symlink-free directory bijection, valid `base`
   references, and `Openings` over all root-reaching well-sized cases (permitting only the two
   exact `verify/known_answer/verify_reject_digit_sum_{159,161}` paths).
3. Pure-Python `evm/xmss.py` (loaded in a clean isolated module BEFORE importing `evm/gen.py`,
   exercising both pure-Python `keccak256` and `shake256`) on all 12 `known_answer` cases,
   the 3 trace cases, seed-to-`P` and seed-to-`wots_pk` cross-checks against `verify_valid`
   (leaf `612` and first sibling) and `shared_key/leaf_00000265` (leaf `613`), and out-of-domain
   `e` probes (`-1`, `2^32`, `2^32 + 7`, `valid_leaf + 2^32`).
4. Accelerated `pycryptodome` scheme check across all 760 cases (`verify` and diagnostic `fails`),
   plus independent full reconstruction of all 3 pinned `vectors/trace/*.json` files and their 6
   sampled hash preimages/outputs.
5. `PragueVM` execution of committed `evm/bytecode/leanxmss.hex` (raw host) on all 737 well-sized
   cases and `evm/bytecode/leanxmss_standalone.hex` on all 754 representable cases (737 well-sized
   + 17 wrong-signature-length cases), checking exact 32-byte `1`/`0` returns.
"""

import hashlib
import importlib.util
import json
import os
import re
import stat
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
VECTORS = os.path.join(ROOT, "vectors")

FROZEN_SUITES = [
    ("known_answer", 12),
    ("valid", 233),
    ("leaf_index", 97),
    ("codeword", 22),
    ("tampered", 147),
    ("transplant", 58),
    ("root", 160),
    ("length", 20),
    ("degenerate", 2),
    ("shared_key", 9),
]
FROZEN_TOTAL = 760
FROZEN_VALID = 235
FROZEN_FALSE = 525
FROZEN_SIZE = 23
OPENING_EXCEPTIONS = frozenset({
    "verify/known_answer/verify_reject_digit_sum_159",
    "verify/known_answer/verify_reject_digit_sum_161",
})
TOP_KEYS = frozenset({"version", "cases"})
REQUIRED_ROW_KEYS = frozenset({"path", "suite", "family", "leaf", "key", "output", "fails"})
ALLOWED_ROW_KEYS = REQUIRED_ROW_KEYS | {"base"}
VALID_FAILS_PATTERNS = {(), ("size",), ("codeword",), ("root",), ("codeword", "root")}
EXPECTED_TRACES = {
    "leaf_00000000.json": "verify/valid/leaf_00000000",
    "leaf_ffffffff.json": "verify/valid/leaf_ffffffff",
    "verify_valid.json": "verify/known_answer/verify_valid",
}
TRACE_KEYS = frozenset({
    "case", "leafIndex", "parameter", "root", "digest", "digits",
    "digitSum", "chainEnds", "leaf", "nodes", "hashes",
})
HEX_RE = re.compile(r"^0x(?:[0-9a-f]{2})*$")
UINT_RE = re.compile(r"^(?:0|[1-9][0-9]*)$")
PLAIN_IDENT_RE = re.compile(r"^[a-z0-9_]+$")
SUM_LINE_RE = re.compile(r"^([0-9a-f]{64})  ([^/].*)$")


def require(cond, msg):
    """Explicit runtime check that cannot be stripped by `python3 -O`."""
    if not cond:
        raise ValueError(msg)


def parse_json_strict(text, where):
    """Strict v1 JSON parser: rejects duplicate keys, floats/exponents, negatives, and `-0`."""
    def no_dups(pairs):
        obj = {}
        for k, v in pairs:
            require(k not in obj, f"{where}: duplicate JSON key {k!r}")
            obj[k] = v
        return obj

    def reject_float(raw):
        raise ValueError(f"{where}: non-integer JSON number {raw!r}")

    def reject_const(raw):
        raise ValueError(f"{where}: invalid JSON constant {raw!r}")

    def parse_uint(raw):
        require(UINT_RE.match(raw) is not None, f"{where}: non-canonical unsigned integer {raw!r}")
        val = int(raw)
        require(0 <= val < 2**64, f"{where}: integer exceeds 64 bits: {raw!r}")
        return val

    return json.loads(
        text,
        object_pairs_hook=no_dups,
        parse_float=reject_float,
        parse_int=parse_uint,
        parse_constant=reject_const,
    )


def parse_canonical_case_path(path):
    parts = path.split("/")
    if len(parts) != 3 or parts[0] != "verify":
        return None
    if not PLAIN_IDENT_RE.match(parts[1]) or not PLAIN_IDENT_RE.match(parts[2]):
        return None
    return parts[1], parts[2]


def require_regular_file(path):
    st = os.lstat(path)
    require(not stat.S_ISLNK(st.st_mode), f"symlink is forbidden: {path}")
    require(stat.S_ISREG(st.st_mode), f"expected regular file: {path}")


def require_real_dir(path):
    st = os.lstat(path)
    require(not stat.S_ISLNK(st.st_mode), f"symlink directory is forbidden: {path}")
    require(stat.S_ISDIR(st.st_mode), f"expected real directory: {path}")


def load_isolated_xmss():
    """Loads a clean, unpatched copy of `evm/xmss.py` before `evm/gen.py` is ever imported."""
    path = os.path.join(ROOT, "evm", "xmss.py")
    spec = importlib.util.spec_from_file_location("_pure_xmss", path)
    require(spec is not None and spec.loader is not None, f"cannot load {path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def parse_data_yaml(text, where):
    require("\r" not in text, f"{where}: CR line ending is not allowed")
    require(text.endswith("\n"), f"{where}: missing trailing newline")
    lines = text[:-1].split("\n")
    require(len(lines) == 6, f"{where}: expected 6 lines, got {len(lines)}")
    require(lines[0] == "input:", f"{where}: line 1 must be 'input:'")

    def quoted_hex(line, prefix):
        require(line.startswith(prefix), f"{where}: expected prefix {prefix!r}")
        val = line[len(prefix):]
        require(len(val) >= 4 and val[0] == "'" and val[-1] == "'", f"{where}: expected single-quoted hex")
        inner = val[1:-1]
        require(HEX_RE.match(inner) is not None, f"{where}: invalid lowercase even-length hex")
        return bytes.fromhex(inner[2:])

    pk = quoted_hex(lines[1], "  public_key: ")
    require(lines[2].startswith("  leaf_index: "), f"{where}: expected '  leaf_index: '")
    leaf_raw = lines[2][len("  leaf_index: "):]
    require(UINT_RE.match(leaf_raw) is not None, f"{where}: non-canonical leaf_index {leaf_raw!r}")
    leaf = int(leaf_raw)
    require(0 <= leaf < 2**32 and str(leaf) == leaf_raw, f"{where}: leaf_index out of range {leaf}")
    msg = quoted_hex(lines[3], "  message: ")
    sig = quoted_hex(lines[4], "  signature: ")
    if lines[5] == "output: true":
        out = True
    elif lines[5] == "output: false":
        out = False
    else:
        raise ValueError(f"{where}: expected boolean output, got {lines[5]!r}")
    return pk, leaf, msg, sig, out


def check_sha256sums(vectors_root=VECTORS):
    require_real_dir(vectors_root)
    sums_path = os.path.join(vectors_root, "SHA256SUMS")
    require_regular_file(sums_path)

    disk_files = []
    for dirpath, dirnames, filenames in os.walk(vectors_root, followlinks=False):
        require_real_dir(dirpath)
        for d in dirnames:
            full = os.path.join(dirpath, d)
            require_real_dir(full)
        for f in filenames:
            full = os.path.join(dirpath, f)
            require_regular_file(full)
            rel = os.path.relpath(full, vectors_root).replace(os.sep, "/")
            require(rel != "-", f"root file named '-' is forbidden: {full}")
            if rel != "SHA256SUMS":
                disk_files.append(rel)
    disk_files.sort(key=lambda s: s.encode("utf-8"))

    raw = open(sums_path, "r", encoding="utf-8", newline="").read()
    require("\r" not in raw and raw.endswith("\n"), "SHA256SUMS must use LF and end with newline")
    lines = raw[:-1].split("\n")
    require(len(lines) > 0, "SHA256SUMS is empty")

    listed = []
    seen = set()
    for i, line in enumerate(lines, 1):
        m = SUM_LINE_RE.match(line)
        require(m is not None, f"SHA256SUMS:{i}: malformed line {line!r}")
        digest, rel = m.group(1), m.group(2)
        require(
            rel != "-" and ".." not in rel.split("/") and not rel.startswith("./")
            and "//" not in rel and "\\" not in rel,
            f"SHA256SUMS:{i}: unsafe path {rel!r}",
        )
        require(rel not in seen, f"SHA256SUMS:{i}: duplicate path {rel!r}")
        seen.add(rel)
        listed.append((rel, digest))

    listed_paths = [rel for rel, _ in listed]
    require(listed_paths == sorted(listed_paths, key=lambda s: s.encode("utf-8")),
            "SHA256SUMS is not sorted in byte order")
    require(listed_paths == disk_files,
            f"SHA256SUMS file set differs from vectors/ ({len(listed_paths)} listed vs {len(disk_files)} on disk)")

    for rel, expected in listed:
        actual = hashlib.sha256(open(os.path.join(vectors_root, rel), "rb").read()).hexdigest()
        require(actual == expected, f"SHA256SUMS mismatch for {rel}: {actual} != {expected}")
    return len(listed)


def walk_verified_cases(vectors_root):
    """Walks `vectors_root` rejecting every symlink or special file and returns `data.yaml` dirs."""
    require_real_dir(vectors_root)
    disk_cases = set()
    for dirpath, dirnames, filenames in os.walk(vectors_root, followlinks=False):
        require_real_dir(dirpath)
        for d in dirnames:
            require_real_dir(os.path.join(dirpath, d))
        for f in filenames:
            full = os.path.join(dirpath, f)
            require_regular_file(full)
            if f == "data.yaml":
                disk_cases.add(os.path.relpath(dirpath, vectors_root).replace(os.sep, "/"))
    return disk_cases


def load_and_check_cases_manifest(vectors_root=VECTORS, check_frozen=True):
    require_real_dir(vectors_root)
    cases_path = os.path.join(vectors_root, "cases.json")
    require_regular_file(cases_path)
    data = parse_json_strict(open(cases_path, "r", encoding="utf-8").read(), cases_path)
    require(isinstance(data, dict), "cases.json must be a JSON object")
    require(set(data.keys()) == TOP_KEYS, f"cases.json unexpected top-level keys: {sorted(data.keys())}")
    version = data["version"]
    require(type(version) is int and version == 1, f"cases.json version must be integer 1, got {version!r}")
    entries = data["cases"]
    require(isinstance(entries, list) and len(entries) > 0, "cases.json 'cases' must be a non-empty array")
    if check_frozen:
        require(len(entries) == FROZEN_TOTAL, f"cases.json expected {FROZEN_TOTAL} entries, got {len(entries)}")

    # Walk the real directory tree BEFORE reading any case files.
    disk_cases = walk_verified_cases(vectors_root)

    seen_paths = set()
    suite_order = []
    suite_counts = {}
    parsed = []
    outputs_by_path = {}
    size_count = 0

    for idx, entry in enumerate(entries):
        where = f"cases.json[{idx}]"
        require(isinstance(entry, dict), f"{where}: not an object")
        keys = set(entry.keys())
        missing = REQUIRED_ROW_KEYS - keys
        extra = keys - ALLOWED_ROW_KEYS
        require(not missing, f"{where}: missing required keys {sorted(missing)}")
        require(not extra, f"{where}: unknown keys {sorted(extra)}")

        path = entry["path"]
        suite = entry["suite"]
        family = entry["family"]
        leaf = entry["leaf"]
        key_kind = entry["key"]
        output = entry["output"]
        fails = entry["fails"]

        require(isinstance(path, str), f"{where}: path must be string")
        canon = parse_canonical_case_path(path)
        require(canon is not None, f"{where}: non-canonical path {path!r}")
        path_suite, _ = canon
        require(path not in seen_paths, f"{where}: duplicate path {path}")
        seen_paths.add(path)

        require(isinstance(suite, str) and suite == path_suite,
                f"{path}: suite {suite!r} does not match path suite {path_suite!r}")
        require(isinstance(family, str) and PLAIN_IDENT_RE.match(family) is not None,
                f"{path}: invalid family {family!r}")
        require(type(leaf) is int and 0 <= leaf < 2**32, f"{path}: invalid leaf {leaf!r}")
        require(isinstance(key_kind, str) and key_kind in ("pruned", "range", "built"),
                f"{path}: invalid key kind {key_kind!r}")
        require(type(output) is bool, f"{path}: output must be bool, got {output!r}")
        require(isinstance(fails, list) and all(isinstance(f, str) for f in fails),
                f"{path}: invalid fails {fails!r}")
        require(tuple(fails) in VALID_FAILS_PATTERNS, f"{path}: invalid fails pattern {fails!r}")
        require(output is (len(fails) == 0), f"{path}: output {output!r} disagrees with fails {fails!r}")
        if "base" in entry:
            require(isinstance(entry["base"], str) and parse_canonical_case_path(entry["base"]) is not None,
                    f"{path}: invalid base path {entry['base']!r}")
        if fails == ["size"]:
            size_count += 1

        if not suite_order or suite_order[-1] != suite:
            if check_frozen:
                require(suite not in suite_counts, f"suite {suite} is non-contiguous")
            suite_order.append(suite)
        suite_counts[suite] = suite_counts.get(suite, 0) + 1

        require(path in disk_cases, f"{path}: listed case missing from verified directory inventory")
        yaml_path = os.path.join(vectors_root, path, "data.yaml")
        require_regular_file(yaml_path)
        pk, y_leaf, msg, sig, y_out = parse_data_yaml(open(yaml_path, "r", encoding="utf-8", newline="").read(), path)
        require(y_leaf == leaf, f"{path}: yaml leaf_index {y_leaf} != cases.json leaf {leaf}")
        require(y_out is output, f"{path}: yaml output {y_out} != cases.json output {output}")

        outputs_by_path[path] = output
        parsed.append((entry, pk, leaf, msg, sig))

    if check_frozen:
        require([(s, suite_counts[s]) for s in suite_order] == FROZEN_SUITES,
                f"suite order/counts mismatch: {[(s, suite_counts[s]) for s in suite_order]}")
        valid_count = sum(1 for entry, _, _, _, _ in parsed if entry["output"])
        require(valid_count == FROZEN_VALID and (len(parsed) - valid_count) == FROZEN_FALSE and size_count == FROZEN_SIZE,
                f"frozen counts mismatch: valid={valid_count}, false={len(parsed)-valid_count}, size={size_count}")

    # Check valid `base` links.
    for entry, _, _, _, _ in parsed:
        if "base" in entry:
            base = entry["base"]
            require(outputs_by_path.get(base) is True, f"{entry['path']}: invalid base {base!r}")

    # Exact bidirectional directory bijection.
    require(disk_cases == seen_paths,
            f"data.yaml bijection failed: extra={disk_cases - seen_paths}, missing={seen_paths - disk_cases}")

    return parsed


def recover_wots_leaf_pure(pure_xmss, pk, leaf, msg, sig):
    """Recovers the WOTS leaf hash from a well-sized signature using unpatched pure-Python `xmss.py`."""
    N, V, W = pure_xmss.N, pure_xmss.V, pure_xmss.W
    root, P = pk[:N], pk[N:]
    R = sig[:N]
    values = pure_xmss.chunks(sig[N:N + V * N], N)
    path = pure_xmss.chunks(sig[N + V * N:], N)
    digest = pure_xmss.keccak256(R + P + root + pure_xmss.FRAME + msg + pure_xmss.be32(leaf))[:N]
    digits = [digest[i // 4] >> (6 - 2 * (i % 4)) & 3 for i in range(V)]
    ends = [pure_xmss.chain(P, leaf, i, values[i], digits[i], W - 1) for i in range(V)]
    wots_leaf = pure_xmss.th(P, pure_xmss.adrs(pure_xmss.WOTS_PK, leaf), b"".join(ends))
    return wots_leaf, path


def check_pure_python_xmss(pure_xmss, parsed):
    """Cross-checks unpatched pure-Python `evm/xmss.py` (both keccak256 and shake256)."""
    # Verify pure-Python functions have NOT been monkey-patched.
    require(pure_xmss.keccak256.__module__ == "_pure_xmss" and pure_xmss.shake256.__module__ == "_pure_xmss",
            "pure_xmss was unexpectedly patched")

    by_path = {entry["path"]: (entry, pk, leaf, msg, sig) for entry, pk, leaf, msg, sig in parsed}

    # Exercise pure-Python shake256 and keccak256 end-to-end on the pruned KAT seed (`0..=1023`)
    # at leaves 612 and 613, comparing derived WOTS leaves against the real signatures.
    kat_seed = bytes((0x80 + i) % 256 for i in range(32))
    kat_p, kat_prf = pure_xmss.keys(kat_seed, 0, 1023)
    require(kat_p.hex() == "249b3f5c33cb7304617e77b817102e1ce1ee1322", "pure xmss.keys(kat_seed) P mismatch")
    require(len(kat_prf) == 32, "pure xmss.keys prf length mismatch")

    _, valid_pk, valid_leaf, valid_msg, valid_sig = by_path["verify/known_answer/verify_valid"]
    _, adj_pk, adj_leaf, adj_msg, adj_sig = by_path["verify/shared_key/leaf_00000265"]
    require(valid_leaf == 612 and adj_leaf == 613, "unexpected KAT leaf indices")
    require(valid_pk[pure_xmss.N:] == kat_p and adj_pk == valid_pk, "KAT public parameter mismatch")

    derived_leaf_612 = pure_xmss.wots_pk(kat_p, kat_seed, valid_leaf)
    derived_leaf_613 = pure_xmss.wots_pk(kat_p, kat_seed, adj_leaf)
    recovered_612, path_612 = recover_wots_leaf_pure(pure_xmss, valid_pk, valid_leaf, valid_msg, valid_sig)
    recovered_613, path_613 = recover_wots_leaf_pure(pure_xmss, adj_pk, adj_leaf, adj_msg, adj_sig)
    require(derived_leaf_612 == recovered_612, "pure wots_pk(612) != verify_valid recovered WOTS leaf")
    require(derived_leaf_613 == path_612[0], "pure wots_pk(613) != verify_valid path[0]")
    require(derived_leaf_613 == recovered_613, "pure wots_pk(613) != leaf_00000265 recovered WOTS leaf")
    require(derived_leaf_612 == path_613[0], "pure wots_pk(612) != leaf_00000265 path[0]")

    pure_paths = [entry["path"] for entry, _, _, _, _ in parsed if entry["suite"] == "known_answer"]
    pure_paths += ["verify/valid/leaf_00000000", "verify/valid/leaf_ffffffff"]
    for path in pure_paths:
        entry, pk, leaf, msg, sig = by_path[path]
        got = pure_xmss.verify(pk, leaf, msg, sig)
        require(got is entry["output"], f"pure xmss.verify mismatch on {path}: got {got}, expected {entry['output']}")

    # Out-of-domain leaf index probes in pure Python.
    for bad_leaf in (-1, 2**32, 2**32 + 7, valid_leaf + 2**32):
        require(pure_xmss.verify(valid_pk, bad_leaf, valid_msg, valid_sig) is False,
                f"pure xmss.verify unexpectedly accepted out-of-domain leaf {bad_leaf}")
    return len(pure_paths)


def explain_fast(xmss_mod, pk, leaf, msg, sig):
    """Independent diagnostic verification continuing past off-sum digests."""
    N, V, W, T, H, MSG_LEN, SIG = xmss_mod.N, xmss_mod.V, xmss_mod.W, xmss_mod.T, xmss_mod.H, xmss_mod.MSG_LEN, xmss_mod.SIG
    if len(pk) != 2 * N or not (0 <= leaf < 2**H) or len(msg) != MSG_LEN or len(sig) != SIG:
        return None, ["size"]
    root, P = pk[:N], pk[N:]
    R = sig[:N]
    values = xmss_mod.chunks(sig[N:N + V * N], N)
    path = xmss_mod.chunks(sig[N + V * N:], N)

    digest_input = R + P + root + xmss_mod.FRAME + msg + xmss_mod.be32(leaf)
    digest = xmss_mod.keccak256(digest_input)[:N]
    digits = [digest[i // 4] >> (6 - 2 * (i % 4)) & 3 for i in range(V)]
    ends = [xmss_mod.chain(P, leaf, i, values[i], digits[i], W - 1) for i in range(V)]
    leaf_hash = xmss_mod.th(P, xmss_mod.adrs(xmss_mod.WOTS_PK, leaf), b"".join(ends))
    nodes = []
    cur = leaf_hash
    for z, sibling in enumerate(path, 1):
        pair = cur + sibling if ((leaf >> (z - 1)) & 1) == 0 else sibling + cur
        cur = xmss_mod.node(P, z, leaf >> z, pair)
        nodes.append(cur)

    fails = []
    if sum(digits) != T:
        fails.append("codeword")
    if nodes[-1] != root:
        fails.append("root")
    trace = {
        "P": P,
        "root": root,
        "R": R,
        "values": values,
        "path": path,
        "digest_input": digest_input,
        "digest": digest,
        "digits": digits,
        "sum": sum(digits),
        "ends": ends,
        "leaf": leaf_hash,
        "nodes": nodes,
    }
    return trace, fails


def check_accelerated_and_traces(xmss_mod, parsed, vectors_root=VECTORS):
    openings = {}
    by_path = {}
    for entry, pk, leaf, msg, sig in parsed:
        path = entry["path"]
        by_path[path] = (entry, pk, leaf, msg, sig)
        got = xmss_mod.verify(pk, leaf, msg, sig)
        require(got is entry["output"], f"accelerated xmss.verify mismatch on {path}")
        trace, fails = explain_fast(xmss_mod, pk, leaf, msg, sig)
        require(fails == entry["fails"], f"{path}: fails {fails} != cases.json {entry['fails']}")

        # Independent Openings check over all root-reaching well-sized cases (including off-sum).
        if trace is not None and "root" not in fails and path not in OPENING_EXCEPTIONS:
            k = (pk, leaf)
            if k in openings:
                prev_digest, prev_path = openings[k]
                require(prev_digest == trace["digest"],
                        f"Openings conflict: {path} and {prev_path} open two digests at leaf {leaf:#010x}")
            else:
                openings[k] = (trace["digest"], path)

    # Independently reconstruct all 3 pinned trace files and all 6 sampled hash preimages/outputs.
    trace_dir = os.path.join(vectors_root, "trace")
    require_real_dir(trace_dir)
    expected_fnames = sorted(EXPECTED_TRACES.keys())
    actual_traces = sorted(os.listdir(trace_dir))
    require(actual_traces == expected_fnames, f"unexpected trace files: {actual_traces}")

    for fname in expected_fnames:
        trace_path = os.path.join(trace_dir, fname)
        require_regular_file(trace_path)
        t = parse_json_strict(open(trace_path, "r", encoding="utf-8").read(), trace_path)
        require(isinstance(t, dict) and set(t.keys()) == TRACE_KEYS,
                f"{fname}: unexpected trace keys {sorted(t.keys()) if isinstance(t, dict) else type(t)}")

        expected_case = EXPECTED_TRACES[fname]
        case_path = t["case"]
        require(isinstance(case_path, str) and case_path == expected_case,
                f"trace {fname}: expected case {expected_case!r}, got {case_path!r}")
        entry, pk, leaf, msg, sig = by_path[case_path]
        require(entry["output"] is True, f"trace {fname}: case {case_path} is not valid")
        tr, fails = explain_fast(xmss_mod, pk, leaf, msg, sig)
        require(fails == [] and tr is not None, f"trace {fname}: explain failed")

        require(type(t["leafIndex"]) is int and t["leafIndex"] == leaf, f"{fname}: leafIndex mismatch")
        require(isinstance(t["parameter"], str) and t["parameter"] == "0x" + tr["P"].hex(),
                f"{fname}: parameter mismatch")
        require(isinstance(t["root"], str) and t["root"] == "0x" + tr["root"].hex(), f"{fname}: root mismatch")
        require(isinstance(t["digest"], str) and t["digest"] == "0x" + tr["digest"].hex(),
                f"{fname}: digest mismatch")
        require(isinstance(t["digits"], list) and all(type(d) is int for d in t["digits"])
                and t["digits"] == tr["digits"], f"{fname}: digits mismatch")
        require(type(t["digitSum"]) is int and t["digitSum"] == xmss_mod.T == tr["sum"],
                f"{fname}: digitSum mismatch")
        require(isinstance(t["chainEnds"], list) and all(isinstance(e, str) for e in t["chainEnds"])
                and t["chainEnds"] == ["0x" + e.hex() for e in tr["ends"]], f"{fname}: chainEnds mismatch")
        require(isinstance(t["leaf"], str) and t["leaf"] == "0x" + tr["leaf"].hex(), f"{fname}: leaf mismatch")
        require(isinstance(t["nodes"], list) and all(isinstance(n, str) for n in t["nodes"])
                and t["nodes"] == ["0x" + n.hex() for n in tr["nodes"]], f"{fname}: nodes mismatch")

        # Independently reconstruct all 6 sampled hash preimages & outputs from case inputs.
        hashes = t["hashes"]
        require(isinstance(hashes, list) and len(hashes) == 6 and all(isinstance(h, dict) for h in hashes),
                f"{fname}: expected 6 sampled hash objects")
        require([h.get("hash") for h in hashes] == ["digest", "chainStep", "leaf", "node", "node", "node"],
                f"{fname}: unexpected hash kinds")

        # 0: digest
        require(set(hashes[0].keys()) == {"hash", "input", "output"}, f"{fname}: digest hash keys mismatch")
        require(hashes[0]["input"] == "0x" + tr["digest_input"].hex(), f"{fname}: digest input mismatch")
        require(hashes[0]["output"] == "0x" + tr["digest"].hex(), f"{fname}: digest output mismatch")

        # 1: chainStep (reconstructed from case inputs at recorded chain & from)
        require(set(hashes[1].keys()) == {"hash", "chain", "from", "input", "output"},
                f"{fname}: chainStep hash keys mismatch")
        c_idx = hashes[1]["chain"]
        c_from = hashes[1]["from"]
        require(type(c_idx) is int and 1 <= c_idx < xmss_mod.V, f"{fname}: bad chain index {c_idx!r}")
        require(type(c_from) is int and 1 <= c_from < xmss_mod.W - 1, f"{fname}: bad chain from {c_from!r}")
        require(tr["digits"][c_idx] <= c_from, f"{fname}: chainStep from < digit")
        before = xmss_mod.chain(tr["P"], leaf, c_idx, tr["values"][c_idx], tr["digits"][c_idx], c_from)
        step_in = tr["P"] + xmss_mod.adrs(xmss_mod.CHAIN, leaf, c_idx, c_from) + before
        step_out = xmss_mod.keccak256(step_in)[:xmss_mod.N]
        require(hashes[1]["input"] == "0x" + step_in.hex(), f"{fname}: chainStep input mismatch")
        require(hashes[1]["output"] == "0x" + step_out.hex(), f"{fname}: chainStep output mismatch")

        # 2: leaf
        require(set(hashes[2].keys()) == {"hash", "input", "output"}, f"{fname}: leaf hash keys mismatch")
        leaf_in = tr["P"] + xmss_mod.adrs(xmss_mod.WOTS_PK, leaf) + b"".join(tr["ends"])
        require(hashes[2]["input"] == "0x" + leaf_in.hex(), f"{fname}: leaf input mismatch")
        require(hashes[2]["output"] == "0x" + tr["leaf"].hex(), f"{fname}: leaf output mismatch")

        # 3..5: node at levels 1, 17, 32
        for h_entry, level in zip(hashes[3:], (1, 17, 32)):
            require(set(h_entry.keys()) == {"hash", "level", "index", "input", "output"},
                    f"{fname}: node {level} hash keys mismatch")
            idx = leaf >> level
            require(type(h_entry["level"]) is int and h_entry["level"] == level
                    and type(h_entry["index"]) is int and h_entry["index"] == idx,
                    f"{fname}: node level/index mismatch for level {level}")
            below = tr["leaf"] if level == 1 else tr["nodes"][level - 2]
            sib = tr["path"][level - 1]
            pair = below + sib if ((leaf >> (level - 1)) & 1) == 0 else sib + below
            node_in = tr["P"] + xmss_mod.adrs(xmss_mod.TREE, 0, level, idx) + pair
            require(h_entry["input"] == "0x" + node_in.hex(), f"{fname}: node {level} input mismatch")
            require(h_entry["output"] == "0x" + tr["nodes"][level - 1].hex(), f"{fname}: node {level} output mismatch")


def check_praguevm(gen_mod, parsed):
    core_blob = bytes.fromhex(open(os.path.join(ROOT, "evm", "bytecode", "leanxmss.hex")).read().strip())
    standalone_rt = bytes.fromhex(
        open(os.path.join(ROOT, "evm", "bytecode", "leanxmss_standalone.hex")).read().strip()
    )
    raw_host = gen_mod._build_raw_host_py(core_blob)

    raw_checked = 0
    sa_checked = 0
    one = (1).to_bytes(32, "big")
    zero = (0).to_bytes(32, "big")

    pk_len = 2 * gen_mod.xmss.N
    msg_len = gen_mod.xmss.MSG_LEN
    sig_len = gen_mod.xmss.SIG
    for entry, pk, leaf, msg, sig in parsed:
        path = entry["path"]
        expected = one if entry["output"] else zero

        # Standalone can faithfully encode any case with 40-byte pk and 40-byte msg (754 cases).
        if len(pk) == pk_len and len(msg) == msg_len:
            cd_sa = gen_mod.call(pk, leaf, msg, sig)
            vm_sa = gen_mod.PragueVM(standalone_rt, calldata=cd_sa)
            status_sa = vm_sa.run()
            require(status_sa == "RETURN" and vm_sa.ret == expected,
                    f"PragueVM standalone mismatch on {path}: status={status_sa}, ret={vm_sa.ret.hex()}")
            sa_checked += 1

        # Embedded raw host tests all 737 well-sized direct-V inputs.
        if len(pk) == pk_len and len(msg) == msg_len and len(sig) == sig_len:
            cd_em = gen_mod.raw_call(pk, leaf, msg, sig)
            vm_em = gen_mod.PragueVM(raw_host, calldata=cd_em)
            status_em = vm_em.run()
            require(status_em == "RETURN" and vm_em.ret == expected,
                    f"PragueVM raw host mismatch on {path}: status={status_em}, ret={vm_em.ret.hex()}")
            raw_checked += 1

    require(raw_checked == 737, f"expected 737 raw-host PragueVM cases, ran {raw_checked}")
    require(sa_checked == 754, f"expected 754 standalone PragueVM cases, ran {sa_checked}")
    return raw_checked, sa_checked


def main():
    n_sums = check_sha256sums()
    parsed = load_and_check_cases_manifest()

    # Step 1: unpatched pure-Python xmss.py BEFORE importing evm/gen.py.
    pure_xmss = load_isolated_xmss()
    n_pure = check_pure_python_xmss(pure_xmss, parsed)

    # Step 2: import evm/gen.py (pycryptodome-accelerated xmss + PragueVM).
    sys.path.insert(0, os.path.join(ROOT, "evm"))
    import gen
    import xmss

    check_accelerated_and_traces(xmss, parsed)
    raw_checked, sa_checked = check_praguevm(gen, parsed)
    print(
        f"ok: verified {n_sums} SHA256SUMS, {len(parsed)} cases (pure-Python xmss on {n_pure} + "
        f"accelerated on {len(parsed)} + 3 traces), PragueVM raw_host ({raw_checked}) and standalone ({sa_checked})"
    )


if __name__ == "__main__":
    main()
