#!/usr/bin/env bash
# Generates consecutive-leaf signature windows with `tools/vectors` and verifies every
# signature across all six Foundry conformance verifiers (`test_Sweep`).
#
#     evm/scripts/sweep.sh [--key <name>]
#     evm/scripts/sweep.sh --from <leaf> --count <n> [--key <name>]
#
# Without --from/--count, sweeps 23 windows (24,576 leaves, 57.6 MB payload):
#   - [0, 2048) covering 2^k boundaries for k = 1..10
#   - [2^k - 512, 2^k + 512) for k = 11..31 (window 1 overlaps leaves 1536..2047 under its own key)
#   - [2^32 - 1024, 2^32)
set -euo pipefail

usage() {
  echo "usage: $0 [--from <leaf> --count <n>] [--key <name>]" >&2
  exit 2
}

die() {
  echo "error: $*" >&2
  exit 1
}

evm_dir=$(cd "$(dirname "$0")/.." && pwd)
repo_dir=$(cd "$evm_dir/.." && pwd)

has_from=false
has_count=false
has_key=false
from=
count=
key=

while [[ $# -gt 0 ]]; do
  [[ $# -ge 2 ]] || usage
  case $1 in
    --from)
      $has_from && die "duplicate --from option"
      [[ -n $2 ]] || die "empty --from option"
      has_from=true
      from=$2
      ;;
    --count)
      $has_count && die "duplicate --count option"
      [[ -n $2 ]] || die "empty --count option"
      has_count=true
      count=$2
      ;;
    --key)
      $has_key && die "duplicate --key option"
      [[ -n $2 ]] || die "empty --key option"
      has_key=true
      key=$2
      ;;
    *) usage ;;
  esac
  shift 2
done

if [[ $has_from != "$has_count" ]]; then
  die "--from and --count must be provided together"
fi

num_re='^(0x[0-9a-fA-F]+|0|[1-9][0-9]*)$'
if $has_key; then
  [[ $key =~ ^[A-Za-z0-9._-]+$ && $key != .* && $key != *".."* ]] || die "invalid --key: $key"
fi

windows=()
total_sigs=0
if $has_from; then
  [[ $from =~ $num_re && $count =~ $num_re ]] || die "invalid --from/--count: $from / $count"
  read -r first leaves < <(python3 -c '
import sys
f = int(sys.argv[1], 0)
c = int(sys.argv[2], 0)
if not (0 <= f < (1 << 32)) or c <= 0 or c > (1 << 32) - f:
    sys.exit(1)
print(f, c)
' "$from" "$count") || die "window out of [0, 2^32) range: from=$from count=$count"
  run="from-$(printf '%08x' "$first")-count-$leaves"
  windows+=("$first $leaves")
  total_sigs=$leaves
else
  run="sample"
  windows+=("0 2048")
  total_sigs=$((total_sigs + 2048))
  for k in $(seq 11 31); do
    start=$(( (1 << k) - 512 ))
    windows+=("$start 1024")
    total_sigs=$((total_sigs + 1024))
  done
  windows+=("$(( (1 << 32) - 1024 )) 1024")
  total_sigs=$((total_sigs + 1024))
fi

# Build the release generator first (honoring CARGO_TARGET_DIR via Cargo JSON output) before touching outputs.
build_log=$(mktemp)
json_out=$(mktemp)
err_out=$(mktemp)
run_dir=
cleanup() {
  rm -f "$build_log" "$json_out" "$err_out"
  if [[ -n $run_dir && -d $run_dir ]]; then
    rm -rf "$run_dir"
  fi
}
trap cleanup EXIT

(
  cd "$repo_dir/tools/vectors"
  cargo build --release --locked --message-format=json >"$build_log"
)

bin=$(python3 -c '
import json, sys
exe = None
for line in open(sys.argv[1], encoding="utf-8"):
    msg = json.loads(line)
    if msg.get("reason") == "compiler-artifact" and msg.get("target", {}).get("name") == "leanxmss-vectors":
        if msg.get("executable"):
            exe = msg["executable"]
if not exe:
    sys.exit(1)
print(exe)
' "$build_log") || die "failed to resolve built leanxmss-vectors binary from cargo output"
[[ -x $bin ]] || die "resolved binary is not executable: $bin"

# Allocate a fresh isolated run directory inside evm/sweep/ (never clobbering sibling or pre-existing files).
[[ ! -L "$evm_dir/sweep" ]] || die "symlink sweep directory is forbidden"
mkdir -p "$evm_dir/sweep"
run_dir=$(mktemp -d "$evm_dir/sweep/${run}${key:+-key-$key}.XXXXXX")
rel_dir="sweep/$(basename "$run_dir")"

# Write explicit manifest.json pinning exact requested (dir, first, count) pairs.
python3 -c '
import json, sys
out_path = sys.argv[1]
wins = []
for raw in sys.argv[2:]:
    first_s, count_s = raw.split()
    first, count = int(first_s), int(count_s)
    wins.append({"dir": f"{first:08x}", "first": first, "count": count})
with open(out_path, "w", encoding="utf-8", newline="\n") as f:
    json.dump({"version": 1, "windows": wins}, f, indent=2)
    f.write("\n")
' "$run_dir/manifest.json" "${windows[@]}"

# Generate every window and verify exact shard counts and exact shard byte sizes.
for window in "${windows[@]}"; do
  read -r first leaves <<<"$window"
  wdir="$run_dir/$(printf '%08x' "$first")"
  args=(sweep --from "$first" --count "$leaves" --out "$wdir")
  $has_key && args+=(--key "$key")
  "$bin" "${args[@]}"
  python3 -c '
import os, sys
wdir, leaves = sys.argv[1], int(sys.argv[2])
shards = (leaves + 255) // 256
entries = sorted(os.listdir(wdir))
expected = sorted(f"{i}.bin" for i in range(shards))
if entries != expected:
    sys.exit(f"{wdir}: shard list {entries} != expected {expected}")
for i in range(shards):
    p = os.path.join(wdir, f"{i}.bin")
    want = min(256, leaves - 256 * i) * 2344
    got = os.path.getsize(p)
    if got != want:
        sys.exit(f"{p}: size {got} != expected {want}")
' "$wdir" "$leaves"
done

# Run `test_Sweep` across all 6 verifiers, preserving diagnostics on failure.
cd "$evm_dir"
set +e
LEANXMSS_SWEEP="$rel_dir" \
FOUNDRY_GAS_LIMIT=100000000000 \
  forge test --match-test '^test_Sweep\(\)$' --json -vv >"$json_out" 2>"$err_out"
forge_rc=$?
set -e

python3 -c '
import json, sys
json_path, err_path, manifest_path, forge_rc = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
manifest = json.load(open(manifest_path, encoding="utf-8"))
exp_win = len(manifest["windows"])
exp_sigs = sum(w["count"] for w in manifest["windows"])
expected_contracts = {
    "test/VerifierReference.t.sol:VerifierReferenceTest",
    "test/StandaloneConformance.t.sol:StandaloneConformanceTest",
    "test/EmbeddedConformance.t.sol:EmbeddedRawHostTest",
    "test/EmbeddedConformance.t.sol:EmbeddedBuilderHostTest",
    "test/EmbeddedConformance.t.sol:EmbeddedValidatorHostTest",
    "test/EmbeddedConformance.t.sol:EmbeddedDirtyPadHostTest",
}
raw = open(json_path, encoding="utf-8").read().strip()
try:
    data = json.loads(raw) if raw else {}
except json.JSONDecodeError:
    err = open(err_path, encoding="utf-8").read()
    sys.stderr.write(f"forge exited {forge_rc}; raw output:\n{raw}\n{err}\n")
    sys.exit(forge_rc or 1)

failures = []
for contract, info in sorted(data.items()):
    for name, res in sorted(info.get("test_results", {}).items()):
        if res.get("status") != "Success":
            st, rsn = res.get("status"), res.get("reason")
            failures.append(f"{contract}:{name} -> {st} ({rsn})")
if failures or forge_rc != 0:
    for f in failures:
        sys.stderr.write(f"FAIL: {f}\n")
    err = open(err_path, encoding="utf-8").read().strip()
    if err:
        sys.stderr.write(err + "\n")
    sys.exit(forge_rc or 1)

found = set(data.keys())
if found != expected_contracts:
    sys.exit(f"error: test_Sweep matched {sorted(found)}, expected {sorted(expected_contracts)}")
for contract in sorted(expected_contracts):
    res = data[contract]["test_results"]
    if "test_Sweep()" not in res or res["test_Sweep()"]["status"] != "Success":
        sys.exit(f"error: {contract}:test_Sweep() did not succeed: {res}")
print(f"ok: test_Sweep passed on all 6 verifiers ({exp_win} window(s), {exp_sigs} signature(s) each)")
' "$json_out" "$err_out" "$run_dir/manifest.json" "$forge_rc"
