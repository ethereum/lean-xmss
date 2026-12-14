# leanXMSS verification test vectors (v1)

Portable scheme-only verification test vectors for leanXMSS (`n = 20`, `h = 32`, `w = 4`,
`v = 80`, `T = 160`):

- Public key: `root (20) || P (20)` = `40` bytes
- Leaf index: explicit canonical unsigned decimal `uint32` (`0..=4294967295`)
- Message: `40` bytes
- Signature: `R (20) || values[80] (1,600) || path[32] (640)` = `2,260` bytes

This directory is self-contained for downstream scheme consumers. [`SHA256SUMS`](SHA256SUMS)
lists the SHA-256 of every other file in byte-sorted relative path order (`sha256sum -c SHA256SUMS`
checks a copy from inside `vectors/`, and `tools/vectors/sums.sh --check` rejects extras, missing
files, symlinks, or unsafe paths).

EIP-8483 proof-of-possession fixtures (`leanxmss_pop.json`) are out of scope here and live
downstream in `ethereum/sys-asm`.

## Layout

| Path | Contents |
| --- | --- |
| `verify/<suite>/<case>/data.yaml` | 760 verification cases across 10 suites, each suite with a `format.md` |
| `trace/<case>.json` | Step-by-step verification traces for `leaf_00000000`, `leaf_ffffffff`, and `verify_valid` |
| `cases.json` | Schema v1 index (`"version": 1`) of all 760 cases in suite/family order |
| `SHA256SUMS` | Sorted SHA-256 manifest of every other file under `vectors/` |

## Case format (`data.yaml`, v1)

```yaml
input:
  public_key: '0x...'
  leaf_index: 0
  message: '0x...'
  signature: '0x...'
output: true
```

Strict v1 encoding rules:

- Exact 6 lines, LF line endings, trailing newline, no duplicate or unknown fields.
- Byte fields (`public_key`, `message`, `signature`): single-quoted lowercase even-length `0x...` hex (`'0x'` for empty).
- `leaf_index`: canonical unsigned decimal integer matching `0` or `[1-9][0-9]*` in `[0, 2^32 - 1]`, always present (including on size-error cases).
- `output`: Boolean `true` or `false`, matching `formal/Scheme/Spec.lean` (`Perm Bool`) and `evm/xmss.py`. Size errors carry `output: false` and `fails: ["size"]` in `cases.json`.

## Index format (`cases.json`, v1)

Strict v1 JSON rules enforced consistently across the Rust, Lean 4, and Python readers:

- No duplicate keys in any JSON object; no floats, scientific notation (`1e0`, `0e0`), leading zeros, negative numbers, or `-0` (integers must match `0` or `[1-9][0-9]*`).
- Top-level keys must be exactly `version` (integer `1`) and `cases` (non-empty array).
- Each row in `cases` must have required keys `path` (canonical `verify/<suite>/<case>`), `suite` (matching the path suite), `family` (`[a-z0-9_]+`), `leaf` (`uint32`), `key` (`"pruned"`, `"range"`, or `"built"`), `output` (Boolean), and `fails` (one of `[]`, `["size"]`, `["codeword"]`, `["root"]`, `["codeword", "root"]`, empty iff `output == true`), plus optional `base` (canonical path to a verifying case). Unknown keys are rejected.

## Suites (760 cases: 235 true, 525 false, including 23 size errors)

| Suite | Cases | What it tests |
| --- | ---: | --- |
| [`known_answer`](verify/known_answer/format.md) | 12 | Curated pruned-key known-answer witness (`0..=1023`, leaf `612` = `0x00000264`, matching `formal/Tests/Spec.lean`), 9 single-byte/index corruptions, 2 off-sum re-openings (`159`, `161`) |
| [`valid`](verify/valid/format.md) | 233 | Valid signatures across 170 unique leaves in the first 6 families (183 distinct leaves overall), all 320 `(chain, digit)` arms at leaf 0 and nonzero leaves, range/top-split keys, unusual bytes, `digest_byte_40` |
| [`leaf_index`](verify/leaf_index/format.md) | 97 | 96 single-bit flips of explicit `leaf_index` plus byte-swapped `reversed_leaf_01020304` |
| [`codeword`](verify/codeword/format.md) | 22 | Root-reaching off-sum signatures (`fails: ["codeword"]` alone) |
| [`tampered`](verify/tampered/format.md) | 147 | Single-bit and part corruptions holding `leaf_index` fixed |
| [`transplant`](verify/transplant/format.md) | 58 | Walked chain values, swapped chains/siblings, and parts transplanted between signatures of one key |
| [`root`](verify/root/format.md) | 160 | Zero root/key, single-bit root errors, XOR-folded root errors, swapped children (levels 1, 16, 17, 32), intermediate values on the path, zero-root early exits (`0`, `2259`, `2261` B) |
| [`length`](verify/length/format.md) | 20 | Shorter (`2240`, `2259` B), longer (`+1..+2260`, `4520` B), wrong key/message lengths (`32`, `39`, `41` B), empty signature |
| [`degenerate`](verify/degenerate/format.md) | 2 | All-`0x00` (`leaf_index: 0`) and all-`0xff` (`leaf_index: 4294967295`) |
| [`shared_key`](verify/shared_key/format.md) | 9 | Adjacent sibling leaf `613` (`0x00000265`, 1 valid) and 8 transplants with `verify_valid` (`612`) |

## Traces (`trace/*.json`)

Three traces (`leaf_00000000.json`, `leaf_ffffffff.json`, `verify_valid.json`) record `leafIndex`,
`parameter`, `root`, `digest`, `digits[80]`, `digitSum`, `chainEnds[80]`, computed `leaf`,
`nodes[32]`, and 6 sampled hash preimages and 20-byte outputs (`digest`, one nonzero `chainStep`,
`leaf`, and `node` at levels 1, 17, and 32).

## Regeneration and multi-oracle verification

The zero-dependency pure-Rust generator in `tools/vectors/` writes every owned file under
`vectors/` deterministically:

```sh
(cd tools/vectors && cargo run --release --locked -- vectors)
tools/vectors/sums.sh
```

Committed vectors are cross-checked by independent scheme implementations and execution engines:

1. Normative Lean 4 specification (`formal/Scheme/Spec.lean` via `formal/VerifyVectors.lean`).
2. Pure-Python and `pycryptodome`-accelerated `evm/xmss.py` plus `PragueVM` execution of both
   `evm/bytecode/leanxmss.hex` (raw host) and `evm/bytecode/leanxmss_standalone.hex`
   (`scripts/verify_vectors.py`).
3. Pure-Rust generator and reader checks (`cargo run --release --locked -- vectors --check` and
   `cargo run --release --locked -- check ../../vectors/cases.json`).
4. Foundry conformance suites (`evm/test/{Vectors,VerifierReference,StandaloneConformance,EmbeddedConformance}.t.sol`),
   checking all 760 cases on the plain Solidity reference verifier, 737 core cases + 23 host-guarded
   size errors on each `PC = 4` embedded host, 754 representable cases on `LeanXmssStandalone` (with
   the 6 wrong key/message lengths counted and skipped before the ABI call), trace preimages, and
   exact gas models.

## Known coverage limits

- Digit sums testing bits 4, 6, or 7 alone (`176`, `224`, `32`) are impractical as committed YAML
  fixtures; synthetic sums `0..=240` are verified directly on the emitted codeword branch in
  `evm/gen.py` and on `LeanXmssReference.isCodeword` in
  `evm/test/helpers/CodewordCheckConformance.sol`.
- Very large wrong-length signatures (`+65,536` B) are tested across all conformance suites
  (`evm/test/helpers/VerifierConformance.sol`), and `262,144`-byte wrong-length signatures are tested
  on the standalone ABI dispatcher (`evm/test/StandaloneConformance.t.sol`).
- Out-of-domain leaf indices `e >= 2^32` are tested in both the Lean 4 and Python oracles; negative
  `e` is tested in the Python oracle (Lean's `Spec.verify` takes a `Nat`).
- All seeds and keys in `vectors/` are public test data derived from public labels and must never
  be used for production signing.
