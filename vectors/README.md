# leanXMSS Test Vectors

Canonical verification test vectors and 114-`KECCAK256` byte-layout traces for the authoritative leanXMSS specification in [`formal/Scheme/Spec.lean`](../formal/Scheme/Spec.lean).

| Property | Value |
| --- | --- |
| Construction | One Merkle tree `h = 32` · WOTS+C `v = 80, w = 4, T = 160` · FIPS 205 `ADRSc` |
| Public key | 40 bytes: `P (20) \|\| root (20)` (FIPS 205 order) |
| Message | 40 bytes |
| Signature | 2,264 bytes: `BE_32(e) (4) \|\| R (20) \|\| 80 chain values (1,600) \|\| 32 siblings (640)` |
| Context & frame | `0x00 \|\| 0x12 \|\| "leanXMSS:160-v1" \|\| 0x000000` (20 bytes) |

## Layout

| Path | Contents |
| --- | --- |
| `verify/<suite>.jsonl` | Canonical JSONL suites (one JSON object per line, `schema_version = 1`), human-readable and language-agnostic |
| `verify/corpus.bin` | Length-framed binary replay pack (`LXRV` v2) encoding all 333 cases from `verify/*.jsonl` for Foundry |
| `trace/mixed_index.json` | Step-by-step ordered 114-`KECCAK256` preimages and digests for mixed-index leaves `0x01020304` and `0x01020305` |
| `SHA256SUMS` | SHA-256 digests of every file under `verify/` and `trace/` (`cd vectors && sha256sum -c SHA256SUMS`) |

## Input Domain & Observable Outcome Matrix

`formal/Scheme/Spec.lean` accepts three arbitrary-length byte strings `(pk, m, sig)` and returns `Bool`. The standalone EVM verifier (`evm/bytecode/leanxmss.hex`, 780 B) exposes `verify(bytes calldata pk, bytes calldata message, bytes calldata sig) external pure returns (bool)` (`0xde8f50a1`), so **every corpus input is directly EVM-representable**. The verifier answers only the canonical encoding of a 40-byte key, a 40-byte message and a 2,264-byte signature; on any other length it reverts where the specification returns `false`:

| Input class | Lean 4 `Spec.verify` & Python `xmss.verify` | Direct EVM call (`evm/bytecode/leanxmss.hex`) | `ILeanXmss` / `LeanXmss.requireValidVerifier` |
| --- | --- | --- | --- |
| Valid widths (`pk=40 B`, `m=40 B`, `sig=2264 B`) & canonical ABI framing | `true` / `false` | `success=true`, `returndatasize=32`, word `== 1` or `0` | Same `bool` on pinned verifier |
| Wrong `pk` (`!= 40 B`), `message` (`!= 40 B`), or `sig` (`!= 2264 B`) length under valid Solidity ABI (including zero-offset empty args) | `false` (`["size"]`) | `success=false`, `returndatasize=0` (`REVERT`) | Reverts |
| Malformed wire framing (`callvalue != 0`, `calldatasize < 0x64`, wrong selector, out-of-bounds offset/length, or wrong total size, non-canonical offsets or dirty ABI padding) | Out of spec domain (tested in `evm/test/LeanXmssWire.t.sol`) | `success=false`, `returndatasize=0`, child gas remaining (`REVERT`) | Reverts |

## Record Schema (`schema_version = 1`)

Each line of `verify/<suite>.jsonl` is a compact JSON object:

- `schema_version`: `1`
- `id`: unique `"<suite>/<name>"`
- `suite`, `family`: suite and logical test family
- `key_kind`: `"lean_spec"` (exact fixture from `formal/Tests/Spec.lean`), `"pruned"` (single-leaf `keygen_range`), `"range"` (multi-leaf `keygen_range`), or `"built"` (keyless explicit `OneTimeKey` + sibling path). Only a key over the leaf indices `0..2^b - 1` is a leanXMSS key; the other kinds exist to test `verify`, which accepts their signatures
- `public_key`, `message`, `signature`: lowercase `0x`-prefixed hex byte strings (`leaf_index` is the big-endian `uint32` prefix `signature[0:4]`)
- `expected`: authoritative `leanXMSS.Spec.verify` Boolean
- `fails`: counterfactual diagnostic array with strict precedence:
  1. `["size"]` if `pk.length != 40`, `m.length != 40`, or `sig.length != 2264`
  2. Otherwise, independently evaluates `sum(digits)` and walks chains + Merkle path regardless of digit sum: includes `"codeword"` iff `sum != 160`, and `"root"` iff `reached_root != pk[20:40]`.
  - Invariant: `expected == (fails.length == 0)`.
- Optional witness metadata (omitted when inapplicable, never `null`):
  - `base`: source case `id` when derived from another vector
  - `expected_digit_sum`: exact expected digit sum for isolated codeword/root witnesses
  - `expected_root_xor`: exact 20-byte XOR mask `pk[20:40] ^ reached_root` for root-width & folded-slice witnesses
  - `expected_reached_root`: exact 20-byte root reached by walking chains + Merkle path
  - `counter`: pinned deterministic search counter

## Suites

| Suite | Purpose |
| --- | --- |
| `lean_spec` | Exact 6 fixtures from `formal/Tests/Spec.lean` (`low_leaf_235` matching `Spec.sign`, `high_leaf_ffffffff`, `mid_leaf_04030201`, `sum_159`, `sum_161`, `root_bit0`) — direct Lean↔EVM anchor |
| `valid` | Deduplicated leaf-index geometry (`2^k`, `~2^k`, `0x0000ffff`, byte-order & alternating patterns), shared-tree `range` and `top_split` keys, `second_randomizer`, unusual zero/`0xff` byte cases, and `from_starts` witnesses |
| `codeword` | Isolated off-sum negatives (`fails = ["codeword"]` only; chains and path genuinely climb to `pk.root`): `T ± 1`, bit flips & modulo sums of `160` (`162, 164, 168, 152, 144, 128, 96`), step count `80`, and decimal `100` |
| `root` | 75 root-comparison negatives: 69 isolated root-only (`fails = ["root"]`, sum-160 digest under altered `pk.root`: all 20 root bytes, folded slices `2×10..20×1`, `zero_root`/`zero_key`, `leaf_hash` + intermediate nodes `1..31` + `last_sibling`, `swapped_children`), plus 3 off-sum+root (`zero_root_early_exit_sum_159` and `swapped_halves_of_key`) and 3 size early-exit (`zero_root_early_exit_sig_*`) |
| `leaf_index` | All 32 single-bit flips of `sig[0:4]`, byte-reversed `0x01020304 -> 0x04030201`, and isolated on-sum wrong-index root reject (`on_sum_wrong_index_bit0`) |
| `tampered` | First-byte LSB and last-byte MSB bit flips of `R`, `P`, `m0` (bytes `0/31`), `m1` (bytes `32/39`), boundary chains across all 4 lanes & pass boundaries, boundary siblings, `last_sibling_zeros`, `other_codeword`, `other_key`, `other_message` |
| `transplant` | Chain values stepped forward (`d+1`, `3`) and backward (`d-1`), swapped chain values, swapped siblings, and parts moved between two signatures of the same key (`range` adjacent & `top_split` disjoint) |
| `length` | Truncated zero-tail signature (`2263 B`, `2244 B`), empty signature (`0 B`), longer signatures (`+1, +20, +32, +256, +2264 B`), and wrong `pk` (`0, 36, 39, 41 B`) / `message` (`0, 32, 39, 41 B`) lengths — all replayed on Lean 4 and Python, which reject, and on the EVM, which reverts |
| `degenerate` | All-`0x00` (`e = 0`) and all-`0xff` (`e = 0xffffffff`) inputs |

## Verification Commands

The Python check requires all 320 chain and digit pairs among valid
signatures and at least one with different digits at positions 3 and 4.
Use `--regenerate-check` in place of `--verify` to rebuild and compare
all files. Add `--from-scratch` to search without the pinned counters.
See the [verifier guide](../tests/verifier/) for setup.

```sh
# Check integrity and the Python reference.
(cd vectors && sha256sum -c SHA256SUMS)
python3 scripts/gen_vectors.py --verify
python3 -S scripts/gen_vectors.py --check-pure-python

# Check against the Lean specification.
(cd formal && lake exe verify-vectors ../vectors/verify/)

# Check replay, assembly slices, ABI, deployment and traces.
(cd evm && make test)
python3 scripts/trace_check.py
```

## What the Vectors Do Not Cover

- **Rare arithmetically attainable digit sums (`32`, `176`, `224`):** These sums are mathematically reachable by 80 2-bit digits (`0..240`) and catch ignoring bits 4, 6, or 7 of `T = 160`, but are too rare to hit by Keccak preimage search. They are tested exhaustively against the **actual assembled digit-sum slice** of `evm/bytecode/leanxmss.hex` in `evm/test/LeanXmssSlices.t.sol` (along with all 241 totals `0..240`, single-digit `±1` perturbations for all 80 digits, and all 256 byte values of the assembled 4-lane `%chain` dispatch).
- **Large length-wraparound signatures (`+65,536` bytes):** Committing a ~68 KB signature file is avoided; `evm/test/LeanXmssWire.t.sol` sweeps signature lengths `0..2400` plus `2264 + 256` and `2264 + 65536`.
- **Full `2^32`-leaf tree key generation:** Building a full tree requires `266 · 2^32` Keccak permutations. Verifiers observe only `P || root` and cannot distinguish pruned, range, or keyless built keys; full-key derivations and `Spec.sign` are checked in `formal/Tests/Spec.lean` and `formal/Tests/Derivations.lean`.
- **Stateful signer nonce / leaf-reuse tracking:** Verification is stateless; callers must never reuse a leaf index across two messages.
