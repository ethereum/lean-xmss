# Test format: leanXMSS verification, signatures that verify

Check a signature of a 40-byte message at an explicit `uint32` leaf index under a public key.
Every case here verifies (`output: true`).

## Test case format

```yaml
input:
  public_key: Bytes40 -- `root || P`
  leaf_index: uint32 -- canonical unsigned decimal leaf index
  message: Bytes40 -- the message
  signature: Bytes2260 -- `R || values[80] || path[32]`
output: bool -- true in every case
```

All byte fields are lowercase even-length `0x`-prefixed hex strings in single quotes, with fields
in exact order and a trailing LF newline. `cases.json` (`version: 1`) lists every case across all
10 suites with its `path`, `suite`, `family`, `leaf`, `key`, `output`, `fails`, and optional `base`.

## Keys

| `key` | Meaning |
| --- | --- |
| `pruned` | Pruned key (`keygen_range`) built over the single leaf of the case |
| `range` | Pruned key built over a range of leaves shared across cases |
| `built` | Constructed directly from explicit `OneTimeKey` chain starts and siblings |

## Cases

There are 233 cases across 14 families:

| Family | Leaves | Count | Key |
| --- | --- | ---: | --- |
| `bit` | `2^k` (`bit_<k>`) | 32 | `pruned` |
| `all_but_bit` | `~2^k` (`all_but_bit_<k>`) | 32 | `pruned` |
| `low_ones` | `2^k - 1` for `k = 2..=30` | 29 | `pruned` |
| `high_ones` | `2^32 - 2^k` for `k = 2..=30` | 29 | `pruned` |
| `named` | 16 structured patterns (`leaf_<hex>`) including `0`, `0xffffffff`, `0xa5c37e19` | 16 | `pruned` |
| `drawn` | 32 pseudo-random unique leaves | 32 | `pruned` |
| `arms_leaf0` | `0`, completing all 320 `(chain, digit)` pairs at leaf 0 | 25 | `pruned` |
| `range` | 16 leaves in `0..=0xffff` under one key | 16 | `range` |
| `top_split` | `0x7fffffff` and `0x80000000` under one key | 2 | `range` |
| `unusual_bytes` | All-zero / all-`0xff` fields, zero last sibling, siblings equal to nodes | 11 | `built` |
| `zero_in_root` | Root starting or ending with a zero byte | 2 | `built` |
| `digest_byte` | `digest_byte_40` containing digest byte `0x40` | 1 | `built` |
| `from_starts` | Signatures built from chain starts at the three base leaves | 3 | `built` |
| `refilled` | Built with fresh drawn siblings under the root they reach | 3 | `built` |

Together, the first 6 families cover 170 distinct leaves with distinct keys, and the suite covers
all 320 `(chain, digit)` arms at leaf 0 and across nonzero leaves.
