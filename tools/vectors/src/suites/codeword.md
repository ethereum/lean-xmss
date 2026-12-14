# Test format: leanXMSS verification, digests that are not codewords

Check a signature of a 40-byte message at an explicit `uint32` leaf index under a public key.
Every case here reaches the public key's root and fails only the codeword sum check (`T = 160`,
`output: false`, `fails: ["codeword"]`).

## Test case format

```yaml
input:
  public_key: Bytes40 -- the public key
  leaf_index: uint32 -- canonical unsigned decimal leaf index
  message: Bytes40 -- the message
  signature: Bytes2260 -- signature whose digest sum != 160
output: bool -- false in every case
```

## Cases

There are 22 cases across five families:

| Family | Sums | Leaves | Target bug |
| --- | --- | --- | --- |
| `off_by_one` | 159, 161 | 0, `0xffffffff`, `0xa5c37e19` | `>=` / `<=` or off-by-one constant (161 also isolates bit 0) |
| `bit_of_sum` | 162, 164, 168, 128 | 0, `0xa5c37e19` | Bits 1, 2, 3, or 5 of sum ignored (`160 ^ {2,4,8,32}`; 128 = 160 mod 32) |
| `low_bits_of_sum` | 96, 144 | 0, `0xa5c37e19` | Sum compared modulo 64 or 16 |
| `steps` | 80 | 0, `0xa5c37e19` | Step count (`240 - 160`) summed instead of digits |
| `wrong_constant` | 100 | 0, `0xa5c37e19` | Wrong target sum constant (`100` vs `160`) |

Sums requiring bits 4, 6, or 7 alone (`176`, `224`, `32`) are impractical to search in CI and are
covered directly by exhaustive unit tests on the codeword predicate (`0..=240`).
