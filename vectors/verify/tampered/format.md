# Test format: leanXMSS verification, a changed part

Check a signature of a 40-byte message at an explicit `uint32` leaf index under a public key.
Every case modifies one part of a verifying base case while holding `leaf_index` fixed (`output: false`).

## Test case format

```yaml
input:
  public_key: Bytes40 -- the public key
  leaf_index: uint32 -- unchanged explicit leaf index
  message: Bytes40 -- the message
  signature: Bytes2260 -- the signature
output: bool -- false in every case
```

## Cases

There are 147 cases (49 at each of the three base leaves `0`, `0xffffffff`, `0xa5c37e19`) across
eight families:

| Family | Per leaf | What changes |
| --- | ---: | --- |
| `randomizer_bit` | 2 | Low bit of first byte or high bit of last byte of `R` |
| `message_bit` | 2 | Low bit of first byte or high bit of last byte of `M` |
| `parameter_bit` | 2 | Low bit of first byte or high bit of last byte of `P` |
| `other_codeword` | 1 | Next randomizer whose digest is also a codeword (fails `root` alone) |
| `chain_value_bit` | 24 | End bits of chains 0, 1, 3, 4, 39, 40, 63, 64, 75, 76, 78, 79 |
| `sibling_bit` | 15 | End bits of levels 1, 2, 15, 16, 17, 31, 32 plus zeroed last sibling |
| `other_key` | 2 | Key from another seed or another pruned range |
| `other_message` | 1 | Another 40-byte message |
