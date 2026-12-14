# Test format: leanXMSS verification, under the shared known-answer key

Check a signature of a 40-byte message at an explicit `uint32` leaf index under the pruned
known-answer public key (`seed[i] = (0x80 + i) mod 256`, leaf range `0..=1023`).

## Test case format

```yaml
input:
  public_key: Bytes40 -- pruned known-answer public key (`0..=1023`)
  leaf_index: uint32 -- explicit leaf index (`612` or `613`)
  message: Bytes40 -- the message
  signature: Bytes2260 -- `R || values[80] || path[32]`
output: bool -- true for `next_leaf`, false for `two_signatures`
```

## Cases

There are 9 cases across two families:

- `next_leaf` (1 case): `leaf_00000265` signs under the adjacent sibling leaf `613` (`0x00000265`,
  verified at counter `179,963`, hashing to `verify_valid`'s `path[0]` and sharing siblings
  `1..31`).
- `two_signatures` (8 cases): transplants `path`, `chain_values`, `randomizer`, or explicit
  `index` in both directions between `verify_valid` (`612` = `0x00000264`) and `leaf_00000265`
  (`613` = `0x00000265`).
