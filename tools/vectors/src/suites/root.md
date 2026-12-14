# Test format: leanXMSS verification, the comparison of the root

Check a signature of a 40-byte message at an explicit `uint32` leaf index under a public key.
Every case tests root comparison, intermediate path nodes, child order, XOR-folded root errors,
or zero-root early exits (`output: false`).

## Test case format

```yaml
input:
  public_key: Bytes40 -- `root || P`
  leaf_index: uint32 -- explicit leaf index
  message: Bytes40 -- the message
  signature: Bytes2260 -- 2,260 bytes except the three size cases in `zero_root_early_exit`
output: bool -- false in every case
```

## Cases

There are 160 cases across nine families:

| Family | Count | Description |
| --- | ---: | --- |
| `zero_root_early_exit` | 4 | Zero root paired with `not_codeword` or signature lengths `0`, `2259`, `2261` (`fails: ["size"]`) |
| `zero_root` | 3 | All-zero 20-byte root with a codeword-passing signature |
| `zero_key` | 1 | All-zero 40-byte key with a codeword-passing signature |
| `changed_bit` | 30 | Single bit flipped in the reached root while keeping a valid codeword under the wrong root |
| `folded_halves` | 5 | Identical XOR differences across 10-byte halves, 5-byte quarters, or every byte of the root |
| `swapped_children` | 12 | Reached root when children at level 1, 16, 17, or 32 are hashed in opposite order (across 3 leaves) |
| `value_on_the_way` | 99 | Intermediate `leaf_hash`, `node_01`..`node_31`, or `last_sibling` placed in `pk.root` (across 3 leaves) |
| `swapped_halves_of_key` | 3 | `P || root` in place of `root || P` |
| `refilled` | 3 | Fresh siblings under the root of an older path |
