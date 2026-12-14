# Test format: leanXMSS verification, a part in another place

Check a signature of a 40-byte message at an explicit `uint32` leaf index under a public key.
Every case moves valid hash outputs to places where they do not belong (`output: false`).

## Test case format

```yaml
input:
  public_key: Bytes40 -- the public key
  leaf_index: uint32 -- explicit leaf index
  message: Bytes40 -- the message
  signature: Bytes2260 -- the signature
output: bool -- false in every case
```

## Cases

There are 58 cases across four families:

| Family | Count | What moves |
| --- | ---: | --- |
| `walked_chain` | 24 | One chain value replaced by `next_step`, `end`, or `step_before` along the same chain |
| `swapped_chain_values` | 9 | Values of chain pairs `(0,1)`, `(0,79)`, `(39,40)` swapped at the three base leaves |
| `swapped_siblings` | 9 | Siblings of level pairs `(1,2)`, `(16,17)`, `(31,32)` swapped at the three base leaves |
| `two_signatures` | 16 | `path`, `chain_values`, `randomizer`, or explicit `index` transplanted between `range_00`/`range_01` and `top_split_0`/`top_split_1` |
