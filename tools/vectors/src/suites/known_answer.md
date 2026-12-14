# Test format: leanXMSS verification, curated known-answer cases

Check a signature of a 40-byte message at an explicit `uint32` leaf index under a public key.

The 12 cases here are built from the curated known-answer witness in
`tools/vectors/fixtures/known_answer/`, matching `formal/Tests/Spec.lean` (`lowPublicKey` and
`lowSignature`).

## Test case format

```yaml
input:
  public_key: Bytes40 -- the public key (`root || P`)
  leaf_index: uint32 -- canonical unsigned decimal leaf index
  message: Bytes40 -- the message
  signature: Bytes2260 -- `R || values[80] || path[32]`
output: bool -- whether the signature verifies
```

## Families and cases

There are 12 cases across three families (`valid`, `changed_byte`, `digit_sum`):

- `valid`: `verify_valid` is the known answer for seed `S[i] = (0x80 + i) mod 256` under the
  pruned key over `0..=1023` at `leaf_index = 612` (`0x00000264`) and
  `message[i] = (0x21 + i) mod 256`. On every run the generator re-signs from `S` against the
  pinned root and path (verifying counter `7` and all 80 chain values).
- `changed_byte` (9 cases): `verify_reject_<part>` flips a single bit of one field of
  `verify_valid`: `leaf_index`, `randomizer`, `first_chain_value`, `last_chain_value`,
  `first_path_node`, `last_path_node`, `root`, `public_param`, or `message`.
- `digit_sum` (2 cases): `verify_reject_digit_sum_159` and `verify_reject_digit_sum_161` open
  the same one-time key at leaf `612` (`0x00000264`) for the first randomizers from zero with
  digit sums 159 (`62,805`) and 161 (`66,473`) while preserving the Merkle path to the root.
  These two exact paths are the only permitted exceptions to the generator's one-time-key
  single-digest rule.
