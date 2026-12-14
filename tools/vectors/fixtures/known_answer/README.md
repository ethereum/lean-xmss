# Curated known-answer witness

This directory holds the pinned known-answer test (KAT) witness for leanXMSS
(`n = 20`, `h = 32`, `w = 4`, `v = 80`, `T = 160`) with explicit `uint32 leaf_index`
and `2,260`-byte signatures (`R || values[80] || path[32]`).

## Provenance

- Source: `formal/Tests/Spec.lean` (`lowPublicKey` and `lowSignature`), generated from
  the public test seed `S[i] = (0x80 + i) mod 256` (`i = 0..32`) with pruned key
  `keygen_range(S, 0, 1023)`.
- Valid case (`known_answer.hex`):
  - `public_key` (40 B): `0e61665e8237e574498b7d1612dcaaa81ca3b79e249b3f5c33cb7304617e77b817102e1ce1ee1322`
  - `leaf_index`: `612` (`0x00000264`)
  - `message` (40 B): `m[i] = (0x21 + i) mod 256`
  - `signature` (2,260 B): `R || values[80] || path[32]`
- Rejects (`known_answer_rejects.hex`): 9 single-byte/index corruptions plus
  the 2 off-sum re-openings (`digit_sum_159` at counter `62,805` and
  `digit_sum_161` at counter `66,473`) at leaf `612` (`0x00000264`).

The vector generator keeps this curated input outside `vectors/` and validates
on every run that re-signing `S` at leaf `612` reproduces `R` (counter `7`) and
all 80 chain values against the pinned Merkle path and root, and that the
adjacent sibling leaf `613` (`0x00000265`, counter `179,963`) hashes to
`path[0]` and verifies under the same root.
