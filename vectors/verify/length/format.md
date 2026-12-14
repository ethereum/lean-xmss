# Test format: leanXMSS verification, a field of another size

Check a signature of a 40-byte message at an explicit `uint32` leaf index under a public key,
where a byte field has a length other than `(40, 40, 2260)`.
Under `formal/Scheme/Spec.lean` (`Perm Bool`) and `evm/xmss.py`, size mismatches return
`output: false` with `fails: ["size"]`.

## Test case format

```yaml
input:
  public_key: Bytes -- 40 bytes except key-length cases
  leaf_index: uint32 -- canonical unsigned decimal leaf index
  message: Bytes -- 40 bytes except message-length cases
  signature: Bytes -- 2,260 bytes except signature-length cases
output: bool -- false in every case
```

## Cases

There are 20 cases across three families:

| Family | Count | What it has |
| --- | ---: | --- |
| `shorter` | 2 | `last_sibling_zeros` truncated to `2,259` (`without_last_byte`) and `2,240` (`without_last_sibling`) bytes |
| `longer` | 11 | `leaf_00000000` extended by `1`, `20`, `32`, `256`, or `2,260` bytes of `0x00`/`0xff`, plus `signature_twice` (`4,520` bytes) |
| `key_or_message` | 7 | Key or message of `32`, `39`, or `41` bytes, plus `empty_signature` (`0` bytes) |
