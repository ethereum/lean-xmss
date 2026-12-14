# Test format: leanXMSS verification, another leaf index

Check a signature of a 40-byte message at an explicit `uint32` leaf index under a public key.
Every case here takes a verifying case and modifies only `leaf_index`, holding the 2,260-byte
signature unchanged (`output: false`).

## Test case format

```yaml
input:
  public_key: Bytes40 -- the public key
  leaf_index: uint32 -- modified explicit leaf index
  message: Bytes40 -- the message
  signature: Bytes2260 -- unchanged signature from base case
output: bool -- false in every case
```

## Cases

There are 97 cases across two families:

| Family | Count | What changes |
| --- | ---: | --- |
| `changed_bit` | 96 | Bit `k` (`0..32`) flipped in explicit `leaf_index` at the three base leaves (`0`, `0xffffffff`, `0xa5c37e19`) |
| `reversed_bytes` | 1 | Byte-swapped `leaf_index` in `reversed_leaf_01020304` (`0x01020304` -> `0x04030201`) |

Because `BE_32(leaf_index)` enters the message digest, changing `leaf_index` causes both the
codeword check and root comparison to fail.
