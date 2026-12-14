# Test format: leanXMSS verification, one byte repeated

Check a signature of a 40-byte message at an explicit `uint32` leaf index under a public key.
Both cases fill every byte of key, message, and signature (and the explicit `leaf_index`) with
the same byte value (`output: false`, `fails: ["codeword", "root"]`).

## Test case format

```yaml
input:
  public_key: Bytes40 -- all 0x00 or all 0xff
  leaf_index: uint32 -- 0 or 4294967295
  message: Bytes40 -- all 0x00 or all 0xff
  signature: Bytes2260 -- all 0x00 or all 0xff
output: bool -- false in both cases
```

## Cases

The single family `same_byte` has two cases:

- `zeros`: all `0x00` bytes with `leaf_index = 0`.
- `ones`: all `0xff` bytes with `leaf_index = 4294967295` (`0xffffffff`).
