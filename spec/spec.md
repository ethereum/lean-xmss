# leanXMSS

TBD

## Sizes

| Item        | Size                                                                  |
|-------------|-----------------------------------------------------------------------|
| Public key  | 36 bytes (an 18-byte root, then an 18-byte public parameter)          |
| Private key | 32 bytes (a random seed), plus a cache of the tree                    |
| Message     | 36 bytes (all messages have this length)                              |
| Signature   | 1,890 bytes (randomizer, 72 chain values, 32 path nodes)              |

## Functions

```
keygen(seed)                                       -> (public_key, private_key)
sign(private_key, leaf_index, message)             -> signature
verify(public_key, leaf_index, message, signature) -> true or false
```

- `keygen`: `seed` is 32 random bytes. It hashes all `2^32` one-time keys.
- `sign`: `leaf_index` is below `2^32`; the caller must never sign at one leaf index twice. The same key,
  leaf index and message always give the same signature.
- `verify`: returns `false` if `leaf_index` is not below `2^32`, a length is wrong, or the signature is not valid.
