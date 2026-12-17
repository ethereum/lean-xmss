# leanXMSS

A stateful hash-based signature scheme for Ethereum, with a Lean 4 proof of its security.

> [!WARNING]
> **Under audit.** The scheme is currently undergoing an audit and may change for security reasons. Do not use in production.

## Parameters

| Property         | Value                                                                      |
| ---------------- | -------------------------------------------------------------------------- |
| Construction     | One Merkle tree `h=32` · WOTS+C `v=80, w=4, T=160` · FIPS 205 addresses    |
| Security         | 159-bit SUF-CMA in the random permutation model                            |
| Signature limit  | 2^32 signatures, one per leaf index (stateful: never sign twice at one)    |
| Signature        | 2,264 B (4-byte leaf index first)                                          |
| Keys             | 40 B public key, 32 B secret seed                                          |
| Message          | 40 B                                                                       |
| EVM runtime      | 908 B (926 B initcode, geas `shanghai`, standard Solidity ABI)             |
| EVM execution    | ~19.9k gas on Prague (warm call, 19,845–19,891 measured; 114 Keccak-256 calls) |
| EVM calldata     | 2,596 B (2,588 B unpadded)                                                 |

A cold call from another contract adds 2,500 gas on Prague. On Glamsterdam,
[EIP-8038](https://eips.ethereum.org/EIPS/eip-8038#parameters) raises that surcharge to 2,900 gas
(3,000 cold versus 100 warm).

## Start here

| Task                       | Read                                                           |
| -------------------------- | -------------------------------------------------------------- |
| Implement the scheme       | [formal/Scheme/Spec.lean](formal/Scheme/Spec.lean) (normative) |
| Check the security claims  | [formal/README.md](formal/README.md)                           |
| Verify signatures on chain | [evm/README.md](evm/README.md) (reference verifier)            |
| Produce signatures         | [evm/xmss.py](evm/xmss.py) (Python reference signer)           |
| Run canonical test vectors | [vectors/README.md](vectors/README.md) (Lean-anchored corpus)  |

The Lean specification is authoritative; the Python signer and EVM verifier are
reference implementations. The standalone Geas verifier ([evm/asm/main.eas](evm/asm/main.eas))
is assembled with pinned `geas v0.3.3` via [evm/Makefile](evm/Makefile) into [evm/bytecode/](evm/bytecode/),
with typed Solidity wrappers in [evm/src/](evm/src/) and Foundry suites in [evm/test/](evm/test/).
[scripts/check.py](scripts/check.py) checks that the bytecode, wrapper, vectors, semantic mutation pins, and Lean statement checks stay consistent.

## Verify

```sh
(cd evm && make test)                                 # check Geas assembly/bytecode and run Foundry suites
(cd formal && lake exe cache get && lake build)       # Lean 4 proofs, axioms, and statement checks
(cd formal && lake build verify-vectors)              # compile Lean 4 vector oracle over Scheme.Spec
formal/.lake/build/bin/verify-vectors vectors/verify/ # verify 333 canonical vectors against Lean 4 Spec
python3 scripts/check.py                              # bytecode, wrapper, vectors, mutants, and formal/BUILT
python3 scripts/trace_check.py                        # 114-Keccak runtime trace equivalence
python3 evm/scripts/semantic_mutants.py               # 69 targeted semantic bytecode mutation controls
python3 scripts/diff_fuzz.py --seed 0x12345678 --count 32 # seeded 3-way Lean 4 / Python / EVM diff fuzzing
```

After changing anything under `formal/` (or rebasing across formal changes), rebuild with `(cd formal && lake build)` and refresh `formal/BUILT` from the repo root via `python3 scripts/check.py --built`.

## License

MIT or Apache-2.0.
