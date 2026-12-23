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
| Pruned keys      | Only `[0, 2^b)`, `b ≤ 32`: no other range makes a leanXMSS key             |
| One key per seed | Never generate two keys from one seed, not even with different `b`         |
| Signature        | 2,264 B (4-byte leaf index first)                                          |
| Keys             | 40 B public key, 32 B secret seed                                          |
| Message          | 40 B                                                                       |
| EVM runtime      | 780 B (798 B initcode, geas `shanghai`, standard Solidity ABI)             |
| EVM execution    | ~19.8k gas on Prague (warm call, 19,799–19,845 measured; 114 Keccak-256 calls) |
| EVM calldata     | 2,596 B                                                                    |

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
| Compare the verifiers      | [tests/verifier](tests/verifier/) (Lean, Python and EVM)       |
| Run canonical test vectors | [vectors/README.md](vectors/README.md) (Lean-anchored corpus)  |

The Lean specification is authoritative; the Python signer and EVM verifier are
reference implementations. The standalone Geas verifier ([evm/asm/main.eas](evm/asm/main.eas))
is assembled with pinned `geas v0.3.3` via [evm/Makefile](evm/Makefile) into [evm/bytecode/](evm/bytecode/),
with typed Solidity wrappers in [evm/src/](evm/src/) and Foundry suites in [evm/test/](evm/test/).
[scripts/check.py](scripts/check.py) checks that the bytecode, wrapper, mutation controls and Lean statements agree.

## Verify

See [the verifier guide](tests/verifier/) for Python setup, differential
tests and replay. The standard checks need no pip packages.

```sh
(cd evm && make test)                                     # check Geas assembly/bytecode and run Foundry tests
(cd formal && lake exe cache get && lake build)           # Lean 4 proofs, axioms, and statement checks
(cd formal && lake comparator)                            # sandboxed statement, axiom, and kernel check (needs bwrap)
python3 scripts/check.py                                  # bytecode, wrapper, and Lean check consistency
```

## License

MIT or Apache-2.0.
