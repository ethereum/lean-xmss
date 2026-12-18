# Verifier agreement

Run the same public key, message and signature through Lean's
`Spec.verify`, the Python reference in `evm/xmss.py` and the runtime in
`evm/bytecode/leanxmss.hex`. The Ethereum execution specs (Prague) run the
bytecode locally. A revert or an unexpected return word fails the test.

Replay all 333 [verification vectors](../../vectors/README.md). Check
the expected result and the number of EVM hash calls on each path.

| Path | Cases | Keccak calls per case |
| --- | ---: | ---: |
| Invalid length | 19 | 0 |
| Invalid digit sum | 71 | 1 |
| Root mismatch | 134 | 114 |
| Accepted | 109 | 114 |

[Hedgehog](https://github.com/hedgehogqa/lean-hedgehog) generates a leaf
index, a message and a bit position. The Python signer makes a test key
pruned to that leaf. Every example checks all three cases.

| Signature | Expected answer | EVM Keccak calls |
| --- | --- | ---: |
| Original | Accept | 114 |
| Missing the last byte | Reject | 0 |
| One changed sibling bit | Reject | 114 |

A changed sibling leaves the message digest intact. Requiring all 114
hashes catches an early rejection even when the verdict is correct.
The test also feeds the EVM hash inputs through Lean's Keccak sponge and
compares every permutation input with the trace of `Spec.verify`. This
assumes the verifier hashes in specification order.

## Differential checks

Hedgehog chooses the leaf, message, seed, public parameter, digit sum,
bit positions, chain and chunk indices. Each draw produces 18 cases.

- Sign with a pruned key and construct a second valid signature.
- Violate only the digit sum or only the claimed root.
- Change a signature bit, chain value, chunk order, key bit or message bit.
- Try nine malformed lengths, including three empty arguments together.

The Python [replay helper](../../scripts/verifier_replay.py) constructs
these cases deterministically. It compares the native Lean oracle with
Python on the verdict, failure reasons, digit sum and reconstructed root.
Foundry checks the return word, gas bounds and replay count. Lean and
EELS then check the permutation inputs as above. Shrinking repeats these
checks, including Foundry, for each candidate.

The windows property signs eight consecutive leaves at each of four
boundaries near zero, 2^16, 2^31 and 2^32. It runs the same checks.

## Run

From the repository root with elan, Foundry and Python 3.12 installed:

```sh
(cd formal && lake exe cache get && lake build verify-vectors)
cd tests/verifier
python3.12 -m venv .venv
. .venv/bin/activate
python3 -m pip install pycryptodome==3.23.0 ethereum-execution==2.20.0
lake exe verifier 20 6
```

Only this test package depends on Hedgehog. It shares the formal
dependency cache. No node or RPC endpoint is needed.

## CI and replay

The first argument counts generated signature triples. The second
counts differential batches. Each run also checks the corpus and windows.

| Run | Vectors | Triples | Batches | Windows | Total cases |
| --- | ---: | ---: | ---: | ---: | ---: |
| PR | 333 | 20 | 6 | 32 | 533 |
| Nightly | 333 | 100 | 43 | 32 | 1,439 |

At 100 generated triples or more, at least 10% each must have even
indices, odd indices and indices in the upper half of the tree.

Set `LEANXMSS_SEED` to the exact seed string from CI to repeat a run.
The PR job uses the commit SHA prefixed with `0x`. Nightly uses the
same seed string as Foundry. Each property derives its own seed from
the string and property name. Use `HEDGEHOG_ONLY` to select `vectors`,
`generated`, `differential` or `windows`.

```sh
LEANXMSS_SEED=0xdeadbeef lake exe verifier 100 43
```

On failure Hedgehog tries smaller inputs. To replay a generated case,
copy the size and two seed numbers from its `recheck` line in that order.
For example:

```sh
HEDGEHOG_ONLY=generated HEDGEHOG_RECHECK="10 42 17" lake exe verifier
```
