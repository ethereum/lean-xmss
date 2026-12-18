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

## Run

From the repository root with elan and Python 3.12 installed:

```sh
(cd formal && lake exe cache get && lake build Scheme.Spec)
cd tests/verifier
python3.12 -m venv .venv
. .venv/bin/activate
python3 -m pip install pycryptodome==3.23.0 ethereum-execution==2.20.0
lake exe verifier
```

This Lake package shares the formal dependency cache. Only the test
package depends on Hedgehog. No node or RPC endpoint is needed.

## CI and replay

The EVM workflow runs all vectors and 20 generated examples on each PR.
The nightly workflow runs all vectors and 100 examples. Both share the
Lean build with the three-way Foundry tests. At 100 examples or more,
at least 10% each must have even indices, odd indices and indices in
the upper half of the tree.

To run just one group, set `HEDGEHOG_ONLY=vectors` or
`HEDGEHOG_ONLY=generated`. For the nightly count use `lake exe verifier 100`.
The nightly workflow seed controls Foundry and the Python generator.
Hedgehog prints its own replay values.

On failure Hedgehog tries smaller inputs. To replay a generated case,
copy the size and two seed numbers from its `recheck` line in that order.
For example:

```sh
HEDGEHOG_ONLY=generated HEDGEHOG_RECHECK="10 42 17" lake exe verifier
```
