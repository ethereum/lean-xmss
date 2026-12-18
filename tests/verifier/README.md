# Verifier agreement

Run the same public key, message and signature through Lean's
`Spec.verify`, the Python reference in `evm/xmss.py` and the runtime in
`evm/bytecode/leanxmss.hex`. The Ethereum execution specs (Prague) run the
bytecode locally. A revert or an unexpected return word fails the test.

The executable imports six fixtures from `formal/Tests/Spec.lean`. Three
pass, two fail the digit sum and one fails only the final root check.
These give deterministic controls for both rejection paths.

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
(cd formal && lake exe cache get && lake build Tests.Spec)
cd tests/verifier
python3.12 -m venv .venv
. .venv/bin/activate
python3 -m pip install ethereum-execution==2.20.0
lake exe verifier
```

The formal build runs the existing known-answer tests and can take several
minutes. The separate Lake package shares its dependency cache and adds
Hedgehog only to the test executable. No node or RPC endpoint is needed.

CI runs the fixtures and 20 generated examples. For a longer run use
`lake exe verifier 100`. At 100 examples or more, at least 10% each must
have even indices, odd indices and indices in the upper half of the tree.

On failure Hedgehog tries smaller inputs. To replay a generated case,
copy the size and two seed numbers from its `recheck` line in that order.
For example:

```sh
HEDGEHOG_ONLY=generated HEDGEHOG_RECHECK="10 42 17" lake exe verifier
```
