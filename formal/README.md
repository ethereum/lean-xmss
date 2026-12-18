# Lean4 proofs

To review the formally verified proofs, read the following three folders:

| Folder | Content |
|---|---|
| [`Statements/`](Statements) | The high-level theorems (see below) of leanXMSS. |
| [`Model/`](Model) | The classical and quantum random permutation models, what a stateful signature scheme is, correctness, strong unforgeability, the costs of the honest parties. |
| [`Scheme/`](Scheme) | The specification of leanXMSS, and the specs of Keccak-f, Keccak-256 and SHAKE256 (`Keccak.lean`, `Shake.lean`). |

Reviewing `Statements/` and `Model/` shows that there is a scheme with the properties of the theorems. Reviewing
`Scheme/` tells you which scheme that is.

## Theorems

### Security and correctness

- `security` (`Statements/Security.lean`): proof of classical strong unforgeability (SUF-CMA) in the random
  permutation model, at 159 bits. The adversary chooses the leaf index of each signing request; a run that requests one
  leaf index twice is a loss. See [`SECURITYMODEL.md`](SECURITYMODEL.md) for nuances on the bit-security notion.
- `qrpmUnforgeability` and `multiUserQrpmUnforgeability` (`Statements/QuantumSecurity.lean`): proofs of single-user
  and multi-user (up to `2^40` users) strong unforgeability in the quantum random permutation model (QRPM) against
  parallel coherent `π`/`π⁻¹` adversaries, with closed-form `(P, q)` bounds and a `1/2` guarantee at `q ≤ 2^40`,
  `P * q ≤ 2^109`. See [`SECURITYMODEL.md`](SECURITYMODEL.md).
- `correctness` (`Statements/Correctness.lean`): for a seed, a leaf index and a message, the signer returns a valid
  signature, except with negligible probability.

### Performance

- `fixedCosts` (`Statements/Costs.lean`): worst-case costs of key generation and of verification.
- `signingCost` (`Statements/Costs.lean`): worst-case cost of signing a message at a leaf index that an adversary
  chooses, except with negligible probability.

### Modeling

- `randomPermutationModelEquiv` and `randomPermutationModelEquiv_prEvent` (`Statements/RandomPermutationModel.lean`):
  proof that the random permutation model of `Model/RandomPermutationModel.lean` is equivalent to a uniformly random
  bijection of `KeccakState` drawn at the start.

## Security model

The classical and quantum security games, the definition of bits of security, and the multi-user quantum counting mode
are explained in [`SECURITYMODEL.md`](SECURITYMODEL.md).

## Check

```sh
lake exe cache get    # Mathlib's prebuilt files
lake build            # every proof
```

The build also runs `AxiomsCheck.lean` (the theorems, and every module `leanXMSS.lean` imports, use only
`propext`, `Classical.choice` and `Quot.sound`), `StatementsCheck.lean` (the statements and the definitions they
are stated with are the ones written there) and the known answers of `Tests/` (`Tests/Spec.lean` signs once with
the interpreted Keccak-f: about 7 minutes).

The security proof is adapted from leanVM's `formal/lean_xmss`, the quantum random permutation model infrastructure
from `lean-sphincs`, and parts of the Keccak and permutation models from leanVM's `formal/`.
