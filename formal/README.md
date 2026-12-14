# Lean4 proofs

To review the formally verified proofs, read the following three folders:

| Folder | Content |
|---|---|
| [`Statements/`](Statements) | The high-level theorems (see below) of leanXMSS. |
| [`Model/`](Model) | The random permutation model, what a stateful signature scheme is, correctness, strong unforgeability, the costs of the honest parties. |
| [`Scheme/`](Scheme) | The specification of leanXMSS, and the specs of Keccak-f, Keccak-256 and SHAKE256 (`Keccak.lean`, `Shake.lean`). |

Reviewing `Statements/` and `Model/` shows that there is a scheme with the properties of the theorems. Reviewing
`Scheme/` tells you which scheme that is.

## Theorems

### Security and correctness

- `security` (`Statements/Security.lean`): proof of strong unforgeability (SUF-CMA) in the random permutation
  model, at 143 bits, for any contiguous leaf range `r : Spec.LeafRange` (full `2^32`-leaf keys and pruned keys
  alike) chosen adaptively by the adversary before key generation. The adversary may query `π` and `π⁻¹` before
  choosing the range, then receives the public key for a freshly sampled seed, chooses the leaf index of each
  signing request (never twice the same), and may forge at any leaf index below `2^32` (active or pruned). See
  below for nuances on the bit-security notion.
- `correctness` (`Statements/Correctness.lean`): for any seed, contiguous leaf range `r : Spec.LeafRange`,
  active leaf index (`r.contains`), and message chosen adaptively by the adversary, the signer returns a valid
  signature, except with negligible probability.

### Performance

- `fixedCosts` (`Statements/Costs.lean`): worst-case costs of key generation (`Spec.keygenCalls r` for any
  leaf range `r : Spec.LeafRange`) and of verification (112, for any leaf index below `2^32`).
- `signingCost` (`Statements/Costs.lean`): worst-case cost of signing a message at an active leaf index
  (`r.contains`) for a leaf range `r` and index chosen adaptively by an adversary (13,214,408 calls of `π`),
  except with negligible probability.

### Modeling

- `randomPermutationModelEquiv` and `randomPermutationModelEquiv_prEvent` (`Statements/RandomPermutationModel.lean`):
  proof that the random permutation model of `Model/RandomPermutationModel.lean` is equivalent to a uniformly random
  bijection of `KeccakState` drawn at the start.

## Defining bits of security

Bit security of hash-based signatures depends on which calls count as the adversary's work. For this, see Kudinov,
Wagner and Wambsgans, [*The Exact Bit Security of Hash-Based Signatures*](https://eprint.iacr.org/2026/2626). Our
definition is their *Definition 5*.

Our SUF-CMA proof uses their counting mode `{q_H, q_Ver}`: `q` counts the adversary's calls to the random permutation
oracle (`π` and `π⁻¹`), and also the 112 calls to `π` that are needed to verify the forgery (see `QueryKind`). In their
most conservative mode, `{q_H}`, our bound becomes `(q + 112) / 2^143`.

## Check

```sh
lake exe cache get    # Mathlib's prebuilt files
lake build            # every proof
```

The build also runs `AxiomsCheck.lean` (the theorems, and every module `leanXMSS.lean` imports, use only
`propext`, `Classical.choice` and `Quot.sound`), `StatementsCheck.lean` (the statements and the definitions they
are stated with are the ones written there) and the known answers of `Tests/` (`Tests/Spec.lean` signs once with
the interpreted Keccak-f: about 8 minutes).

The security proof is adapted from leanVM's `formal/lean_xmss`, and parts of the Keccak and permutation models
from leanVM's `formal/`.
