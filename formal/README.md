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

- `security` (`Statements/Security.lean`): proof of single-user strong unforgeability (SUF-CMA) in the random
  permutation model, at 143 bits in the mode `{direct, verifier}`. The adversary chooses the leaf index of each signing
  request; a run that requests one leaf index twice is a loss.
- `multiUserSecurity` (`Statements/Security.lean`): generic multi-user SUF-CMA for up to `2^k` users at `143 - k` bits
  in the mode `{direct, keygen, signer, verifier}` (guessing reduction from single-user security; because `keygen` costs
  `237 · 2^32` calls of `π` per user, this generic bound is vacuous at `2^k` users for `k ≥ 52`).
- `multiUserSecuritySignMode` (`Statements/Security.lean`): direct tight multi-user SUF-CMA for up to `2^40` users at
  142 bits in the mode `{direct, sign, verifier}`. In the multi-user game, index reuse is forbidden for the target user
  of the forgery (`NoTargetIndexReused`); reuse on other users is permitted.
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

## Defining bits of security

Bit security of hash-based signatures depends on which calls count as the adversary's work. For this, see Kudinov,
Wagner and Wambsgans, [*The Exact Bit Security of Hash-Based Signatures*](https://eprint.iacr.org/2026/2626). Our
definition follows their *Definition 5*, with the bound on the work as part of the event.

Our single-user SUF-CMA proof (`security`) uses their counting mode `{q_H, q_Ver}` (`{direct, verifier}`): `q` counts
the adversary's calls to the random permutation oracle (`π` and `π⁻¹`), and also the 112 calls to `π` that are needed to
verify the forgery (see `QueryKind`). In their most conservative mode, `{q_H}`, our single-user bound becomes
`(q + 112) / 2^143`. Our tight multi-user proof (`multiUserSecuritySignMode`, up to `2^40` users at 142 bits) uses
`{direct, sign, verifier}`, which additionally counts each signing request as 1 unit of work (`q_S`) to cap the total
signer calls entering the sponge transfer, while `multiUserSecurity` (up to `2^k` users at `143 - k` bits) uses
`{direct, keygen, signer, verifier}`.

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
