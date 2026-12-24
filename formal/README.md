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

A key may be pruned to the leaf indices below `2^b`, for `b ≤ 32` (`Spec.scheme b`; `b = 32` is the whole tree): it
generates the `2^b` one-time keys of those leaf indices and the tree above them, and at each level `z` from `b` up
replaces the subtree beside them (node `1` of level `z`) by a surrogate, `SHAKE256(P ‖ A(8, 0, z, 1) ‖ S)` read to 20
bytes. Its derivation of `P` binds its last leaf index `2^b − 1`, and its signer refuses the leaf indices from `2^b` up.
The verifier is the same for every `b`. No other pruning makes a leanXMSS key: a key over any other range of leaf
indices, whose signatures the verifier also accepts, serves only to make test vectors.

**One key per seed.** A seed generates one key, at one pruning `b`. The application must never generate a second key
from a seed it has used, whatever the pruning: in particular it must not use a seed for `b = 20` and later the same
seed for `b = 21` to extend the key. To sign at more leaf indices, it generates a new key from a fresh, uniformly
random seed. The theorems sample an independent seed for every key and prove nothing about two keys of one seed
(see [`SECURITYMODEL.md`](SECURITYMODEL.md#one-key-per-seed)).

- `unforgeability` (`Statements/Security.lean`): for any fixed `b`, proof of strong unforgeability (SUF-CMA) in the
  random permutation model, at 159 bits, for one user with a key pruned at `b`. The adversary chooses the leaf index
  of each signing request; a forgery for a user to which it requested one leaf index twice does not win. See
  [`SECURITYMODEL.md`](SECURITYMODEL.md) for nuances on the bit-security notion.
- `unforgeabilityMultiUser` (`Statements/Security.lean`): for any fixed `b`, strong unforgeability for the multi-user
  setting, at 158 bits for up to `2^40` users, all with keys pruned at `b` (see [`SECURITYMODEL.md`](SECURITYMODEL.md)
  for more details, and for users with different prunings).
- `qrpmUnforgeability` and `multiUserQrpmUnforgeability` (`Statements/QuantumSecurity.lean`): for any fixed `b`,
  proofs of single-user and multi-user (up to `2^40` users, all pruned at `b`) strong unforgeability in the quantum
  random permutation model (QRPM). The adversary can choose the width of each round adaptively. The
  bounds apply at every depth and total work budget `q` (sum of round widths), with a `1/2` guarantee
  when `depth ≤ 2^40` and `q ≤ 2^111`. The separate signing budgets of `2^32` and `2^72` requests cover every
  leaf of every key. See [`SECURITYMODEL.md`](SECURITYMODEL.md#quantum-adversaries).
- `correctness` (`Statements/Correctness.lean`): for any fixed `b`, a seed, a leaf index below `2^b` and a message, the
  signer returns a valid signature, except with negligible probability.

### Performance

- `fixedCosts` (`Statements/Costs.lean`): worst-case costs of key generation (`266 · 2^b + 2 · (32 − b)` calls of
  `π`) and of verification (126).
- `signingCost` (`Statements/Costs.lean`): worst-case cost of signing a message at a leaf index that an adversary
  chooses, except with negligible probability, for any fixed `b`.

### Modeling

- `randomPermutationModelEquiv` and `randomPermutationModelEquiv_prEvent` (`Statements/RandomPermutationModel.lean`):
  proof that the random permutation model of `Model/RandomPermutationModel.lean` is equivalent to a uniformly random
  bijection of `KeccakState` drawn at the start.

## Security model

The classical and quantum security games (with several users and leaf indices), the definition of bits of security, the
multi-user theorems and what the theorems do not cover are explained in [`SECURITYMODEL.md`](SECURITYMODEL.md). The
model follows leanSPHINCS, except that the signing oracle also takes a leaf index, and a forgery for a user to which the
adversary requested one leaf index twice does not win. Both the classical and quantum theorems hold for every pruning
`b`, with all users pruned at the same `b` (for users with different prunings, see *Users with different prunings*).

## Check

```sh
lake exe cache get    # Mathlib's prebuilt files
lake build            # every proof
lake comparator       # sandboxed statement, axiom, and kernel check against Challenge.lean (needs bwrap)
```

The build also runs `AxiomsCheck.lean` (the theorems, and every module `leanXMSS.lean` imports, use only
`propext`, `Classical.choice` and `Quot.sound`), `StatementsCheck.lean` (the statements and the definitions they
are stated with are the ones written there) and the known answers of `Tests/` (`Tests/Spec.lean` signs once with
the interpreted Keccak-f: about 7 minutes).

`Challenge.lean` (configured by `comparator.json`) states all 9 headline theorems using only `Model/` and
`Scheme/Spec.lean`, with no `Proof/` imports. Running `lake comparator` independently verifies in a `bwrap`
sandbox that `leanXMSS` proves those exact statements using only `[propext, Quot.sound, Classical.choice]`,
closing `lake build`-only gaps such as `debug.skipKernelTC` or instance/delaborator overrides in `Proof/`.

The security proof is adapted from leanVM's `formal/lean_xmss`, the quantum random permutation model infrastructure
from `lean-sphincs`, and parts of the Keccak and permutation models from leanVM's `formal/`.
