# Security model

How the security theorems of `Statements/Security.lean` and `Statements/QuantumSecurity.lean` are stated: the classical
game of `Model/SufCma.lean`, the quantum game of `Model/Quantum/SufCma.lean`, what counts as the adversary's work, and
the theorems for one and for many users. The model is that of
[leanSPHINCS](https://github.com/ethereum/lean-sphincs/blob/395169fc92c7c378aa7f39ef9c06af38a2ace67c/formal/SECURITYMODEL.md),
except that the scheme is stateful: the signing oracle takes a leaf index, and the game accounts for its reuse.

## The game

`Model/SufCma.lean` defines strong unforgeability (SUF-CMA) with several users, without corruption. With
`numUsers` users, the game samples a seed for each user and generates that user's key pair from it. The adversary
gets every public key. It can call the random permutation (`π` and `π⁻¹`, one permutation shared by all users) and
a signing oracle that takes a user, a leaf index and a message and answers with a signature of the message at that
leaf index under that user's secret key, or with nothing if the signer gives up. At the end it outputs a user, a
message and a signature. It wins if the signature verifies under that user's public key, the adversary never
requested one leaf index twice for that user, and the signing oracle never returned this signature for this user and
message (at any leaf index). The game records six counts (`QueryKind`).

| Counter | What it counts |
|---|---|
| `signingRequests` | Signing requests across all users. |
| `targetSigningRequests` (`q_Target`) | Signing requests for the user of the forgery. |
| `direct` | The adversary's own calls to `π` and `π⁻¹`. |
| `keygen` | Calls to `π` during key generation for all users. |
| `signer` | Calls to `π` made by all signers across all requests. |
| `verifier` | Calls to `π` when verifying the forgery. |

Both request counters include repeated requests and requests that return no signature.

### Leaf indices

The scheme is stateful: the application must never sign at one leaf index of a key twice. The game leaves the leaf
index of each signing request to the adversary and checks this obligation only for the user of the forgery: a
forgery for a user to which the adversary requested one leaf index twice does not win. The adversary may repeat
leaf indices for the other users, and a forgery for a user whose leaf indices it never repeated still wins.

A key pruned to the leaf indices below `2^b` (`Spec.scheme b`, `b ≤ 32`; `b = 32` is the whole tree) has `2^b`
leaf indices, so a winning run makes at most `2^b ≤ 2^32` signing requests for the user of the forgery.
The classical theorems set `maxSignings` to `2^32`, which adds no restriction. The quantum game uses the
leaf-index rule directly.

The application enforces the signing limits and the rule on leaf indices. The reference signer and verifier
do not enforce them. The classical theorems in `Statements/Security.lean` cover classical adversaries in the
random permutation model. The quantum theorems are described below.

### One key per seed

The application must also generate every key from its own uniformly random seed, and never two keys from one seed,
whatever their prunings: a key pruned at `b` and a key pruned at `b' ≠ b` (for example `b = 20`, then `b = 21` to
extend the key) must come from two independent seeds. The game samples an independent seed for each user, so the
theorems say nothing about two keys of one seed. Different prunings give different `P` (it binds `2^b − 1`), and
every hash of a key is under its `P`, so we know of no attack on such keys; but this is not proven, and the
reduction of *Users with different prunings* below does not apply to them: it generates the keys of the other
prunings itself, which it cannot do for a key whose seed is the challenge user's secret.

## Defining bits of security

Bit security of hash-based signatures depends on which calls count as the adversary's work. For this, see Kudinov,
Wagner and Wambsgans, [*The Exact Bit Security of Hash-Based Signatures*](https://eprint.iacr.org/2026/2626). Our
definition follows their *Definition 5*, with the bounds on the work and on the signing requests as part of the
event: it bounds, for every adversary, the probability of winning within the bounds. For an adversary that stays
within the bounds on every run, this is the probability that it wins.

Our one-user SUF-CMA theorem (`unforgeability`) uses their counting mode `{q_H, q_Ver}`: `q` counts the adversary's
calls to the random permutation oracle (`π` and `π⁻¹`), and also the 126 calls to `π` that are needed to verify the
forgery (see `QueryKind`). In their most conservative mode, `{q_H}`, our bound becomes `(q + 126) / 2^159`.

## The multi-user theorem

`unforgeabilityMultiUser` (`Statements/Security.lean`) is a multi-user security theorem: 158 bits for up to `2^40`
users. It takes into account how security degrades when the attacker has the option of attacking a big set of users
(instead of just targeting a single one).

The counting mode `{direct, signingRequests, verifier}` charges one unit per signing request to any user.
With one user, the rule on leaf indices bounds the total number of signing requests on a winning run.
With several users, the adversary may repeat leaf indices for users other than the user of the forgery.
The proof replaces the hash function with random oracles at a cost of `Q² / 2^509`, where `Q` counts the
calls to `π` of all parties. Charging for signing requests also bounds the signers' contribution to `Q`.

The classical theorems hold for every pruning `b`, with all users pruned at the same `b`.

### Users with different prunings

If the users choose different prunings, security would follow from the theorems for each `b` by one reduction for
every pruning, as in leanSPHINCS's
[Why one profile suffices](https://github.com/ethereum/lean-sphincs/blob/395169fc92c7c378aa7f39ef9c06af38a2ace67c/formal/SECURITYMODEL.md#why-one-profile-suffices).
The reduction for `b` plays the game for `b` alone: it forwards the public keys and signing requests of the users
pruned at `b`, and simulates the users of the other prunings honestly, generating their keys from their own
independent seeds and answering their
signing requests with the shared permutation. When the adversary forges for a user pruned at `b`, the reduction for
`b` outputs that forgery. So the adversary's advantage is at most the sum, over the prunings, of the advantages of
these reductions.

This holds only if the mixed game charges the adversary for that simulation, i.e. if its counting mode also counts
the calls of `π` of key generation and of the signer (`{direct, signingRequests, keygen, signer, verifier}`). Then each
reduction does at most the adversary's work, and users of `m` prunings, up to `2^40` users of each, get
`158 − ⌈log₂ m⌉` bits. In the mode of the multi-user theorem, `{direct, signingRequests, verifier}`, the reductions
do more work than the adversary (a key pruned at `b` takes up to `266 · 2^b + 2 · (32 − b)` calls of `π` to generate, a
signature up to 9,627,535 except with negligible probability), and the bound loses accordingly. This is a sketch:
the composition lemma is not formalized.

## Quantum adversaries

[`Statements/QuantumSecurity.lean`](Statements/QuantumSecurity.lean) states single-user and multi-user strong
unforgeability theorems for every pruning `b` (`Spec.scheme b`, `b ≤ 32`, all users pruned at the same `b`) in the
quantum random permutation model (QRPM).

The [quantum SUF-CMA game](Model/Quantum/SufCma.lean) mirrors the [classical game](Model/SufCma.lean)
without corruption. Key generation, signing, verification and the adversary share one uniform permutation
`π` of the 1,600-bit Keccak state. Each user draws a seed independently from `scheme.sampleSeed`.

The adversary chooses the number of parallel slots in each
[permutation round](Model/Quantum/RandomPermutationModel.lean) classically. The choice can depend on
earlier results. The width determines the size of the query register, while each slot holds a direction
bit, an input and an XOR response register. This lets a slot query `π` or `π⁻¹` in superposition.
Slots may be entangled. A round of width zero still counts as a round.

The game logs every classical signing request, including repeats and failures. Reusing a leaf index
for the user of the forgery loses the game. A new signature on a previously signed message still
counts as a forgery.

Both quantum theorems bound the probability of winning within the following budgets.

- `depth` limits the number of permutation rounds.
- `q` limits the sum of the widths of all rounds. Both theorems use counting mode `{.direct}`.
  The game also records signing requests and the calls made by key generation, signing and verification,
  so the same definition of advantage supports other counting modes.
- `maxSignings` limits requests for the forgery target to `2^32`. On a winning run the distinct
  leaf indices already imply at most `2^b` requests for that user.
- `maxTotalSignings` limits the total number of requests across all users. It imposes no individual
  limit on other users, who may also repeat leaf indices.

| Theorem | `maxUsers` | `maxTotalSignings` | Additive term `ε` |
|---|---:|---:|---:|
| `qrpmUnforgeability` | `1` | `2^32` | `1 / 2^84` |
| `multiUserQrpmUnforgeability` | `2^40` | `2^40 · 2^32 = 2^72` | `1 / 2^44` |

The shared budget covers every leaf of every key, even for the full tree. It stays the same when fewer
users participate. For every `q` and `depth`, the probability of a successful forgery within budget is at most

`(1560 · q · depth + 288,000,000 · q) / 2^160 + ε`.

Both theorems also prove a bound of `1/2` when `depth ≤ 2^40` and `q ≤ 2^109`, with the full signing budgets
above. The [square-root estimates](Proof/Quantum/Xmss/Ledger.lean) give the derivation of the coefficients.

## Not covered

The theorems do not cover: several keys generated from one seed, at one or at different prunings (the application must
not do this, see *One key per seed*); users with different prunings (a sketch above); keys over a range of leaf
indices other than `0..2^b - 1`, which are not leanXMSS keys (`Scheme/Spec.lean`); messages of other than 40 bytes; a
signer other than the deterministic one of `Scheme/Spec.lean`; a seed that is not uniformly random; Keccak-f[1600]
itself (all theorems are in the ideal permutation model); the link between this model and an implementation.

### BUFF properties

We define and prove strong unforgeability but none of the [BUFF properties](https://eprint.iacr.org/2020/1525).
We do not make any claims about security of the scheme with respect to such properties. Applications that need such
properties must get them in another way, e.g., by applying the paper's BUFF transform.
