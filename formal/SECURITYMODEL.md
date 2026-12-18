# Security model

How the security theorems of `Statements/Security.lean` are stated: the game of `Model/SufCma.lean`, what counts
as the adversary's work, and the theorems for one and for many users. The model is that of
[leanSPHINCS](https://github.com/ethereum/lean-sphincs/blob/34833cf9c75a5b9c8ee385e7a776ac05d3387583/formal/SECURITYMODEL.md),
except that the scheme is stateful: the signing oracle takes a leaf index, and the game accounts for its reuse.

## The game

`Model/SufCma.lean` defines strong unforgeability (SUF-CMA) with several users, without corruption. With
`numUsers` users, the game samples a seed for each user and generates that user's key pair from it. The adversary
gets every public key. It can call the random permutation (`π` and `π⁻¹`, one permutation shared by all users) and
a signing oracle that takes a user, a leaf index and a message and answers with a signature of the message at that
leaf index under that user's secret key, or with nothing if the signer gives up. At the end it outputs a user, a
message and a signature. It wins if the signature verifies under that user's public key, the adversary never
requested one leaf index twice for that user, and the signing oracle never returned this signature for this user and
message (at any leaf index). The game counts the work of a run by kind (`QueryKind`): the signing requests (`sign`),
the signing requests for the user of the forgery (`signTarget`, written `q_Target`), the adversary's own calls of `π`
and `π⁻¹` (`direct`), the calls of `π` of key generation (`keygen`), of the signer (`signer`) and of the verification
of the forgery (`verifier`); `sign`, `keygen` and `signer` are summed over all users.

### Leaf indices

The scheme is stateful: the application must never sign at one leaf index of a key twice. The game leaves the leaf
index of each signing request to the adversary and checks this obligation only for the user of the forgery: a
forgery for a user to which the adversary requested one leaf index twice does not win. The adversary may repeat
leaf indices for the other users, and a forgery for a user whose leaf indices it never repeated still wins.

A key pruned to the leaf indices below `2^b` (`Spec.scheme b`, `b ≤ 32`; `b = 32` is the whole tree) has `2^b`
leaf indices, so a winning run makes at most `2^b ≤ 2^32` signing requests for the user of the forgery. The theorems
set the cap `maxSignings` on these requests to `2^32`, which restricts nothing further.

`signTarget` counts every signing request for the user of the forgery, including requests that return no
signature. It does not count distinct messages or returned signatures. The reference signer and verifier do not
enforce the signing limits or the obligation on leaf indices. The theorems are for a classical adversary in the
random permutation model: they give no bound for a quantum adversary or for Keccak-f[1600] itself.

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

Its counting mode also counts signing requests, for all users (mode: `{direct, sign, verifier}`), for the same reason
as in leanSPHINCS. With one user, a winning run makes at most one signing request per leaf index, so the
signatures, and with them the signer's calls of `π`, are bounded too. In the multi-user setting, however, the adversary can cause Alice to sign as many times as it wants, even if
Alice is not the target that gets attacked, and it may even repeat her leaf indices. This unlimited signing is an
issue: the proof replaces the hash function with random oracles, and this step loses `Q² / 2^509`, where `Q` is the
number of `π` calls of all parties. If we did not count the signing requests, the adversary could use them to bloat
up that term and reduce security.

The theorems hold for every pruning `b`, with all users pruned at the same `b`.

### Users with different prunings

If the users choose different prunings, security would follow from the theorems for each `b` by one reduction for
every pruning, as in leanSPHINCS's
[Why one profile suffices](https://github.com/ethereum/lean-sphincs/blob/34833cf9c75a5b9c8ee385e7a776ac05d3387583/formal/SECURITYMODEL.md#why-one-profile-suffices).
The reduction for `b` plays the game for `b` alone: it forwards the public keys and signing requests of the users
pruned at `b`, and simulates the users of the other prunings honestly, generating their keys from their own
independent seeds and answering their
signing requests with the shared permutation. When the adversary forges for a user pruned at `b`, the reduction for
`b` outputs that forgery. So the adversary's advantage is at most the sum, over the prunings, of the advantages of
these reductions.

This holds only if the mixed game charges the adversary for that simulation, i.e. if its counting mode also counts
the calls of `π` of key generation and of the signer (`{direct, sign, keygen, signer, verifier}`). Then each
reduction does at most the adversary's work, and users of `m` prunings, up to `2^40` users of each, get
`158 − ⌈log₂ m⌉` bits. In the mode of the multi-user theorem, `{direct, sign, verifier}`, the reductions do more
work than the adversary (a key pruned at `b` takes up to `266 · 2^b + 2 · (32 − b)` calls of `π` to generate, a
signature up to 9,627,535 except with negligible probability), and the bound loses accordingly. This is a sketch:
the composition lemma is not formalized.

## Not covered

The theorems do not cover: several keys generated from one seed, at one or at different prunings (the application
must not do this, see *One key per seed*); users with different prunings (a sketch above); keys pruned to a range of leaf indices
other than `0..2^b - 1`; quantum adversaries; messages of other than 40 bytes; a signer other than the deterministic
one of `Scheme/Spec.lean`; a seed that is not uniformly random; the link between this model and an implementation.

### BUFF properties

We define and prove strong unforgeability but none of the [BUFF properties](https://eprint.iacr.org/2020/1525).
We do not make any claims about security of the scheme with respect to such properties. Applications that need such
properties must get them in another way, e.g., by applying the paper's BUFF transform.
