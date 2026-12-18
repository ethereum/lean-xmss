# Security model

How the security theorems of `Statements/Security.lean` and `Statements/QuantumSecurity.lean` are
stated: the classical game of `Model/SufCma.lean`, the quantum game of `Model/Quantum/SufCma.lean`,
and what counts as the adversary's work.

## The classical game

`Model/SufCma.lean` defines stateful strong unforgeability (SUF-CMA) for a single user. The game
samples a seed and generates a key pair from it. The adversary gets the public key. It can call the
random permutation (`π` and `π⁻¹`) and a signing oracle that takes a leaf index and a message and
answers with a signature of the message under the secret key at that leaf index, or with nothing if
the signer gives up. At the end it outputs a message and a signature. It wins if the signature
verifies under the public key, the signing oracle never received two requests at the same leaf
index, and the signing oracle never returned this signature for this message.

The game counts the work of a run by kind (`QueryKind`): the signing requests (`sign`), the
adversary's own calls of `π` and `π⁻¹` (`direct`), the calls of `π` of key generation (`keygen`),
of the signer (`signer`), and of the verification of the forgery (`verifier`). The reference signer
and verifier do not enforce non-reuse of leaf indices; the application must never sign at one leaf
index twice.

## Defining bits of security

Bit security of hash-based signatures depends on which calls count as the adversary's work. For
this, see Kudinov, Wagner and Wambsgans,
[*The Exact Bit Security of Hash-Based Signatures*](https://eprint.iacr.org/2026/2626). Our
classical definition follows their *Definition 5*.

Our classical SUF-CMA theorem (`Statements/Security.lean`) uses their counting mode `{q_H, q_Ver}`:
`q` counts the adversary's calls to the random permutation oracle (`π` and `π⁻¹`), and also the 126
calls to `π` that are needed to verify the forgery (see `QueryKind`). In their most conservative
mode, `{q_H}`, our bound becomes `(q + 126) / 2^159`.

## Quantum adversaries

[`Statements/QuantumSecurity.lean`](Statements/QuantumSecurity.lean) states single-user and
multi-user strong unforgeability theorems for [`Spec.scheme`](Scheme/Spec.lean) in the quantum
random permutation model (QRPM).

The [quantum SUF-CMA game](Model/Quantum/SufCma.lean) mirrors the
[classical game](Model/SufCma.lean) and extends it to `numUsers` users without corruption: one
uniform permutation `π` of the 1,600-bit Keccak state serves key generation, signing, verification,
and the adversary (for an ideal permutation, not Keccak-f[1600] itself), and each of `numUsers`
users samples its seed independently from `scheme.sampleSeed`. In each
[permutation round](Model/Quantum/RandomPermutationModel.lean) the adversary queries `P` slots in
parallel, choosing forward (`π`) or inverse (`π⁻¹`) *coherently* in superposition with XOR response
registers. Signing requests are classical (every request is logged, including repeats and `none`).
A run that requests one leaf index twice for the forged user is a loss; a new signature on a
previously signed message still counts as a forgery.

* **Single-user (`qrpmUnforgeability`)**: `maxUsers = 1`, counting mode `{.direct}` counts only
  quantum rounds. Because any winning run uses each of the `2^32` leaf indices at most once,
  signing requests are capped automatically without being charged to `q`.
* **Multi-user (`multiUserQrpmUnforgeability`)**: `maxUsers = 2^40`, counting mode
  `{.direct, .sign}` counts each quantum round and each signing request to **any** user as one unit
  of `q`. Counting signing requests across all users prevents an adversary from bloating capacity
  collisions via unlimited signing queries to unattacked users. For `P ≥ 1`, `P · q` therefore
  bounds the total number of parallel permutation slots queried, not the number of quantum gates.
* In both regimes, at depth `q ≤ 2^40` and total parallel slot work `P · q ≤ 2^109`, the
  adversary's forging probability is at most `1/2`.
