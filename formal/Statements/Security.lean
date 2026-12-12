module

public import Proof.Rpm.Keys
public import Proof.MultiUser.Main

@[expose] public section

/-!
# leanXMSS: the security theorems

The scheme (`Scheme/Spec.lean`): 18-byte hash values, one tree of height 32 over `2^32` WOTS+C keys
of 72 chains of length 4 and target sum 147, Keccak-256 and SHAKE256.

The model (`Model/RandomPermutationModel.lean`): Keccak-f[1600] is a uniformly random permutation `π`
that every party queries, the adversary in both directions. Keccak-256 is the sponge over `π`, and
the scheme runs over `π`.

The statements (`Model/SufCma.lean`): the multi-user SUF-CMA game with up to `maxUsers` users, each
with an independent seed. The adversary chooses the user and leaf index of every signing request,
and wins with a new signature for any user whose transcript never requested one leaf index twice.
The game counts the work of a run by kind, and a counting mode says which kinds are charged to the
adversary:
- `security`: 1 user at 143 bits in the mode `{direct, verifier}` (the adversary's own calls of `π`
  and `π⁻¹` and the calls of `π` of the final verification; key generation and the signer are not
  charged).
- `multiUserSecurity`: up to `2^k` users at `143 - k` bits in the mode
  `{direct, keygen, signer, verifier}` (generic guessing reduction from single-user security).
- `multiUserSecuritySignMode`: up to `2^40` users at 142 bits in the mode
  `{direct, sign, verifier}` (direct multi-user proof; charges the adversary's own calls of `π`
  and `π⁻¹`, its signing requests at one unit each, and the final verification).

The same bounds hold in every mode that charges more kinds (`StronglyUnforgeable.mono_mode`).

Obligation: the scheme is stateful, so each user must never sign at one leaf index twice.

Not covered: pruned keys (a range of leaf indices, the subtrees outside it replaced by surrogates);
quantum adversaries; messages of other than 36 bytes; a signer other than the deterministic one of
`Scheme/Spec.lean`; seeds that are not uniformly random and independent; the link between this
model and an implementation.
-/

namespace leanXMSS

open Model

/-- leanXMSS has 143 bits of security for one user in the mode `{direct, verifier}`: for every
adversary and every `q ≥ 1`, the probability that the adversary forges without reusing a leaf index
and with at most `q` calls of `π` and `π⁻¹` (its own and those of the final verification) is at
most `q · 2^-143`. Key generation and the signer are not charged to `q`. -/
theorem security : StronglyUnforgeable Spec.scheme 1 {.direct, .verifier} 143 :=
  Rpm.spec_stronglyUnforgeable_143

/-- leanXMSS has `143 - k` bits of security (truncated `ℕ` subtraction; `0` for `k ≥ 143`) for up
to `2^k` users in the mode `{direct, keygen, signer, verifier}`, by guessing the user of the
forgery: for every number of users from 1 to `2^k`, every adversary and every `q ≥ 1`, the
probability that the adversary forges for a user whose leaf indices were never reused, with at most
`q` calls of `π` and `π⁻¹` in all (its own, key generation, the signer and the final verification),
is at most `q · 2^-(143 - k)`.

Note that key generation makes `237 · 2^32 ≈ 2^39.9` calls of `π` per user, so charging `keygen`
makes this generic bound vacuous at `numUsers = 2^k` for `k ≥ 52`. For a tight multi-user bound
that does not charge key generation or signer calls of `π`, use `multiUserSecuritySignMode`. -/
theorem multiUserSecurity (k : ℕ) :
    StronglyUnforgeable Spec.scheme (2 ^ k) {.direct, .keygen, .signer, .verifier} (143 - k) :=
  Rpm.spec_stronglyUnforgeable_users k

/-- leanXMSS has 142 bits of security for up to `2^40` users in the mode
`{direct, sign, verifier}`: for every number of users from 1 to `2^40`, every adversary and every
`q ≥ 1`, the probability that the adversary forges for a user whose leaf indices were never reused,
with its own calls of `π` and `π⁻¹`, its signing requests (for all users, one unit each; this caps
total signer calls in the sponge transfer) and the calls of `π` of the final verification at most
`q` in all, is at most `q · 2^-142`. -/
theorem multiUserSecuritySignMode :
    StronglyUnforgeable Spec.scheme (2 ^ 40) {.direct, .sign, .verifier} 142 :=
  MultiUser.stronglyUnforgeable_users40

end leanXMSS
