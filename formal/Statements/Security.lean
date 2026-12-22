module

public import Proof.MultiUser.Main

@[expose] public section

/-!
# leanXMSS: the strong unforgeability (SUF-CMA) theorems

The SUF-CMA game (`Model/SufCma.lean`) in the random permutation model, with up to `maxUsers` users:
the game counts the work of a run by kind, a counting mode says which kinds are charged to the
adversary, and `maxSignings` caps the signing requests for the user of the forgery.

A key is pruned to the leaf indices below `2^b`, `b ≤ 32` (`Spec.scheme b`); `b = 32` is the whole
tree.

The first theorem is for one user, in the mode `{direct, verifier}`: the adversary's own calls of `π`
and `π⁻¹` and the calls of `π` of the final verification are charged; key generation and the signer
are not.

The second is for up to `2^40` users, in the mode `{direct, signingRequests, verifier}`, which charges the
adversary's own calls, its signing requests (one unit each) and the final verification.

Both hold for every pruning `b`.

Obligations: the scheme is stateful, so the application must never sign at one leaf index of a key
twice; and every key comes from its own uniformly random seed, so the application must never
generate two keys from one seed, not even with two different prunings `b` (the theorems sample an
independent seed for every key and say nothing about two keys of one seed). -/

namespace leanXMSS

open Model

/-- In the random permutation model, leanXMSS with keys pruned to the leaf indices below `2^b` has
159 bits of security for one user in the counting mode `{direct, verifier}`: for every adversary
and every `q ≥ 1`, the probability that the adversary forges with signing requests never two at one
leaf index (so at most `2^b` of them, the number of leaf indices: the cap `maxSignings := 2^32`
restricts nothing further) and with at most `q` calls of `π` and `π⁻¹`, its own and those of the
final verification, is at most `q · 2^-159`. -/
theorem unforgeability (b : Fin 33) :
    StronglyUnforgeable (Spec.scheme b)
      (maxUsers := 1)
      (maxSignings := 2 ^ 32)
      (countingMode := {.direct, .verifier})
      (securityBits := 159) :=
  MultiUser.stronglyUnforgeable_one159 b

/-- In the random permutation model, leanXMSS with keys pruned to the leaf indices below `2^b` has
158 bits of security for up to `2^40` users in the counting mode `{direct, signingRequests, verifier}`: for
every number of users up to the bound, every adversary and every `q ≥ 1`, the probability that the
adversary forges for a user to which it made signing requests never two at one leaf index (so at
most `2^b` of them: the cap `maxSignings := 2^32` restricts nothing further), with its own calls of
`π` and `π⁻¹`, its signing requests (for all users) and the calls of `π` of the final verification
at most `q` in all, is at most `q · 2^-158`. The requests for the other users may repeat leaf
indices. -/
theorem unforgeabilityMultiUser (b : Fin 33) :
    StronglyUnforgeable (Spec.scheme b)
      (maxUsers := 2 ^ 40)
      (maxSignings := 2 ^ 32)
      (countingMode := {.direct, .signingRequests, .verifier})
      (securityBits := 158) :=
  MultiUser.stronglyUnforgeable_users40 b _

end leanXMSS
