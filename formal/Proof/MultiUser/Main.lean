module

public import Proof.MultiUser.Reduction.Bits

@[expose] public section

/-!
# Multi-user security of the scheme

`Core.muRomBound`: in the random-oracle experiment of `n` users of `schemeWithHash`, an adversary
that itself makes at most `q` hash calls on every path wins with probability at most
`forgeryBound n (q + 114)`, `114` the hash calls of a verification (`Reduction/Combine.lean`).

With the transfer from the random oracles to the permutation
(`stronglyUnforgeable_signMode_of_muRom_accept`) and the numbers of `Reduction/Bits.lean`, this gives
multi-user strong unforgeability of the scheme of `Scheme/Spec.lean` in the counting mode
`{direct, sign, verifier}`: 158 bits for up to `2^40` users, for every bound on the signing requests
for the user of the forgery (the transcript of a winning run requests at most one signature per
leaf index of that user). The leading term of `forgeryBound`, `2 · qH / 2^160`, does not depend on
the number of users, and the terms that do are below `2^-159 · q` up to `2^40` users.
-/

namespace leanXMSS.MultiUser

open Core

/-- **Multi-user strong unforgeability, `2^40` users: 158 bits.** -/
theorem stronglyUnforgeable_users40 (maxSignings : ℕ) :
    Model.StronglyUnforgeable Spec.scheme (2 ^ 40) maxSignings {.direct, .sign, .verifier} 158 :=
  stronglyUnforgeable_signMode_of_muRom_accept
    (fun n q' => forgeryBound n (q' + 114))
    (fun n _ _ => muRomBound n)
    harith_users40

end leanXMSS.MultiUser

end
