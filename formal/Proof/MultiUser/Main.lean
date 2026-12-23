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
multi-user strong unforgeability of the scheme of `Scheme/Spec.lean`, for every pruning `b`, in the
counting mode `{direct, signingRequests, verifier}`: 158 bits for up to `2^40` users, for every bound on the
signing requests for the user of the forgery (the transcript of a winning run requests at most one
signature per leaf index of that user). The leading term of `forgeryBound`, `2 · qH / 2^160`, does
not depend on the number of users, and the terms that do are below `2^-159 · q` up to `2^40` users.

At one user `forgeryBound 1 qH` is `2 · qH / 2^160` (a hash call claims or aims at a digest, or
claims the seed or the randomizer's secret, not both), and with the signing requests cut at `2^32`
rather than at the budget this gives 159 bits in the counting mode `{direct, verifier}`, for every
pruning `b` (`stronglyUnforgeable_one159`).
-/

namespace leanXMSS.MultiUser

open Core

/-- **Multi-user strong unforgeability, `2^40` users: 158 bits**, for keys pruned to the leaf
indices below `2^b`. -/
theorem stronglyUnforgeable_users40 (b : Fin (Spec.H + 1)) (maxSignings : ℕ) :
    Model.StronglyUnforgeable (Spec.scheme b) (2 ^ 40) maxSignings {.direct, .signingRequests, .verifier} 158 :=
  letI := Spec.pruning b
  stronglyUnforgeable_signMode_of_muRom_accept b
    (fun n q' => forgeryBound n (q' + 114))
    (fun n _ _ => muRomBound n)
    harith_users40

/-- **One user: 159 bits** in the counting mode `{direct, verifier}`, for every pruning and at most
`2^32` signing requests, from the multi-user bound at one user (`forgeryBound 1 qH = 2 qH / 2^160`). -/
theorem stronglyUnforgeable_one159 (b : Fin (Spec.H + 1)) :
    Model.StronglyUnforgeable (Spec.scheme b) 1 (2 ^ 32) {.direct, .verifier} 159 :=
  letI := Spec.pruning b
  stronglyUnforgeable_one_of_muRom_accept b
    (fun q' => forgeryBound 1 (q' + 114))
    (muRomBound 1)
    harith_one

end leanXMSS.MultiUser

end
