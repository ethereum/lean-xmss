module

public import Proof.MultiUser.Reduction.Bits

@[expose] public section

/-!
# Tight multi-user security of leanXMSS

Combines the multi-user random-oracle bound (`Core.muRomBound`), the transfer from the
random-oracle model to the random-permutation model (`stronglyUnforgeable_signMode_of_muRom_accept`),
and the arithmetic bound (`Core.harith_users40`) to obtain **142 bits of strong unforgeability
for up to `2^40` users** in the counting mode `{.direct, .sign, .verifier}`.
-/

namespace leanXMSS.MultiUser

open Core

/-- **Tight multi-user strong unforgeability of `Spec.scheme`: 142 bits for up to `2^40` users**
in the counting mode `{.direct, .sign, .verifier}`. -/
theorem stronglyUnforgeable_users40 :
    Model.StronglyUnforgeable Spec.scheme (2 ^ 40) {.direct, .sign, .verifier} 142 :=
  stronglyUnforgeable_signMode_of_muRom_accept
    (fun n q' => forgeryBound n (q' + 103))
    (fun n _ _ => muRomBound n)
    harith_users40

end leanXMSS.MultiUser

end
