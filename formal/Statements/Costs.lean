module

public import Proof.Signing.Main
public import Proof.Spec.Costs

@[expose] public section

/-!
# leanXMSS: the costs of the honest parties

Key generation (as a function of the range) and verification make a fixed number of calls of `π`
(`fixedCosts`). Signing is bounded at an active leaf index in an adaptively chosen range and for a
message chosen by a two-phase adversary that queries `π` and `π⁻¹` to choose the range, sees the
public key, makes more calls of `π` and `π⁻¹` and asks for earlier signatures, never twice at one
leaf index, except with a probability linear in those calls (`signingCost`).

The signer of `Scheme/Spec.lean` searches for a randomizer whose digest is a codeword (its 72 digits
sum to 147, probability about `2^-17` per attempt), stopping after `2^32` attempts. Outside its
search a signature makes at most 242,867 calls, most of them rebuilding the active leaves in the
`2^10`-leaf subtree under the signed leaf.
-/

namespace leanXMSS

open Model
open scoped ENNReal

/-- Key generation for leaf range `r` makes at most `Spec.keygenCalls r` calls of `π` and a
verification makes at most 112. -/
theorem fixedCosts : CostsAtMost Spec.scheme Spec.keygenCalls 112 :=
  Spec.costsAtMost

/-- For a leaf range chosen adaptively before key generation and an active leaf index in that range
(`Spec.scheme.inRange`) and a message an adversary chooses after at most `q` total calls of `π` and
`π⁻¹` across both phases and signatures at other leaf indices, the signer returns a signature within
13,214,408 calls of `π`, except with probability `(q + 1) · 2^-144`. -/
theorem signingCost :
    SignsWithin Spec.scheme (calls := 13_214_408)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 144) :=
  Spec.signingCost

end leanXMSS
