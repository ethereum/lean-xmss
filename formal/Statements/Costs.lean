module

public import Proof.Signing.Main
public import Proof.Spec.Costs

@[expose] public section

/-!
# leanXMSS: the costs of the honest parties

Key generation and verification make a fixed number of calls of `π` (`fixedCosts`). Signing is
bounded at a leaf index and for a message chosen by an adversary that sees the public key, makes its
own calls of `π` and `π⁻¹` and asks for earlier signatures, never twice at one leaf index, except
with a probability linear in those calls (`signingCost`).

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
theorem fixedCosts (r : Spec.LeafRange) : CostsAtMost (Spec.scheme r) (Spec.keygenCalls r) 112 :=
  Spec.costsAtMost r

/-- For any leaf range `r : Spec.LeafRange`, and for an active leaf index (`r.contains`) and a
message an adversary chooses after at most `q` calls of `π` and `π⁻¹` and signatures at other leaf
indices, the signer returns a signature within 13,214,408 calls of `π`, except with probability
`(q + 1) · 2^-144`. -/
theorem signingCost (r : Spec.LeafRange) :
    SignsWithin (Spec.scheme r) r.contains (calls := 13_214_408)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 144) :=
  Spec.signingCost r

end leanXMSS
