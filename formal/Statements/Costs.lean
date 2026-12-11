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

The signer of `Scheme/Spec.lean` searches for a randomizer whose digest is a codeword (its 80 digits
sum to 160, probability about `2^-16.4` per attempt), stopping after `2^32` attempts. Outside its
search a signature makes 272,556 calls, most of them rebuilding the `2^10` one-time keys under the
signed leaf.
-/

namespace leanXMSS

open Model
open scoped ENNReal

/-- Key generation makes at most 1,142,461,300,736 calls of `π` and a verification at most 126. -/
theorem fixedCosts : CostsAtMost Spec.scheme 1_142_461_300_736 126 :=
  Spec.costsAtMost

/-- For a leaf index and a message an adversary chooses after at most `q` calls of `π` and `π⁻¹` and
signatures at other leaf indices, the signer returns a signature within 9,627,535 calls of `π`,
except with probability `(q + 1) · 2^-160`. -/
theorem signingCost :
    SignsWithin Spec.scheme (calls := 9_627_535)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 160) :=
  Spec.signingCost

end leanXMSS
