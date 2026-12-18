module

public import Proof.Signing.Main
public import Proof.Spec.Costs

@[expose] public section

/-!
# leanXMSS: the costs of the honest parties

Keys are pruned to the leaf indices below `2^b`, `b ≤ 32` (`b = 32` the whole tree). Key generation
and verification make a fixed number of calls of `π` (`fixedCosts`). Signing is bounded at a leaf
index and for a message chosen by an adversary that sees the public key, makes its own calls of `π`
and `π⁻¹` and asks for earlier signatures, never twice at one leaf index, except with a probability
linear in those calls (`signingCost`).

The signer of `Scheme/Spec.lean` searches for a randomizer whose digest is a codeword (its 80 digits
sum to 160, probability about `2^-16.4` per attempt), stopping after `2^32` attempts. Outside its
search a signature makes 272,556 calls, most of them rebuilding the `2^10` one-time keys under the
signed leaf.
-/

namespace leanXMSS

open Model
open scoped ENNReal

/-- For keys pruned to the leaf indices below `2^b`, key generation makes at most
`266 · 2^b + 2 · (32 - b)` calls of `π` (1,142,461,300,736 for the whole tree, `b = 32`) and a
verification at most 126. -/
theorem fixedCosts (b : Fin 33) :
    CostsAtMost (Spec.scheme b) (266 * 2 ^ (b : ℕ) + 2 * (32 - b)) 126 :=
  Spec.keygenCalls_eq b ▸ Spec.costsAtMost b

/-- For keys pruned to the leaf indices below `2^b`, a leaf index below `2^b` and a message an
adversary chooses after at most `q` calls of `π` and `π⁻¹` and signatures at other leaf indices, the
signer returns a signature within 9,627,535 calls of `π`, except with probability
`(q + 1) · 2^-160`. -/
theorem signingCost (b : Fin 33) :
    SignsWithin (Spec.scheme b) (calls := 9_627_535)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 160) :=
  Spec.signingCost b

end leanXMSS
