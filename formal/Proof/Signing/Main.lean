module

public import Proof.Signing.Transfer
public import Proof.Signing.Numbers
public import Proof.Transfer.BudgetsInEvent

@[expose] public section

/-!
# Signing at a leaf index and a message an adversary chooses

The signer of `Scheme/Spec.lean` returns a signature within `signFixed + 9,354,979 = 9,627,535`
calls of `π` at a leaf index and for a message an adversary chooses, after its own `q` calls of `π`
and `π⁻¹` and signatures at other leaf indices, except with probability `(q + 1) · 2^-160`: its
search makes at most `9,354,979` attempts except with probability
`(q + 1) · rho ^ 9,354,979 + Q² / 2^509` (`Gen.signsWithin_adaptive`), which the numbers bound
below `2^160` calls of the adversary (`Gen.adaptive_bound_le`); from `2^160` calls on, the bound is
at least one. The budget of `q` calls is moved into the event by `Transfer.signsWithin_of_onPaths`.
-/

open ENNReal

namespace leanXMSS.Spec

open Model

/-- **Signing at an adversary's leaf index and message**: under a key pruned to the leaf indices
below `2^b`, the signer returns a signature within 9,627,535 calls of `π` (at most 272,556 outside
its search and 9,354,979 attempts), except with probability `(q + 1) · 2^-160` for an adversary of
`q` calls of `π` and `π⁻¹`. -/
theorem signingCost (b : Fin (H + 1)) :
    SignsWithin (scheme b) 9_627_535 fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 160 := by
  refine Transfer.signsWithin_of_onPaths _ ?_
  intro q A hA
  by_cases hq : q < 2 ^ 160
  · have h := Gen.signsWithin_adaptive b (X := Gen.triesBound) (by decide) q A hA
    rw [signFixed_eq, show 272_556 + Gen.triesBound = 9_627_535 from rfl] at h
    exact h.trans (Gen.adaptive_bound_le (Nat.le_of_lt_succ b.isLt) hq)
  · refine (prEvent_le_one _).trans ?_
    calc (1 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 160 * (2 : ℝ≥0∞)⁻¹ ^ 160 := by
          rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ofNat_ne_top, one_pow]
      _ ≤ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 160 := by
          gcongr
          exact_mod_cast (show 2 ^ 160 ≤ q + 1 by omega)

end leanXMSS.Spec
