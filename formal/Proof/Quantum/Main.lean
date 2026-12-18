module

public import Model.Quantum.SufCma
public import Scheme.Spec
import Proof.Quantum.Xmss.ModelBridge
import Proof.Quantum.Xmss.Ledger

/-!
# Coherent permutation bounds for `leanXMSS`

The model counts only successful runs within the specified budgets. Transport their mass to
the classical-direction coherent experiment (`ModelBridge`), where the stopped adversary satisfies
an explicit `Bounded` query budget, and apply the square-root ledger (`Ledger`) for either the
closed-form polynomial bound or the sharper `1/2` work threshold.
-/

@[expose] public section

namespace leanXMSS.Proof.Quantum

open leanXMSS.QuantumGame leanXMSS.QuantumGame.Parallel
open leanXMSS.QuantumGame.ModelBridge leanXMSS.QuantumGame.Xmss.Ledger
open scoped ENNReal

private theorem single (P q : ℕ) {b : ℝ≥0∞}
    (h : ∀ a : Adversary (Rpm (2 * P)) 1, Bounded a q (2 ^ 32) → rpmWin 1 (2 * P) a ≤ b) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme (Fin.last Spec.H))
      (maxUsers := 1) (width := P) (countingMode := {.direct}) (q := q) b := by
  intro n hn hu
  obtain rfl := Nat.le_antisymm hu hn
  intro a
  rw [advantage_one_eq_rpmWin]
  exact h _ (bounded_widen (bounded_stopNoReuse q (translate a)))

private theorem many (P q : ℕ) {b : ℝ≥0∞}
    (h : ∀ a : Adversary (Rpm (2 * P)) (2 ^ 40), Bounded a q q → rpmWin (2 ^ 40) (2 * P) a ≤ b) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme (Fin.last Spec.H))
      (maxUsers := 2 ^ 40) (width := P) (countingMode := {.direct, .sign}) (q := q) b := by
  intro n _ hu a
  refine (advantage_multi_le_rpmWin hu P q a).trans ?_
  exact h _ (bounded_pad (Fin.castLEEmb hu) (bounded_widen (bounded_stop q q (translate a))))

theorem qrpmUnforgeability_proof (P q : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme (Fin.last Spec.H))
      (maxUsers := 1) (width := P) (countingMode := {.direct}) (q := q)
      (((2187 * P * q ^ 2 + 432_000_000 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 84) ∧
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 109 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme (Fin.last Spec.H))
        (maxUsers := 1) (width := P) (countingMode := {.direct}) (q := q) (1 / 2)) := by
  constructor
  · exact single P q (rpmWin_single_closed P q)
  · intro hq hw
    exact single P q (rpmWin_single_half hq hw)

theorem multiUserQrpmUnforgeability_proof (P q : ℕ) (hP : 1 ≤ P) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme (Fin.last Spec.H))
      (maxUsers := 2 ^ 40) (width := P) (countingMode := {.direct, .sign}) (q := q)
      (((2187 * P * q ^ 2 + 432_000_000 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 40) ∧
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 109 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme (Fin.last Spec.H))
        (maxUsers := 2 ^ 40) (width := P) (countingMode := {.direct, .sign}) (q := q) (1 / 2)) := by
  constructor
  · exact many P q (rpmWin_multi_closed hP)
  · intro hq hw
    exact many P q (rpmWin_multi_half hq hw)

end leanXMSS.Proof.Quantum
