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

private theorem single (b : Fin (Spec.H + 1)) (P q : ℕ) {bound : ℝ≥0∞}
    (h : ∀ a : Adversary (Rpm (2 * P)) 1, Bounded a q (2 ^ 32) → rpmWin b 1 (2 * P) a ≤ bound) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme b)
      (maxUsers := 1) (width := P) (countingMode := {.direct}) (q := q) bound := by
  intro n hn hu
  obtain rfl := Nat.le_antisymm hu hn
  intro a
  rw [advantage_one_eq_rpmWin]
  exact h _ (bounded_widen (bounded_stopNoReuse q (translate b a)))

private theorem many (b : Fin (Spec.H + 1)) (P q : ℕ) {bound : ℝ≥0∞}
    (h : ∀ a : Adversary (Rpm (2 * P)) (2 ^ 40), Bounded a q q → rpmWin b (2 ^ 40) (2 * P) a ≤ bound) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme b)
      (maxUsers := 2 ^ 40) (width := P) (countingMode := {.direct, .signingRequests}) (q := q) bound := by
  intro n _ hu a
  refine (advantage_multi_le_rpmWin b hu P q a).trans ?_
  exact h _ (bounded_pad (Fin.castLEEmb hu) (bounded_widen (bounded_stop q q (translate b a))))

theorem qrpmUnforgeability_proof (b : Fin 33) (P q : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme b)
      (maxUsers := 1) (width := P) (countingMode := {.direct}) (q := q)
      (((2187 * P * q ^ 2 + 432_000_000 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 84) ∧
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 109 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme b)
        (maxUsers := 1) (width := P) (countingMode := {.direct}) (q := q) (1 / 2)) := by
  constructor
  · exact single b P q (rpmWin_single_closed b P q)
  · intro hq hw
    exact single b P q (rpmWin_single_half b hq hw)

theorem multiUserQrpmUnforgeability_proof (b : Fin 33) (P q : ℕ) (hP : 1 ≤ P) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme b)
      (maxUsers := 2 ^ 40) (width := P) (countingMode := {.direct, .signingRequests}) (q := q)
      (((2187 * P * q ^ 2 + 432_000_000 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 40) ∧
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 109 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme b)
        (maxUsers := 2 ^ 40) (width := P) (countingMode := {.direct, .signingRequests}) (q := q) (1 / 2)) := by
  constructor
  · exact many b P q (rpmWin_multi_closed b hP)
  · intro hq hw
    exact many b P q (rpmWin_multi_half b hq hw)

end leanXMSS.Proof.Quantum
