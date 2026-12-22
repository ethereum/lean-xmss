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

/-- Stop at depth `d` and `s` signing requests, widen the direction ports and pad to `N` users.
The same reduction applies to the single-user and multi-user estimates. -/
private theorem of_rpmWin (b : Fin (Spec.H + 1)) (N P d s : ℕ) {bound : ℝ≥0∞}
    (h : ∀ a : Adversary (Rpm (2 * P)) N, Bounded a d s → rpmWin b N (2 * P) a ≤ bound) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme b) N P d {.signingRequests} s bound := by
  intro n _ hu a
  rw [advantage_eq, rpmChoiceWinWithin_eq_rpmWin, rpmWin_pad b hu]
  exact h _ (bounded_pad (Fin.castLEEmb hu) (bounded_widen (bounded_stop d s (translate b a))))

theorem qrpmUnforgeability_proof (b : Fin 33) (P d : ℕ) :
    let maxSignings := 2 ^ 32
    Model.Quantum.StronglyUnforgeable (Spec.scheme b)
      (maxUsers := 1) (width := P) (depth := d)
      (countingMode := {.signingRequests}) (q := maxSignings)
      (((2187 * P * d ^ 2 + 432_000_000 * P * d : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 84)
    ∧
    (d ≤ 2 ^ 40 → P * d ≤ 2 ^ 109 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme b)
        (maxUsers := 1) (width := P) (depth := d)
        (countingMode := {.signingRequests}) (q := maxSignings) (1 / 2)) := by
  intro maxSignings
  constructor
  · exact of_rpmWin b 1 P d maxSignings (rpmWin_single_closed b P d)
  · intro hd hw
    exact of_rpmWin b 1 P d maxSignings (rpmWin_single_half b hd hw)

theorem multiUserQrpmUnforgeability_proof (b : Fin 33) (P d : ℕ) :
    let maxUsers := 2 ^ 40
    let maxSignings := 2 ^ 32
    Model.Quantum.StronglyUnforgeable (Spec.scheme b)
      (maxUsers := maxUsers) (width := P) (depth := d)
      (countingMode := {.signingRequests}) (q := maxUsers * maxSignings)
      (((2187 * P * d ^ 2 + 432_000_000 * P * d : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 40)
    ∧
    (d ≤ 2 ^ 40 → P * d ≤ 2 ^ 109 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme b)
        (maxUsers := maxUsers) (width := P) (depth := d)
        (countingMode := {.signingRequests}) (q := maxUsers * maxSignings) (1 / 2)) := by
  intro maxUsers maxSignings
  have hs : maxUsers * maxSignings ≤ 2 ^ 75 := by norm_num [maxUsers, maxSignings]
  constructor
  · exact of_rpmWin b maxUsers P d (maxUsers * maxSignings) (rpmWin_multi_closed b hs)
  · intro hd hw
    exact of_rpmWin b maxUsers P d (maxUsers * maxSignings) (rpmWin_multi_half b hs hd hw)

end leanXMSS.Proof.Quantum
