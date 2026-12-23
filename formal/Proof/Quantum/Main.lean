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

/-- Stop at the depth, direct-slot and signing budgets, widen the direction ports and pad to
`N` users. The same reduction applies to the single-user and multi-user estimates. -/
private theorem of_rpmWin (b : Fin (Spec.H + 1)) (N q depth s : ℕ) {bound : ℝ≥0∞}
    (h : ∀ a : Adversary Rpm N, Bounded Sigma.fst a depth (2 * q) s → rpmWin b N a ≤ bound) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme b) N depth (2 ^ 32) s {.direct} q bound := by
  intro n _ hu a
  rw [advantage_eq, rpmChoiceWinWithin_eq_rpmWin, rpmWin_pad b hu]
  exact h _ (bounded_pad (Fin.castLEEmb hu) (bounded_widen (bounded_stop id depth q s (translate b a))))

theorem qrpmUnforgeability_proof (b : Fin 33) (q depth : ℕ) :
    let maxSignings := 2 ^ 32
    Model.Quantum.StronglyUnforgeable (Spec.scheme b)
      (maxUsers := 1) (depth := depth) (maxSignings := maxSignings)
      (maxTotalSignings := maxSignings) (countingMode := {.direct}) (q := q)
      (((1560 * q * depth + 288_000_000 * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 84)
    ∧
    (depth ≤ 2 ^ 40 → q ≤ 2 ^ 109 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme b)
        (maxUsers := 1) (depth := depth) (maxSignings := maxSignings)
        (maxTotalSignings := maxSignings) (countingMode := {.direct}) (q := q) (1 / 2)) := by
  intro maxSignings
  constructor
  · exact of_rpmWin b 1 q depth maxSignings (rpmWin_single_closed b q depth)
  · intro hd hw
    exact of_rpmWin b 1 q depth maxSignings (rpmWin_single_half b hd hw)

theorem multiUserQrpmUnforgeability_proof (b : Fin 33) (q depth : ℕ) :
    let maxUsers := 2 ^ 40
    let maxSignings := 2 ^ 32
    Model.Quantum.StronglyUnforgeable (Spec.scheme b)
      (maxUsers := maxUsers) (depth := depth) (maxSignings := maxSignings)
      (maxTotalSignings := maxUsers * maxSignings) (countingMode := {.direct}) (q := q)
      (((1560 * q * depth + 288_000_000 * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 44)
    ∧
    (depth ≤ 2 ^ 40 → q ≤ 2 ^ 109 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme b)
        (maxUsers := maxUsers) (depth := depth) (maxSignings := maxSignings)
        (maxTotalSignings := maxUsers * maxSignings) (countingMode := {.direct}) (q := q) (1 / 2)) := by
  intro maxUsers maxSignings
  have hs : maxUsers * maxSignings ≤ 2 ^ 72 := by norm_num [maxUsers, maxSignings]
  constructor
  · exact of_rpmWin b maxUsers q depth (maxUsers * maxSignings) (rpmWin_multi_closed b hs)
  · intro hd hw
    exact of_rpmWin b maxUsers q depth (maxUsers * maxSignings) (rpmWin_multi_half b hs hd hw)

end leanXMSS.Proof.Quantum
