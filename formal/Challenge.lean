module

public import Model.Correctness
public import Model.Costs
public import Model.Quantum.SufCma
public import Model.RandomPermutationModel
public import Model.SufCma
public import Scheme.Spec

@[expose] public section

/-!
# Comparator challenge: headline theorems of leanXMSS

This file imports only `Model/` and `Scheme/Spec.lean` (no `Proof/` modules) and states all 9
headline theorems with `sorry` proofs. Run `lake comparator` from `formal/` to check that the
proof library (`leanXMSS`) proves these exact statements using only
`[propext, Quot.sound, Classical.choice]`.
-/

namespace leanXMSS

open OracleComp Model
open scoped ENNReal

/-! ## Strong unforgeability (SUF-CMA) -/

theorem unforgeability (b : Fin 33) :
    let maxSignings := 2 ^ 32
    StronglyUnforgeable (Spec.scheme b)
      (maxUsers := 1)
      (maxSignings := maxSignings)
      (countingMode := {.direct, .verifier})
      (securityBits := 159) :=
  sorry

theorem unforgeabilityMultiUser (b : Fin 33) :
    let maxUsers := 2 ^ 40
    let maxSignings := 2 ^ 32
    StronglyUnforgeable (Spec.scheme b)
      (maxUsers := maxUsers)
      (maxSignings := maxSignings)
      (countingMode := {.direct, .signingRequests, .verifier})
      (securityBits := 158) :=
  sorry

theorem qrpmUnforgeability (b : Fin 33) (P d : ℕ) :
    let maxSignings := 2 ^ 32
    Model.Quantum.StronglyUnforgeable (Spec.scheme b)
      (maxUsers := 1) (width := P) (depth := d)
      (countingMode := {.signingRequests}) (q := maxSignings)
      (((1560 * P * d ^ 2 + 288_000_000 * P * d : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 84)
    ∧
    (d ≤ 2 ^ 40 → P * d ≤ 2 ^ 109 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme b)
        (maxUsers := 1) (width := P) (depth := d)
        (countingMode := {.signingRequests}) (q := maxSignings) (1 / 2)) :=
  sorry

theorem multiUserQrpmUnforgeability (b : Fin 33) (P d : ℕ) :
    let maxUsers := 2 ^ 40
    let maxSignings := 2 ^ 32
    Model.Quantum.StronglyUnforgeable (Spec.scheme b)
      (maxUsers := maxUsers) (width := P) (depth := d)
      (countingMode := {.signingRequests}) (q := maxUsers * maxSignings)
      (((1560 * P * d ^ 2 + 288_000_000 * P * d : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 44)
    ∧
    (d ≤ 2 ^ 40 → P * d ≤ 2 ^ 109 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme b)
        (maxUsers := maxUsers) (width := P) (depth := d)
        (countingMode := {.signingRequests}) (q := maxUsers * maxSignings) (1 / 2)) :=
  sorry

/-! ## Correctness -/

theorem correctness (b : Fin 33) :
    Correct (Spec.scheme b) fun q ↦ ((q : ℝ≥0∞) + 2 ^ 41) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508 :=
  sorry

/-! ## Costs of the honest parties -/

theorem fixedCosts (b : Fin 33) :
    CostsAtMost (Spec.scheme b) (266 * 2 ^ (b : ℕ) + 2 * (32 - b)) 126 :=
  sorry

theorem signingCost (b : Fin 33) :
    SignsWithin (Spec.scheme b) (calls := 9_627_535)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 160) :=
  sorry

/-! ## Random permutation model -/

theorem randomPermutationModelEquiv {α : Type}
    (game : OracleComp RandomPermutationOracles α) :
    runWithRandomPermutation game =ᵈ
      uniformPermutation >>= fun σ ↦ simulateQ (permutationImpl σ) game :=
  sorry

theorem randomPermutationModelEquiv_prEvent {α : Type}
    (game : OracleComp RandomPermutationOracles α) (p : α → Prop) :
    Pr{let a ← runWithRandomPermutation game}[p a] =
      Pr{let a ← uniformPermutation >>= fun σ ↦ simulateQ (permutationImpl σ) game}[p a] :=
  sorry

end leanXMSS
