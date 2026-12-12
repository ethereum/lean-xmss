module

public import Proof.MultiUser.Infrastructure.Average

@[expose] public section

/-!
# Averages over pairs, under expectations and over tables

An average over pairs is an average of averages, and an average of expectations is the
expectation of the averages. A table has one value per coordinate, the values of different
coordinates in different types: resampling one coordinate of a uniform table leaves it uniform.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser.Cover

variable {α β : Type} [Fintype α] [Fintype β]

/-- An average of expectations is the expectation of the averages. -/
theorem average_expectedValue {γ : Type} (mx : ProbComp γ) (F : α → γ → ℝ≥0∞) :
    average (fun g => expectedValue mx (F g)) =
      expectedValue mx fun x => average fun g => F g x := by
  simp only [average, div_eq_mul_inv]
  rw [← expectedValue_finsetSum, expectedValue_mul_const]

/-- An average over pairs is an average of averages. -/
theorem average_prod (f : α × β → ℝ≥0∞) :
    average f = average fun x => average fun y => f (x, y) := by
  simp only [average, div_eq_mul_inv, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_mul,
    Fintype.sum_prod_type]
  rw [ENNReal.mul_inv (by simp) (by simp), mul_assoc, mul_comm (Fintype.card α : ℝ≥0∞)⁻¹,
    ← mul_assoc]

/-- Summing over a table and a fresh value for one of its coordinates counts every table once
per value. -/
theorem sum_sum_update_pi {κ : Type} [DecidableEq κ] [Fintype κ] {R : κ → Type}
    [∀ c, Fintype (R c)] (x : κ) (G : (∀ c, R c) → ℝ≥0∞) :
    ∑ b : R x, ∑ f : ∀ c, R c, G (Function.update f x b) = Fintype.card (R x) * ∑ f, G f := by
  have key : ∀ b : R x, ∑ f : ∀ c, R c, G (Function.update f x b) =
      ∑ p : R x × (∀ j : {j // j ≠ x}, R j), G ((Equiv.piSplitAt x R).symm (b, p.2)) := by
    intro b
    refine Fintype.sum_equiv (Equiv.piSplitAt x R) _ _ fun f => congrArg G ?_
    funext j
    by_cases hj : j = x
    · subst hj; simp [Equiv.piSplitAt]
    · simp [Equiv.piSplitAt, hj]
  simp_rw [key, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.sum_prod_type (f := fun p : R x × (∀ j : {j // j ≠ x}, R j) =>
    G ((Equiv.piSplitAt x R).symm p))]
  exact Fintype.sum_equiv (Equiv.piSplitAt x R).symm _ _ fun _ => rfl

/-- Resampling one coordinate of a uniform table leaves it uniform. -/
theorem average_average_update_pi {κ : Type} [DecidableEq κ] [Fintype κ] {R : κ → Type}
    [∀ c, Fintype (R c)] [∀ c, Nonempty (R c)] (x : κ) (G : (∀ c, R c) → ℝ≥0∞) :
    average (fun b : R x => average fun f : ∀ c, R c => G (Function.update f x b)) =
      average G := by
  have hcard : (Fintype.card (R x) : ℝ≥0∞) ≠ 0 := by simp
  have htop : (Fintype.card (R x) : ℝ≥0∞) ≠ ⊤ := by simp
  simp only [average, div_eq_mul_inv, ← Finset.sum_mul]
  rw [sum_sum_update_pi, mul_comm (Fintype.card (R x) : ℝ≥0∞), mul_assoc, mul_assoc,
    mul_comm _ (Fintype.card (R x) : ℝ≥0∞)⁻¹, ← mul_assoc (Fintype.card (R x) : ℝ≥0∞),
    ENNReal.mul_inv_cancel hcard htop, one_mul]

end leanXMSS.MultiUser.Cover

end
