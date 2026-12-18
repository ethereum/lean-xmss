module

public import Proof.MultiUser.Infrastructure.Expectation

@[expose] public section

/-!
# Averages over finite types

Lemmas on `Cover.average`: linearity, monotonicity, resampling one coordinate of a function, and
the expectation of a uniform sample.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser.Cover

/-- The average of `f` over a finite type. -/
noncomputable def average {α : Type} [Fintype α] (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ x, f x) / Fintype.card α

variable {α β : Type} [Fintype α] [Fintype β]

theorem average_mono {f g : α → ℝ≥0∞} (h : ∀ x, f x ≤ g x) : average f ≤ average g :=
  ENNReal.div_le_div_right (Finset.sum_le_sum fun x _ => h x) _

theorem average_add (f g : α → ℝ≥0∞) : average (fun x => f x + g x) = average f + average g := by
  simp [average, Finset.sum_add_distrib, ENNReal.add_div]

theorem average_const_mul (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    average (fun x => c * f x) = c * average f := by
  simp [average, ← Finset.mul_sum, mul_div_assoc]

theorem average_const [Nonempty α] (c : ℝ≥0∞) : average (fun _ : α => c) = c := by
  have hcard : (Fintype.card α : ℝ≥0∞) ≠ 0 := by simp
  have htop : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := by simp
  simp only [average, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm, mul_div_assoc, ENNReal.div_self hcard htop, mul_one]

theorem average_le_of_le {f : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ x, f x ≤ c) : average f ≤ c := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp [average]
  · exact (average_mono h).trans (average_const c).le

/-- An average does not depend on how the points are named. -/
theorem average_equiv (e : α ≃ β) (f : β → ℝ≥0∞) : average (fun x => f (e x)) = average f := by
  simp only [average, Fintype.card_congr e]
  rw [Fintype.sum_equiv e (fun x => f (e x)) f fun _ => rfl]

/-- Averaging over two finite types in either order. -/
theorem average_comm (f : α → β → ℝ≥0∞) :
    average (fun x => average fun y => f x y) = average fun y => average fun x => f x y := by
  simp only [average, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm, mul_right_comm]

/-- The average of an indicator is the fraction of the points where it holds. -/
theorem average_indicator (p : α → Prop) [DecidablePred p] :
    average (fun x => if p x then (1 : ℝ≥0∞) else 0) =
      (Finset.univ.filter p).card / Fintype.card α := by
  simp [average]

/-- Summing over a function and a fresh value for one of its coordinates counts every function
once per value. -/
theorem sum_sum_update [DecidableEq α] (x : α) (G : (α → β) → ℝ≥0∞) :
    ∑ b, ∑ f : α → β, G (Function.update f x b) = Fintype.card β * ∑ f, G f := by
  have key : ∀ b, ∑ f : α → β, G (Function.update f x b) =
      ∑ p : β × ({j // j ≠ x} → β), G ((Equiv.funSplitAt x β).symm (b, p.2)) := by
    intro b
    refine Fintype.sum_equiv (Equiv.funSplitAt x β) _ _ fun f => congrArg G ?_
    funext j
    by_cases hj : j = x
    · subst hj; simp [Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [Equiv.funSplitAt, Equiv.piSplitAt, hj]
  simp_rw [key, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.sum_prod_type (f := fun p : β × ({j // j ≠ x} → β) =>
    G ((Equiv.funSplitAt x β).symm p))]
  exact Fintype.sum_equiv (Equiv.funSplitAt x β).symm _ _ fun _ => rfl

/-- Resampling one coordinate of a uniform function leaves it uniform. -/
theorem average_average_update [DecidableEq α] [Nonempty β] (x : α) (G : (α → β) → ℝ≥0∞) :
    average (fun b => average fun f : α → β => G (Function.update f x b)) = average G := by
  have hcard : (Fintype.card β : ℝ≥0∞) ≠ 0 := by simp
  have htop : (Fintype.card β : ℝ≥0∞) ≠ ⊤ := by simp
  simp only [average, div_eq_mul_inv, ← Finset.sum_mul]
  rw [sum_sum_update, mul_comm (Fintype.card β : ℝ≥0∞), mul_assoc, mul_assoc,
    mul_comm _ (Fintype.card β : ℝ≥0∞)⁻¹, ← mul_assoc (Fintype.card β : ℝ≥0∞),
    ENNReal.mul_inv_cancel hcard htop, one_mul]

/-- The expectation of a function of a uniform sample is its average. -/
theorem expectedValue_uniformSample [SampleableType α] (g : α → ℝ≥0∞) :
    expectedValue ($ᵗ α) g = average g := by
  simp [expectedValue_def, average, div_eq_mul_inv, Finset.sum_mul, mul_comm,
    SampleableType.prEvent_uniformSample_eq_singleton]

end leanXMSS.MultiUser.Cover

end
