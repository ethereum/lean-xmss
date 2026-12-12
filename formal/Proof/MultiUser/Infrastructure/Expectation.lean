module

public import VCVio.OracleComp.EvalDist.Sum
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.EvalDist.ProbabilityBounds

@[expose] public section

/-!
# Expected values of `ℝ≥0∞`-valued functions of a probabilistic computation

`expectedValue mx g` is `∑' x, Pr{let y ← mx}[y = x] * g x`, the average of `g` over the output of
`mx`. The laws below are the ones the recursions over a simulation use: `pure` and `bind`
(`expectedValue_bind` is the tower property), monotonicity, additivity, linearity over a `Finset`
sum, and the probability of an event as the expectation of its indicator.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanXMSS.MultiUser

variable {α β : Type}

/-- The expectation of `g` at the output of `mx`. -/
noncomputable def expectedValue (mx : ProbComp α) (g : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x, Pr{let y ← mx}[y = x] * g x

theorem expectedValue_def (mx : ProbComp α) (g : α → ℝ≥0∞) :
    expectedValue mx g = ∑' x, Pr{let y ← mx}[y = x] * g x := rfl

@[simp] theorem expectedValue_pure (x : α) (g : α → ℝ≥0∞) :
    expectedValue (pure x : ProbComp α) g = g x :=
  tsum_prEvent_pure_mul x g

/-- The tower property: averaging a bind is averaging the inner averages. -/
theorem expectedValue_bind (mx : ProbComp α) (my : α → ProbComp β) (g : β → ℝ≥0∞) :
    expectedValue (mx >>= my) g = expectedValue mx fun x => expectedValue (my x) g :=
  tsum_prEvent_bind_mul mx my g

@[simp] theorem expectedValue_map (mx : ProbComp α) (f : α → β) (g : β → ℝ≥0∞) :
    expectedValue (f <$> mx) g = expectedValue mx fun x => g (f x) :=
  tsum_prEvent_map_mul mx f g

theorem expectedValue_mono (mx : ProbComp α) {g h : α → ℝ≥0∞} (hgh : ∀ x, g x ≤ h x) :
    expectedValue mx g ≤ expectedValue mx h :=
  tsum_le_tsum fun x => mul_le_mul_right (hgh x) _

/-- `expectedValue_mono` with the hypothesis restricted to `support mx`. -/
theorem expectedValue_mono_of_support {mx : ProbComp α} {g h : α → ℝ≥0∞}
    (hgh : ∀ x ∈ support mx, g x ≤ h x) : expectedValue mx g ≤ expectedValue mx h := by
  refine tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ support mx
  · exact mul_le_mul_right (hgh x hx) _
  · rw [prEvent_eq_zero_of_not_mem_support mx hx, zero_mul, zero_mul]

theorem expectedValue_congr_of_support {mx : ProbComp α} {g h : α → ℝ≥0∞}
    (hgh : ∀ x ∈ support mx, g x = h x) : expectedValue mx g = expectedValue mx h :=
  le_antisymm (expectedValue_mono_of_support fun x hx => (hgh x hx).le)
    (expectedValue_mono_of_support fun x hx => (hgh x hx).ge)

/-- A constant function averages to itself. -/
theorem expectedValue_const (mx : ProbComp α) (c : ℝ≥0∞) :
    expectedValue mx (fun _ => c) = c := by
  rw [expectedValue_def, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

theorem expectedValue_le_of_le (mx : ProbComp α) {g : α → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ x, g x ≤ c) : expectedValue mx g ≤ c :=
  (expectedValue_mono mx h).trans (expectedValue_const mx c).le

theorem expectedValue_add (mx : ProbComp α) (g h : α → ℝ≥0∞) :
    expectedValue mx (fun x => g x + h x) = expectedValue mx g + expectedValue mx h := by
  simp only [expectedValue_def, mul_add, tsum_add]

/-- The probability of an event is the expectation of its indicator. -/
theorem expectedValue_ite_one (mx : ProbComp α) (p : α → Prop) [DecidablePred p] :
    expectedValue mx (fun x => if p x then 1 else 0) = Pr{let x ← mx}[p x] := by
  rw [prEvent_eq_tsum_ite, expectedValue_def]
  refine tsum_congr fun x => ?_
  split_ifs <;> simp

theorem expectedValue_mul_const (mx : ProbComp α) (g : α → ℝ≥0∞) (c : ℝ≥0∞) :
    expectedValue mx (fun x => g x * c) = expectedValue mx g * c := by
  simp only [expectedValue_def, ← mul_assoc, ENNReal.tsum_mul_right]

/-- Linearity over a finite sum of functions. -/
theorem expectedValue_finsetSum {ι' : Type} (mx : ProbComp α) (s : Finset ι')
    (g : ι' → α → ℝ≥0∞) :
    expectedValue mx (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, expectedValue mx (g i) := by
  simp only [expectedValue_def, Finset.mul_sum]
  exact Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable

end leanXMSS.MultiUser

end
