module

public import Proof.Correctness.Transfer
public import Proof.Signing.Numbers

@[expose] public section

/-!
# The numbers of the correctness bound

A search that rejects `2^31` answers in a row: at most `(1 - p)^(2^31) ≤ e^{-p 2^31} ≤ 2^-509`,
`p 2^31 ≈ 16,525`. Key generation and one signature make `Vc r ≤ 1,022,202,459,315 < 2^41` calls of
`π`, so `(q + Vc r) 2^-509 + (q + Vc r)² / 2^509 ≤ (q + 2^41)² / 2^508`.
-/

open ENNReal

namespace leanXMSS.Correctness

open Spec Spec.Gen

theorem real_rho_pow : (1 - (codeWords : ℝ) / 2 ^ 144) ^ 2 ^ 31 ≤ ((2 : ℝ) ^ 509)⁻¹ := by
  set p : ℝ := (codeWords : ℝ) / 2 ^ 144 with hp
  have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have hp1 : 0 ≤ 1 - p := by rw [hp]; norm_num [codeWords]
  have h2 : (1 - p) ^ 2 ^ 31 ≤ Real.exp (((2 ^ 31 : ℕ) : ℝ) * -p) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hp1 h1 _
  have hlog := Real.log_two_lt_d9
  have h3 : ((2 ^ 31 : ℕ) : ℝ) * -p ≤ -Real.log (2 ^ 509) := by
    have : (509 : ℝ) * 0.6931471808 ≤ ((2 ^ 31 : ℕ) : ℝ) * p := by
      rw [hp]; norm_num [codeWords]
    rw [Real.log_pow]
    push_cast at this ⊢
    linarith
  calc (1 - p) ^ 2 ^ 31 ≤ Real.exp (((2 ^ 31 : ℕ) : ℝ) * -p) := h2
    _ ≤ Real.exp (-Real.log (2 ^ 509)) := Real.exp_le_exp.mpr h3
    _ = ((2 : ℝ) ^ 509)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]

/-- A search that rejects `2^31` answers in a row: at most `2^-509`. -/
theorem rho_pow_le : rho ^ 2 ^ 31 ≤ (2 : ℝ≥0∞)⁻¹ ^ 509 := by
  have hr : (1 - (codeWords : ℝ≥0∞) / 2 ^ 144) = ENNReal.ofReal (1 - (codeWords : ℝ) / 2 ^ 144) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have htarget : (2 : ℝ≥0∞)⁻¹ ^ 509 = ENNReal.ofReal (((2 : ℝ) ^ 509)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.inv_pow]
  refine (pow_le_pow_left' rho_le _).trans ?_
  rw [hr, ← ENNReal.ofReal_pow (by norm_num [codeWords]), htarget]
  exact ENNReal.ofReal_le_ofReal real_rho_pow

theorem Vc_le (r : LeafRange) : Vc r ≤ 2 ^ 41 := by
  rw [Vc, signCalls_eq]
  have := Calls.keygenCalls_le_full r
  omega

/-- The bound in the adversary's calls. -/
theorem bound_le (r : LeafRange) (q : ℕ) :
    ((q + Vc r : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 509 +
        ((0 + (q + 0 * 0) + Vc r : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 ≤
      ((q : ℝ≥0∞) + 2 ^ 41) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508 := by
  rw [show 0 + (q + 0 * 0) + Vc r = q + Vc r by ring]
  have hN : ((q + Vc r : ℕ) : ℝ≥0∞) ≤ (q : ℝ≥0∞) + 2 ^ 41 := by
    have : ((q + Vc r : ℕ) : ℝ≥0∞) ≤ ((q + 2 ^ 41 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast Nat.add_le_add_left (Vc_le r) q
    push_cast at this ⊢
    exact this.trans_eq (by norm_num)
  have h1 : (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞) + 2 ^ 41 :=
    (one_le_pow₀ (one_le_two : (1 : ℝ≥0∞) ≤ 2)).trans le_add_self
  have hsq : (q : ℝ≥0∞) + 2 ^ 41 ≤ ((q : ℝ≥0∞) + 2 ^ 41) ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left' h1
  have hhalf : (2 : ℝ≥0∞)⁻¹ ^ 508 = (2 : ℝ≥0∞)⁻¹ ^ 509 + (2 : ℝ≥0∞)⁻¹ ^ 509 := by
    rw [pow_succ _ 508, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  rw [hhalf, mul_add, ENNReal.div_eq_inv_mul, ← ENNReal.inv_pow,
    mul_comm ((2 ^ 509 : ℝ≥0∞)⁻¹) (((q + Vc r : ℕ) : ℝ≥0∞) ^ 2)]
  exact add_le_add (mul_le_mul' (hN.trans hsq) le_rfl)
    (mul_le_mul' (pow_le_pow_left' hN 2) le_rfl)

end leanXMSS.Correctness
