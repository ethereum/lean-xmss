module

public import Proof.Signing.Codeword
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The number of attempts

`X = 9,354,979` attempts: the search rejects each with probability `1 - p`, `p = codeWords / 2^160`,
and `(1 - p)^X ≤ e^{-pX} ≤ 2^-160 / (1 + 1/200000)`, since `pX ≥ 160 · 0.6931471808 + 1/200000 >
160 log 2 + 1/200000`; the rest of `2^-160` holds the transfer's `Q² / 2^509` for `Q ≤ 2^161`
(`rho_pow_add_le`). (The least `X` with `e^{-pX} ≤ 2^-160` is `9,354,979`; with `(1 - p)^X`
itself, `9,354,924`.) Below `2^160` calls of the adversary, the game of at most `2^32` signatures
makes at most `2^161` calls, so the adaptive bound `(q + 1) · rho ^ X + Q² / 2^509` is at most
`(q + 1) · 2^-160` (`adaptive_bound_le`).
-/

open ENNReal

namespace leanXMSS.Spec.Gen

/-- The attempts of the signing bound. -/
def triesBound : ℕ := 9_354_979

theorem real_bound :
    (1 - (codeWords : ℝ) / 2 ^ 160) ^ triesBound ≤ ((2 : ℝ) ^ 160)⁻¹ * (1 + 1 / 200000)⁻¹ := by
  set p : ℝ := (codeWords : ℝ) / 2 ^ 160 with hp
  have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have hp1 : 0 ≤ 1 - p := by rw [hp]; norm_num [codeWords]
  have h2 : (1 - p) ^ triesBound ≤ Real.exp (triesBound * -p) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hp1 h1 _
  have hlog := Real.log_two_lt_d9
  have h3 : (triesBound : ℝ) * -p ≤ -Real.log (2 ^ 160) + -(1 / 200000) := by
    have : (160 : ℝ) * 0.6931471808 + 1 / 200000 ≤ triesBound * p := by
      rw [hp]; norm_num [triesBound, codeWords]
    rw [Real.log_pow]
    push_cast
    linarith
  have h4 : Real.exp (-Real.log (2 ^ 160) + -(1 / 200000)) =
      ((2 : ℝ) ^ 160)⁻¹ * (Real.exp (1 / 200000))⁻¹ := by
    rw [Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity)]
  have h5 : (Real.exp (1 / 200000))⁻¹ ≤ (1 + 1 / 200000 : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / 200000 : ℝ)])
  calc (1 - p) ^ triesBound ≤ Real.exp (triesBound * -p) := h2
    _ ≤ Real.exp (-Real.log (2 ^ 160) + -(1 / 200000)) := Real.exp_le_exp.mpr h3
    _ = ((2 : ℝ) ^ 160)⁻¹ * (Real.exp (1 / 200000))⁻¹ := h4
    _ ≤ ((2 : ℝ) ^ 160)⁻¹ * (1 + 1 / 200000)⁻¹ := mul_le_mul_of_nonneg_left h5 (by positivity)

set_option exponentiation.threshold 600 in
/-- **The signing bound's numbers**: `rho ^ X` and the transfer's term for at most `2^161` calls of
`π` together are at most `2^-160`. -/
theorem rho_pow_add_le {Q : ℕ} (hQ : Q ≤ 2 ^ 161) :
    rho ^ triesBound + ((Q : ℝ≥0∞) ^ 2) / 2 ^ 509 ≤ (2 : ℝ≥0∞)⁻¹ ^ 160 := by
  have hr : (1 - (codeWords : ℝ≥0∞) / 2 ^ 160) = ENNReal.ofReal (1 - (codeWords : ℝ) / 2 ^ 160) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  have hpow : rho ^ triesBound ≤ ENNReal.ofReal (((2 : ℝ) ^ 160)⁻¹ * (1 + 1 / 200000)⁻¹) := by
    refine (pow_le_pow_left' rho_le _).trans ?_
    rw [hr, ← ENNReal.ofReal_pow (by norm_num [codeWords])]
    exact ENNReal.ofReal_le_ofReal real_bound
  have hQ' : ((Q : ℝ≥0∞) ^ 2) / 2 ^ 509 = ENNReal.ofReal ((Q : ℝ) ^ 2 / 2 ^ 509) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have htarget : (2 : ℝ≥0∞)⁻¹ ^ 160 = ENNReal.ofReal (((2 : ℝ) ^ 160)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.inv_pow]
  have hQr : (Q : ℝ) ≤ 2 ^ 161 := by exact_mod_cast hQ
  have hsum : ((2 : ℝ) ^ 160)⁻¹ * (1 + 1 / 200000)⁻¹ + (Q : ℝ) ^ 2 / 2 ^ 509 ≤
      ((2 : ℝ) ^ 160)⁻¹ := by
    have hsq : (Q : ℝ) ^ 2 ≤ (2 ^ 161) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hQr 2
    have : (Q : ℝ) ^ 2 / 2 ^ 509 ≤ (2 ^ 161) ^ 2 / 2 ^ 509 :=
      div_le_div_of_nonneg_right hsq (by positivity)
    refine (add_le_add le_rfl this).trans ?_
    norm_num
  rw [hQ', htarget]
  refine (add_le_add hpow le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hsum

/-- **The adaptive bound's numbers**: below `2^160` calls of the adversary, `(q + 1) · rho ^ X` and
the transfer's term for key generation pruned to the leaf indices below `2^b`, `2^b` signatures and
the last one are at most `(q + 1) · 2^-160`. -/
theorem adaptive_bound_le {b : ℕ} (hb : b ≤ H) {q : ℕ} (hq : q < 2 ^ 160) :
    ((q : ℝ≥0∞) + 1) * rho ^ triesBound +
        ((keygenCalls b + (q + signCalls * 2 ^ b) + signCalls : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 ≤
      ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 160 := by
  have hQ : keygenCalls b + (q + signCalls * 2 ^ b) + signCalls ≤ 2 ^ 161 := by
    have hk := keygenCalls_le hb
    have hs : signCalls * 2 ^ b ≤ signCalls * 2 ^ H :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hb)
    rw [keygenCalls_H] at hk
    rw [signCalls_eq] at hs ⊢
    norm_num [H] at hq hs ⊢
    omega
  calc ((q : ℝ≥0∞) + 1) * rho ^ triesBound +
          ((keygenCalls b + (q + signCalls * 2 ^ b) + signCalls : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509
      ≤ ((q : ℝ≥0∞) + 1) * rho ^ triesBound + ((q : ℝ≥0∞) + 1) *
          (((keygenCalls b + (q + signCalls * 2 ^ b) + signCalls : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509) :=
        add_le_add le_rfl (le_mul_of_one_le_left zero_le le_add_self)
    _ = ((q : ℝ≥0∞) + 1) * (rho ^ triesBound +
          ((keygenCalls b + (q + signCalls * 2 ^ b) + signCalls : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509) :=
        (mul_add _ _ _).symm
    _ ≤ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 160 := mul_le_mul' le_rfl (rho_pow_add_le hQ)

end leanXMSS.Spec.Gen
