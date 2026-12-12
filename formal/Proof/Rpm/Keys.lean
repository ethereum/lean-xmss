module

public import Proof.Rpm.Security
public import Proof.Rpm.Bridge

@[expose] public section

/-!
# The proofs' bound in units of `2^-144`

The security proof bounds the proofs' game by `rpmBound q`
(`leanXMSS.Security.leanXMSS_rpm_security`): the model's `(2q + ownModelSlack) · 2^-144`, the
verification's seed guesses `verifyHashCalls / 2^256`, and the sponge term `Q² / 2^509` of the
game's permutation calls `Q ≤ q + 2^100`. Below `2^143` calls the last two terms are below `2^-144`
(`rpmBound_le_two`), and the bound is `(2q + ownModelSlack + 1) · 2^-144`: security of `Spec.scheme`
at `bits` bits whenever `ownModelSlack + 1 ≤ 112 · 2^(144 - bits)`, `112` the calls of an accepting
verification (`spec_stronglyUnforgeable_of_slack`), so at 143 bits (`spec_stronglyUnforgeable_143`,
`ownModelSlack + 1 = 224 = 112 · 2`).
-/

open ENNReal

namespace leanXMSS.Rpm

open Model Transfer Generic Security Generic.Cost Generic.Cost.KeyGenerationAndSigning
  Generic.Cost.Verification

/-- A count over `2^k`, in units of `2^-N`. -/
theorem div_two_pow_eq (n k N : ℕ) (hk : k ≤ N) :
    (n : ℝ≥0∞) / ((2 ^ k : ℕ) : ℝ≥0∞) =
      ((n * 2 ^ (N - k) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow, show k + j - k = j by omega,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_assoc]
  congr 1
  rw [mul_comm ((2 : ℝ≥0∞)⁻¹ ^ k), ← mul_assoc, ← mul_pow,
    ENNReal.mul_inv_cancel two_ne_zero ofNat_ne_top, one_pow, one_mul]

/-- The game's permutation calls, a request per leaf index: at most `q + 2^100`. -/
theorem permutationCalls_le (q : ℕ) :
    keygenCost + (q + signCost * Generic.lifetime) + verifyCost ≤ q + 2 ^ 100 := by
  have : keygenCost + signCost * Generic.lifetime + verifyCost ≤ 2 ^ 100 := by
    simp only [keygenCost, signCost, verifyCost, otsLeafCost, otsSignCost, openCost,
      otsSecretsCost, oneTimePublicKeyCost, treeNodeCost, treePathCost, thCost, chainCount,
      logLifetime, Generic.lifetime, randomizerAttemptLimit]
    norm_num
  omega

set_option exponentiation.threshold 600 in
/-- **The proofs' bound below `2^143` calls**: at most `(2q + ownModelSlack + 1) · 2^-144`. -/
theorem rpmBound_le_two (q : ℕ) (hq : q < 2 ^ 143) :
    rpmBound q ≤ ((2 * q + (ownModelSlack + 1) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 144 := by
  set Q := keygenCost + (q + signCost * Generic.lifetime) + verifyCost with hQdef
  have hQ : Q ≤ 2 ^ 143 + 2 ^ 100 := (permutationCalls_le q).trans (by omega)
  have hnat : (2 * q + ownModelSlack) * 2 ^ 365 + verifyHashCalls * 2 ^ 253 + Q ^ 2 ≤
      (2 * q + (ownModelSlack + 1)) * 2 ^ 365 := by
    have hQ2 : Q ^ 2 ≤ (2 ^ 143 + 2 ^ 100) ^ 2 := Nat.pow_le_pow_left hQ 2
    have hnum : 103 * 2 ^ 253 + (2 ^ 143 + 2 ^ 100) ^ 2 ≤ 2 ^ 365 := by norm_num
    rw [verifyHashCalls_eq]
    clear_value Q
    nlinarith
  have hsq : ((Q : ℝ≥0∞)) ^ 2 / 2 ^ 509 = ((Q ^ 2 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 509 := by
    rw [div_eq_mul_inv, ENNReal.inv_pow, Nat.cast_pow]
  have hrhs : ((2 * q + (ownModelSlack + 1) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 144 =
      (((2 * q + (ownModelSlack + 1)) * 2 ^ (509 - 144) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 509 := by
    rw [← div_two_pow_eq _ 144 509 (by norm_num), div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.inv_pow]
  unfold rpmBound Bridge.romAdversaryBound
  rw [← hQdef, hsq, hrhs, div_two_pow_eq _ 144 509 (by norm_num),
    div_two_pow_eq _ 256 509 (by norm_num), ← add_mul, ← add_mul]
  gcongr
  simp only [← Nat.cast_add]
  exact_mod_cast (by simpa using hnat)

/-- **One-key security of `Spec.scheme`** at `bits = 144 - k` bits. -/
theorem spec_stronglyUnforgeable_oneKey_of_slack (bits k : ℕ) (hk : bits + k = 144) (h2 : 2 ≤ 2 ^ k)
    (hc : ownModelSlack + 1 ≤ 112 * 2 ^ k) :
    SingleUser.StronglyUnforgeable Spec.scheme {.direct, .verifier} bits := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    norm_num at h2
  refine stronglyUnforgeable_oneKey_of_scaled leanXMSS_rpm_security le_rfl (fun q hq ↦ ?_) h2 hc
  rw [hk]
  exact rpmBound_le_two q (hq.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- **Security of `Spec.scheme`** for one user at `bits = 144 - k` bits, when
`ownModelSlack + 1 ≤ 112 · 2^k`. -/
theorem spec_stronglyUnforgeable_of_slack (bits k : ℕ) (hk : bits + k = 144) (h2 : 2 ≤ 2 ^ k)
    (hc : ownModelSlack + 1 ≤ 112 * 2 ^ k) :
    StronglyUnforgeable Spec.scheme 1 {.direct, .verifier} bits :=
  stronglyUnforgeable_one Spec.scheme (spec_stronglyUnforgeable_oneKey_of_slack bits k hk h2 hc)

/-- **One-key security of `Spec.scheme` at 143 bits**: `ownModelSlack + 1 = 224 ≤ 112 · 2`. -/
theorem spec_stronglyUnforgeable_oneKey_143 :
    SingleUser.StronglyUnforgeable Spec.scheme {.direct, .verifier} 143 :=
  spec_stronglyUnforgeable_oneKey_of_slack 143 1 rfl (by norm_num) (by rw [ownModelSlack_eq]; norm_num)

/-- **Security of `Spec.scheme` for one user at 143 bits**: `ownModelSlack + 1 = 224 ≤ 112 · 2`. -/
theorem spec_stronglyUnforgeable_143 :
    StronglyUnforgeable Spec.scheme 1 {.direct, .verifier} 143 :=
  stronglyUnforgeable_one Spec.scheme spec_stronglyUnforgeable_oneKey_143

/-- **Generic multi-user security of `Spec.scheme`**: up to `2^k` users at `143 - k` bits, in the
mode `{direct, keygen, signer, verifier}`, by guessing the user of the forgery. -/
theorem spec_stronglyUnforgeable_users (k : ℕ) :
    StronglyUnforgeable Spec.scheme (2 ^ k) {.direct, .keygen, .signer, .verifier} (143 - k) :=
  stronglyUnforgeable_users Spec.scheme (by decide)
    (SingleUser.stronglyUnforgeable_mono_mode Spec.scheme (by decide)
      spec_stronglyUnforgeable_oneKey_143)
    k (2 ^ k) le_rfl

end leanXMSS.Rpm

end
