module

public import Proof.Rom.Security
public import Proof.Rpm.Cost

section

@[expose] public section

/-!
# Pruned leanXMSS in the random-permutation model

For every leaf range `r : Spec.LeafRange`, the pruned ROM theorem (`Pruned.pruned_rom_security r`)
is `leanXMSS.Transfer.RomBoundAdv` for the pruned hash-query scheme (`romBoundAdv r`), and lifts to
the random-permutation model via `leanXMSS.Transfer.advantageAtMost_of_romBoundAdv`
(`rpm_security r`), adding the sponges' indifferentiability term `Q² / 2^509`. Below `2^143`
adversary calls, all secondary terms sum to below `2^-144` (`rpmBound_le_two`), preserving the
exact 143-bit security level for every `r : Spec.LeafRange`.
-/

open ENNReal leanXMSS.Spec leanXMSS.Security

namespace leanXMSS.Pruned

/-- **The pruned ROM theorem in the form of `RomBoundAdv`**. -/
theorem romBoundAdv (r : LeafRange) :
    leanXMSS.Transfer.RomBoundAdv leanXMSS.Generic.xofReadingOf.cut (schemeWithHash r)
      romAdversaryBound leanXMSS.Generic.lifetime :=
  fun q main hq _ ↦ pruned_rom_security r q main hq

open leanXMSS.Generic.Cost.KeyGenerationAndSigning leanXMSS.Generic.Cost.Verification in
/-- **The pruned RPM bound** at `q` adversary calls of `π`/`π⁻¹` and at most `lifetime` signing
requests. -/
noncomputable def rpmBound (q : ℕ) : ℝ≥0∞ :=
  romAdversaryBound q +
    ((keygenCost + (q + signCost * leanXMSS.Generic.lifetime) + verifyCost : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509

/-- **Pruned leanXMSS in the random-permutation model**: for every leaf range `r : LeafRange`,
an adversary with at most `q` calls of `π`/`π⁻¹` and `lifetime` signing requests forges with
probability at most `rpmBound q`. -/
theorem rpm_security (r : LeafRange) :
    leanXMSS.Transfer.SufCma.AdvantageAtMost (sufCmaScheme r) leanXMSS.Generic.lifetime rpmBound := by
  apply advantageAtMost_of_overPermutation r
  exact leanXMSS.Transfer.advantageAtMost_of_romBoundAdv leanXMSS.Generic.keccakReading
    leanXMSS.Generic.xofReadingOf (schemeWithHash r) (romBoundAdv r)
    (fun seed ↦ scheme_eq r ▸ sufCmaScheme_generateKeys_cost r seed)
    (fun sk req ↦ scheme_eq r ▸ sufCmaScheme_sign_cost r sk req)
    (fun pk f ↦ scheme_eq r ▸ sufCmaScheme_verify_cost r pk f)

open leanXMSS.Generic.Cost leanXMSS.Generic.Cost.KeyGenerationAndSigning
  leanXMSS.Generic.Cost.Verification in
private theorem permutationCalls_le (q : ℕ) :
    keygenCost + (q + signCost * leanXMSS.Generic.lifetime) + verifyCost ≤ q + 2 ^ 100 := by
  have : keygenCost + signCost * leanXMSS.Generic.lifetime + verifyCost ≤ 2 ^ 100 := by
    simp only [keygenCost, signCost, verifyCost, otsLeafCost, otsSignCost, openCost,
      otsSecretsCost, oneTimePublicKeyCost, treeNodeCost, treePathCost, thCost,
      leanXMSS.Generic.chainCount, leanXMSS.Generic.logLifetime, leanXMSS.Generic.lifetime,
      leanXMSS.Generic.randomizerAttemptLimit]
    norm_num
  omega

private theorem div_two_pow_eq (n k N : ℕ) (hk : k ≤ N) :
    (n : ℝ≥0∞) / ((2 ^ k : ℕ) : ℝ≥0∞) =
      ((n * 2 ^ (N - k) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow, show k + j - k = j by omega,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_assoc]
  congr 1
  rw [mul_comm ((2 : ℝ≥0∞)⁻¹ ^ k), ← mul_assoc, ← mul_pow,
    ENNReal.mul_inv_cancel two_ne_zero ofNat_ne_top, one_pow, one_mul]

set_option exponentiation.threshold 600 in
/-- **The pruned RPM bound below `2^143` calls**: at most `(2q + ownModelSlack + 1) · 2^-144`,
matching the exact 143-bit security level of the full-tree scheme. -/
theorem rpmBound_le_two (q : ℕ) (hq : q < 2 ^ 143) :
    rpmBound q ≤ ((2 * q + (ownModelSlack + 1) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 144 := by
  set Q := leanXMSS.Generic.Cost.KeyGenerationAndSigning.keygenCost +
    (q + leanXMSS.Generic.Cost.KeyGenerationAndSigning.signCost * leanXMSS.Generic.lifetime) +
    leanXMSS.Generic.Cost.Verification.verifyCost with hQdef
  have hQ : Q ≤ 2 ^ 143 + 2 ^ 100 := (permutationCalls_le q).trans (by omega)
  have hnat : (2 * q + ownModelSlack) * 2 ^ 365 + verifyHashCalls * 2 ^ 253 +
      (q + verifyHashCalls) * 2 ^ 221 + Q ^ 2 ≤
      (2 * q + (ownModelSlack + 1)) * 2 ^ 365 := by
    have hQ2 : Q ^ 2 ≤ (2 ^ 143 + 2 ^ 100) ^ 2 := Nat.pow_le_pow_left hQ 2
    have hnum : 103 * 2 ^ 253 + (2 ^ 143 + 103) * 2 ^ 221 + (2 ^ 143 + 2 ^ 100) ^ 2 ≤ 2 ^ 365 := by
      norm_num
    rw [verifyHashCalls_eq]
    clear_value Q
    nlinarith
  have hsq : ((Q : ℝ≥0∞)) ^ 2 / 2 ^ 509 = ((Q ^ 2 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 509 := by
    rw [div_eq_mul_inv, ENNReal.inv_pow, Nat.cast_pow]
  have hrhs : ((2 * q + (ownModelSlack + 1) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 144 =
      (((2 * q + (ownModelSlack + 1)) * 2 ^ (509 - 144) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 509 := by
    rw [← div_two_pow_eq _ 144 509 (by norm_num), div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.inv_pow]
  unfold rpmBound romAdversaryBound
  rw [← hQdef, hsq, hrhs, div_two_pow_eq _ 144 509 (by norm_num),
    div_two_pow_eq _ 256 509 (by norm_num), div_two_pow_eq _ 288 509 (by norm_num),
    ← add_mul, ← add_mul, ← add_mul]
  gcongr
  simp only [← Nat.cast_add]
  exact_mod_cast (by simpa using hnat)

end leanXMSS.Pruned
end

end
