module

public import Proof.Rpm.Security
public import Proof.Rpm.Bridge

@[expose] public section

/-!
# The proofs' bound in units of `2^-160`

The security proof bounds the proofs' game by `rpmBound q`
(`leanXMSS.Security.leanXMSS_rpm_security`): the model's `(2q + ownModelSlack) · 2^-160`, the
verification's seed guesses `verifyHashCalls / 2^256`, and the sponge term `Q² / 2^509` of the
game's permutation calls `Q ≤ q + 2^100`. Below `2^159` calls the last two terms are below `2^-160`
(`rpmBound_le_two`), and the bound is `(2q + ownModelSlack + 1) · 2^-160`: security of `Spec.scheme`
at `bits` bits whenever `ownModelSlack + 1 ≤ 126 · 2^(160 - bits)`, `126` the calls of an accepting
verification (`spec_stronglyUnforgeable_of_slack`), so at 159 bits (`spec_stronglyUnforgeable_159`,
`ownModelSlack + 1 = 40 ≤ 252 = 126 · 2`). Counting only the adversary's own calls, the bound
`(2q + 40) · 2^-160 = (q + 20) · 2^-159` holds for every `q` (`spec_direct_le`), which is 154 bits for
`q ≥ 1` (`spec_stronglyUnforgeable_direct_154`).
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
/-- **The proofs' bound below `2^159` calls**: at most `(2q + ownModelSlack + 1) · 2^-160`. -/
theorem rpmBound_le_two (q : ℕ) (hq : q < 2 ^ 159) :
    rpmBound q ≤ ((2 * q + (ownModelSlack + 1) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 160 := by
  set Q := keygenCost + (q + signCost * Generic.lifetime) + verifyCost with hQdef
  have hQ : Q ≤ 2 ^ 159 + 2 ^ 100 := (permutationCalls_le q).trans (by omega)
  have hnat : (2 * q + ownModelSlack) * 2 ^ 349 + verifyHashCalls * 2 ^ 253 + Q ^ 2 ≤
      (2 * q + (ownModelSlack + 1)) * 2 ^ 349 := by
    have hQ2 : Q ^ 2 ≤ (2 ^ 159 + 2 ^ 100) ^ 2 := Nat.pow_le_pow_left hQ 2
    have hnum : 114 * 2 ^ 253 + (2 ^ 159 + 2 ^ 100) ^ 2 ≤ 2 ^ 349 := by norm_num
    rw [verifyHashCalls_eq]
    clear_value Q
    nlinarith
  have hsq : ((Q : ℝ≥0∞)) ^ 2 / 2 ^ 509 = ((Q ^ 2 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 509 := by
    rw [div_eq_mul_inv, ENNReal.inv_pow, Nat.cast_pow]
  have hrhs : ((2 * q + (ownModelSlack + 1) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 160 =
      (((2 * q + (ownModelSlack + 1)) * 2 ^ (509 - 160) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 509 := by
    rw [← div_two_pow_eq _ 160 509 (by norm_num), div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.inv_pow]
  unfold rpmBound Bridge.romAdversaryBound
  rw [← hQdef, hsq, hrhs, div_two_pow_eq _ 160 509 (by norm_num),
    div_two_pow_eq _ 256 509 (by norm_num), ← add_mul, ← add_mul]
  gcongr
  simp only [← Nat.cast_add]
  exact_mod_cast (by simpa using hnat)

/-- **Security of `Spec.scheme`** at `bits = 160 - k` bits, when `ownModelSlack + 1 ≤ 126 · 2^k`:
the proofs' bound (`leanXMSS_rpm_security`) through `rpmBound_le_two`, the byte encoding
(`Spec.encoding`) and the 126 calls of an accepting verification. -/
theorem spec_stronglyUnforgeable_of_slack (bits k : ℕ) (hk : bits + k = 160) (h2 : 2 ≤ 2 ^ k)
    (hc : ownModelSlack + 1 ≤ 126 * 2 ^ k) :
    StronglyUnforgeable Spec.scheme {.direct, .verifier} bits := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    norm_num at h2
  refine stronglyUnforgeable_of_scaled leanXMSS_rpm_security le_rfl (fun q hq ↦ ?_) h2 hc
  rw [hk]
  exact rpmBound_le_two q (hq.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- **Security of `Spec.scheme` at 159 bits**: `ownModelSlack + 1 = 40 ≤ 126 · 2`. -/
theorem spec_stronglyUnforgeable_159 : StronglyUnforgeable Spec.scheme {.direct, .verifier} 159 :=
  spec_stronglyUnforgeable_of_slack 159 1 rfl (by norm_num) (by rw [ownModelSlack_eq]; norm_num)

open Transfer in
/-- A bound on every path also bounds the advantage of an adversary whose `{direct}` calls are at
most `q` with probability one: `(q + slack) · 2^-bits`. -/
theorem _root_.leanXMSS.Model.StronglyUnforgeableOnPaths.advantage_le_direct
    {Seed PK SK Index M Sig : Type} [DecidableEq Index] [DecidableEq M] [DecidableEq Sig]
    {scheme : SignatureScheme Seed PK SK Index M Sig} {slack bits : ℕ}
    (h : StronglyUnforgeableOnPaths scheme slack bits) (q : ℕ)
    (adversary : PK → OracleComp (RandomPermutationOracles + SigningOracle Index M Sig)
      (Index × M × Sig))
    (hq : HasQueryBound scheme {.direct} adversary q) :
    advantage scheme adversary ≤ ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits := by
  have hbudget := (OracleComp.prEvent_eq_one_iff _ _).mp hq
  have hadv : advantage scheme adversary =
      Pr{let r ← runWithRandomPermutation (forgeryGame scheme adversary)}[
        r.1 = true ∧ r.2 .direct ≤ q] :=
    prEvent_congr_of_support _ _ _ fun r hr ↦
      ⟨fun hw ↦ ⟨hw, by simpa only [Finset.sum_singleton] using hbudget r hr⟩, And.left⟩
  rw [hadv]
  exact (prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦
    prEvent_countedGame_le_truncate σ scheme adversary q).trans
      (h q _ fun pk ↦ truncate_cost _ _ _)

/-- `Spec.scheme` on every path with slack `20` at 159 bits: the proofs' bound below `2^159` calls,
`(2q + 40) · 2^-160` (`rpmBound_le_two`), is `(q + 20) · 2^-159`. -/
theorem spec_stronglyUnforgeableOnPaths_20 : StronglyUnforgeableOnPaths Spec.scheme 20 159 := by
  refine Spec.encoding.stronglyUnforgeableOnPaths
    (stronglyUnforgeableOnPaths_of_advantageAtMost xmssScheme
      (advantageAtMost_xmssScheme leanXMSS_rpm_security)
      (by rw [Fintype.card_fin]) ?_)
  intro q hq
  exact (rpmBound_le_two q hq).trans
    (scaled_bound_le (k := 1) (by decide) (by rw [ownModelSlack_eq]; decide) q)

/-- An adversary whose `{direct}` calls are at most `q` with probability one has advantage at most
`(q + 20) · 2^-159` against `Spec.scheme`. -/
theorem spec_direct_le (q : ℕ)
    (adversary : Spec.Bytes → OracleComp
      (RandomPermutationOracles +
        SigningOracle (Fin (2 ^ Spec.H)) (Vector UInt8 Spec.MSG_LEN) Spec.Bytes)
      (Fin (2 ^ Spec.H) × Vector UInt8 Spec.MSG_LEN × Spec.Bytes))
    (hq : HasQueryBound Spec.scheme {.direct} adversary q) :
    advantage Spec.scheme adversary ≤ ((q : ℝ≥0∞) + 20) * (2 : ℝ≥0∞)⁻¹ ^ 159 := by
  simpa only [Nat.cast_ofNat] using
    spec_stronglyUnforgeableOnPaths_20.advantage_le_direct q adversary hq

/-- **Security of `Spec.scheme` at 154 bits in the mode `{direct}`**: `q + 20 ≤ 2^5 · q` for
`q ≥ 1`. -/
theorem spec_stronglyUnforgeable_direct_154 : StronglyUnforgeable Spec.scheme {.direct} 154 := by
  intro q hq adversary ha
  refine (spec_direct_le q adversary ha).trans ?_
  calc
    _ ≤ ((q * 2 ^ 5 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 159 := by
      gcongr ?_ * _
      exact_mod_cast (by omega : q + 20 ≤ q * 2 ^ 5)
    _ = (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 154 := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show 159 = 5 + 154 by decide,
        pow_add, mul_assoc, ← mul_assoc ((2 : ℝ≥0∞) ^ 5), ← mul_pow,
        ENNReal.mul_inv_cancel two_ne_zero ofNat_ne_top, one_pow, one_mul]

end leanXMSS.Rpm

end
