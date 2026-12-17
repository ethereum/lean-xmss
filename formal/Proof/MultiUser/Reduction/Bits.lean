module

public import Proof.MultiUser.Reduction.Combine
public import Proof.MultiUser.Transfer

@[expose] public section

/-!
# Arithmetic from the multi-user bound to 158 security bits

For up to `2^40` users and `q ≥ 126` total work in `{direct, sign, verifier}`, combines
`forgeryBound n (q - 126 + 114)` and the RPM-to-ROM sponge transfer loss
`usersCalls n (q - 126)² / 2^509` into `min 1 (...) ≤ q · 2⁻¹⁵⁸` (`harith_users40`).
-/

open ENNReal

namespace leanXMSS.MultiUser.Core

open leanXMSS.Generic.Cost leanXMSS.Generic.Cost.KeyGenerationAndSigning
  leanXMSS.Generic.Cost.Verification leanXMSS.MultiUser

/-! ## Crude power-of-two bounds on worst-case permutation costs -/

theorem keygenCost_le : keygenCost ≤ 2 ^ 44 := by
  simp only [keygenCost, treeNodeCost, oneTimePublicKeyCost, otsSecretsCost, thCost,
    Generic.chainCount, Generic.logLifetime]
  norm_num

theorem signCost_le : signCost ≤ 2 ^ 49 := by
  simp only [signCost, otsSignCost, KeyGenerationAndSigning.openCost, otsSecretsCost, treePathCost,
    treeNodeCost, oneTimePublicKeyCost, thCost, Generic.chainCount, Generic.logLifetime,
    Generic.randomizerAttemptLimit]
  norm_num

theorem verifyCost_le : verifyCost ≤ 2 ^ 12 := by
  simp only [verifyCost, otsLeafCost, thCost, Generic.chainCount, Generic.logLifetime]
  norm_num

/-! ## `ℝ≥0∞` power-of-two helpers -/

theorem inv_two_pow_eq (a b c : ℕ) (h : a + b = c) :
    ((2 : ℝ≥0∞) ^ a)⁻¹ = 2 ^ b * (2 ^ c)⁻¹ := by
  have h0 : ∀ k, (2 : ℝ≥0∞) ^ k ≠ 0 := fun k => pow_ne_zero _ two_ne_zero
  have ht : ∀ k, (2 : ℝ≥0∞) ^ k ≠ ⊤ := fun k => pow_ne_top ofNat_ne_top
  rw [← h, pow_add, ENNReal.mul_inv (Or.inl (h0 a)) (Or.inl (ht a)), mul_left_comm,
    ENNReal.mul_inv_cancel (h0 b) (ht b), mul_one]

theorem inv_two_pow_le_inv_two_pow {a b : ℕ} (h : b ≤ a) :
    ((2 : ℝ≥0∞) ^ a)⁻¹ ≤ ((2 : ℝ≥0∞) ^ b)⁻¹ :=
  ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) h)

theorem two_pow_mul_inv_two_pow_le {a b c : ℕ} (h : a + c ≤ b) :
    (2 : ℝ≥0∞) ^ a * ((2 : ℝ≥0∞) ^ b)⁻¹ ≤ ((2 : ℝ≥0∞) ^ c)⁻¹ := by
  have h0 : (2 : ℝ≥0∞) ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
  have ht : (2 : ℝ≥0∞) ^ a ≠ ⊤ := pow_ne_top ofNat_ne_top
  calc (2 : ℝ≥0∞) ^ a * ((2 : ℝ≥0∞) ^ b)⁻¹
      ≤ (2 : ℝ≥0∞) ^ a * ((2 : ℝ≥0∞) ^ (a + c))⁻¹ :=
        mul_le_mul' le_rfl (inv_two_pow_le_inv_two_pow h)
    _ = ((2 : ℝ≥0∞) ^ c)⁻¹ := by
        rw [pow_add, ENNReal.mul_inv (Or.inl h0) (Or.inl ht), ← mul_assoc,
          ENNReal.mul_inv_cancel h0 ht, one_mul]

/-! ## Bounding the transfer loss and forgery bound for `n ≤ 2^40` -/

theorem usersCalls_le_mul {n q' q : ℕ} (hn : n ≤ 2 ^ 40) (hq' : q' ≤ q) (hq : 1 ≤ q) :
    usersCalls n q' ≤ q * 2 ^ 85 := by
  have hK := keygenCost_le
  have hS := signCost_le
  have hV := verifyCost_le
  have h1 : n * keygenCost ≤ q * 2 ^ 84 := by
    have ha : n * keygenCost ≤ 2 ^ 40 * 2 ^ 44 := Nat.mul_le_mul hn hK
    have hb : 2 ^ 40 * 2 ^ 44 = 2 ^ 84 := by rw [← pow_add]
    exact (ha.trans_eq hb).trans (Nat.le_mul_of_pos_left _ hq)
  have h2 : signCost * q' ≤ q * 2 ^ 49 := by
    rw [mul_comm]
    exact Nat.mul_le_mul hq' hS
  have h3 : verifyCost ≤ q * 2 ^ 12 := hV.trans (Nat.le_mul_of_pos_left _ hq)
  have h4 : 2 ^ 84 + 1 + 2 ^ 49 + 2 ^ 12 ≤ 2 ^ 85 := by norm_num
  calc usersCalls n q'
      = n * keygenCost + (q' + signCost * q') + verifyCost := rfl
    _ ≤ q * 2 ^ 84 + (q * 1 + q * 2 ^ 49) + q * 2 ^ 12 := by omega
    _ = q * (2 ^ 84 + 1 + 2 ^ 49 + 2 ^ 12) := by ring
    _ ≤ q * 2 ^ 85 := Nat.mul_le_mul_left q h4

theorem transferLoss_users40_le {n q' q : ℕ} (hn : n ≤ 2 ^ 40) (hq' : q' ≤ q) (hq : 1 ≤ q)
    (hqb : q < 2 ^ 158) :
    ((usersCalls n q' : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 ≤ (q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 181)⁻¹ := by
  have hU := usersCalls_le_mul hn hq' hq
  have h328 : 2 ^ 158 * (2 ^ 85) ^ 2 = 2 ^ 328 := by
    rw [← pow_mul, ← pow_add]
  have hnat : usersCalls n q' ^ 2 ≤ q * 2 ^ 328 := by
    calc usersCalls n q' ^ 2
        ≤ (q * 2 ^ 85) ^ 2 := Nat.pow_le_pow_left hU 2
      _ = q * (q * (2 ^ 85) ^ 2) := by ring
      _ ≤ q * (2 ^ 158 * (2 ^ 85) ^ 2) := Nat.mul_le_mul_left q (Nat.mul_le_mul_right _ hqb.le)
      _ = q * 2 ^ 328 := by rw [h328]
  have hcast : ((usersCalls n q' : ℕ) : ℝ≥0∞) ^ 2 ≤ (q : ℝ≥0∞) * 2 ^ 328 := by
    exact_mod_cast hnat
  calc ((usersCalls n q' : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509
      = ((usersCalls n q' : ℕ) : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 509)⁻¹ := div_eq_mul_inv _ _
    _ ≤ ((q : ℝ≥0∞) * 2 ^ 328) * ((2 : ℝ≥0∞) ^ 509)⁻¹ := mul_le_mul' hcast le_rfl
    _ = (q : ℝ≥0∞) * (2 ^ 328 * ((2 : ℝ≥0∞) ^ 509)⁻¹) := mul_assoc _ _ _
    _ ≤ (q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 181)⁻¹ :=
        mul_le_mul' le_rfl (two_pow_mul_inv_two_pow_le (by norm_num))

theorem pairs_le_two_pow_79 {n : ℕ} (hn : n ≤ 2 ^ 40) : n * (n - 1) / 2 ≤ 2 ^ 79 := by
  have h1 : n * (n - 1) ≤ 2 ^ 40 * 2 ^ 40 :=
    Nat.mul_le_mul hn ((Nat.sub_le n 1).trans hn)
  have h2 : 2 ^ 40 * 2 ^ 40 / 2 = 2 ^ 79 := by
    rw [← pow_add]
    have : 2 ^ 80 = 2 ^ 79 * 2 := by rw [pow_succ]
    rw [this, Nat.mul_div_cancel _ (by norm_num)]
  exact (Nat.div_le_div_right h1).trans_eq h2

theorem forgeryBound_users40_le {n qH q : ℕ} (hn : n ≤ 2 ^ 40) (hqH : qH ≤ q) (hq : 1 ≤ q) :
    forgeryBound n qH ≤
      (q : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ 159)⁻¹ + ((2 : ℝ≥0∞) ^ 176)⁻¹ +
        ((2 : ℝ≥0∞) ^ 240)⁻¹ + ((2 : ℝ≥0∞) ^ 216)⁻¹) := by
  have hC : ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) ≤ 2 ^ 79 := by
    exact_mod_cast pairs_le_two_pow_79 hn
  have hN : (n : ℝ≥0∞) ≤ 2 ^ 40 := by exact_mod_cast hn
  have hq1 : (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞) := by exact_mod_cast hq
  have hqH' : (qH : ℝ≥0∞) ≤ (q : ℝ≥0∞) := by exact_mod_cast hqH
  -- the pairs of users with a common key part: at most `2^-176`, so at most `q · 2^-176`
  have hterm1 : ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) *
        (1 / 2 ^ 256 + (1 + (322 * 2 ^ 32 : ℕ)) / 2 ^ 320) ≤
      (q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 176)⁻¹ := by
    have hsum : (1 : ℝ≥0∞) / 2 ^ 256 + (1 + (322 * 2 ^ 32 : ℕ)) / 2 ^ 320 ≤
        2 ^ 65 * ((2 : ℝ≥0∞) ^ 320)⁻¹ := by
      have e256 : (1 : ℝ≥0∞) / 2 ^ 256 = 2 ^ 64 * ((2 : ℝ≥0∞) ^ 320)⁻¹ := by
        rw [one_div]; exact inv_two_pow_eq 256 64 320 rfl
      rw [e256, div_eq_mul_inv, ← add_mul]
      refine mul_le_mul' ?_ le_rfl
      have hnat : 2 ^ 64 + (1 + 322 * 2 ^ 32) ≤ 2 ^ 65 := by norm_num
      exact_mod_cast hnat
    calc ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) *
            (1 / 2 ^ 256 + (1 + (322 * 2 ^ 32 : ℕ)) / 2 ^ 320)
        ≤ 2 ^ 79 * (2 ^ 65 * ((2 : ℝ≥0∞) ^ 320)⁻¹) := mul_le_mul' hC hsum
      _ = 2 ^ 144 * ((2 : ℝ≥0∞) ^ 320)⁻¹ := by rw [← mul_assoc, ← pow_add]
      _ ≤ ((2 : ℝ≥0∞) ^ 176)⁻¹ := two_pow_mul_inv_two_pow_le (by norm_num)
      _ = 1 * ((2 : ℝ≥0∞) ^ 176)⁻¹ := (one_mul _).symm
      _ ≤ (q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 176)⁻¹ := mul_le_mul' hq1 le_rfl
  -- the factor of the hash calls: at most `2^-159 + 2^-240 + 2^-216`
  have h2_160 : (2 : ℝ≥0∞) / 2 ^ 160 ≤ ((2 : ℝ≥0∞) ^ 159)⁻¹ := by
    rw [div_eq_mul_inv]
    simpa only [pow_one] using two_pow_mul_inv_two_pow_le (a := 1) (b := 160) (c := 159) (by norm_num)
  have hpairs_320 : 2 * ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) / 2 ^ 320 ≤ ((2 : ℝ≥0∞) ^ 240)⁻¹ := by
    calc 2 * ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) / 2 ^ 320
        = (2 * ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞)) * ((2 : ℝ≥0∞) ^ 320)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (2 * 2 ^ 79) * ((2 : ℝ≥0∞) ^ 320)⁻¹ := mul_le_mul' (mul_le_mul' le_rfl hC) le_rfl
      _ = 2 ^ 80 * ((2 : ℝ≥0∞) ^ 320)⁻¹ := by rw [← pow_succ']
      _ ≤ ((2 : ℝ≥0∞) ^ 240)⁻¹ := two_pow_mul_inv_two_pow_le (by norm_num)
  have hN_256 : (n : ℝ≥0∞) / 2 ^ 256 ≤ ((2 : ℝ≥0∞) ^ 216)⁻¹ := by
    calc (n : ℝ≥0∞) / 2 ^ 256
        = (n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ := div_eq_mul_inv _ _
      _ ≤ 2 ^ 40 * ((2 : ℝ≥0∞) ^ 256)⁻¹ := mul_le_mul' hN le_rfl
      _ ≤ ((2 : ℝ≥0∞) ^ 216)⁻¹ := two_pow_mul_inv_two_pow_le (by norm_num)
  have hterm2 : (2 / 2 ^ 160 + 2 * ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) / 2 ^ 320 +
        (n : ℝ≥0∞) / 2 ^ 256) * (qH : ℝ≥0∞) ≤
      (q : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ 159)⁻¹ + ((2 : ℝ≥0∞) ^ 240)⁻¹ + ((2 : ℝ≥0∞) ^ 216)⁻¹) := by
    rw [mul_comm (q : ℝ≥0∞)]
    exact mul_le_mul' (add_le_add (add_le_add h2_160 hpairs_320) hN_256) hqH'
  unfold forgeryBound
  calc _ ≤ (q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 176)⁻¹ +
        (q : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ 159)⁻¹ + ((2 : ℝ≥0∞) ^ 240)⁻¹ + ((2 : ℝ≥0∞) ^ 216)⁻¹) :=
        add_le_add hterm1 hterm2
    _ = _ := by ring

/-- **Arithmetic hypothesis of `stronglyUnforgeable_signMode_of_muRom_accept` for `2^40` users
and 158 security bits.** -/
theorem harith_users40 :
    ∀ n, 1 ≤ n → n ≤ 2 ^ 40 → ∀ q, 126 ≤ q →
      min 1 (forgeryBound n (q - 126 + 114) +
        ((usersCalls n (q - 126) : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509) ≤
        (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 158 := by
  intro n _ hn q hq
  rw [← ENNReal.inv_pow]
  by_cases hqb : q < 2 ^ 158
  · refine (min_le_right _ _).trans ?_
    have hq1 : 1 ≤ q := by omega
    have hqH : q - 126 + 114 ≤ q := by omega
    have hq' : q - 126 ≤ q := Nat.sub_le _ _
    have h1 := forgeryBound_users40_le hn hqH hq1
    have h2 := transferLoss_users40_le hn hq' hq1 hqb
    have htail : ((2 : ℝ≥0∞) ^ 176)⁻¹ + ((2 : ℝ≥0∞) ^ 240)⁻¹ + ((2 : ℝ≥0∞) ^ 216)⁻¹ +
        ((2 : ℝ≥0∞) ^ 181)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 159)⁻¹ := by
      have ha : ((2 : ℝ≥0∞) ^ 176)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 161)⁻¹ :=
        inv_two_pow_le_inv_two_pow (by norm_num)
      have hb : ((2 : ℝ≥0∞) ^ 240)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 161)⁻¹ :=
        inv_two_pow_le_inv_two_pow (by norm_num)
      have hc : ((2 : ℝ≥0∞) ^ 216)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 161)⁻¹ :=
        inv_two_pow_le_inv_two_pow (by norm_num)
      have hd : ((2 : ℝ≥0∞) ^ 181)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 161)⁻¹ :=
        inv_two_pow_le_inv_two_pow (by norm_num)
      have h4 : ((2 : ℝ≥0∞) ^ 161)⁻¹ + ((2 : ℝ≥0∞) ^ 161)⁻¹ +
          ((2 : ℝ≥0∞) ^ 161)⁻¹ + ((2 : ℝ≥0∞) ^ 161)⁻¹ = ((2 : ℝ≥0∞) ^ 159)⁻¹ := by
        have hsum : ((2 : ℝ≥0∞) ^ 161)⁻¹ + ((2 : ℝ≥0∞) ^ 161)⁻¹ +
            ((2 : ℝ≥0∞) ^ 161)⁻¹ + ((2 : ℝ≥0∞) ^ 161)⁻¹ =
            2 ^ 2 * ((2 : ℝ≥0∞) ^ 161)⁻¹ := by ring
        rw [hsum, ← inv_two_pow_eq 159 2 161 rfl]
      calc ((2 : ℝ≥0∞) ^ 176)⁻¹ + ((2 : ℝ≥0∞) ^ 240)⁻¹ + ((2 : ℝ≥0∞) ^ 216)⁻¹ +
              ((2 : ℝ≥0∞) ^ 181)⁻¹
          ≤ ((2 : ℝ≥0∞) ^ 161)⁻¹ + ((2 : ℝ≥0∞) ^ 161)⁻¹ + ((2 : ℝ≥0∞) ^ 161)⁻¹ +
              ((2 : ℝ≥0∞) ^ 161)⁻¹ := add_le_add (add_le_add (add_le_add ha hb) hc) hd
        _ = ((2 : ℝ≥0∞) ^ 159)⁻¹ := h4
    have hhalf : ((2 : ℝ≥0∞) ^ 159)⁻¹ + ((2 : ℝ≥0∞) ^ 159)⁻¹ = ((2 : ℝ≥0∞) ^ 158)⁻¹ := by
      have hsum : ((2 : ℝ≥0∞) ^ 159)⁻¹ + ((2 : ℝ≥0∞) ^ 159)⁻¹ =
          2 ^ 1 * ((2 : ℝ≥0∞) ^ 159)⁻¹ := by ring
      rw [hsum, ← inv_two_pow_eq 158 1 159 rfl]
    calc forgeryBound n (q - 126 + 114) +
            ((usersCalls n (q - 126) : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509
        ≤ (q : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ 159)⁻¹ + ((2 : ℝ≥0∞) ^ 176)⁻¹ +
            ((2 : ℝ≥0∞) ^ 240)⁻¹ + ((2 : ℝ≥0∞) ^ 216)⁻¹) +
          (q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 181)⁻¹ := add_le_add h1 h2
      _ = (q : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ 159)⁻¹ +
            (((2 : ℝ≥0∞) ^ 176)⁻¹ + ((2 : ℝ≥0∞) ^ 240)⁻¹ + ((2 : ℝ≥0∞) ^ 216)⁻¹ +
              ((2 : ℝ≥0∞) ^ 181)⁻¹)) := by ring
      _ ≤ (q : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ 159)⁻¹ + ((2 : ℝ≥0∞) ^ 159)⁻¹) :=
          mul_le_mul' le_rfl (add_le_add le_rfl htail)
      _ = (q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 158)⁻¹ := by rw [hhalf]
  · refine (min_le_left _ _).trans ?_
    have hge : (2 : ℝ≥0∞) ^ 158 ≤ (q : ℝ≥0∞) := by exact_mod_cast Nat.le_of_not_lt hqb
    calc (1 : ℝ≥0∞)
        = (2 : ℝ≥0∞) ^ 158 * ((2 : ℝ≥0∞) ^ 158)⁻¹ :=
          (ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) (pow_ne_top ofNat_ne_top)).symm
      _ ≤ (q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 158)⁻¹ := mul_le_mul' hge le_rfl

end leanXMSS.MultiUser.Core

end
