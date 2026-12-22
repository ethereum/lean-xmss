module

public import Proof.MultiUser.Reduction.Combine
public import Proof.MultiUser.Transfer

@[expose] public section

/-!
# Arithmetic from the multi-user bound to 158 security bits

For up to `2^40` users and `q ≥ 126` total work in `{direct, signingRequests, verifier}`, combines
`forgeryBound n (q - 126 + 114)` and the RPM-to-ROM sponge transfer loss
`usersCalls n (q - 126)² / 2^509` into `min 1 (...) ≤ q · 2⁻¹⁵⁸` (`harith_users40`); for one user
with at most `2^32` signing requests and `q ≥ 126` total work in `{direct, verifier}`,
`forgeryBound 1 (q - 12) = 2 (q - 12) / 2^160` and `usersCallsCut 1 (q - 126) 2^32² / 2^509` into
`min 1 (...) ≤ q · 2⁻¹⁵⁹` (`harith_one`).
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

/-- The sponges' loss for a game of at most `q · 2^85` calls, below `2^158`: at most
`q · 2^-181`. -/
theorem transferLoss_le {U q : ℕ} (hU : U ≤ q * 2 ^ 85) (hqb : q < 2 ^ 158) :
    ((U : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 ≤ (q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 181)⁻¹ := by
  have h328 : 2 ^ 158 * (2 ^ 85) ^ 2 = 2 ^ 328 := by
    rw [← pow_mul, ← pow_add]
  have hnat : U ^ 2 ≤ q * 2 ^ 328 := by
    calc U ^ 2
        ≤ (q * 2 ^ 85) ^ 2 := Nat.pow_le_pow_left hU 2
      _ = q * (q * (2 ^ 85) ^ 2) := by ring
      _ ≤ q * (2 ^ 158 * (2 ^ 85) ^ 2) := Nat.mul_le_mul_left q (Nat.mul_le_mul_right _ hqb.le)
      _ = q * 2 ^ 328 := by rw [h328]
  have hcast : ((U : ℕ) : ℝ≥0∞) ^ 2 ≤ (q : ℝ≥0∞) * 2 ^ 328 := by
    exact_mod_cast hnat
  calc ((U : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509
      = ((U : ℕ) : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 509)⁻¹ := div_eq_mul_inv _ _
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
  have hterm2 : (max (2 / 2 ^ 160) ((n : ℝ≥0∞) / 2 ^ 256) +
        2 * ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) / 2 ^ 320) * (qH : ℝ≥0∞) ≤
      (q : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ 159)⁻¹ + ((2 : ℝ≥0∞) ^ 240)⁻¹ + ((2 : ℝ≥0∞) ^ 216)⁻¹) := by
    rw [mul_comm (q : ℝ≥0∞)]
    refine mul_le_mul' ?_ hqH'
    calc max (2 / 2 ^ 160) ((n : ℝ≥0∞) / 2 ^ 256) + 2 * ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) / 2 ^ 320
        ≤ (2 / 2 ^ 160 + (n : ℝ≥0∞) / 2 ^ 256) + 2 * ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) / 2 ^ 320 :=
          add_le_add (max_le le_self_add le_add_self) le_rfl
      _ = 2 / 2 ^ 160 + 2 * ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) / 2 ^ 320 + (n : ℝ≥0∞) / 2 ^ 256 :=
          add_right_comm _ _ _
      _ ≤ _ := add_le_add (add_le_add h2_160 hpairs_320) hN_256
  unfold forgeryBound
  calc _ ≤ (q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 176)⁻¹ +
        (q : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ 159)⁻¹ + ((2 : ℝ≥0∞) ^ 240)⁻¹ + ((2 : ℝ≥0∞) ^ 216)⁻¹) :=
        add_le_add hterm1 hterm2
    _ = _ := by ring

/-- The forgery bound for at most `2^40` users and a game of at most `q · 2^85` calls of `π` and
`π⁻¹`: at most `q · 2^-158`. -/
theorem harith_of_calls {n : ℕ} (hn : n ≤ 2 ^ 40) (U : ℕ → ℕ)
    (hU : ∀ q, 1 ≤ q → U q ≤ q * 2 ^ 85) :
    ∀ q, 126 ≤ q →
      min 1 (forgeryBound n (q - 126 + 114) + ((U q : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509) ≤
        (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 158 := by
  intro q hq
  rw [← ENNReal.inv_pow]
  by_cases hqb : q < 2 ^ 158
  · refine (min_le_right _ _).trans ?_
    have hq1 : 1 ≤ q := by omega
    have hqH : q - 126 + 114 ≤ q := by omega
    have h1 := forgeryBound_users40_le hn hqH hq1
    have h2 := transferLoss_le (hU q hq1) hqb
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
    calc forgeryBound n (q - 126 + 114) + ((U q : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509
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

/-- **Arithmetic hypothesis of `stronglyUnforgeable_signMode_of_muRom_accept` for `2^40` users
and 158 security bits.** -/
theorem harith_users40 :
    ∀ n, 1 ≤ n → n ≤ 2 ^ 40 → ∀ q, 126 ≤ q →
      min 1 (forgeryBound n (q - 126 + 114) +
        ((usersCalls n (q - 126) : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509) ≤
        (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 158 :=
  fun n _ hn ↦ harith_of_calls hn (fun q ↦ usersCalls n (q - 126))
    (fun _ hq ↦ usersCalls_le_mul hn (Nat.sub_le _ _) hq)

/-- One user with at most `2^32` signing requests and `q'` own calls: at most `q' + 2^82` calls. -/
theorem usersCallsCut_one_le (q' : ℕ) : usersCallsCut 1 q' (2 ^ 32) ≤ q' + 2 ^ 82 := by
  have hK := keygenCost_le
  have hS := signCost_le
  have hV := verifyCost_le
  have h2 : signCost * 2 ^ 32 ≤ 2 ^ 81 := by
    calc signCost * 2 ^ 32 ≤ 2 ^ 49 * 2 ^ 32 := Nat.mul_le_mul_right _ hS
      _ = 2 ^ 81 := by rw [← pow_add]
  have h4 : 2 ^ 44 + 2 ^ 81 + 2 ^ 12 ≤ 2 ^ 82 := by norm_num
  calc usersCallsCut 1 q' (2 ^ 32)
      = 1 * keygenCost + (q' + signCost * 2 ^ 32) + verifyCost := rfl
    _ ≤ 1 * 2 ^ 44 + (q' + 2 ^ 81) + 2 ^ 12 :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 hK) (Nat.add_le_add_left h2 _)) hV
    _ = q' + (2 ^ 44 + 2 ^ 81 + 2 ^ 12) := by ring
    _ ≤ q' + 2 ^ 82 := Nat.add_le_add_left h4 _

theorem two_div_two_pow_160 : (2 : ℝ≥0∞) / 2 ^ 160 = ((2 : ℝ≥0∞) ^ 159)⁻¹ := by
  rw [div_eq_mul_inv, inv_two_pow_eq 159 1 160 rfl, pow_one]

/-- The forgery bound of one user: `2 · qH / 2^160`, a hash call claiming or aiming at a digest
(`2 / 2^160`) or claiming the seed or the randomizer's secret (`1 / 2^256`), and no pair of users. -/
theorem forgeryBound_one (qH : ℕ) : forgeryBound 1 qH = 2 / 2 ^ 160 * qH := by
  have hmax : max ((2 : ℝ≥0∞) / 2 ^ 160) (((1 : ℕ) : ℝ≥0∞) / 2 ^ 256) = 2 / 2 ^ 160 := by
    refine max_eq_left ?_
    rw [Nat.cast_one, one_div, two_div_two_pow_160]
    exact inv_two_pow_le_inv_two_pow (by norm_num)
  unfold forgeryBound
  rw [hmax]
  simp

/-- **Arithmetic hypothesis of `stronglyUnforgeable_one_of_muRom_accept` for one user, `2^32`
signing requests and 159 security bits**: `2 (q - 12) / 2^160` and a sponges' loss below
`2^-189`. -/
theorem harith_one :
    ∀ q, 126 ≤ q →
      min 1 (forgeryBound 1 (q - 126 + 114) +
        ((usersCallsCut 1 (q - 126) (2 ^ 32) : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509) ≤
        (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 159 := by
  intro q hq
  rw [← ENNReal.inv_pow]
  by_cases hqb : q < 2 ^ 159
  · refine (min_le_right _ _).trans ?_
    rw [forgeryBound_one]
    set U := usersCallsCut 1 (q - 126) (2 ^ 32)
    have hU : U ≤ 2 ^ 160 :=
      calc U ≤ q - 126 + 2 ^ 82 := usersCallsCut_one_le _
        _ ≤ 2 ^ 159 + 2 ^ 159 := Nat.add_le_add ((Nat.sub_le _ _).trans hqb.le) (by norm_num)
        _ = 2 ^ 160 := by norm_num
    have hU2 : ((U : ℕ) : ℝ≥0∞) ^ 2 ≤ 2 ^ 320 := by
      have h : U ^ 2 ≤ 2 ^ 320 := (Nat.pow_le_pow_left hU 2).trans_eq (by rw [← pow_mul])
      exact_mod_cast h
    have h2 := two_div_two_pow_160
    have hT : ((U : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 ≤ 12 * ((2 : ℝ≥0∞) ^ 159)⁻¹ :=
      calc ((U : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509
          = ((U : ℕ) : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 509)⁻¹ := div_eq_mul_inv _ _
        _ ≤ 2 ^ 320 * ((2 : ℝ≥0∞) ^ 509)⁻¹ := mul_le_mul' hU2 le_rfl
        _ ≤ ((2 : ℝ≥0∞) ^ 159)⁻¹ := two_pow_mul_inv_two_pow_le (by norm_num)
        _ ≤ 12 * ((2 : ℝ≥0∞) ^ 159)⁻¹ := le_mul_of_one_le_left' (by norm_num)
    have hq12 : q - 126 + 114 + 12 = q := by omega
    calc 2 / 2 ^ 160 * ((q - 126 + 114 : ℕ) : ℝ≥0∞) + ((U : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509
        ≤ ((q - 126 + 114 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 159)⁻¹ + 12 * ((2 : ℝ≥0∞) ^ 159)⁻¹ := by
          rw [h2, mul_comm]
          exact add_le_add le_rfl hT
      _ = (q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 159)⁻¹ := by
          rw [← add_mul]
          congr 1
          exact_mod_cast hq12
  · refine (min_le_left _ _).trans ?_
    have hge : (2 : ℝ≥0∞) ^ 159 ≤ (q : ℝ≥0∞) := by exact_mod_cast Nat.le_of_not_lt hqb
    calc (1 : ℝ≥0∞)
        = (2 : ℝ≥0∞) ^ 159 * ((2 : ℝ≥0∞) ^ 159)⁻¹ :=
          (ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) (pow_ne_top ofNat_ne_top)).symm
      _ ≤ (q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 159)⁻¹ := mul_le_mul' hge le_rfl

end leanXMSS.MultiUser.Core

end
