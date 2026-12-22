module

public import Proof.Quantum.Xmss.ParallelBound
public import Proof.Quantum.Xmss.Switch

@[expose] public section

/-!
# The complete square-root ledger for QRPM `leanXMSS`

Scalar arithmetic only. For width `P` (so `m = 2 P` classical-direction ports), depth `q`,
user count `n ∈ {1, 2^40}`, and signing budget `s` (`2^32` single-user, `q` multi-user),
write `u = 2^-160`, `x = q √P / 2^80` (`depthAmp P q`), and `y = √(P q) / 2^80` (`workAmp P q`).

Whenever the closed-form bound is `< 1`, we have `P q ≤ 2^132` and (in multi-user with `1 ≤ P`)
`q ≤ 2^75`, so the total database grade satisfies `T_ver ≤ 2^136` and `crossBound T_ver · 2^-512 ≤ 2^-220`.
The rows of the square-root amplitude ledger are:

| source | single-user (`n = 1, s = 2^32`) | multi-user (`n = 2^40, s = q ≤ 2^75`) |
|---|---|---|
| `Switch` (`SHAKE256` + `PRF` + `GoodP`) | `(1/10) x + 2^-63` | `(1/10) x + 2^-40` |
| Run 1 (`UnopenedChainHit`) Grover + static | `√289 · x + 2^-61` | `√289 · x + 2^-41` |
| Run 2 (`¬UnopenedChainHit`) Grover + static | `√433 · x + 2^-58` | `√433 · x + 2^-38` |
| Run 2 `verSuffix` (`verErr`) | `2^-69` | `2^-69` |
| Run 2 `WindowCuts` (`clear` + `k'` + `h` + `codeWords`) | `12000 y + 2^-43 + 2^-48` | `12000 y + 2^-21 + 2^-28` |
| Run 2 `cleanTry` (`s · L` signing tries) | `2^-51` | `2^-30` |

Combining the two Grover terms under the square root (`√(289 + 433) = √722 ≤ 269/10`, plus `1/10`
from `Switch` giving `27 x`) yields:

* **Single-user**: `rpmWin^(1/2) ≤ 27 x + 12000 y + 2^-42`, hence
  `rpmWin ≤ (2187 P q^2 + 432_000_000 P q) / 2^160 + 3 / 2^84`,
  and `rpmWin ≤ 1/2` whenever `q ≤ 2^40` and `P * q ≤ 2^109`.
* **Multi-user (`n = 2^40`, `1 ≤ P`)**: `rpmWin^(1/2) ≤ 27 x + 12000 y + 2^-20`, hence
  `rpmWin ≤ (2187 P q^2 + 432_000_000 P q) / 2^160 + 3 / 2^40`,
  and `rpmWin ≤ 1/2` whenever `q ≤ 2^40` and `P * q ≤ 2^109`.
-/

open scoped ENNReal

namespace leanXMSS.QuantumGame.Xmss.Ledger

open Model Spec
open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Sponge.Short
open leanXMSS.QuantumGame leanXMSS.QuantumGame.Parallel leanXMSS.QuantumGame.Compare
open leanXMSS.QuantumGame.Parallel.Qrpm
open leanXMSS.QuantumGame.Xmss
open leanXMSS.QuantumGame.Xmss.VerSuffix
open leanXMSS.QuantumGame.Xmss.ParallelBound

noncomputable section

/-! ## Section 1: Elementary `ENNReal` root and power-of-two helpers -/

/-- `x = q √P / 2^80`, the Grover depth amplitude. -/
def depthAmp (P q : ℕ) : ℝ≥0∞ :=
  (q : ℝ≥0∞) * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 80)⁻¹

/-- `y = √(P q) / 2^80`, the parallel work amplitude. -/
def workAmp (P q : ℕ) : ℝ≥0∞ :=
  ((P * q : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 80)⁻¹

/-- Closed-form polynomial upper bound for single-user QRPM (`n = 1`, `countingMode = {.direct}`). -/
def singleClosedBound (P q : ℕ) : ℝ≥0∞ :=
  ((2187 * P * q ^ 2 + 432_000_000 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 84

/-- Closed-form polynomial upper bound for multi-user QRPM (`n = 2^40`, `countingMode = {.direct, .signingRequests}`). -/
def multiClosedBound (P q : ℕ) : ℝ≥0∞ :=
  ((2187 * P * q ^ 2 + 432_000_000 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 40

private theorem root_mul (a b : ℝ≥0∞) :
    (a * b) ^ (2⁻¹ : ℝ) = a ^ (2⁻¹ : ℝ) * b ^ (2⁻¹ : ℝ) :=
  ENNReal.mul_rpow_of_nonneg a b (by norm_num)

private theorem rpow_inv_two_sq (a : ℝ≥0∞) : (a ^ 2) ^ (2⁻¹ : ℝ) = a := by
  rw [← ENNReal.rpow_natCast a 2, ← ENNReal.rpow_mul]
  norm_num

private theorem sq_rpow_inv_two (a : ℝ≥0∞) : (a ^ (2⁻¹ : ℝ)) ^ 2 = a := by
  rw [← ENNReal.rpow_natCast (a ^ (2⁻¹ : ℝ)) 2, ← ENNReal.rpow_mul]
  norm_num

private theorem root_le_of_le_sq {a b : ℝ≥0∞} (h : a ≤ b ^ 2) : a ^ (2⁻¹ : ℝ) ≤ b :=
  (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq (rpow_inv_two_sq b)

private theorem sq_le_of_root_le {a b : ℝ≥0∞} (h : a ^ (2⁻¹ : ℝ) ≤ b) : a ≤ b ^ 2 :=
  (sq_rpow_inv_two a).symm.trans_le (pow_le_pow_left' h 2)

private theorem root_add_le (a b : ℝ≥0∞) :
    (a + b) ^ (2⁻¹ : ℝ) ≤ a ^ (2⁻¹ : ℝ) + b ^ (2⁻¹ : ℝ) := by
  refine root_le_of_le_sq ?_
  calc a + b = (a ^ (2⁻¹ : ℝ)) ^ 2 + (b ^ (2⁻¹ : ℝ)) ^ 2 := by rw [sq_rpow_inv_two, sq_rpow_inv_two]
    _ ≤ (a ^ (2⁻¹ : ℝ)) ^ 2 + 2 * a ^ (2⁻¹ : ℝ) * b ^ (2⁻¹ : ℝ) + (b ^ (2⁻¹ : ℝ)) ^ 2 := by
          have : (a ^ (2⁻¹ : ℝ)) ^ 2 + (b ^ (2⁻¹ : ℝ)) ^ 2 ≤
              (a ^ (2⁻¹ : ℝ)) ^ 2 + (b ^ (2⁻¹ : ℝ)) ^ 2 + 2 * a ^ (2⁻¹ : ℝ) * b ^ (2⁻¹ : ℝ) := le_self_add
          simpa only [add_assoc, add_comm] using this.trans_eq (by ring)
    _ = (a ^ (2⁻¹ : ℝ) + b ^ (2⁻¹ : ℝ)) ^ 2 := by ring

/-- Euclidean shift: `√((a₁ + b₁)² + (a₂ + b₂)²) ≤ √(a₁² + a₂²) + b₁ + b₂`. -/
private theorem root_sq_add_sq_shift (a₁ b₁ a₂ b₂ : ℝ≥0∞) :
    ((a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2) ^ (2⁻¹ : ℝ) ≤
      (a₁ ^ 2 + a₂ ^ 2) ^ (2⁻¹ : ℝ) + b₁ + b₂ := by
  refine root_le_of_le_sq ?_
  set r := (a₁ ^ 2 + a₂ ^ 2) ^ (2⁻¹ : ℝ)
  have hr1 : a₁ ≤ r := (rpow_inv_two_sq a₁).symm.trans_le (ENNReal.rpow_le_rpow le_self_add (by norm_num))
  have hr2 : a₂ ≤ r := (rpow_inv_two_sq a₂).symm.trans_le (ENNReal.rpow_le_rpow le_add_self (by norm_num))
  have hrsq : r ^ 2 = a₁ ^ 2 + a₂ ^ 2 := sq_rpow_inv_two _
  have h1 : 2 * a₁ * b₁ + 2 * a₂ * b₂ ≤ 2 * r * (b₁ + b₂) := by
    calc 2 * a₁ * b₁ + 2 * a₂ * b₂
        ≤ 2 * r * b₁ + 2 * r * b₂ := by gcongr
      _ = 2 * r * (b₁ + b₂) := by ring
  calc (a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2
      = (a₁ ^ 2 + a₂ ^ 2) + (2 * a₁ * b₁ + 2 * a₂ * b₂) + (b₁ ^ 2 + b₂ ^ 2) := by ring
    _ ≤ r ^ 2 + 2 * r * (b₁ + b₂) + (b₁ ^ 2 + b₂ ^ 2 + 2 * b₁ * b₂) := by
          rw [hrsq]; exact add_le_add (add_le_add le_rfl h1) le_self_add
    _ = (r + b₁ + b₂) ^ 2 := by ring

private theorem two_mul_le_sq_add_sq (a b : ℝ≥0∞) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · rcases eq_or_ne b 0 with rfl | hb
    · simp
    · simp [hb, sq]
  · rcases eq_or_ne b ⊤ with rfl | hb
    · rcases eq_or_ne a 0 with rfl | ha0
      · simp
      · simp [ha0, sq]
    · lift a to NNReal using ha
      lift b to NNReal using hb
      norm_cast
      rw [← NNReal.coe_le_coe]
      push_cast
      nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]

private theorem add_three_sq_le (a b c : ℝ≥0∞) :
    (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  have hab := two_mul_le_sq_add_sq a b
  have hbc := two_mul_le_sq_add_sq b c
  have hac := two_mul_le_sq_add_sq a c
  calc (a + b + c) ^ 2
      = (a ^ 2 + b ^ 2 + c ^ 2) + (2 * a * b) + (2 * b * c) + (2 * a * c) := by ring
    _ ≤ (a ^ 2 + b ^ 2 + c ^ 2) + (a ^ 2 + b ^ 2) + (b ^ 2 + c ^ 2) + (a ^ 2 + c ^ 2) := by gcongr
    _ = 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by ring

private theorem inv_two_pow_le {a b : ℕ} (h : b ≤ a) :
    ((2 : ℝ≥0∞) ^ a)⁻¹ ≤ ((2 : ℝ≥0∞) ^ b)⁻¹ :=
  ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two h)

private theorem inv_two_pow_sq (b : ℕ) :
    (((2 : ℝ≥0∞) ^ b)⁻¹) ^ 2 = ((2 : ℝ≥0∞) ^ (2 * b))⁻¹ := by
  rw [← ENNReal.inv_pow, ← pow_mul, Nat.mul_comm]

private theorem root_inv_two_pow (b : ℕ) :
    (((2 : ℝ≥0∞) ^ (2 * b))⁻¹) ^ (2⁻¹ : ℝ) = ((2 : ℝ≥0∞) ^ b)⁻¹ := by
  rw [← inv_two_pow_sq, rpow_inv_two_sq]

private theorem nat_mul_inv_two_pow_le {k a b : ℕ} (hab : b ≤ a) (hk : k ≤ 2 ^ (a - b)) :
    (k : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ a)⁻¹ ≤ ((2 : ℝ≥0∞) ^ b)⁻¹ := by
  have h1 : (k : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (a - b) := by exact_mod_cast hk
  have h2 : (2 : ℝ≥0∞) ^ a = (2 : ℝ≥0∞) ^ (a - b) * (2 : ℝ≥0∞) ^ b := by
    rw [← pow_add, Nat.sub_add_cancel hab]
  calc (k : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ a)⁻¹
      ≤ (2 : ℝ≥0∞) ^ (a - b) * ((2 : ℝ≥0∞) ^ a)⁻¹ := by gcongr
    _ = (2 : ℝ≥0∞) ^ (a - b) * ((2 : ℝ≥0∞) ^ (a - b) * (2 : ℝ≥0∞) ^ b)⁻¹ := by rw [h2]
    _ = (2 : ℝ≥0∞) ^ (a - b) * (((2 : ℝ≥0∞) ^ (a - b))⁻¹ * ((2 : ℝ≥0∞) ^ b)⁻¹) := by
          rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
    _ = ((2 : ℝ≥0∞) ^ (a - b) * ((2 : ℝ≥0∞) ^ (a - b))⁻¹) * ((2 : ℝ≥0∞) ^ b)⁻¹ := by ring
    _ = ((2 : ℝ≥0∞) ^ b)⁻¹ := by
          rw [ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]

private theorem root_nat_mul_inv_two_pow_le {k a b : ℕ} (hab : 2 * b ≤ a) (hk : k ≤ 2 ^ (a - 2 * b)) :
    ((k : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ a)⁻¹) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ b)⁻¹ :=
  root_le_of_le_sq ((nat_mul_inv_two_pow_le hab hk).trans_eq (inv_two_pow_sq b).symm)

private theorem depthAmp_sq (P q : ℕ) :
    (depthAmp P q) ^ 2 = ((P * q ^ 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
  unfold depthAmp
  rw [mul_pow, mul_pow, sq_rpow_inv_two, inv_two_pow_sq]
  push_cast
  ring

private theorem workAmp_sq (P q : ℕ) :
    (workAmp P q) ^ 2 = ((P * q : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
  unfold workAmp
  rw [mul_pow, sq_rpow_inv_two, inv_two_pow_sq]

private theorem choose_two_le_sq (m : ℕ) : m.choose 2 ≤ m ^ 2 := by
  rw [Nat.choose_two_right, sq]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left m (Nat.sub_le m 1))

private theorem two_pow_le_two_pow {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) h

private theorem crossBound_le_pow {T e : ℕ} (hT : T ≤ 2 ^ e) :
    crossBound T ≤ 2 ^ (18 + 2 * e) := by
  unfold crossBound
  have h1 : T + 1 ≤ 2 ^ (e + 1) := by
    have hp : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    rw [pow_succ]; omega
  calc 2 ^ 16 * (T + 1) ^ 2 ≤ 2 ^ 16 * (2 ^ (e + 1)) ^ 2 := by gcongr
    _ = 2 ^ (18 + 2 * e) := by rw [← pow_mul, ← pow_add]; congr 1; omega

private theorem ennreal_div_pow (a b : ℝ≥0∞) (n : ℕ) : (a / b) ^ n = a ^ n / b ^ n := by
  rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv]

private theorem two_pow_143_le_codeWords : 2 ^ 143 ≤ Spec.Gen.codeWords := by
  unfold Spec.Gen.codeWords; norm_num

private theorem inv_codeWords_le :
    (Spec.Gen.codeWords : ℝ≥0∞)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 143)⁻¹ := by
  refine ENNReal.inv_le_inv.mpr ?_
  exact_mod_cast two_pow_143_le_codeWords

private theorem triesBound_le_two_pow_24 : Spec.Gen.triesBound ≤ 2 ^ 24 := by
  unfold Spec.Gen.triesBound; norm_num

private theorem twelve_mul_triesBound_le : 12 * Spec.Gen.triesBound ≤ 10_600 ^ 2 := by
  unfold Spec.Gen.triesBound; norm_num

/-! ## Section 2: Row bounds under the active grade regime `P * q ≤ 2^132` -/

private theorem switchCost_bound {P q s cKey cSign cVer : ℕ} {δ : ℝ≥0∞} {a : ℕ}
    (hδ : δ ≤ ((2 : ℝ≥0∞) ^ a)⁻¹) :
    switchCost (2 * P) q s cKey cSign cVer δ ≤
      ((cVer : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ a)⁻¹) ^ (2⁻¹ : ℝ) +
      2 * (q : ℝ≥0∞) * ((2 * P : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ a)⁻¹) ^ (2⁻¹ : ℝ) +
      (((s * cSign : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ a)⁻¹) ^ (2⁻¹ : ℝ) +
      ((cKey : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ a)⁻¹) ^ (2⁻¹ : ℝ) := by
  unfold switchCost
  have hs : (s : ℝ≥0∞) * ((cSign : ℝ≥0∞) * δ) = ((s * cSign : ℕ) : ℝ≥0∞) * δ := by
    push_cast; ring
  have hm : ((2 * P : ℕ) : ℝ≥0∞) = 2 * P := by push_cast; rfl
  rw [hs, hm]
  gcongr

private theorem two_q_root_two_P_inv_le {P q a : ℕ} (ha : 163 ≤ a) :
    2 * (q : ℝ≥0∞) * ((2 * (P : ℝ≥0∞)) * ((2 : ℝ≥0∞) ^ a)⁻¹) ^ (2⁻¹ : ℝ) ≤
      ((2 : ℝ≥0∞) ^ ((a - 163) / 2))⁻¹ * depthAmp P q := by
  set k := (a - 163) / 2
  have hle : 2 * k + 163 ≤ a := by omega
  have h1 : (8 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ a)⁻¹ ≤ ((2 : ℝ≥0∞) ^ (2 * k + 160))⁻¹ := by
    have : (8 : ℕ) ≤ 2 ^ (a - (2 * k + 160)) := by
      have h3 : 3 ≤ a - (2 * k + 160) := by omega
      exact le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) h3)
    exact_mod_cast nat_mul_inv_two_pow_le (by omega) this
  have hsq : (2 * (q : ℝ≥0∞) * ((2 * (P : ℝ≥0∞)) * ((2 : ℝ≥0∞) ^ a)⁻¹) ^ (2⁻¹ : ℝ)) ^ 2 ≤
      (((2 : ℝ≥0∞) ^ k)⁻¹ * depthAmp P q) ^ 2 := by
    rw [mul_pow, mul_pow, sq_rpow_inv_two, mul_pow, depthAmp_sq, inv_two_pow_sq]
    have h2 : ((2 : ℝ≥0∞) ^ (2 * k + 160))⁻¹ = ((2 : ℝ≥0∞) ^ (2 * k))⁻¹ * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
      rw [pow_add, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
    calc (2 : ℝ≥0∞) ^ 2 * (q : ℝ≥0∞) ^ 2 * (2 * (P : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ a)⁻¹)
        = ((P * q ^ 2 : ℕ) : ℝ≥0∞) * ((8 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ a)⁻¹) := by push_cast; ring
      _ ≤ ((P * q ^ 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (2 * k + 160))⁻¹ := by gcongr
      _ = ((2 : ℝ≥0∞) ^ (2 * k))⁻¹ * (((P * q ^ 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
            rw [h2]; ring
  exact (rpow_inv_two_sq _).symm.trans_le (root_le_of_le_sq hsq)

/-- `p1Loss` bound for single-user (`n = 1`, `s = 2^32`). -/
private theorem p1Loss_single_le (P q : ℕ) :
    p1Loss 1 (2 * P) q (2 ^ 32) ≤
      ((2 : ℝ≥0∞) ^ 10)⁻¹ * depthAmp P q + ((2 : ℝ≥0∞) ^ 60)⁻¹ := by
  have hshSupp : shakeSupportBound 1 ≤ ((2 : ℝ≥0∞) ^ 255)⁻¹ := by
    unfold shakeSupportBound
    have h1 : ((1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ := by simp
    have h2 : (2 * (((1 : ℕ) : ℝ≥0∞) * (1 + 12 * 2 ^ H))) * ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
      have : 2 * (1 * (1 + 12 * 2 ^ H)) ≤ 2 ^ (512 - 256) := by unfold H; norm_num
      exact_mod_cast nat_mul_inv_two_pow_le (by norm_num : 256 ≤ 512) this
    calc _ ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹ := add_le_add h1 h2
      _ = (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by ring
      _ ≤ ((2 : ℝ≥0∞) ^ 255)⁻¹ := by exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 2 ≤ 2 ^ (256 - 255))
  have hprfSupp : prfSupportBound 1 ≤ ((2 : ℝ≥0∞) ^ 255)⁻¹ := by
    unfold prfSupportBound
    have h1 : ((1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ := by simp
    have h2 : (((1 : ℕ) : ℝ≥0∞) * 2 ^ 352) * ((2 : ℝ≥0∞) ^ 1440)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
      have : 1 * 2 ^ 352 ≤ 2 ^ (1440 - 256) := by
        rw [one_mul]; exact two_pow_le_two_pow (by norm_num)
      exact_mod_cast nat_mul_inv_two_pow_le (by norm_num : 256 ≤ 1440) this
    calc _ ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹ := add_le_add h1 h2
      _ = (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by ring
      _ ≤ ((2 : ℝ≥0∞) ^ 255)⁻¹ := by exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 2 ≤ 2 ^ (256 - 255))
  have hshColl : (shakeCollBound 1) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 120)⁻¹ := by
    unfold shakeCollBound
    have hc : Nat.choose 1 2 = 0 := rfl
    rw [hc, Nat.cast_zero, zero_mul, zero_add]
    refine root_nat_mul_inv_two_pow_le (by norm_num) ?_
    have hM : 1 * (1 + 12 * 2 ^ H) ≤ 2 ^ 37 := by unfold H; norm_num
    have hch := choose_two_le_sq (1 * (1 + 12 * 2 ^ H))
    calc (1 * (1 + 12 * 2 ^ H)).choose 2 + (1 * (1 + 12 * 2 ^ H)) ^ 2
        ≤ 2 * (1 * (1 + 12 * 2 ^ H)) ^ 2 := by omega
      _ ≤ 2 * (2 ^ 37) ^ 2 := by gcongr
      _ = 2 ^ 75 := by norm_num
      _ ≤ 2 ^ (1600 - 2 * 120) := two_pow_le_two_pow (by norm_num)
  have hprfColl : (prfCollBound 1) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 120)⁻¹ := by
    unfold prfCollBound
    have hc : Nat.choose 1 2 = 0 := rfl
    rw [hc, Nat.cast_zero, zero_mul, zero_add]
    refine root_nat_mul_inv_two_pow_le (by norm_num) ?_
    calc (1 * 2 ^ 352).choose 2 ≤ (1 * 2 ^ 352) ^ 2 := choose_two_le_sq _
      _ = 2 ^ 704 := by rw [one_mul, ← pow_mul]
      _ ≤ 2 ^ (1600 - 2 * 120) := two_pow_le_two_pow (by norm_num)
  have hgp : (((1 : ℕ).choose 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ +
      ((1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 64)⁻¹ := by
    have hc : Nat.choose 1 2 = 0 := rfl
    rw [hc, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul]
    exact (root_inv_two_pow 64).le
  have hsw (δ : ℝ≥0∞) (hδ : δ ≤ ((2 : ℝ≥0∞) ^ 255)⁻¹) :
      switchCost (2 * P) q (2 ^ 32) (1 * treeCalls) signCalls verifyCalls δ ≤
        ((2 : ℝ≥0∞) ^ 46)⁻¹ * depthAmp P q + ((2 : ℝ≥0∞) ^ 63)⁻¹ := by
    refine (switchCost_bound hδ).trans ?_
    have hv : ((verifyCalls : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 255)⁻¹) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 65)⁻¹ := by
      refine root_nat_mul_inv_two_pow_le (by norm_num) ?_
      rw [verifyCalls_eq]; norm_num
    have hs : (((2 ^ 32 * signCalls : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 255)⁻¹) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 65)⁻¹ := by
      refine root_nat_mul_inv_two_pow_le (by norm_num) ?_
      rw [signCalls_eq]; norm_num
    have hk : (((1 * treeCalls : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 255)⁻¹) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 65)⁻¹ := by
      refine root_nat_mul_inv_two_pow_le (by norm_num) ?_
      unfold treeCalls H; norm_num
    have hq := two_q_root_two_P_inv_le (P := P) (q := q) (a := 255) (by norm_num)
    calc _ ≤ ((2 : ℝ≥0∞) ^ 65)⁻¹ + ((2 : ℝ≥0∞) ^ 46)⁻¹ * depthAmp P q +
              ((2 : ℝ≥0∞) ^ 65)⁻¹ + ((2 : ℝ≥0∞) ^ 65)⁻¹ := by gcongr
      _ = ((2 : ℝ≥0∞) ^ 46)⁻¹ * depthAmp P q + (3 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 65)⁻¹ := by ring
      _ ≤ ((2 : ℝ≥0∞) ^ 46)⁻¹ * depthAmp P q + ((2 : ℝ≥0∞) ^ 63)⁻¹ := by
            gcongr; exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 3 ≤ 2 ^ (65 - 63))
  unfold p1Loss
  calc _ ≤ (((2 : ℝ≥0∞) ^ 46)⁻¹ * depthAmp P q + ((2 : ℝ≥0∞) ^ 63)⁻¹) + ((2 : ℝ≥0∞) ^ 120)⁻¹ +
           (((2 : ℝ≥0∞) ^ 46)⁻¹ * depthAmp P q + ((2 : ℝ≥0∞) ^ 63)⁻¹) + ((2 : ℝ≥0∞) ^ 120)⁻¹ +
           ((2 : ℝ≥0∞) ^ 64)⁻¹ := by
          gcongr
          exacts [hsw _ hshSupp, hsw _ hprfSupp]
    _ = ((2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 46)⁻¹) * depthAmp P q +
        (2 * ((2 : ℝ≥0∞) ^ 63)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ 120)⁻¹ + ((2 : ℝ≥0∞) ^ 64)⁻¹) := by ring
    _ ≤ ((2 : ℝ≥0∞) ^ 10)⁻¹ * depthAmp P q + ((2 : ℝ≥0∞) ^ 60)⁻¹ := by
          refine add_le_add (mul_le_mul_left ?_ _) ?_
          · exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 2 ≤ 2 ^ (46 - 10))
          · calc 2 * ((2 : ℝ≥0∞) ^ 63)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ 120)⁻¹ + ((2 : ℝ≥0∞) ^ 64)⁻¹
                ≤ 2 * ((2 : ℝ≥0∞) ^ 63)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ 63)⁻¹ + ((2 : ℝ≥0∞) ^ 63)⁻¹ := by
                    gcongr <;> norm_num
              _ = (5 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 63)⁻¹ := by ring
              _ ≤ ((2 : ℝ≥0∞) ^ 60)⁻¹ := by
                    exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 5 ≤ 2 ^ (63 - 60))

/-- `p1Loss` bound for multi-user (`n = 2^40`, `s ≤ 2^75`). -/
private theorem p1Loss_multi_le {s : ℕ} (hs : s ≤ 2 ^ 75) (P q : ℕ) :
    p1Loss (2 ^ 40) (2 * P) q s ≤
      ((2 : ℝ≥0∞) ^ 10)⁻¹ * depthAmp P q + ((2 : ℝ≥0∞) ^ 38)⁻¹ := by
  have hshSupp : shakeSupportBound (2 ^ 40) ≤ ((2 : ℝ≥0∞) ^ 215)⁻¹ := by
    unfold shakeSupportBound
    have h1 : ((2 ^ 40 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 216)⁻¹ :=
      nat_mul_inv_two_pow_le (by norm_num) (by norm_num)
    have h2 : (2 * (((2 ^ 40 : ℕ) : ℝ≥0∞) * (1 + 12 * 2 ^ H))) * ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 216)⁻¹ := by
      have : 2 * (2 ^ 40 * (1 + 12 * 2 ^ H)) ≤ 2 ^ (512 - 216) :=
        le_trans (by unfold H; norm_num : 2 * (2 ^ 40 * (1 + 12 * 2 ^ H)) ≤ 2 ^ 78) (two_pow_le_two_pow (by norm_num))
      exact_mod_cast nat_mul_inv_two_pow_le (by norm_num : 216 ≤ 512) this
    calc _ ≤ ((2 : ℝ≥0∞) ^ 216)⁻¹ + ((2 : ℝ≥0∞) ^ 216)⁻¹ := by
            push_cast at h1 h2 ⊢; exact add_le_add h1 h2
      _ = (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 216)⁻¹ := by ring
      _ ≤ ((2 : ℝ≥0∞) ^ 215)⁻¹ := by exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 2 ≤ 2 ^ (216 - 215))
  have hprfSupp : prfSupportBound (2 ^ 40) ≤ ((2 : ℝ≥0∞) ^ 215)⁻¹ := by
    unfold prfSupportBound
    have h1 : ((2 ^ 40 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 216)⁻¹ :=
      nat_mul_inv_two_pow_le (by norm_num) (by norm_num)
    have h2 : (((2 ^ 40 : ℕ) : ℝ≥0∞) * 2 ^ 352) * ((2 : ℝ≥0∞) ^ 1440)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 216)⁻¹ := by
      have : 2 ^ 40 * 2 ^ 352 ≤ 2 ^ (1440 - 216) := by
        rw [← pow_add]; exact two_pow_le_two_pow (by norm_num)
      exact_mod_cast nat_mul_inv_two_pow_le (by norm_num : 216 ≤ 1440) this
    calc _ ≤ ((2 : ℝ≥0∞) ^ 216)⁻¹ + ((2 : ℝ≥0∞) ^ 216)⁻¹ := by
            push_cast at h1 h2 ⊢; exact add_le_add h1 h2
      _ = (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 216)⁻¹ := by ring
      _ ≤ ((2 : ℝ≥0∞) ^ 215)⁻¹ := by exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 2 ≤ 2 ^ (216 - 215))
  have hshColl : (shakeCollBound (2 ^ 40)) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 87)⁻¹ := by
    unfold shakeCollBound
    refine (root_add_le _ _).trans ?_
    have h1 : (((2 ^ 40).choose 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 88)⁻¹ := by
      refine root_nat_mul_inv_two_pow_le (by norm_num) ?_
      exact (choose_two_le_sq (2 ^ 40)).trans (by norm_num)
    have h2 : (((((2 ^ 40) * (1 + 12 * 2 ^ H)).choose 2 + ((2 ^ 40) * (1 + 12 * 2 ^ H)) ^ 2 : ℕ) : ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ 1600)⁻¹) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 88)⁻¹ := by
      refine root_nat_mul_inv_two_pow_le (by norm_num) ?_
      have hM : 2 ^ 40 * (1 + 12 * 2 ^ H) ≤ 2 ^ 77 := by unfold H; norm_num
      have hch := choose_two_le_sq (2 ^ 40 * (1 + 12 * 2 ^ H))
      calc (2 ^ 40 * (1 + 12 * 2 ^ H)).choose 2 + (2 ^ 40 * (1 + 12 * 2 ^ H)) ^ 2
          ≤ 2 * (2 ^ 40 * (1 + 12 * 2 ^ H)) ^ 2 := by omega
        _ ≤ 2 * (2 ^ 77) ^ 2 := by gcongr
        _ = 2 ^ 155 := by norm_num
        _ ≤ 2 ^ (1600 - 2 * 88) := two_pow_le_two_pow (by norm_num)
    calc _ ≤ ((2 : ℝ≥0∞) ^ 88)⁻¹ + ((2 : ℝ≥0∞) ^ 88)⁻¹ := add_le_add h1 h2
      _ = (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 88)⁻¹ := by ring
      _ ≤ ((2 : ℝ≥0∞) ^ 87)⁻¹ := by exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 2 ≤ 2 ^ (88 - 87))
  have hprfColl : (prfCollBound (2 ^ 40)) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 87)⁻¹ := by
    unfold prfCollBound
    refine (root_add_le _ _).trans ?_
    have h1 : (((2 ^ 40).choose 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 88)⁻¹ := by
      refine root_nat_mul_inv_two_pow_le (by norm_num) ?_
      exact (choose_two_le_sq (2 ^ 40)).trans (by norm_num)
    have h2 : ((((2 ^ 40 * 2 ^ 352).choose 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 1600)⁻¹) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 88)⁻¹ := by
      refine root_nat_mul_inv_two_pow_le (by norm_num) ?_
      calc (2 ^ 40 * 2 ^ 352).choose 2 ≤ (2 ^ 40 * 2 ^ 352) ^ 2 := choose_two_le_sq _
        _ = 2 ^ 784 := by rw [← pow_add, ← pow_mul]
        _ ≤ 2 ^ (1600 - 2 * 88) := two_pow_le_two_pow (by norm_num)
    calc _ ≤ ((2 : ℝ≥0∞) ^ 88)⁻¹ + ((2 : ℝ≥0∞) ^ 88)⁻¹ := add_le_add h1 h2
      _ = (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 88)⁻¹ := by ring
      _ ≤ ((2 : ℝ≥0∞) ^ 87)⁻¹ := by exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 2 ≤ 2 ^ (88 - 87))
  have hgp : ((((2 ^ 40).choose 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ +
      ((2 ^ 40 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 39)⁻¹ := by
    refine (root_add_le _ _).trans ?_
    have h1 : ((((2 ^ 40).choose 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 40)⁻¹ := by
      refine root_nat_mul_inv_two_pow_le (by norm_num) ?_
      exact (choose_two_le_sq (2 ^ 40)).trans (by norm_num)
    have h2 : (((2 ^ 40 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 44)⁻¹ :=
      root_nat_mul_inv_two_pow_le (by norm_num) (by norm_num)
    calc _ ≤ ((2 : ℝ≥0∞) ^ 40)⁻¹ + ((2 : ℝ≥0∞) ^ 40)⁻¹ := add_le_add h1 (h2.trans (inv_two_pow_le (by norm_num)))
      _ = (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 40)⁻¹ := by ring
      _ ≤ ((2 : ℝ≥0∞) ^ 39)⁻¹ := by exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 2 ≤ 2 ^ (40 - 39))
  have hsw (δ : ℝ≥0∞) (hδ : δ ≤ ((2 : ℝ≥0∞) ^ 215)⁻¹) :
      switchCost (2 * P) q s (2 ^ 40 * treeCalls) signCalls verifyCalls δ ≤
        ((2 : ℝ≥0∞) ^ 26)⁻¹ * depthAmp P q + ((2 : ℝ≥0∞) ^ 50)⁻¹ := by
    refine (switchCost_bound hδ).trans ?_
    have hv : ((verifyCalls : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 215)⁻¹) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 52)⁻¹ := by
      refine root_nat_mul_inv_two_pow_le (by norm_num) ?_
      rw [verifyCalls_eq]; norm_num
    have hs' : (((s * signCalls : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 215)⁻¹) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 52)⁻¹ := by
      refine root_nat_mul_inv_two_pow_le (by norm_num) ?_
      calc s * signCalls ≤ 2 ^ 75 * signCalls := by gcongr
        _ ≤ 2 ^ (215 - 2 * 52) := by rw [signCalls_eq]; norm_num
    have hk : (((2 ^ 40 * treeCalls : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 215)⁻¹) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 52)⁻¹ := by
      refine root_nat_mul_inv_two_pow_le (by norm_num) ?_
      unfold treeCalls H; norm_num
    have hq := two_q_root_two_P_inv_le (P := P) (q := q) (a := 215) (by norm_num)
    calc _ ≤ ((2 : ℝ≥0∞) ^ 52)⁻¹ + ((2 : ℝ≥0∞) ^ 26)⁻¹ * depthAmp P q +
              ((2 : ℝ≥0∞) ^ 52)⁻¹ + ((2 : ℝ≥0∞) ^ 52)⁻¹ := by gcongr
      _ = ((2 : ℝ≥0∞) ^ 26)⁻¹ * depthAmp P q + (3 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 52)⁻¹ := by ring
      _ ≤ ((2 : ℝ≥0∞) ^ 26)⁻¹ * depthAmp P q + ((2 : ℝ≥0∞) ^ 50)⁻¹ := by
            gcongr; exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 3 ≤ 2 ^ (52 - 50))
  unfold p1Loss
  calc _ ≤ (((2 : ℝ≥0∞) ^ 26)⁻¹ * depthAmp P q + ((2 : ℝ≥0∞) ^ 50)⁻¹) + ((2 : ℝ≥0∞) ^ 87)⁻¹ +
           (((2 : ℝ≥0∞) ^ 26)⁻¹ * depthAmp P q + ((2 : ℝ≥0∞) ^ 50)⁻¹) + ((2 : ℝ≥0∞) ^ 87)⁻¹ +
           ((2 : ℝ≥0∞) ^ 39)⁻¹ := by
          gcongr
          exacts [hsw _ hshSupp, hsw _ hprfSupp]
    _ = ((2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 26)⁻¹) * depthAmp P q +
        (2 * ((2 : ℝ≥0∞) ^ 50)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ 87)⁻¹ + ((2 : ℝ≥0∞) ^ 39)⁻¹) := by ring
    _ ≤ ((2 : ℝ≥0∞) ^ 10)⁻¹ * depthAmp P q + ((2 : ℝ≥0∞) ^ 38)⁻¹ := by
          refine add_le_add (mul_le_mul_left ?_ _) ?_
          · exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 2 ≤ 2 ^ (26 - 10))
          · calc 2 * ((2 : ℝ≥0∞) ^ 50)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ 87)⁻¹ + ((2 : ℝ≥0∞) ^ 39)⁻¹
                ≤ ((2 : ℝ≥0∞) ^ 49)⁻¹ + ((2 : ℝ≥0∞) ^ 49)⁻¹ + ((2 : ℝ≥0∞) ^ 39)⁻¹ := by
                    refine add_le_add (add_le_add ?_ ?_) le_rfl
                    · exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 2 ≤ 2 ^ (50 - 49))
                    · exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 2 ≤ 2 ^ (87 - 49))
              _ ≤ ((2 : ℝ≥0∞) ^ 40)⁻¹ + ((2 : ℝ≥0∞) ^ 40)⁻¹ + ((2 : ℝ≥0∞) ^ 39)⁻¹ := by
                    gcongr <;> norm_num
              _ = ((2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 40)⁻¹) + ((2 : ℝ≥0∞) ^ 39)⁻¹ := by ring
              _ ≤ ((2 : ℝ≥0∞) ^ 39)⁻¹ + ((2 : ℝ≥0∞) ^ 39)⁻¹ :=
                    add_le_add (by exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 2 ≤ 2 ^ (40 - 39))) le_rfl
              _ = (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 39)⁻¹ := by ring
              _ ≤ ((2 : ℝ≥0∞) ^ 38)⁻¹ := by
                    exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 2 ≤ 2 ^ (39 - 38))

/-- `verErr T_ver ≤ 2^-68` whenever `T_ver ≤ 2^137`. -/
private theorem verErr_le {T_ver : ℕ} (hT : T_ver ≤ 2 ^ 137) :
    verErr T_ver ≤ ((2 : ℝ≥0∞) ^ 68)⁻¹ := by
  have hcb : (crossBound T_ver : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
    refine nat_mul_inv_two_pow_le (by norm_num) ?_
    exact (crossBound_le_pow hT).trans (two_pow_le_two_pow (by norm_num))
  have hstep : verStepEps T_ver ≤ ((2 : ℝ≥0∞) ^ 160)⁻¹ := max_le le_rfl hcb
  have hkeep : keepCost QuantumBridge.X QuantumBridge.Z (verStepEps T_ver) ≤ ((2 : ℝ≥0∞) ^ 159)⁻¹ := by
    unfold keepCost
    rw [card_keccakRate, card_keccakCapacity]
    have h1 : (2 : ℝ≥0∞) / ((2 ^ 1088 : ℕ) : ℝ≥0∞) ≤ ((2 : ℝ≥0∞) ^ 161)⁻¹ := by
      rw [div_eq_mul_inv]
      exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (two_pow_le_two_pow (a := 1) (by norm_num))
    have h2 : (2 : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) ≤ ((2 : ℝ≥0∞) ^ 161)⁻¹ := by
      rw [div_eq_mul_inv]
      exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (two_pow_le_two_pow (a := 1) (by norm_num))
    calc verStepEps T_ver + 2 / ((2 ^ 1088 : ℕ) : ℝ≥0∞) + 2 / ((2 ^ 512 : ℕ) : ℝ≥0∞)
        ≤ ((2 : ℝ≥0∞) ^ 160)⁻¹ + ((2 : ℝ≥0∞) ^ 161)⁻¹ + ((2 : ℝ≥0∞) ^ 161)⁻¹ := by gcongr
      _ = ((2 : ℝ≥0∞) ^ 160)⁻¹ + (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 161)⁻¹ := by ring
      _ ≤ ((2 : ℝ≥0∞) ^ 160)⁻¹ + ((2 : ℝ≥0∞) ^ 160)⁻¹ :=
            add_le_add le_rfl (by exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 2 ≤ 2 ^ (161 - 160)))
      _ = (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by ring
      _ ≤ ((2 : ℝ≥0∞) ^ 159)⁻¹ := by exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 2 ≤ 2 ^ (160 - 159))
  have hread : (ENNReal.ofReal (readError QuantumBridge.X QuantumBridge.Z verBlocks verBlocks verBlocks)) ^ (2⁻¹ : ℝ) ≤
      ((2 : ℝ≥0∞) ^ 200)⁻¹ := by
    refine root_le_of_le_sq ?_
    rw [inv_two_pow_sq]
    unfold readError
    rw [card_keccakRate, card_keccakCapacity]
    have hvb : (verBlocks : ℝ) = 286 := by unfold verBlocks V H; norm_num
    have hpow1 : ((2 : ℝ) ^ 411) ≤ ((2 ^ 1088 : ℕ) : ℝ) := by
      exact_mod_cast two_pow_le_two_pow (a := 411) (b := 1088) (by norm_num)
    have hpow2 : ((2 : ℝ) ^ 411) ≤ ((2 ^ 512 : ℕ) : ℝ) := by
      exact_mod_cast two_pow_le_two_pow (a := 411) (b := 512) (by norm_num)
    have hR : 2 * ((verBlocks : ℝ) / ((2 ^ 1088 : ℕ) : ℝ) + ((verBlocks : ℝ) + (verBlocks : ℝ)) / ((2 ^ 512 : ℕ) : ℝ)) ≤
        (1 : ℝ) / ((2 : ℝ) ^ 400) := by
      rw [hvb]
      have ha : (286 : ℝ) / ((2 ^ 1088 : ℕ) : ℝ) ≤ 286 / ((2 : ℝ) ^ 411) := by gcongr
      have hb : ((286 : ℝ) + 286) / ((2 ^ 512 : ℕ) : ℝ) ≤ 572 / ((2 : ℝ) ^ 411) := by
        rw [show (286 : ℝ) + 286 = 572 by norm_num]; gcongr
      calc 2 * (286 / ((2 ^ 1088 : ℕ) : ℝ) + (286 + 286) / ((2 ^ 512 : ℕ) : ℝ))
          ≤ 2 * (286 / ((2 : ℝ) ^ 411) + 572 / ((2 : ℝ) ^ 411)) := by gcongr
        _ = (1716 : ℝ) / ((2 : ℝ) ^ 411) := by rw [← add_div, ← mul_div_assoc]; congr 1; norm_num
        _ ≤ ((2 : ℝ) ^ 11) / ((2 : ℝ) ^ 411) :=
              div_le_div_of_nonneg_right (by norm_num : (1716 : ℝ) ≤ 2 ^ 11) (by positivity)
        _ = (1 : ℝ) / ((2 : ℝ) ^ 400) := by
              rw [show (411 : ℕ) = 11 + 400 by norm_num, pow_add,
                div_mul_eq_div_div, div_self (by positivity)]
    refine (ENNReal.ofReal_le_ofReal hR).trans ?_
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
  have h1 : (verReads : ℝ≥0∞) * verStepEps T_ver ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 70)⁻¹ := by
    calc (verReads : ℝ≥0∞) * verStepEps T_ver ^ (2⁻¹ : ℝ)
        ≤ (verReads : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ) := by gcongr
      _ = (verReads : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 80)⁻¹ := by rw [root_inv_two_pow 80]
      _ ≤ ((2 : ℝ≥0∞) ^ 70)⁻¹ := by
            refine nat_mul_inv_two_pow_le (by norm_num) ?_
            unfold verReads verBlocks V H; norm_num
  have h2 : ((verReads : ℝ≥0∞) * keepCost QuantumBridge.X QuantumBridge.Z (verStepEps T_ver)) ^ (2⁻¹ : ℝ) ≤
      ((2 : ℝ≥0∞) ^ 70)⁻¹ := by
    calc _ ≤ ((verReads : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 159)⁻¹) ^ (2⁻¹ : ℝ) := by gcongr
      _ ≤ ((2 : ℝ≥0∞) ^ 70)⁻¹ := by
            refine root_nat_mul_inv_two_pow_le (by norm_num) ?_
            unfold verReads verBlocks V H; norm_num
  unfold verErr
  calc _ ≤ ((2 : ℝ≥0∞) ^ 70)⁻¹ + ((2 : ℝ≥0∞) ^ 70)⁻¹ + ((2 : ℝ≥0∞) ^ 70)⁻¹ :=
          add_le_add (add_le_add h1 h2) (hread.trans (inv_two_pow_le (by norm_num)))
    _ = (3 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 70)⁻¹ := by ring
    _ ≤ ((2 : ℝ≥0∞) ^ 68)⁻¹ := by
          exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 3 ≤ 2 ^ (70 - 68))

/-- `cleanLayerAmp (2 * P) T_ver` squared is at most `433 * (depthAmp P q)^2` when multiplied by `q`. -/
private theorem q_cleanLayerAmp_le {P q T_ver : ℕ} (hT : T_ver ≤ 2 ^ 137) :
    (q : ℝ≥0∞) * cleanLayerAmp (2 * P) T_ver ≤ (433 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * depthAmp P q := by
  have hcb : 416 * ((crossBound T_ver : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) ≤
      ((2 : ℝ≥0∞) ^ 40)⁻¹ * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
    have h1 : 416 * crossBound T_ver ≤ 2 ^ (512 - 200) := by
      calc 416 * crossBound T_ver ≤ 2 ^ 9 * 2 ^ (18 + 2 * 137) := by
              exact Nat.mul_le_mul (by norm_num) (crossBound_le_pow hT)
        _ = 2 ^ 301 := by rw [← pow_add]
        _ ≤ 2 ^ (512 - 200) := two_pow_le_two_pow (by norm_num)
    have h2 : ((416 * crossBound T_ver : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 200)⁻¹ :=
      nat_mul_inv_two_pow_le (by norm_num) h1
    have h3 : ((2 : ℝ≥0∞) ^ 200)⁻¹ = ((2 : ℝ≥0∞) ^ 40)⁻¹ * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
      rw [show (200 : ℕ) = 40 + 160 by norm_num, pow_add,
        ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
    rw [← h3]
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using h2
  refine (rpow_inv_two_sq _).symm.trans_le (root_le_of_le_sq ?_)
  unfold cleanLayerAmp
  rw [mul_pow, mul_pow, sq_rpow_inv_two, mul_pow, sq_rpow_inv_two, depthAmp_sq]
  have hinner : ((2 : ℝ≥0∞) ^ 160)⁻¹ + 416 * ((crossBound T_ver : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) ≤
      (433 / 432 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
    calc _ ≤ ((2 : ℝ≥0∞) ^ 160)⁻¹ + ((2 : ℝ≥0∞) ^ 40)⁻¹ * ((2 : ℝ≥0∞) ^ 160)⁻¹ := add_le_add le_rfl hcb
      _ = (1 + ((2 : ℝ≥0∞) ^ 40)⁻¹) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by ring
      _ ≤ (433 / 432 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
            gcongr
            have h432 : ((2 : ℝ≥0∞) ^ 40)⁻¹ ≤ (432 : ℝ≥0∞)⁻¹ :=
              ENNReal.inv_le_inv.mpr (by norm_num)
            have hadd : (1 : ℝ≥0∞) + (432 : ℝ≥0∞)⁻¹ = 433 / 432 := by
              rw [show (433 : ℝ≥0∞) = 432 + 1 by norm_num, ENNReal.add_div,
                ENNReal.div_self (by norm_num) (by norm_num), one_div]
            exact (add_le_add le_rfl h432).trans_eq hadd
  have h432c : (432 : ℝ≥0∞) * (433 / 432) = 433 := by
    rw [div_eq_mul_inv, mul_comm (432 : ℝ≥0∞), mul_assoc, mul_comm (432 : ℝ≥0∞)⁻¹,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  calc (q : ℝ≥0∞) ^ 2 * ((6 : ℝ≥0∞) ^ 2 * (((2 * P : ℕ) : ℝ≥0∞) * (6 * (((2 : ℝ≥0∞) ^ 160)⁻¹ +
          416 * ((crossBound T_ver : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)))))
      ≤ (q : ℝ≥0∞) ^ 2 * ((6 : ℝ≥0∞) ^ 2 * (((2 * P : ℕ) : ℝ≥0∞) * (6 * ((433 / 432 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹)))) := by gcongr
    _ = ((P * q ^ 2 : ℕ) : ℝ≥0∞) * ((432 * (433 / 432 : ℝ≥0∞)) * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
          push_cast; ring
    _ = 433 * (((P * q ^ 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
          rw [h432c]; ring

/-- Run-1 Grover term is at most `√289 * depthAmp P q` whenever `n ≤ 2^40`. -/
private theorem run1_grover_le {n P q : ℕ} (hn : n ≤ 2 ^ 40) :
    (4 * ((6 * q : ℕ) * ((((2 * P) * (6 * q) : ℕ) : ℝ≥0∞) *
      (((2 : ℝ≥0∞) ^ 160)⁻¹ + (18 * (n * 2 ^ H * V * 3) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)))) ^ (2⁻¹ : ℝ) ≤
    (289 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * depthAmp P q := by
  have hcap : (18 * ((n : ℝ≥0∞) * 2 ^ H * V * 3)) * ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤
      ((2 : ℝ≥0∞) ^ 40)⁻¹ * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
    have h1 : 18 * (n * 2 ^ H * V * 3) ≤ 2 ^ (512 - 200) := by
      calc 18 * (n * 2 ^ H * V * 3) ≤ 18 * (2 ^ 40 * 2 ^ H * V * 3) := by gcongr
        _ ≤ 2 ^ 90 := by unfold H V; norm_num
        _ ≤ 2 ^ (512 - 200) := two_pow_le_two_pow (by norm_num)
    have h2 : ((18 * (n * 2 ^ H * V * 3) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 200)⁻¹ :=
      nat_mul_inv_two_pow_le (by norm_num) h1
    have h3 : ((2 : ℝ≥0∞) ^ 200)⁻¹ = ((2 : ℝ≥0∞) ^ 40)⁻¹ * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
      rw [show (200 : ℕ) = 40 + 160 by norm_num, pow_add,
        ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
    rw [← h3]
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h2
  refine root_le_of_le_sq ?_
  rw [mul_pow, sq_rpow_inv_two, depthAmp_sq]
  have hinner : ((2 : ℝ≥0∞) ^ 160)⁻¹ + (18 * ((n : ℝ≥0∞) * 2 ^ H * V * 3)) * ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤
      (289 / 288 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
    calc _ ≤ ((2 : ℝ≥0∞) ^ 160)⁻¹ + ((2 : ℝ≥0∞) ^ 40)⁻¹ * ((2 : ℝ≥0∞) ^ 160)⁻¹ := add_le_add le_rfl hcap
      _ = (1 + ((2 : ℝ≥0∞) ^ 40)⁻¹) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by ring
      _ ≤ (289 / 288 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
            gcongr
            have h288 : ((2 : ℝ≥0∞) ^ 40)⁻¹ ≤ (288 : ℝ≥0∞)⁻¹ :=
              ENNReal.inv_le_inv.mpr (by norm_num)
            have hadd : (1 : ℝ≥0∞) + (288 : ℝ≥0∞)⁻¹ = 289 / 288 := by
              rw [show (289 : ℝ≥0∞) = 288 + 1 by norm_num, ENNReal.add_div,
                ENNReal.div_self (by norm_num) (by norm_num), one_div]
            exact (add_le_add le_rfl h288).trans_eq hadd
  have h288c : (288 : ℝ≥0∞) * (289 / 288) = 289 := by
    rw [div_eq_mul_inv, mul_comm (288 : ℝ≥0∞), mul_assoc, mul_comm (288 : ℝ≥0∞)⁻¹,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  calc _ ≤ 4 * ((6 * q : ℕ) * ((((2 * P) * (6 * q) : ℕ) : ℝ≥0∞) * ((289 / 288 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹))) := by gcongr
    _ = ((P * q ^ 2 : ℕ) : ℝ≥0∞) * ((288 * (289 / 288 : ℝ≥0∞)) * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by push_cast; ring
    _ = 289 * (((P * q ^ 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
          rw [h288c]; ring

/-- `P * q` work piece of `run2Amp`: `√(12 L P q / 2^160) + √(12 P q / codeWords) ≤ 12000 * workAmp P q`. -/
private theorem work_pieces_le (P q : ℕ) :
    ((Spec.Gen.triesBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ * ((6 * (2 * P) * q : ℕ) : ℝ≥0∞)) ^ (2⁻¹ : ℝ) +
    (((6 * (2 * P) * q : ℕ) : ℝ≥0∞) * (Spec.Gen.codeWords : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ) ≤
      12000 * workAmp P q := by
  have h1 : ((Spec.Gen.triesBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ * ((6 * (2 * P) * q : ℕ) : ℝ≥0∞)) ^ (2⁻¹ : ℝ) ≤
      10600 * workAmp P q := by
    refine root_le_of_le_sq ?_
    rw [mul_pow, workAmp_sq]
    have hL : ((12 * Spec.Gen.triesBound : ℕ) : ℝ≥0∞) ≤ (10600 : ℝ≥0∞) ^ 2 := by
      exact_mod_cast twelve_mul_triesBound_le
    calc (Spec.Gen.triesBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ * ((6 * (2 * P) * q : ℕ) : ℝ≥0∞)
        = ((12 * Spec.Gen.triesBound : ℕ) : ℝ≥0∞) * (((P * q : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
            push_cast; ring
      _ ≤ (10600 : ℝ≥0∞) ^ 2 * (((P * q : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by gcongr
  have h2 : (((6 * (2 * P) * q : ℕ) : ℝ≥0∞) * (Spec.Gen.codeWords : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ) ≤
      1400 * workAmp P q := by
    refine root_le_of_le_sq ?_
    rw [mul_pow, workAmp_sq]
    have hcw : ((2 : ℝ≥0∞) ^ 143)⁻¹ = (2 : ℝ≥0∞) ^ 17 * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
      have h160 : (2 : ℝ≥0∞) ^ 160 = (2 : ℝ≥0∞) ^ 17 * (2 : ℝ≥0∞) ^ 143 := by rw [← pow_add]
      rw [h160, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)), ← mul_assoc,
        ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]
    have hc : (12 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 17 ≤ (1400 : ℝ≥0∞) ^ 2 := by norm_num
    calc ((6 * (2 * P) * q : ℕ) : ℝ≥0∞) * (Spec.Gen.codeWords : ℝ≥0∞)⁻¹
        ≤ ((6 * (2 * P) * q : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 143)⁻¹ := by gcongr; exact_mod_cast two_pow_143_le_codeWords
      _ = (12 * (2 : ℝ≥0∞) ^ 17) * (((P * q : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
            rw [hcw]; push_cast; ring
      _ ≤ (1400 : ℝ≥0∞) ^ 2 * (((P * q : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by gcongr
  calc _ ≤ 10600 * workAmp P q + 1400 * workAmp P q := add_le_add h1 h2
    _ = 12000 * workAmp P q := by ring

/-- Unified `detachedWinGood` square-root amplitude bound parameterized by `(n, s)` and floor `F`. -/
private theorem detachedWinGood_root_le (b : Fin (H + 1)) {n P q s : ℕ}
    (a : Adversary (Rpm (2 * P)) n) (ha : Bounded a q s)
    (hn : n ≤ 2 ^ 40) (hPq : P * q ≤ 2 ^ 132) (hs : s ≤ 2 ^ 75)
    {F_r1 F_r2 F_wc F_cw F_try : ℝ≥0∞}
    (hF_r1 : (((2 : ℝ≥0∞) ^ 777)⁻¹ + ((2 : ℝ≥0∞) ^ 1856)⁻¹ +
        (19 * (n * 2 ^ H * V * 3) ^ 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ +
        ((n * (14 * 2 ^ H) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ +
        (19 * (n * 2 ^ H * V * 3) * (n * (14 * 2 ^ H)) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) ^ (2⁻¹ : ℝ) ≤ F_r1)
    (hF_r2 : (((2 : ℝ≥0∞) ^ 777)⁻¹ + ((2 : ℝ≥0∞) ^ 1856)⁻¹ +
        ((n * (254 * 2 ^ H) : ℕ) : ℝ≥0∞) *
          ((2 * crossBound (n * (254 * 2 ^ H)) : ℕ) * ((2 : ℝ≥0∞) ^ 512)⁻¹) +
        ((n * 2 ^ H * V : ℕ) : ℝ≥0∞) *
          ((6 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ + ((6 * crossBound 3 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ^ (2⁻¹ : ℝ) ≤ F_r2)
    (hF_wc : ((Spec.Gen.triesBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ * ((n * (254 * 2 ^ H) : ℕ) : ℝ≥0∞)) ^ (2⁻¹ : ℝ) ≤ F_wc)
    (hF_cw : ((((n * (254 * 2 ^ H) : ℕ) : ℝ≥0∞) + ((s * Spec.Gen.triesBound : ℕ) : ℝ≥0∞)) * (Spec.Gen.codeWords : ℝ≥0∞)⁻¹ +
        (s : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ) ≤ F_cw)
    (hF_try : (((s * Spec.Gen.triesBound : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 159)⁻¹) ^ (2⁻¹ : ℝ) ≤ F_try) :
    detachedWinGood b n (2 * P) a ^ (2⁻¹ : ℝ) ≤
      (722 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * depthAmp P q + 12000 * workAmp P q +
      (F_r1 + F_r2 + ((2 : ℝ≥0∞) ^ 75)⁻¹ + ((2 : ℝ≥0∞) ^ 150)⁻¹ + ((2 : ℝ≥0∞) ^ 68)⁻¹ +
        F_wc + ((2 : ℝ≥0∞) ^ 130)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ + F_cw + F_try) := by
  let W_max := n * (254 * 2 ^ H)
  let T_tot := W_max + 6 * (2 * P) * q + 3 * s * ATTEMPTS
  let T_ver := T_tot + verReads + 1
  have hT_tot : T_tot ≤ 2 ^ 136 := by
    have hW : W_max ≤ 2 ^ 80 := by
      dsimp only [W_max]
      calc n * (254 * 2 ^ H) ≤ 2 ^ 40 * (254 * 2 ^ H) := by gcongr
        _ ≤ 2 ^ 80 := by unfold H; norm_num
    have hPq' : 6 * (2 * P) * q ≤ 12 * 2 ^ 132 := by
      have : 6 * (2 * P) * q = 12 * (P * q) := by ring
      rw [this]; exact Nat.mul_le_mul_left 12 hPq
    have hs' : 3 * s * ATTEMPTS ≤ 3 * 2 ^ 75 * 2 ^ 32 := by
      unfold ATTEMPTS; gcongr
    have : 2 ^ 80 + 12 * 2 ^ 132 + 3 * 2 ^ 75 * 2 ^ 32 ≤ 2 ^ 136 := by norm_num
    omega
  have hT_ver : T_ver ≤ 2 ^ 137 := by
    have hvr : verReads ≤ 1000 := by unfold verReads verBlocks V H; norm_num
    have : 2 ^ 136 + 1000 + 1 ≤ 2 ^ 137 := by norm_num
    omega
  -- Bound the Run 1 amplitude pieces
  have hleaf : ((240 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 75)⁻¹ :=
    root_nat_mul_inv_two_pow_le (by norm_num) (by norm_num)
  have hr1_s : (((3 * s * ATTEMPTS : ℕ) : ℝ≥0∞) *
      ((18 * (n * 2 ^ H * V * 3) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 150)⁻¹ := by
    have hnat : (3 * s * ATTEMPTS) * (18 * (n * 2 ^ H * V * 3)) ≤ 2 ^ (512 - 2 * 150) := by
      calc (3 * s * ATTEMPTS) * (18 * (n * 2 ^ H * V * 3))
          ≤ (3 * 2 ^ 75 * ATTEMPTS) * (18 * (2 ^ 40 * 2 ^ H * V * 3)) := by gcongr
        _ ≤ 2 ^ (512 - 2 * 150) := by unfold ATTEMPTS H V; norm_num
    have h := root_nat_mul_inv_two_pow_le (b := 150) (by norm_num : 2 * 150 ≤ 512) hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using h
  have hr1_g := run1_grover_le (P := P) (q := q) hn
  -- Bound the Run 2 amplitude pieces
  have hver := verErr_le hT_ver
  have hwin_clear :
      ((Spec.Gen.triesBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
        ((W_max : ℝ≥0∞) + ((6 * (2 * P) * q : ℕ) : ℝ≥0∞))) ^ (2⁻¹ : ℝ) ≤
      ((Spec.Gen.triesBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ * ((6 * (2 * P) * q : ℕ) : ℝ≥0∞)) ^ (2⁻¹ : ℝ) + F_wc := by
    rw [mul_add, add_comm]
    exact (root_add_le _ _).trans (add_le_add le_rfl hF_wc)
  have hwin_k : ((s * Spec.Gen.triesBound : ℝ≥0∞) *
      (((36 * T_tot : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 130)⁻¹ := by
    have hnat : s * Spec.Gen.triesBound * (36 * T_tot) ≤ 2 ^ (512 - 2 * 130) := by
      calc s * Spec.Gen.triesBound * (36 * T_tot)
          ≤ 2 ^ 75 * 2 ^ 24 * (36 * 2 ^ 136) := by
              have hL := triesBound_le_two_pow_24; gcongr
        _ ≤ 2 ^ (512 - 2 * 130) := by norm_num
    have h := root_nat_mul_inv_two_pow_le (b := 130) (by norm_num : 2 * 130 ≤ 512) hnat
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using h
  have hwin_h : ((s * Spec.Gen.triesBound : ℝ≥0∞) *
      (((2 * T_tot : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 130)⁻¹ := by
    have hnat : s * Spec.Gen.triesBound * (2 * T_tot) ≤ 2 ^ (512 - 2 * 130) := by
      calc s * Spec.Gen.triesBound * (2 * T_tot)
          ≤ 2 ^ 75 * 2 ^ 24 * (2 * 2 ^ 136) := by
              have hL := triesBound_le_two_pow_24; gcongr
        _ ≤ 2 ^ (512 - 2 * 130) := by norm_num
    have h := root_nat_mul_inv_two_pow_le (b := 130) (by norm_num : 2 * 130 ≤ 512) hnat
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using h
  have hwin_cw :
      ((((W_max : ℝ≥0∞) + ((6 * (2 * P) * q + s * Spec.Gen.triesBound : ℕ) : ℝ≥0∞)) *
          (Spec.Gen.codeWords : ℝ≥0∞)⁻¹ + (s : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ) ≤
      (((6 * (2 * P) * q : ℕ) : ℝ≥0∞) * (Spec.Gen.codeWords : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ) + F_cw := by
    have heq : ((W_max : ℝ≥0∞) + ((6 * (2 * P) * q + s * Spec.Gen.triesBound : ℕ) : ℝ≥0∞)) *
          (Spec.Gen.codeWords : ℝ≥0∞)⁻¹ + (s : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ =
        ((6 * (2 * P) * q : ℕ) : ℝ≥0∞) * (Spec.Gen.codeWords : ℝ≥0∞)⁻¹ +
        ((((W_max : ℝ≥0∞) + ((s * Spec.Gen.triesBound : ℕ) : ℝ≥0∞)) * (Spec.Gen.codeWords : ℝ≥0∞)⁻¹) +
          (s : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
      push_cast; ring
    rw [heq]
    exact (root_add_le _ _).trans (add_le_add le_rfl hF_cw)
  have htry : (((s * Spec.Gen.triesBound : ℕ) : ℝ≥0∞) * cleanTryEps T_ver) ^ (2⁻¹ : ℝ) ≤ F_try := by
    have hct : cleanTryEps T_ver ≤ ((2 : ℝ≥0∞) ^ 159)⁻¹ := by
      unfold cleanTryEps
      have hcb : 2 * ((crossBound T_ver : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) ≤ ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
        have h1 : 2 * crossBound T_ver ≤ 2 ^ (512 - 160) := by
          calc 2 * crossBound T_ver ≤ 2 * 2 ^ (18 + 2 * 137) := by gcongr; exact crossBound_le_pow hT_ver
            _ = 2 ^ 293 := by rw [← pow_succ']
            _ ≤ 2 ^ (512 - 160) := two_pow_le_two_pow (by norm_num)
        simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using
          nat_mul_inv_two_pow_le (b := 160) (by norm_num : 160 ≤ 512) h1
      calc _ ≤ ((2 : ℝ≥0∞) ^ 160)⁻¹ + ((2 : ℝ≥0∞) ^ 160)⁻¹ := add_le_add le_rfl hcb
        _ = (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by ring
        _ ≤ ((2 : ℝ≥0∞) ^ 159)⁻¹ := by exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 2 ≤ 2 ^ (160 - 159))
    exact (ENNReal.rpow_le_rpow (mul_le_mul_right hct _) (by norm_num)).trans hF_try
  have hr2_g := q_cleanLayerAmp_le (P := P) (q := q) hT_ver
  have hrun2_le : run2Amp n (2 * P) q s ≤
      (433 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * depthAmp P q +
        (12000 * workAmp P q + (((2 : ℝ≥0∞) ^ 68)⁻¹ + F_wc + ((2 : ℝ≥0∞) ^ 130)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ + F_cw + F_try)) := by
    have hwk := work_pieces_le P q
    unfold run2Amp
    dsimp only
    calc _ ≤ ((2 : ℝ≥0∞) ^ 68)⁻¹ +
              ((((Spec.Gen.triesBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ * ((6 * (2 * P) * q : ℕ) : ℝ≥0∞)) ^ (2⁻¹ : ℝ) + F_wc) +
               ((2 : ℝ≥0∞) ^ 130)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ +
               ((((6 * (2 * P) * q : ℕ) : ℝ≥0∞) * (Spec.Gen.codeWords : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ) + F_cw)) +
              F_try + (433 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * depthAmp P q := by
            gcongr
      _ = (433 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * depthAmp P q +
          ((((Spec.Gen.triesBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ * ((6 * (2 * P) * q : ℕ) : ℝ≥0∞)) ^ (2⁻¹ : ℝ) +
            (((6 * (2 * P) * q : ℕ) : ℝ≥0∞) * (Spec.Gen.codeWords : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ)) +
           (((2 : ℝ≥0∞) ^ 68)⁻¹ + F_wc + ((2 : ℝ≥0∞) ^ 130)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ + F_cw + F_try)) := by ring
      _ ≤ _ := by gcongr
  -- Combine Run 1 and Run 2 using `root_sq_add_sq_shift`!
  have hdw := detachedWinGood_le b a ha
  set S1 : ℝ≥0∞ :=
    ((2 : ℝ≥0∞) ^ 777)⁻¹ + ((2 : ℝ≥0∞) ^ 1856)⁻¹ +
    (19 * (n * 2 ^ H * V * 3) ^ 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ +
    ((n * (14 * 2 ^ H) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ +
    (19 * (n * 2 ^ H * V * 3) * (n * (14 * 2 ^ H)) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹
  set S2 : ℝ≥0∞ :=
    ((2 : ℝ≥0∞) ^ 777)⁻¹ + ((2 : ℝ≥0∞) ^ 1856)⁻¹ +
    ((n * (254 * 2 ^ H) : ℕ) : ℝ≥0∞) *
      ((2 * crossBound (n * (254 * 2 ^ H)) : ℕ) * ((2 : ℝ≥0∞) ^ 512)⁻¹) +
    ((n * 2 ^ H * V : ℕ) : ℝ≥0∞) *
      ((6 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ + ((6 * crossBound 3 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)
  have hr1_le :
      (((240 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ) +
        (4 * ((6 * q : ℕ) * ((((2 * P) * (6 * q) : ℕ) : ℝ≥0∞) *
          (((2 : ℝ≥0∞) ^ 160)⁻¹ + (18 * (n * 2 ^ H * V * 3) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)))) ^ (2⁻¹ : ℝ) +
        (((3 * s * ATTEMPTS : ℕ) : ℝ≥0∞) *
          ((18 * (n * 2 ^ H * V * 3) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ^ (2⁻¹ : ℝ)) ≤
      (289 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * depthAmp P q + (((2 : ℝ≥0∞) ^ 75)⁻¹ + ((2 : ℝ≥0∞) ^ 150)⁻¹) := by
    calc _ ≤ ((2 : ℝ≥0∞) ^ 75)⁻¹ + (289 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * depthAmp P q + ((2 : ℝ≥0∞) ^ 150)⁻¹ := by gcongr
      _ = _ := by ring
  have htot : detachedWinGood b n (2 * P) a ≤
      (S1 + S2) +
      (((289 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * depthAmp P q + (((2 : ℝ≥0∞) ^ 75)⁻¹ + ((2 : ℝ≥0∞) ^ 150)⁻¹)) ^ 2 +
       ((433 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * depthAmp P q +
         (12000 * workAmp P q + (((2 : ℝ≥0∞) ^ 68)⁻¹ + F_wc + ((2 : ℝ≥0∞) ^ 130)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ + F_cw + F_try))) ^ 2) := by
    calc detachedWinGood b n (2 * P) a
        ≤ (S1 + (((240 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ) +
            (4 * ((6 * q : ℕ) * ((((2 * P) * (6 * q) : ℕ) : ℝ≥0∞) *
              (((2 : ℝ≥0∞) ^ 160)⁻¹ + (18 * (n * 2 ^ H * V * 3) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)))) ^ (2⁻¹ : ℝ) +
            (((3 * s * ATTEMPTS : ℕ) : ℝ≥0∞) *
              ((18 * (n * 2 ^ H * V * 3) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ^ (2⁻¹ : ℝ)) ^ 2) +
          (S2 + (run2Amp n (2 * P) q s) ^ 2) := hdw
      _ ≤ (S1 + ((289 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * depthAmp P q + (((2 : ℝ≥0∞) ^ 75)⁻¹ + ((2 : ℝ≥0∞) ^ 150)⁻¹)) ^ 2) +
          (S2 + ((433 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * depthAmp P q +
            (12000 * workAmp P q + (((2 : ℝ≥0∞) ^ 68)⁻¹ + F_wc + ((2 : ℝ≥0∞) ^ 130)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ + F_cw + F_try))) ^ 2) := by
            gcongr
      _ = _ := by ring
  have h722 : (((289 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * depthAmp P q) ^ 2 +
        ((433 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * depthAmp P q) ^ 2) ^ (2⁻¹ : ℝ) =
      (722 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * depthAmp P q := by
    rw [mul_pow, mul_pow, sq_rpow_inv_two, sq_rpow_inv_two, ← add_mul,
        show (289 : ℝ≥0∞) + 433 = 722 by norm_num, root_mul, rpow_inv_two_sq]
  calc detachedWinGood b n (2 * P) a ^ (2⁻¹ : ℝ)
      ≤ (S1 + S2) ^ (2⁻¹ : ℝ) +
        (((289 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * depthAmp P q + (((2 : ℝ≥0∞) ^ 75)⁻¹ + ((2 : ℝ≥0∞) ^ 150)⁻¹)) ^ 2 +
         ((433 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * depthAmp P q +
           (12000 * workAmp P q + (((2 : ℝ≥0∞) ^ 68)⁻¹ + F_wc + ((2 : ℝ≥0∞) ^ 130)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ + F_cw + F_try))) ^ 2) ^ (2⁻¹ : ℝ) :=
          (ENNReal.rpow_le_rpow htot (by norm_num)).trans (root_add_le _ _)
    _ ≤ (S1 ^ (2⁻¹ : ℝ) + S2 ^ (2⁻¹ : ℝ)) +
        (((722 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * depthAmp P q) +
          (((2 : ℝ≥0∞) ^ 75)⁻¹ + ((2 : ℝ≥0∞) ^ 150)⁻¹) +
          (12000 * workAmp P q + (((2 : ℝ≥0∞) ^ 68)⁻¹ + F_wc + ((2 : ℝ≥0∞) ^ 130)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ + F_cw + F_try))) := by
          refine add_le_add (root_add_le S1 S2) ?_
          rw [← h722]
          exact root_sq_add_sq_shift _ _ _ _
    _ ≤ (F_r1 + F_r2) +
        (((722 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * depthAmp P q) +
          (((2 : ℝ≥0∞) ^ 75)⁻¹ + ((2 : ℝ≥0∞) ^ 150)⁻¹) +
          (12000 * workAmp P q + (((2 : ℝ≥0∞) ^ 68)⁻¹ + F_wc + ((2 : ℝ≥0∞) ^ 130)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ + F_cw + F_try))) := by
          gcongr
    _ = _ := by ring

private theorem sqrt_722_add_inv_1024_le_27 :
    (722 : ℝ≥0∞) ^ (2⁻¹ : ℝ) + ((2 : ℝ≥0∞) ^ 10)⁻¹ ≤ 27 := by
  have h1 : (722 : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤ 269 / 10 := by
    refine root_le_of_le_sq ?_
    rw [ennreal_div_pow]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr (by norm_num)
  have h2 : ((2 : ℝ≥0∞) ^ 10)⁻¹ ≤ 1 / 10 := by
    rw [one_div]; exact ENNReal.inv_le_inv.mpr (by norm_num)
  calc (722 : ℝ≥0∞) ^ (2⁻¹ : ℝ) + ((2 : ℝ≥0∞) ^ 10)⁻¹
      ≤ 269 / 10 + 1 / 10 := add_le_add h1 h2
    _ = 27 := by
          rw [← ENNReal.add_div, show (269 : ℝ≥0∞) + 1 = 27 * 10 by norm_num,
            ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

/-! ## Section 3: Single-user and multi-user amplitude & closed-form theorems -/

/-- **Single-user sharp amplitude bound** (`n = 1`, `s = 2^32`, `P * q ≤ 2^132`). -/
theorem rpmWin_single_amp_le (b : Fin (H + 1)) {P q : ℕ} (hPq : P * q ≤ 2 ^ 132)
    (a : Adversary (Rpm (2 * P)) 1) (ha : Bounded a q (2 ^ 32)) :
    rpmWin b 1 (2 * P) a ^ (2⁻¹ : ℝ) ≤
      27 * depthAmp P q + 12000 * workAmp P q + ((2 : ℝ≥0∞) ^ 42)⁻¹ := by
  have hsw := rpmWin_le_detached b ha
  have hp1 := p1Loss_single_le P q
  have hF_r1 : (((2 : ℝ≥0∞) ^ 777)⁻¹ + ((2 : ℝ≥0∞) ^ 1856)⁻¹ +
      (19 * (((1 : ℕ) : ℝ≥0∞) * 2 ^ H * V * 3) ^ 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ +
      ((1 * (14 * 2 ^ H) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ +
      (19 * (((1 : ℕ) : ℝ≥0∞) * 2 ^ H * V * 3) * (((1 : ℕ) : ℝ≥0∞) * (14 * 2 ^ H)) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) ^ (2⁻¹ : ℝ) ≤
      ((2 : ℝ≥0∞) ^ 60)⁻¹ := by
    refine root_le_of_le_sq ?_
    rw [inv_two_pow_sq]
    have h1 : ((2 : ℝ≥0∞) ^ 777)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 123)⁻¹ := inv_two_pow_le (by norm_num)
    have h2 : ((2 : ℝ≥0∞) ^ 1856)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 123)⁻¹ := inv_two_pow_le (by norm_num)
    have h3 : (19 * (((1 : ℕ) : ℝ≥0∞) * 2 ^ H * V * 3) ^ 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 123)⁻¹ := by
      have : 19 * (1 * 2 ^ H * V * 3) ^ 2 ≤ 2 ^ (512 - 123) :=
        le_trans (by unfold H V; norm_num : 19 * (1 * 2 ^ H * V * 3) ^ 2 ≤ 2 ^ 100) (two_pow_le_two_pow (by norm_num))
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using nat_mul_inv_two_pow_le (b := 123) (by norm_num) this
    have h4 : ((1 * (14 * 2 ^ H) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 123)⁻¹ := by
      refine nat_mul_inv_two_pow_le (by norm_num) ?_; unfold H; norm_num
    have h5 : (19 * (((1 : ℕ) : ℝ≥0∞) * 2 ^ H * V * 3) * (((1 : ℕ) : ℝ≥0∞) * (14 * 2 ^ H)) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 123)⁻¹ := by
      have : 19 * (1 * 2 ^ H * V * 3) * (1 * (14 * 2 ^ H)) ≤ 2 ^ (512 - 123) :=
        le_trans (by unfold H V; norm_num : 19 * (1 * 2 ^ H * V * 3) * (1 * (14 * 2 ^ H)) ≤ 2 ^ 100) (two_pow_le_two_pow (by norm_num))
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using nat_mul_inv_two_pow_le (b := 123) (by norm_num) this
    calc _ ≤ ((2 : ℝ≥0∞) ^ 123)⁻¹ + ((2 : ℝ≥0∞) ^ 123)⁻¹ + ((2 : ℝ≥0∞) ^ 123)⁻¹ +
              ((2 : ℝ≥0∞) ^ 123)⁻¹ + ((2 : ℝ≥0∞) ^ 123)⁻¹ := by gcongr
      _ = (5 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 123)⁻¹ := by ring
      _ ≤ ((2 : ℝ≥0∞) ^ (2 * 60))⁻¹ := by exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 5 ≤ 2 ^ (123 - 2 * 60))
  have hF_r2 : (((2 : ℝ≥0∞) ^ 777)⁻¹ + ((2 : ℝ≥0∞) ^ 1856)⁻¹ +
      ((1 * (254 * 2 ^ H) : ℕ) : ℝ≥0∞) *
        ((2 * crossBound (1 * (254 * 2 ^ H)) : ℕ) * ((2 : ℝ≥0∞) ^ 512)⁻¹) +
      ((1 * 2 ^ H * V : ℕ) : ℝ≥0∞) *
        ((6 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ + ((6 * crossBound 3 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ^ (2⁻¹ : ℝ) ≤
      ((2 : ℝ≥0∞) ^ 58)⁻¹ := by
    refine root_le_of_le_sq ?_
    rw [inv_two_pow_sq]
    have h1 : ((2 : ℝ≥0∞) ^ 777)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 118)⁻¹ := inv_two_pow_le (by norm_num)
    have h2 : ((2 : ℝ≥0∞) ^ 1856)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 118)⁻¹ := inv_two_pow_le (by norm_num)
    have h3 : ((1 * (254 * 2 ^ H) : ℕ) : ℝ≥0∞) *
        ((2 * crossBound (1 * (254 * 2 ^ H)) : ℕ) * ((2 : ℝ≥0∞) ^ 512)⁻¹) ≤ ((2 : ℝ≥0∞) ^ 118)⁻¹ := by
      have : (1 * (254 * 2 ^ H)) * (2 * crossBound (1 * (254 * 2 ^ H))) ≤ 2 ^ (512 - 118) :=
        le_trans (by unfold crossBound H; norm_num : (1 * (254 * 2 ^ H)) * (2 * crossBound (1 * (254 * 2 ^ H))) ≤ 2 ^ 200)
          (two_pow_le_two_pow (by norm_num))
      simpa only [Nat.cast_mul, mul_assoc] using nat_mul_inv_two_pow_le (b := 118) (by norm_num) this
    have h4 : ((1 * 2 ^ H * V : ℕ) : ℝ≥0∞) *
        ((6 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ + ((6 * crossBound 3 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) ≤
        ((2 : ℝ≥0∞) ^ 118)⁻¹ := by
      rw [mul_add]
      have h4a : ((1 * 2 ^ H * V : ℕ) : ℝ≥0∞) * ((6 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ≤ ((2 : ℝ≥0∞) ^ 119)⁻¹ := by
        have : (1 * 2 ^ H * V) * 6 ≤ 2 ^ (160 - 119) := by unfold H V; norm_num
        simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using nat_mul_inv_two_pow_le (b := 119) (by norm_num) this
      have h4b : ((1 * 2 ^ H * V : ℕ) : ℝ≥0∞) * (((6 * crossBound 3 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) ≤
          ((2 : ℝ≥0∞) ^ 119)⁻¹ := by
        have : (1 * 2 ^ H * V) * (6 * crossBound 3) ≤ 2 ^ (512 - 119) :=
          le_trans (by unfold crossBound H V; norm_num : (1 * 2 ^ H * V) * (6 * crossBound 3) ≤ 2 ^ 100)
            (two_pow_le_two_pow (by norm_num))
        simpa only [Nat.cast_mul, mul_assoc] using nat_mul_inv_two_pow_le (b := 119) (by norm_num) this
      calc _ ≤ ((2 : ℝ≥0∞) ^ 119)⁻¹ + ((2 : ℝ≥0∞) ^ 119)⁻¹ := add_le_add h4a h4b
        _ = (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 119)⁻¹ := by ring
        _ ≤ ((2 : ℝ≥0∞) ^ 118)⁻¹ := by exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 2 ≤ 2 ^ (119 - 118))
    calc _ ≤ ((2 : ℝ≥0∞) ^ 118)⁻¹ + ((2 : ℝ≥0∞) ^ 118)⁻¹ + ((2 : ℝ≥0∞) ^ 118)⁻¹ + ((2 : ℝ≥0∞) ^ 118)⁻¹ := by gcongr
      _ = (4 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 118)⁻¹ := by ring
      _ ≤ ((2 : ℝ≥0∞) ^ (2 * 58))⁻¹ := by exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 4 ≤ 2 ^ (118 - 2 * 58))
  have hF_wc : ((Spec.Gen.triesBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ * ((1 * (254 * 2 ^ H) : ℕ) : ℝ≥0∞)) ^ (2⁻¹ : ℝ) ≤
      ((2 : ℝ≥0∞) ^ 48)⁻¹ := by
    have : Spec.Gen.triesBound * (1 * (254 * 2 ^ H)) ≤ 2 ^ (160 - 2 * 48) := by
      unfold Spec.Gen.triesBound H; norm_num
    have h := root_nat_mul_inv_two_pow_le (b := 48) (by norm_num : 2 * 48 ≤ 160) this
    simpa only [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using h
  have hF_cw : ((((1 * (254 * 2 ^ H) : ℕ) : ℝ≥0∞) + ((2 ^ 32 * Spec.Gen.triesBound : ℕ) : ℝ≥0∞)) *
      (Spec.Gen.codeWords : ℝ≥0∞)⁻¹ + ((2 ^ 32 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ) ≤
      ((2 : ℝ≥0∞) ^ 43)⁻¹ := by
    refine root_le_of_le_sq ?_
    rw [inv_two_pow_sq]
    have h1 : (((1 * (254 * 2 ^ H) + 2 ^ 32 * Spec.Gen.triesBound : ℕ) : ℝ≥0∞)) *
        (Spec.Gen.codeWords : ℝ≥0∞)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 87)⁻¹ := by
      refine (mul_le_mul_right inv_codeWords_le _).trans ?_
      refine nat_mul_inv_two_pow_le (by norm_num) ?_
      unfold Spec.Gen.triesBound H; norm_num
    have h2 : ((2 ^ 32 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 87)⁻¹ :=
      nat_mul_inv_two_pow_le (by norm_num) (by norm_num)
    calc _ ≤ ((2 : ℝ≥0∞) ^ 87)⁻¹ + ((2 : ℝ≥0∞) ^ 87)⁻¹ := by
            push_cast at h1 ⊢; exact add_le_add h1 h2
      _ = (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 87)⁻¹ := by ring
      _ ≤ ((2 : ℝ≥0∞) ^ (2 * 43))⁻¹ := by exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 2 ≤ 2 ^ (87 - 2 * 43))
  have hF_try : (((2 ^ 32 * Spec.Gen.triesBound : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 159)⁻¹) ^ (2⁻¹ : ℝ) ≤
      ((2 : ℝ≥0∞) ^ 51)⁻¹ := by
    refine root_nat_mul_inv_two_pow_le (by norm_num) ?_
    unfold Spec.Gen.triesBound; norm_num
  have hdw := detachedWinGood_root_le b a ha (by norm_num) hPq (by norm_num) hF_r1 hF_r2 hF_wc hF_cw hF_try
  calc rpmWin b 1 (2 * P) a ^ (2⁻¹ : ℝ)
      ≤ detachedWinGood b 1 (2 * P) a ^ (2⁻¹ : ℝ) + p1Loss 1 (2 * P) q (2 ^ 32) := hsw
    _ ≤ ((722 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * depthAmp P q + 12000 * workAmp P q +
          (((2 : ℝ≥0∞) ^ 60)⁻¹ + ((2 : ℝ≥0∞) ^ 58)⁻¹ + ((2 : ℝ≥0∞) ^ 75)⁻¹ + ((2 : ℝ≥0∞) ^ 150)⁻¹ +
           ((2 : ℝ≥0∞) ^ 68)⁻¹ + ((2 : ℝ≥0∞) ^ 48)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ +
           ((2 : ℝ≥0∞) ^ 43)⁻¹ + ((2 : ℝ≥0∞) ^ 51)⁻¹)) +
        (((2 : ℝ≥0∞) ^ 10)⁻¹ * depthAmp P q + ((2 : ℝ≥0∞) ^ 60)⁻¹) := add_le_add hdw hp1
    _ = ((722 : ℝ≥0∞) ^ (2⁻¹ : ℝ) + ((2 : ℝ≥0∞) ^ 10)⁻¹) * depthAmp P q + 12000 * workAmp P q +
        (((2 : ℝ≥0∞) ^ 43)⁻¹ +
         (((2 : ℝ≥0∞) ^ 60)⁻¹ + ((2 : ℝ≥0∞) ^ 58)⁻¹ + ((2 : ℝ≥0∞) ^ 75)⁻¹ + ((2 : ℝ≥0∞) ^ 150)⁻¹ +
          ((2 : ℝ≥0∞) ^ 68)⁻¹ + ((2 : ℝ≥0∞) ^ 48)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ +
          ((2 : ℝ≥0∞) ^ 51)⁻¹ + ((2 : ℝ≥0∞) ^ 60)⁻¹)) := by ring
    _ ≤ 27 * depthAmp P q + 12000 * workAmp P q + ((2 : ℝ≥0∞) ^ 42)⁻¹ := by
          refine add_le_add (add_le_add (mul_le_mul_left sqrt_722_add_inv_1024_le_27 _) le_rfl) ?_
          have hsmall : ((2 : ℝ≥0∞) ^ 60)⁻¹ + ((2 : ℝ≥0∞) ^ 58)⁻¹ + ((2 : ℝ≥0∞) ^ 75)⁻¹ + ((2 : ℝ≥0∞) ^ 150)⁻¹ +
              ((2 : ℝ≥0∞) ^ 68)⁻¹ + ((2 : ℝ≥0∞) ^ 48)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ +
              ((2 : ℝ≥0∞) ^ 51)⁻¹ + ((2 : ℝ≥0∞) ^ 60)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 43)⁻¹ := by
            calc _ ≤ ((2 : ℝ≥0∞) ^ 48)⁻¹ + ((2 : ℝ≥0∞) ^ 48)⁻¹ + ((2 : ℝ≥0∞) ^ 48)⁻¹ + ((2 : ℝ≥0∞) ^ 48)⁻¹ +
                      ((2 : ℝ≥0∞) ^ 48)⁻¹ + ((2 : ℝ≥0∞) ^ 48)⁻¹ + ((2 : ℝ≥0∞) ^ 48)⁻¹ + ((2 : ℝ≥0∞) ^ 48)⁻¹ +
                      ((2 : ℝ≥0∞) ^ 48)⁻¹ + ((2 : ℝ≥0∞) ^ 48)⁻¹ := by
                    gcongr <;> norm_num
              _ = (10 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 48)⁻¹ := by ring
              _ ≤ ((2 : ℝ≥0∞) ^ 43)⁻¹ := by exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 10 ≤ 2 ^ (48 - 43))
          calc ((2 : ℝ≥0∞) ^ 43)⁻¹ + _ ≤ ((2 : ℝ≥0∞) ^ 43)⁻¹ + ((2 : ℝ≥0∞) ^ 43)⁻¹ := add_le_add le_rfl hsmall
            _ = (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 43)⁻¹ := by ring
            _ ≤ ((2 : ℝ≥0∞) ^ 42)⁻¹ := by exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 2 ≤ 2 ^ (43 - 42))

/-- **Multi-user sharp amplitude bound** (`n = 2^40`, `s ≤ 2^75`, `P * q ≤ 2^132`). -/
theorem rpmWin_multi_amp_le (b : Fin (H + 1)) {P q s : ℕ} (hPq : P * q ≤ 2 ^ 132) (hs : s ≤ 2 ^ 75)
    (a : Adversary (Rpm (2 * P)) (2 ^ 40)) (ha : Bounded a q s) :
    rpmWin b (2 ^ 40) (2 * P) a ^ (2⁻¹ : ℝ) ≤
      27 * depthAmp P q + 12000 * workAmp P q + ((2 : ℝ≥0∞) ^ 20)⁻¹ := by
  have hsw := rpmWin_le_detached b ha
  have hp1 := p1Loss_multi_le hs P q
  have hF_r1 : (((2 : ℝ≥0∞) ^ 777)⁻¹ + ((2 : ℝ≥0∞) ^ 1856)⁻¹ +
      (19 * (((2 ^ 40 : ℕ) : ℝ≥0∞) * 2 ^ H * V * 3) ^ 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ +
      ((2 ^ 40 * (14 * 2 ^ H) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ +
      (19 * (((2 ^ 40 : ℕ) : ℝ≥0∞) * 2 ^ H * V * 3) * (((2 ^ 40 : ℕ) : ℝ≥0∞) * (14 * 2 ^ H)) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) ^ (2⁻¹ : ℝ) ≤
      ((2 : ℝ≥0∞) ^ 40)⁻¹ := by
    refine root_le_of_le_sq ?_
    rw [inv_two_pow_sq]
    have h1 : ((2 : ℝ≥0∞) ^ 777)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 83)⁻¹ := inv_two_pow_le (by norm_num)
    have h2 : ((2 : ℝ≥0∞) ^ 1856)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 83)⁻¹ := inv_two_pow_le (by norm_num)
    have h3 : (19 * (((2 ^ 40 : ℕ) : ℝ≥0∞) * 2 ^ H * V * 3) ^ 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 83)⁻¹ := by
      have : 19 * (2 ^ 40 * 2 ^ H * V * 3) ^ 2 ≤ 2 ^ (512 - 83) :=
        le_trans (by unfold H V; norm_num : 19 * (2 ^ 40 * 2 ^ H * V * 3) ^ 2 ≤ 2 ^ 180)
          (two_pow_le_two_pow (by norm_num))
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using nat_mul_inv_two_pow_le (b := 83) (by norm_num) this
    have h4 : ((2 ^ 40 * (14 * 2 ^ H) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 83)⁻¹ := by
      refine nat_mul_inv_two_pow_le (by norm_num) ?_; unfold H; norm_num
    have h5 : (19 * (((2 ^ 40 : ℕ) : ℝ≥0∞) * 2 ^ H * V * 3) * (((2 ^ 40 : ℕ) : ℝ≥0∞) * (14 * 2 ^ H)) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 83)⁻¹ := by
      have : 19 * (2 ^ 40 * 2 ^ H * V * 3) * (2 ^ 40 * (14 * 2 ^ H)) ≤ 2 ^ (512 - 83) :=
        le_trans (by unfold H V; norm_num : 19 * (2 ^ 40 * 2 ^ H * V * 3) * (2 ^ 40 * (14 * 2 ^ H)) ≤ 2 ^ 180)
          (two_pow_le_two_pow (by norm_num))
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using nat_mul_inv_two_pow_le (b := 83) (by norm_num) this
    calc _ ≤ ((2 : ℝ≥0∞) ^ 83)⁻¹ + ((2 : ℝ≥0∞) ^ 83)⁻¹ + ((2 : ℝ≥0∞) ^ 83)⁻¹ +
              ((2 : ℝ≥0∞) ^ 83)⁻¹ + ((2 : ℝ≥0∞) ^ 83)⁻¹ := by gcongr
      _ = (5 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 83)⁻¹ := by ring
      _ ≤ ((2 : ℝ≥0∞) ^ (2 * 40))⁻¹ := by exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 5 ≤ 2 ^ (83 - 2 * 40))
  have hF_r2 : (((2 : ℝ≥0∞) ^ 777)⁻¹ + ((2 : ℝ≥0∞) ^ 1856)⁻¹ +
      ((2 ^ 40 * (254 * 2 ^ H) : ℕ) : ℝ≥0∞) *
        ((2 * crossBound (2 ^ 40 * (254 * 2 ^ H)) : ℕ) * ((2 : ℝ≥0∞) ^ 512)⁻¹) +
      ((2 ^ 40 * 2 ^ H * V : ℕ) : ℝ≥0∞) *
        ((6 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ + ((6 * crossBound 3 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ^ (2⁻¹ : ℝ) ≤
      ((2 : ℝ≥0∞) ^ 38)⁻¹ := by
    refine root_le_of_le_sq ?_
    rw [inv_two_pow_sq]
    have h1 : ((2 : ℝ≥0∞) ^ 777)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 78)⁻¹ := inv_two_pow_le (by norm_num)
    have h2 : ((2 : ℝ≥0∞) ^ 1856)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 78)⁻¹ := inv_two_pow_le (by norm_num)
    have h3 : ((2 ^ 40 * (254 * 2 ^ H) : ℕ) : ℝ≥0∞) *
        ((2 * crossBound (2 ^ 40 * (254 * 2 ^ H)) : ℕ) * ((2 : ℝ≥0∞) ^ 512)⁻¹) ≤ ((2 : ℝ≥0∞) ^ 78)⁻¹ := by
      have hW80 : 2 ^ 40 * (254 * 2 ^ H) ≤ 2 ^ 80 := by unfold H; norm_num
      have : (2 ^ 40 * (254 * 2 ^ H)) * (2 * crossBound (2 ^ 40 * (254 * 2 ^ H))) ≤ 2 ^ (512 - 78) := by
        calc (2 ^ 40 * (254 * 2 ^ H)) * (2 * crossBound (2 ^ 40 * (254 * 2 ^ H)))
            ≤ 2 ^ 80 * (2 * 2 ^ (18 + 2 * 80)) := by
                exact Nat.mul_le_mul hW80 (Nat.mul_le_mul_left 2 (crossBound_le_pow hW80))
          _ = 2 ^ 259 := by rw [← pow_succ', ← pow_add]
          _ ≤ 2 ^ (512 - 78) := two_pow_le_two_pow (by norm_num)
      simpa only [Nat.cast_mul, mul_assoc] using nat_mul_inv_two_pow_le (b := 78) (by norm_num) this
    have h4 : ((2 ^ 40 * 2 ^ H * V : ℕ) : ℝ≥0∞) *
        ((6 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ + ((6 * crossBound 3 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) ≤
        ((2 : ℝ≥0∞) ^ 78)⁻¹ := by
      rw [mul_add]
      have h4a : ((2 ^ 40 * 2 ^ H * V : ℕ) : ℝ≥0∞) * ((6 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ≤ ((2 : ℝ≥0∞) ^ 79)⁻¹ := by
        have : (2 ^ 40 * 2 ^ H * V) * 6 ≤ 2 ^ (160 - 79) := by unfold H V; norm_num
        simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using nat_mul_inv_two_pow_le (b := 79) (by norm_num) this
      have h4b : ((2 ^ 40 * 2 ^ H * V : ℕ) : ℝ≥0∞) * (((6 * crossBound 3 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) ≤
          ((2 : ℝ≥0∞) ^ 79)⁻¹ := by
        have : (2 ^ 40 * 2 ^ H * V) * (6 * crossBound 3) ≤ 2 ^ (512 - 79) :=
          le_trans (by unfold crossBound H V; norm_num : (2 ^ 40 * 2 ^ H * V) * (6 * crossBound 3) ≤ 2 ^ 150)
            (two_pow_le_two_pow (by norm_num))
        simpa only [Nat.cast_mul, mul_assoc] using nat_mul_inv_two_pow_le (b := 79) (by norm_num) this
      calc _ ≤ ((2 : ℝ≥0∞) ^ 79)⁻¹ + ((2 : ℝ≥0∞) ^ 79)⁻¹ := add_le_add h4a h4b
        _ = (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 79)⁻¹ := by ring
        _ ≤ ((2 : ℝ≥0∞) ^ 78)⁻¹ := by exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 2 ≤ 2 ^ (79 - 78))
    calc _ ≤ ((2 : ℝ≥0∞) ^ 78)⁻¹ + ((2 : ℝ≥0∞) ^ 78)⁻¹ + ((2 : ℝ≥0∞) ^ 78)⁻¹ + ((2 : ℝ≥0∞) ^ 78)⁻¹ := by gcongr
      _ = (4 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 78)⁻¹ := by ring
      _ ≤ ((2 : ℝ≥0∞) ^ (2 * 38))⁻¹ := by exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 4 ≤ 2 ^ (78 - 2 * 38))
  have hF_wc : ((Spec.Gen.triesBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ * ((2 ^ 40 * (254 * 2 ^ H) : ℕ) : ℝ≥0∞)) ^ (2⁻¹ : ℝ) ≤
      ((2 : ℝ≥0∞) ^ 28)⁻¹ := by
    have : Spec.Gen.triesBound * (2 ^ 40 * (254 * 2 ^ H)) ≤ 2 ^ (160 - 2 * 28) := by
      unfold Spec.Gen.triesBound H; norm_num
    have h := root_nat_mul_inv_two_pow_le (b := 28) (by norm_num : 2 * 28 ≤ 160) this
    simpa only [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using h
  have hF_cw : ((((2 ^ 40 * (254 * 2 ^ H) : ℕ) : ℝ≥0∞) + ((s * Spec.Gen.triesBound : ℕ) : ℝ≥0∞)) *
      (Spec.Gen.codeWords : ℝ≥0∞)⁻¹ + (s : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ) ≤
      ((2 : ℝ≥0∞) ^ 21)⁻¹ := by
    refine root_le_of_le_sq ?_
    rw [inv_two_pow_sq]
    have h1 : (((2 ^ 40 * (254 * 2 ^ H) + s * Spec.Gen.triesBound : ℕ) : ℝ≥0∞)) *
        (Spec.Gen.codeWords : ℝ≥0∞)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 43)⁻¹ := by
      refine (mul_le_mul_right inv_codeWords_le _).trans ?_
      refine nat_mul_inv_two_pow_le (by norm_num) ?_
      calc 2 ^ 40 * (254 * 2 ^ H) + s * Spec.Gen.triesBound
          ≤ 2 ^ 40 * (254 * 2 ^ H) + 2 ^ 75 * Spec.Gen.triesBound := by gcongr
        _ ≤ 2 ^ (143 - 43) := by unfold Spec.Gen.triesBound H; norm_num
    have h2 : (s : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 43)⁻¹ :=
      nat_mul_inv_two_pow_le (by norm_num) (hs.trans (by norm_num))
    calc _ ≤ ((2 : ℝ≥0∞) ^ 43)⁻¹ + ((2 : ℝ≥0∞) ^ 43)⁻¹ := by
            push_cast at h1 ⊢; exact add_le_add h1 h2
      _ = (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 43)⁻¹ := by ring
      _ ≤ ((2 : ℝ≥0∞) ^ (2 * 21))⁻¹ := by exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 2 ≤ 2 ^ (43 - 2 * 21))
  have hF_try : (((s * Spec.Gen.triesBound : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 159)⁻¹) ^ (2⁻¹ : ℝ) ≤
      ((2 : ℝ≥0∞) ^ 30)⁻¹ := by
    refine root_nat_mul_inv_two_pow_le (by norm_num) ?_
    calc s * Spec.Gen.triesBound ≤ 2 ^ 75 * Spec.Gen.triesBound := by gcongr
      _ ≤ 2 ^ (159 - 2 * 30) := by unfold Spec.Gen.triesBound; norm_num
  have hdw := detachedWinGood_root_le b a ha le_rfl hPq hs hF_r1 hF_r2 hF_wc hF_cw hF_try
  calc rpmWin b (2 ^ 40) (2 * P) a ^ (2⁻¹ : ℝ)
      ≤ detachedWinGood b (2 ^ 40) (2 * P) a ^ (2⁻¹ : ℝ) + p1Loss (2 ^ 40) (2 * P) q s := hsw
    _ ≤ ((722 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * depthAmp P q + 12000 * workAmp P q +
          (((2 : ℝ≥0∞) ^ 40)⁻¹ + ((2 : ℝ≥0∞) ^ 38)⁻¹ + ((2 : ℝ≥0∞) ^ 75)⁻¹ + ((2 : ℝ≥0∞) ^ 150)⁻¹ +
           ((2 : ℝ≥0∞) ^ 68)⁻¹ + ((2 : ℝ≥0∞) ^ 28)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ +
           ((2 : ℝ≥0∞) ^ 21)⁻¹ + ((2 : ℝ≥0∞) ^ 30)⁻¹)) +
        (((2 : ℝ≥0∞) ^ 10)⁻¹ * depthAmp P q + ((2 : ℝ≥0∞) ^ 38)⁻¹) := add_le_add hdw hp1
    _ = ((722 : ℝ≥0∞) ^ (2⁻¹ : ℝ) + ((2 : ℝ≥0∞) ^ 10)⁻¹) * depthAmp P q + 12000 * workAmp P q +
        (((2 : ℝ≥0∞) ^ 21)⁻¹ +
         (((2 : ℝ≥0∞) ^ 40)⁻¹ + ((2 : ℝ≥0∞) ^ 38)⁻¹ + ((2 : ℝ≥0∞) ^ 75)⁻¹ + ((2 : ℝ≥0∞) ^ 150)⁻¹ +
          ((2 : ℝ≥0∞) ^ 68)⁻¹ + ((2 : ℝ≥0∞) ^ 28)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ +
          ((2 : ℝ≥0∞) ^ 30)⁻¹ + ((2 : ℝ≥0∞) ^ 38)⁻¹)) := by ring
    _ ≤ 27 * depthAmp P q + 12000 * workAmp P q + ((2 : ℝ≥0∞) ^ 20)⁻¹ := by
          refine add_le_add (add_le_add (mul_le_mul_left sqrt_722_add_inv_1024_le_27 _) le_rfl) ?_
          have hsmall : ((2 : ℝ≥0∞) ^ 40)⁻¹ + ((2 : ℝ≥0∞) ^ 38)⁻¹ + ((2 : ℝ≥0∞) ^ 75)⁻¹ + ((2 : ℝ≥0∞) ^ 150)⁻¹ +
              ((2 : ℝ≥0∞) ^ 68)⁻¹ + ((2 : ℝ≥0∞) ^ 28)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ +
              ((2 : ℝ≥0∞) ^ 30)⁻¹ + ((2 : ℝ≥0∞) ^ 38)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 21)⁻¹ := by
            calc _ ≤ ((2 : ℝ≥0∞) ^ 28)⁻¹ + ((2 : ℝ≥0∞) ^ 28)⁻¹ + ((2 : ℝ≥0∞) ^ 28)⁻¹ + ((2 : ℝ≥0∞) ^ 28)⁻¹ +
                      ((2 : ℝ≥0∞) ^ 28)⁻¹ + ((2 : ℝ≥0∞) ^ 28)⁻¹ + ((2 : ℝ≥0∞) ^ 28)⁻¹ + ((2 : ℝ≥0∞) ^ 28)⁻¹ +
                      ((2 : ℝ≥0∞) ^ 28)⁻¹ + ((2 : ℝ≥0∞) ^ 28)⁻¹ := by
                    gcongr <;> norm_num
              _ = (10 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 28)⁻¹ := by ring
              _ ≤ ((2 : ℝ≥0∞) ^ 21)⁻¹ := by exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 10 ≤ 2 ^ (28 - 21))
          calc ((2 : ℝ≥0∞) ^ 21)⁻¹ + _ ≤ ((2 : ℝ≥0∞) ^ 21)⁻¹ + ((2 : ℝ≥0∞) ^ 21)⁻¹ := add_le_add le_rfl hsmall
            _ = (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 21)⁻¹ := by ring
            _ ≤ ((2 : ℝ≥0∞) ^ 20)⁻¹ := by exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 2 ≤ 2 ^ (21 - 20))

/-- Squaring `27 * depthAmp + 12000 * workAmp + 2^-f` gives the closed-form polynomial bound. -/
private theorem amp_sq_le_closed (P q f : ℕ) :
    (27 * depthAmp P q + 12000 * workAmp P q + ((2 : ℝ≥0∞) ^ f)⁻¹) ^ 2 ≤
      ((2187 * P * q ^ 2 + 432_000_000 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ (2 * f) := by
  refine (add_three_sq_le _ _ _).trans_eq ?_
  rw [mul_pow, mul_pow, depthAmp_sq, workAmp_sq, inv_two_pow_sq]
  simp only [div_eq_mul_inv, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- Concrete `1/2` evaluation of `27 * depthAmp + 12000 * workAmp + 2^-20` at `q ≤ 2^40, P * q ≤ 2^109`. -/
private theorem amp_sq_le_half {P q : ℕ} (hq : q ≤ 2 ^ 40) (hw : P * q ≤ 2 ^ 109) :
    (27 * depthAmp P q + 12000 * workAmp P q + ((2 : ℝ≥0∞) ^ 20)⁻¹) ^ 2 ≤ 1 / 2 := by
  have h1 : 27 * depthAmp P q ≤ 6 / 10 := by
    refine (rpow_inv_two_sq _).symm.trans_le (root_le_of_le_sq ?_)
    rw [mul_pow, depthAmp_sq, ennreal_div_pow]
    have hPq2 : P * q ^ 2 ≤ 2 ^ 149 := by
      calc P * q ^ 2 = (P * q) * q := by ring
        _ ≤ 2 ^ 109 * 2 ^ 40 := by gcongr
        _ = 2 ^ 149 := by norm_num
    have hnat : 27 ^ 2 * (P * q ^ 2) * 10 ^ 2 ≤ 6 ^ 2 * 2 ^ 160 := by
      calc 27 ^ 2 * (P * q ^ 2) * 10 ^ 2 ≤ 27 ^ 2 * 2 ^ 149 * 10 ^ 2 := by gcongr
        _ ≤ 6 ^ 2 * 2 ^ 160 := by norm_num
    rw [← div_eq_mul_inv, ← mul_div_assoc]
    refine (ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by finiteness))).mpr ?_
    rw [← ENNReal.mul_div_right_comm]
    refine (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr ?_
    exact_mod_cast (show 27 ^ 2 * (P * q ^ 2) * 10 ^ 2 ≤ 6 ^ 2 * 2 ^ 160 from hnat)
  have h2 : 12000 * workAmp P q ≤ 1 / 100 := by
    refine (rpow_inv_two_sq _).symm.trans_le (root_le_of_le_sq ?_)
    rw [mul_pow, workAmp_sq, ennreal_div_pow]
    have hnat : 12000 ^ 2 * (P * q) * 100 ^ 2 ≤ 1 ^ 2 * 2 ^ 160 := by
      calc 12000 ^ 2 * (P * q) * 100 ^ 2 ≤ 12000 ^ 2 * 2 ^ 109 * 100 ^ 2 := by gcongr
        _ ≤ 1 ^ 2 * 2 ^ 160 := by norm_num
    rw [← div_eq_mul_inv, ← mul_div_assoc]
    refine (ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by finiteness))).mpr ?_
    rw [← ENNReal.mul_div_right_comm]
    refine (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr ?_
    exact_mod_cast hnat
  have h3 : ((2 : ℝ≥0∞) ^ 20)⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact ENNReal.inv_le_inv.mpr (by norm_num)
  have hsum : 27 * depthAmp P q + 12000 * workAmp P q + ((2 : ℝ≥0∞) ^ 20)⁻¹ ≤ 62 / 100 := by
    calc _ ≤ 6 / 10 + 1 / 100 + 1 / 100 := add_le_add (add_le_add h1 h2) h3
      _ = 62 / 100 := by
            have h60 : (6 : ℝ≥0∞) / 10 = 60 / 100 := by
              rw [show (60 : ℝ≥0∞) = 6 * 10 by norm_num, show (100 : ℝ≥0∞) = 10 * 10 by norm_num,
                ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]
            rw [h60, ← ENNReal.add_div, ← ENNReal.add_div]; norm_num
  calc (27 * depthAmp P q + 12000 * workAmp P q + ((2 : ℝ≥0∞) ^ 20)⁻¹) ^ 2
      ≤ (62 / 100 : ℝ≥0∞) ^ 2 := pow_le_pow_left' hsum 2
    _ ≤ 1 / 2 := by
          rw [ennreal_div_pow]
          refine (ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr ?_
          rw [mul_comm (1 / 2 : ℝ≥0∞), mul_one_div]
          exact (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr (by norm_num)

private theorem rpmWin_le_one (b : Fin (H + 1)) {n m : ℕ} (a : Adversary (Rpm m) n) :
    rpmWin b n m a ≤ 1 := by
  unfold rpmWin
  exact (avg_mono fun w ↦ winOf_le_one _ _ a).trans_eq (avg_const 1)

/-- **Single-user closed-form QRPM bound** for all prunings `b`, widths `P`, and depths `q`. -/
theorem rpmWin_single_closed (b : Fin (H + 1)) (P q : ℕ) (a : Adversary (Rpm (2 * P)) 1)
    (ha : Bounded a q (2 ^ 32)) :
    rpmWin b 1 (2 * P) a ≤ singleClosedBound P q := by
  by_cases hPq : P * q ≤ 2 ^ 132
  · exact (sq_le_of_root_le (rpmWin_single_amp_le b hPq a ha)).trans (amp_sq_le_closed P q 42)
  · refine (rpmWin_le_one b a).trans ?_
    have hge : 2 ^ 160 ≤ 2187 * P * q ^ 2 + 432_000_000 * P * q := by
      have h1 : 2 ^ 132 ≤ P * q := by omega
      calc 2 ^ 160 = 2 ^ 28 * 2 ^ 132 := by norm_num
        _ ≤ 432_000_000 * (P * q) := by gcongr; norm_num
        _ ≤ 2187 * P * q ^ 2 + 432_000_000 * P * q := by
              rw [show 432_000_000 * (P * q) = 432_000_000 * P * q by ring]
              exact Nat.le_add_left _ _
    unfold singleClosedBound
    refine le_trans ?_ le_self_add
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)), one_mul]
    exact_mod_cast hge

/-- **Single-user concrete `1/2` QRPM bound** at `q ≤ 2^40`, `P * q ≤ 2^109`. -/
theorem rpmWin_single_half (b : Fin (H + 1)) {P q : ℕ} (hq : q ≤ 2 ^ 40) (hw : P * q ≤ 2 ^ 109)
    (a : Adversary (Rpm (2 * P)) 1) (ha : Bounded a q (2 ^ 32)) :
    rpmWin b 1 (2 * P) a ≤ 1 / 2 := by
  have hPq : P * q ≤ 2 ^ 132 := hw.trans (by norm_num)
  have hamp := (rpmWin_single_amp_le b hPq a ha).trans
    (add_le_add le_rfl (inv_two_pow_le (by norm_num : 20 ≤ 42)))
  exact (sq_le_of_root_le hamp).trans (amp_sq_le_half hq hw)

/-- **Multi-user closed-form QRPM bound** for all prunings `b`, `n = 2^40`, `1 ≤ P`, and all budgets `q`. -/
theorem rpmWin_multi_closed (b : Fin (H + 1)) {P q : ℕ} (hP : 1 ≤ P) (a : Adversary (Rpm (2 * P)) (2 ^ 40))
    (ha : Bounded a q q) :
    rpmWin b (2 ^ 40) (2 * P) a ≤ multiClosedBound P q := by
  by_cases hcond : P * q ≤ 2 ^ 132 ∧ q ≤ 2 ^ 75
  · exact (sq_le_of_root_le (rpmWin_multi_amp_le b hcond.1 hcond.2 a ha)).trans (amp_sq_le_closed P q 20)
  · refine (rpmWin_le_one b a).trans ?_
    have hge : 2 ^ 160 ≤ 2187 * P * q ^ 2 + 432_000_000 * P * q := by
      by_cases hPq : P * q ≤ 2 ^ 132
      · have hq : 2 ^ 75 < q := by omega
        calc 2 ^ 160 ≤ 2187 * (2 ^ 75) ^ 2 := by norm_num
          _ ≤ 2187 * (P * q ^ 2) := by
                have h1 : (2 ^ 75) ^ 2 ≤ q ^ 2 := by gcongr
                have h2 : q ^ 2 ≤ P * q ^ 2 := Nat.le_mul_of_pos_left _ hP
                exact Nat.mul_le_mul_left _ (h1.trans h2)
          _ = 2187 * P * q ^ 2 := by ring
          _ ≤ 2187 * P * q ^ 2 + 432_000_000 * P * q := Nat.le_add_right _ _
      · have h1 : 2 ^ 132 ≤ P * q := by omega
        calc 2 ^ 160 = 2 ^ 28 * 2 ^ 132 := by norm_num
          _ ≤ 432_000_000 * (P * q) := by gcongr; norm_num
          _ ≤ 2187 * P * q ^ 2 + 432_000_000 * P * q := by
                rw [show 432_000_000 * (P * q) = 432_000_000 * P * q by ring]
                exact Nat.le_add_left _ _
    unfold multiClosedBound
    refine le_trans ?_ le_self_add
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)), one_mul]
    exact_mod_cast hge

/-- **Multi-user concrete `1/2` QRPM bound** for `n = 2^40` at `q ≤ 2^40`, `P * q ≤ 2^109`. -/
theorem rpmWin_multi_half (b : Fin (H + 1)) {P q : ℕ} (hq : q ≤ 2 ^ 40) (hw : P * q ≤ 2 ^ 109)
    (a : Adversary (Rpm (2 * P)) (2 ^ 40)) (ha : Bounded a q q) :
    rpmWin b (2 ^ 40) (2 * P) a ≤ 1 / 2 := by
  have hPq : P * q ≤ 2 ^ 132 := hw.trans (by norm_num)
  have hs : q ≤ 2 ^ 75 := hq.trans (by norm_num)
  exact (sq_le_of_root_le (rpmWin_multi_amp_le b hPq hs a ha)).trans (amp_sq_le_half hq hw)

end

end leanXMSS.QuantumGame.Xmss.Ledger
