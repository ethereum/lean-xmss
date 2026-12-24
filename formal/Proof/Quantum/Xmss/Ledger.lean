module

public import Proof.Quantum.Xmss.ParallelBound
public import Proof.Quantum.Xmss.Switch

@[expose] public section

/-!
# The complete square-root ledger for QRPM `leanXMSS`

Here `W` is total direct work before converting the direction registers and `q` is depth.
The public statements call these `q` and `depth`. In the nontrivial range `W ≤ 2^132`,
the database grade is at most `2^137`. The capacity terms are at most `2^-40` times the digest
loss in Run 1, and at most `2^-21` times the digest amplitude in Run 2.

Write `u = 2^-160`, `t = 1 + 2^-40`, `t' = 1 + 2^-19`, `L = Spec.Gen.triesBound` and
`T = n · 254 · 2^32`. In Run 1 only the `k` reads can hit a hidden chain word: each of the `2 W`
lanes reads `k` in two of the six sublayers, so the `6 q` sublayers carry a lane mass of `4 W u`
and the hybrid gives `4 · 6 q · 4 W u = 96 W q u`. In Run 2 only the `h` reads pay the digest
rate: each of the `2 W` lanes
of a round reads `h` in two of the six sublayers, and at most four sublayers have an `h` read,
so a round costs `√(8 · 2 W_r · 6 u)` and Cauchy–Schwarz over the rounds gives `96 W q u`.
The two disjoint forgery cases contribute `A² + (B + C + D)²` to the principal bound.

| Amplitude | Squared bound |
|---|---|
| `A`, Run 1 depth | `96 t W q u` |
| `B`, Run 2 depth | `96 t' W q u` |
| `C`, clearing signing windows | `L (T + 12 W) u` |
| `D`, codewords and failed signing | `(84,353 (T + 12 W + s L) + s) u` |

The tree and signing costs stay under the same square roots as the work terms. We square
`B + C + D` with relative weights `195 : 214 : 91` for the polynomial and `4 : 1 : 1` at
the concrete threshold. The outer weights `1024 : 1 : 1` combine the principal amplitude,
the switching term `2^-10 √(W q u)` and the remaining fixed costs, bounded by `5 √n / 2^54`.

For `s ≤ n · 2^32`, the result is `(343 W q + 2^28 W) / 2^160 + n / 2^86`. Padding to
`n = 1` or `2^40` gives the single-user and multi-user additive terms. Both bounds also
give `rpmWin ≤ 1/2` when `q ≤ 2^40` and `W ≤ 2^111`.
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

/-- `x = √(W q) / 2^80`, the Grover depth amplitude. -/
def depthAmp (W q : ℕ) : ℝ≥0∞ :=
  ((W * q : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 80)⁻¹

/-- Closed-form polynomial upper bound for single-user QRPM (`n = 1`, `s = 2^32`). -/
def singleClosedBound (W q : ℕ) : ℝ≥0∞ :=
  ((343 * W * q + 2 ^ 28 * W : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 86

/-- Closed-form polynomial upper bound for multi-user QRPM (`n = 2^40`, `s ≤ 2^72`). -/
def multiClosedBound (W q : ℕ) : ℝ≥0∞ :=
  ((343 * W * q + 2 ^ 28 * W : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 46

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

private theorem depthAmp_sq (W q : ℕ) :
    (depthAmp W q) ^ 2 = ((W * q : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
  unfold depthAmp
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

/-- Express the inverse codeword count in the same units as the 160-bit digest loss. -/
private theorem inv_codeWords_le :
    (Spec.Gen.codeWords : ℝ≥0∞)⁻¹ ≤ 84_353 * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
  rw [← one_div, ← div_eq_mul_inv]
  refine (ENNReal.div_le_iff_le_mul (Or.inl ?_) (Or.inl (by norm_num))).mpr ?_
  · norm_num [Spec.Gen.codeWords]
  rw [← ENNReal.mul_div_right_comm]
  refine (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by norm_num))).mpr ?_
  norm_num [Spec.Gen.codeWords]

private theorem triesBound_le_two_pow_24 : Spec.Gen.triesBound ≤ 2 ^ 24 := by
  unfold Spec.Gen.triesBound; norm_num

/-! ## Section 2: Row bounds under the active grade regime `W ≤ 2^132` -/

private theorem switchCost_bound {W q s cKey cSign cVer : ℕ} {δ : ℝ≥0∞} {a : ℕ}
    (hδ : δ ≤ ((2 : ℝ≥0∞) ^ a)⁻¹) :
    switchCost (2 * W) q s cKey cSign cVer δ ≤
      ((cVer : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ a)⁻¹) ^ (2⁻¹ : ℝ) +
      ((q : ℝ≥0∞) * (4 * ((2 * W : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ a)⁻¹))) ^ (2⁻¹ : ℝ) +
      (((s * cSign : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ a)⁻¹) ^ (2⁻¹ : ℝ) +
      ((cKey : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ a)⁻¹) ^ (2⁻¹ : ℝ) := by
  unfold switchCost
  have hs : (s : ℝ≥0∞) * ((cSign : ℝ≥0∞) * δ) = ((s * cSign : ℕ) : ℝ≥0∞) * δ := by
    push_cast; ring
  have hm : ((2 * W : ℕ) : ℝ≥0∞) = 2 * W := by push_cast; rfl
  rw [hs, hm]
  gcongr

private theorem switch_direct_le {W q a : ℕ} (ha : 163 ≤ a) :
    ((q : ℝ≥0∞) * (4 * ((2 * W : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ a)⁻¹))) ^ (2⁻¹ : ℝ) ≤
      ((2 : ℝ≥0∞) ^ ((a - 163) / 2))⁻¹ * depthAmp W q := by
  set k := (a - 163) / 2
  have hle : 2 * k + 163 ≤ a := by omega
  have h1 : (8 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ a)⁻¹ ≤ ((2 : ℝ≥0∞) ^ (2 * k + 160))⁻¹ := by
    have : (8 : ℕ) ≤ 2 ^ (a - (2 * k + 160)) := by
      have h3 : 3 ≤ a - (2 * k + 160) := by omega
      exact le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) h3)
    exact_mod_cast nat_mul_inv_two_pow_le (by omega) this
  have hsq : (((q : ℝ≥0∞) * (4 * ((2 * W : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ a)⁻¹))) ^ (2⁻¹ : ℝ)) ^ 2 ≤
      (((2 : ℝ≥0∞) ^ k)⁻¹ * depthAmp W q) ^ 2 := by
    rw [sq_rpow_inv_two, mul_pow, depthAmp_sq, inv_two_pow_sq]
    have h2 : ((2 : ℝ≥0∞) ^ (2 * k + 160))⁻¹ = ((2 : ℝ≥0∞) ^ (2 * k))⁻¹ * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
      rw [pow_add, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
    calc (q : ℝ≥0∞) * (4 * ((2 * W : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ a)⁻¹))
        = ((W * q : ℕ) : ℝ≥0∞) * ((8 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ a)⁻¹) := by push_cast; ring
      _ ≤ ((W * q : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (2 * k + 160))⁻¹ := by gcongr
      _ = ((2 : ℝ≥0∞) ^ (2 * k))⁻¹ * (((W * q : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
            rw [h2]; ring
  exact (rpow_inv_two_sq _).symm.trans_le (root_le_of_le_sq hsq)

/-- `p1Loss` bound for single-user (`n = 1`, `s = 2^32`). -/
private theorem p1Loss_single_le (W q : ℕ) :
    p1Loss 1 (2 * W) q (2 ^ 32) ≤
      ((2 : ℝ≥0∞) ^ 10)⁻¹ * depthAmp W q + ((2 : ℝ≥0∞) ^ 60)⁻¹ := by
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
      switchCost (2 * W) q (2 ^ 32) (1 * treeCalls) signCalls verifyCalls δ ≤
        ((2 : ℝ≥0∞) ^ 46)⁻¹ * depthAmp W q + ((2 : ℝ≥0∞) ^ 63)⁻¹ := by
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
    have hq := switch_direct_le (W := W) (q := q) (a := 255) (by norm_num)
    calc _ ≤ ((2 : ℝ≥0∞) ^ 65)⁻¹ + ((2 : ℝ≥0∞) ^ 46)⁻¹ * depthAmp W q +
              ((2 : ℝ≥0∞) ^ 65)⁻¹ + ((2 : ℝ≥0∞) ^ 65)⁻¹ := by gcongr
      _ = ((2 : ℝ≥0∞) ^ 46)⁻¹ * depthAmp W q + (3 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 65)⁻¹ := by ring
      _ ≤ ((2 : ℝ≥0∞) ^ 46)⁻¹ * depthAmp W q + ((2 : ℝ≥0∞) ^ 63)⁻¹ := by
            gcongr; exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 3 ≤ 2 ^ (65 - 63))
  unfold p1Loss
  calc _ ≤ (((2 : ℝ≥0∞) ^ 46)⁻¹ * depthAmp W q + ((2 : ℝ≥0∞) ^ 63)⁻¹) + ((2 : ℝ≥0∞) ^ 120)⁻¹ +
           (((2 : ℝ≥0∞) ^ 46)⁻¹ * depthAmp W q + ((2 : ℝ≥0∞) ^ 63)⁻¹) + ((2 : ℝ≥0∞) ^ 120)⁻¹ +
           ((2 : ℝ≥0∞) ^ 64)⁻¹ := by
          gcongr
          exacts [hsw _ hshSupp, hsw _ hprfSupp]
    _ = ((2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 46)⁻¹) * depthAmp W q +
        (2 * ((2 : ℝ≥0∞) ^ 63)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ 120)⁻¹ + ((2 : ℝ≥0∞) ^ 64)⁻¹) := by ring
    _ ≤ ((2 : ℝ≥0∞) ^ 10)⁻¹ * depthAmp W q + ((2 : ℝ≥0∞) ^ 60)⁻¹ := by
          refine add_le_add (mul_le_mul_left ?_ _) ?_
          · exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 2 ≤ 2 ^ (46 - 10))
          · calc 2 * ((2 : ℝ≥0∞) ^ 63)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ 120)⁻¹ + ((2 : ℝ≥0∞) ^ 64)⁻¹
                ≤ 2 * ((2 : ℝ≥0∞) ^ 63)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ 63)⁻¹ + ((2 : ℝ≥0∞) ^ 63)⁻¹ := by
                    gcongr <;> norm_num
              _ = (5 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 63)⁻¹ := by ring
              _ ≤ ((2 : ℝ≥0∞) ^ 60)⁻¹ := by
                    exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 5 ≤ 2 ^ (63 - 60))

/-- `p1Loss` bound for multi-user (`n = 2^40`, `s ≤ 2^72`). -/
private theorem p1Loss_multi_le {s : ℕ} (hs : s ≤ 2 ^ 75) (W q : ℕ) :
    p1Loss (2 ^ 40) (2 * W) q s ≤
      ((2 : ℝ≥0∞) ^ 10)⁻¹ * depthAmp W q + ((2 : ℝ≥0∞) ^ 38)⁻¹ := by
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
      switchCost (2 * W) q s (2 ^ 40 * treeCalls) signCalls verifyCalls δ ≤
        ((2 : ℝ≥0∞) ^ 26)⁻¹ * depthAmp W q + ((2 : ℝ≥0∞) ^ 50)⁻¹ := by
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
    have hq := switch_direct_le (W := W) (q := q) (a := 215) (by norm_num)
    calc _ ≤ ((2 : ℝ≥0∞) ^ 52)⁻¹ + ((2 : ℝ≥0∞) ^ 26)⁻¹ * depthAmp W q +
              ((2 : ℝ≥0∞) ^ 52)⁻¹ + ((2 : ℝ≥0∞) ^ 52)⁻¹ := by gcongr
      _ = ((2 : ℝ≥0∞) ^ 26)⁻¹ * depthAmp W q + (3 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 52)⁻¹ := by ring
      _ ≤ ((2 : ℝ≥0∞) ^ 26)⁻¹ * depthAmp W q + ((2 : ℝ≥0∞) ^ 50)⁻¹ := by
            gcongr; exact_mod_cast nat_mul_inv_two_pow_le (by norm_num) (by norm_num : 3 ≤ 2 ^ (52 - 50))
  unfold p1Loss
  calc _ ≤ (((2 : ℝ≥0∞) ^ 26)⁻¹ * depthAmp W q + ((2 : ℝ≥0∞) ^ 50)⁻¹) + ((2 : ℝ≥0∞) ^ 87)⁻¹ +
           (((2 : ℝ≥0∞) ^ 26)⁻¹ * depthAmp W q + ((2 : ℝ≥0∞) ^ 50)⁻¹) + ((2 : ℝ≥0∞) ^ 87)⁻¹ +
           ((2 : ℝ≥0∞) ^ 39)⁻¹ := by
          gcongr
          exacts [hsw _ hshSupp, hsw _ hprfSupp]
    _ = ((2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 26)⁻¹) * depthAmp W q +
        (2 * ((2 : ℝ≥0∞) ^ 50)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ 87)⁻¹ + ((2 : ℝ≥0∞) ^ 39)⁻¹) := by ring
    _ ≤ ((2 : ℝ≥0∞) ^ 10)⁻¹ * depthAmp W q + ((2 : ℝ≥0∞) ^ 38)⁻¹ := by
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

/-- The capacity terms are at most a `2^-40` fraction of the digest loss in both runs. -/
private def rate (r : ℝ≥0∞) := r * (1 + ((2 : ℝ≥0∞) ^ 40)⁻¹)

/-- Run 2 keeps its capacity term as a separate amplitude, at most a `2^-21` fraction of the
digest amplitude; squaring costs the factor `(1 + 2^-21)^2 ≤ 1 + 2^-19`. -/
private def rate2 (r : ℝ≥0∞) := r * (1 + ((2 : ℝ≥0∞) ^ 19)⁻¹)

private theorem mul_root (c a : ℝ≥0∞) : c * a ^ (2⁻¹ : ℝ) = (c ^ 2 * a) ^ (2⁻¹ : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), rpow_inv_two_sq]

/-- Run 2 per round: the `h` reads, `48` per lane after Cauchy–Schwarz, and over `q` rounds of
`2 W` lanes `96 W q / 2^160`. -/
private theorem cleanLayerAmp_le {W q T_ver : ℕ} (hT : T_ver ≤ 2 ^ 137) :
    cleanLayerAmp (q * (2 * W)) T_ver ≤ (rate2 96) ^ (2⁻¹ : ℝ) * depthAmp W q := by
  set A : ℝ≥0∞ := ((q * (2 * W) : ℕ) : ℝ≥0∞) with hA
  have hcap : 6 * (A * (2496 * ((crossBound T_ver : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹))) ^ (2⁻¹ : ℝ) ≤
      ((2 : ℝ≥0∞) ^ 21)⁻¹ * (A * (48 * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ) := by
    rw [mul_root 6, mul_root ((2 : ℝ≥0∞) ^ 21)⁻¹]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have hlhs : (6 : ℝ≥0∞) ^ 2 * (2496 * ((crossBound T_ver : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ≤
        ((2 : ℝ≥0∞) ^ 203)⁻¹ := by
      have h1 : 6 ^ 2 * 2496 * crossBound T_ver ≤ 2 ^ (512 - 203) := by
        calc 6 ^ 2 * 2496 * crossBound T_ver ≤ 2 ^ 17 * 2 ^ (18 + 2 * 137) := by
              exact Nat.mul_le_mul (by norm_num) (crossBound_le_pow hT)
          _ = 2 ^ (512 - 203) := by rw [← pow_add]
      have h2 := nat_mul_inv_two_pow_le (b := 203) (by norm_num : 203 ≤ 512) h1
      refine le_trans (le_of_eq ?_) h2
      push_cast; ring
    have hrhs : ((2 : ℝ≥0∞) ^ 203)⁻¹ ≤ (((2 : ℝ≥0∞) ^ 21)⁻¹) ^ 2 * (48 * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
      rw [inv_two_pow_sq]
      calc ((2 : ℝ≥0∞) ^ 203)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 202)⁻¹ := inv_two_pow_le (by norm_num)
        _ = ((2 : ℝ≥0∞) ^ (2 * 21))⁻¹ * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
            rw [← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)), ← pow_add]
        _ ≤ ((2 : ℝ≥0∞) ^ (2 * 21))⁻¹ * (48 * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
            gcongr
            exact le_mul_of_one_le_left zero_le (by norm_num)
    calc (6 : ℝ≥0∞) ^ 2 * (A * (2496 * ((crossBound T_ver : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)))
        = A * ((6 : ℝ≥0∞) ^ 2 * (2496 * ((crossBound T_ver : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹))) := by ring
      _ ≤ A * ((((2 : ℝ≥0∞) ^ 21)⁻¹) ^ 2 * (48 * ((2 : ℝ≥0∞) ^ 160)⁻¹)) := by
          exact mul_le_mul_right (hlhs.trans hrhs) _
      _ = _ := by ring
  have hconst : (1 + ((2 : ℝ≥0∞) ^ 21)⁻¹) ^ 2 * 96 ≤ 96 * (1 + ((2 : ℝ≥0∞) ^ 19)⁻¹) := by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_inv, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  unfold cleanLayerAmp
  calc _ ≤ (A * (48 * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ) +
        ((2 : ℝ≥0∞) ^ 21)⁻¹ * (A * (48 * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ) := add_le_add le_rfl hcap
    _ = (1 + ((2 : ℝ≥0∞) ^ 21)⁻¹) * (A * (48 * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ) := by ring
    _ = ((1 + ((2 : ℝ≥0∞) ^ 21)⁻¹) ^ 2 * (A * (48 * ((2 : ℝ≥0∞) ^ 160)⁻¹))) ^ (2⁻¹ : ℝ) :=
        mul_root _ _
    _ ≤ (rate2 96 * depthAmp W q ^ 2) ^ (2⁻¹ : ℝ) := by
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [depthAmp_sq, hA]
        unfold rate2
        calc (1 + ((2 : ℝ≥0∞) ^ 21)⁻¹) ^ 2 * (((q * (2 * W) : ℕ) : ℝ≥0∞) * (48 * ((2 : ℝ≥0∞) ^ 160)⁻¹))
            = ((1 + ((2 : ℝ≥0∞) ^ 21)⁻¹) ^ 2 * 96) * (((W * q : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
              push_cast; ring
          _ ≤ (96 * (1 + ((2 : ℝ≥0∞) ^ 19)⁻¹)) * (((W * q : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
              gcongr
    _ = (rate2 96) ^ (2⁻¹ : ℝ) * depthAmp W q := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), rpow_inv_two_sq]

private theorem run1_grover_le {n W q : ℕ} (hn : n ≤ 2 ^ 40) :
    (4 * ((6 * q : ℕ) * (((2 * (2 * W) : ℕ) : ℝ≥0∞) *
      (((2 : ℝ≥0∞) ^ 160)⁻¹ + (36 * (n * 2 ^ H * V * 3) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)))) ^ (2⁻¹ : ℝ) ≤
    (rate 96) ^ (2⁻¹ : ℝ) * depthAmp W q := by
  have hcap : (36 * ((n : ℝ≥0∞) * 2 ^ H * V * 3)) * ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤
      ((2 : ℝ≥0∞) ^ 40)⁻¹ * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
    have h1 : 36 * (n * 2 ^ H * V * 3) ≤ 2 ^ (512 - 200) := by
      calc 36 * (n * 2 ^ H * V * 3) ≤ 36 * (2 ^ 40 * 2 ^ H * V * 3) := by gcongr
        _ ≤ 2 ^ 90 := by unfold H V; norm_num
        _ ≤ 2 ^ (512 - 200) := two_pow_le_two_pow (by norm_num)
    have h2 : ((36 * (n * 2 ^ H * V * 3) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 200)⁻¹ :=
      nat_mul_inv_two_pow_le (by norm_num) h1
    have h3 : ((2 : ℝ≥0∞) ^ 200)⁻¹ = ((2 : ℝ≥0∞) ^ 40)⁻¹ * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
      rw [show (200 : ℕ) = 40 + 160 by norm_num, pow_add,
        ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
    rw [← h3]
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h2
  refine root_le_of_le_sq ?_
  rw [mul_pow, sq_rpow_inv_two, depthAmp_sq]
  have hinner : ((2 : ℝ≥0∞) ^ 160)⁻¹ + (36 * ((n : ℝ≥0∞) * 2 ^ H * V * 3)) * ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤
      (1 + ((2 : ℝ≥0∞) ^ 40)⁻¹) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
    calc _ ≤ ((2 : ℝ≥0∞) ^ 160)⁻¹ + ((2 : ℝ≥0∞) ^ 40)⁻¹ * ((2 : ℝ≥0∞) ^ 160)⁻¹ := add_le_add le_rfl hcap
      _ = (1 + ((2 : ℝ≥0∞) ^ 40)⁻¹) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by ring
  calc _ ≤ 4 * ((6 * q : ℕ) * (((2 * (2 * W) : ℕ) : ℝ≥0∞) * ((1 + ((2 : ℝ≥0∞) ^ 40)⁻¹) * ((2 : ℝ≥0∞) ^ 160)⁻¹))) := by gcongr
    _ = _ := by unfold rate; push_cast; ring

/-- Keep each signing loss under one square root, including the tree and signing terms.
Splitting off the fixed costs here would increase the final additive term. -/
private def clearLoss (n W : ℕ) : ℝ≥0∞ :=
  (Spec.Gen.triesBound : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
    (((n * (254 * 2 ^ H) : ℕ) : ℝ≥0∞) + ((6 * (2 * W) : ℕ) : ℝ≥0∞))

private def codeLoss (n W s : ℕ) : ℝ≥0∞ :=
  (((n * (254 * 2 ^ H) : ℕ) : ℝ≥0∞) + ((6 * (2 * W) + s * Spec.Gen.triesBound : ℕ) : ℝ≥0∞)) *
    (84_353 * ((2 : ℝ≥0∞) ^ 160)⁻¹) + s * ((2 : ℝ≥0∞) ^ 160)⁻¹

private def run2Main (n W q s : ℕ) : ℝ≥0∞ :=
  (rate2 96) ^ (2⁻¹ : ℝ) * depthAmp W q +
    clearLoss n W ^ (2⁻¹ : ℝ) + codeLoss n W s ^ (2⁻¹ : ℝ)

/-- The two forgery cases contribute disjoint probabilities. Only the second incurs signing
losses, so keep its amplitude separate from the first until after squaring. -/
private def mainAmp (n W q s : ℕ) : ℝ≥0∞ :=
  (((rate 96) ^ (2⁻¹ : ℝ) * depthAmp W q) ^ 2 + run2Main n W q s ^ 2) ^ (2⁻¹ : ℝ)

/-- Unified `detachedWinGood` square-root amplitude bound parameterized by `(n, s)` and floor `F`. -/
private theorem detachedWinGood_root_le (b : Fin (H + 1)) {n W q s : ℕ}
    (a : Adversary Rpm n) (ha : Bounded Sigma.fst a q (2 * W) s)
    (hn : n ≤ 2 ^ 40) (hW : W ≤ 2 ^ 132) (hs : s ≤ 2 ^ 75)
    {F_r1 F_r2 F_try : ℝ≥0∞}
    (hF_r1 : (((2 : ℝ≥0∞) ^ 777)⁻¹ + ((2 : ℝ≥0∞) ^ 1856)⁻¹ +
        (19 * (n * 2 ^ H * V * 3) ^ 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ +
        ((n * (14 * 2 ^ H) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ +
        (19 * (n * 2 ^ H * V * 3) * (n * (14 * 2 ^ H)) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) ^ (2⁻¹ : ℝ) ≤ F_r1)
    (hF_r2 : (((2 : ℝ≥0∞) ^ 777)⁻¹ + ((2 : ℝ≥0∞) ^ 1856)⁻¹ +
        ((n * (254 * 2 ^ H) : ℕ) : ℝ≥0∞) *
          ((2 * crossBound (n * (254 * 2 ^ H)) : ℕ) * ((2 : ℝ≥0∞) ^ 512)⁻¹) +
        ((n * 2 ^ H * V : ℕ) : ℝ≥0∞) *
          ((6 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ + ((6 * crossBound 3 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ^ (2⁻¹ : ℝ) ≤ F_r2)
    (hF_try : (((s * Spec.Gen.triesBound : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 159)⁻¹) ^ (2⁻¹ : ℝ) ≤ F_try) :
    detachedWinGood b n a ^ (2⁻¹ : ℝ) ≤
      mainAmp n W q s +
      (F_r1 + F_r2 + ((2 : ℝ≥0∞) ^ 75)⁻¹ + ((2 : ℝ≥0∞) ^ 150)⁻¹ + ((2 : ℝ≥0∞) ^ 68)⁻¹ +
        ((2 : ℝ≥0∞) ^ 130)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ + F_try) := by
  let W_max := n * (254 * 2 ^ H)
  let T_tot := W_max + 6 * (2 * W) + 3 * s * ATTEMPTS
  let T_ver := T_tot + verReads + 1
  have hT_tot : T_tot ≤ 2 ^ 136 := by
    have hW_max : W_max ≤ 2 ^ 80 := by
      dsimp only [W_max]
      calc n * (254 * 2 ^ H) ≤ 2 ^ 40 * (254 * 2 ^ H) := by gcongr
        _ ≤ 2 ^ 80 := by unfold H; norm_num
    have hW' : 6 * (2 * W) ≤ 12 * 2 ^ 132 := by
      have : 6 * (2 * W) = 12 * W := by ring
      rw [this]; exact Nat.mul_le_mul_left 12 hW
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
  have hr1_g := run1_grover_le (W := W) (q := q) hn
  -- Bound the Run 2 amplitude pieces
  have hver := verErr_le hT_ver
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
      ((((W_max : ℝ≥0∞) + ((6 * (2 * W) + s * Spec.Gen.triesBound : ℕ) : ℝ≥0∞)) *
          (Spec.Gen.codeWords : ℝ≥0∞)⁻¹ + (s : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ) ≤
      codeLoss n W s ^ (2⁻¹ : ℝ) := by
    unfold codeLoss
    exact ENNReal.rpow_le_rpow (add_le_add (mul_le_mul_right inv_codeWords_le _) le_rfl) (by norm_num)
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
  have hr2_g := cleanLayerAmp_le (W := W) (q := q) hT_ver
  let extra₁ := ((2 : ℝ≥0∞) ^ 75)⁻¹ + ((2 : ℝ≥0∞) ^ 150)⁻¹
  let extra₂ := ((2 : ℝ≥0∞) ^ 68)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ + F_try
  have hrun2_le : run2Amp n (2 * W) q s ≤ run2Main n W q s + extra₂ := by
    unfold run2Amp
    dsimp only
    calc _ ≤ ((2 : ℝ≥0∞) ^ 68)⁻¹ +
              (clearLoss n W ^ (2⁻¹ : ℝ) + ((2 : ℝ≥0∞) ^ 130)⁻¹ + ((2 : ℝ≥0∞) ^ 130)⁻¹ +
                codeLoss n W s ^ (2⁻¹ : ℝ)) +
              F_try + (rate2 96) ^ (2⁻¹ : ℝ) * depthAmp W q :=
            add_le_add (add_le_add (add_le_add hver (add_le_add
              (add_le_add (add_le_add le_rfl hwin_k) hwin_h) hwin_cw)) htry) hr2_g
      _ = _ := by unfold run2Main extra₂; ring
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
        (4 * ((6 * q : ℕ) * (((2 * (2 * W) : ℕ) : ℝ≥0∞) *
          (((2 : ℝ≥0∞) ^ 160)⁻¹ + (36 * (n * 2 ^ H * V * 3) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)))) ^ (2⁻¹ : ℝ) +
        (((3 * s * ATTEMPTS : ℕ) : ℝ≥0∞) *
          ((18 * (n * 2 ^ H * V * 3) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ^ (2⁻¹ : ℝ)) ≤
      (rate 96) ^ (2⁻¹ : ℝ) * depthAmp W q + (((2 : ℝ≥0∞) ^ 75)⁻¹ + ((2 : ℝ≥0∞) ^ 150)⁻¹) := by
    calc _ ≤ ((2 : ℝ≥0∞) ^ 75)⁻¹ + (rate 96) ^ (2⁻¹ : ℝ) * depthAmp W q + ((2 : ℝ≥0∞) ^ 150)⁻¹ := by gcongr
      _ = _ := by ring
  have htot : detachedWinGood b n a ≤
      (S1 + S2) +
      (((rate 96) ^ (2⁻¹ : ℝ) * depthAmp W q + (((2 : ℝ≥0∞) ^ 75)⁻¹ + ((2 : ℝ≥0∞) ^ 150)⁻¹)) ^ 2 +
       (run2Main n W q s + extra₂) ^ 2) := by
    calc detachedWinGood b n a
        ≤ (S1 + (((240 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ) +
            (4 * ((6 * q : ℕ) * (((2 * (2 * W) : ℕ) : ℝ≥0∞) *
              (((2 : ℝ≥0∞) ^ 160)⁻¹ + (36 * (n * 2 ^ H * V * 3) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)))) ^ (2⁻¹ : ℝ) +
            (((3 * s * ATTEMPTS : ℕ) : ℝ≥0∞) *
              ((18 * (n * 2 ^ H * V * 3) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ^ (2⁻¹ : ℝ)) ^ 2) +
          (S2 + (run2Amp n (2 * W) q s) ^ 2) := hdw
      _ ≤ (S1 + ((rate 96) ^ (2⁻¹ : ℝ) * depthAmp W q + (((2 : ℝ≥0∞) ^ 75)⁻¹ + ((2 : ℝ≥0∞) ^ 150)⁻¹)) ^ 2) +
          (S2 + (run2Main n W q s + extra₂) ^ 2) := by
            gcongr
      _ = _ := by ring
  refine (ENNReal.rpow_le_rpow htot (by norm_num)).trans ((root_add_le _ _).trans ?_)
  calc _ ≤ (F_r1 + F_r2) + (mainAmp n W q s + extra₁ + extra₂) :=
          add_le_add ((root_add_le S1 S2).trans (add_le_add hF_r1 hF_r2))
            (root_sq_add_sq_shift _ _ _ _)
    _ = _ := by unfold extra₁ extra₂; ring

/-! ## Section 3: Single-user and multi-user amplitude & closed-form theorems -/

/-- **Single-user sharp amplitude bound** (`n = 1`, `s = 2^32`, `W ≤ 2^132`). -/
private theorem rpmWin_single_amp_le (b : Fin (H + 1)) {W q : ℕ} (hW : W ≤ 2 ^ 132)
    (a : Adversary Rpm 1) (ha : Bounded Sigma.fst a q (2 * W) (2 ^ 32)) :
    rpmWin b 1 a ^ (2⁻¹ : ℝ) ≤
      mainAmp 1 W q (2 ^ 32) + ((2 : ℝ≥0∞) ^ 10)⁻¹ * depthAmp W q + 5 * ((2 : ℝ≥0∞) ^ 54)⁻¹ := by
  have hsw := rpmWin_le_detached b ha
  have hp1 := p1Loss_single_le W q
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
  have hF_try : ((((2 ^ 32) * Spec.Gen.triesBound : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 159)⁻¹) ^ (2⁻¹ : ℝ) ≤
      9 * ((2 : ℝ≥0∞) ^ 55)⁻¹ := by
    refine root_le_of_le_sq ?_
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    norm_num [Spec.Gen.triesBound, ENNReal.toReal_inv]
  have hdw := detachedWinGood_root_le b a ha (by norm_num) hW (by norm_num) hF_r1 hF_r2 hF_try
  refine hsw.trans ((add_le_add hdw hp1).trans ?_)
  rw [add_add_add_comm]
  refine add_le_add le_rfl ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add]
  norm_num [ENNReal.toReal_inv]

/-- **Multi-user sharp amplitude bound** (`n = 2^40`, `s ≤ 2^72`, `W ≤ 2^132`). -/
private theorem rpmWin_multi_amp_le (b : Fin (H + 1)) {W q s : ℕ} (hW : W ≤ 2 ^ 132) (hs : s ≤ 2 ^ 72)
    (a : Adversary Rpm (2 ^ 40)) (ha : Bounded Sigma.fst a q (2 * W) s) :
    rpmWin b (2 ^ 40) a ^ (2⁻¹ : ℝ) ≤
      mainAmp (2 ^ 40) W q s + ((2 : ℝ≥0∞) ^ 10)⁻¹ * depthAmp W q + 5 * ((2 : ℝ≥0∞) ^ 34)⁻¹ := by
  have hsw := rpmWin_le_detached b ha
  have hs' : s ≤ 2 ^ 75 := hs.trans (by norm_num)
  have hp1 := p1Loss_multi_le hs' W q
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
  have hF_try : (((s * Spec.Gen.triesBound : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 159)⁻¹) ^ (2⁻¹ : ℝ) ≤
      9 * ((2 : ℝ≥0∞) ^ 35)⁻¹ := by
    refine root_le_of_le_sq ?_
    refine le_trans (mul_le_mul_left (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hs)) _) ?_
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    norm_num [Spec.Gen.triesBound, ENNReal.toReal_inv]
  have hdw := detachedWinGood_root_le b a ha le_rfl hW hs' hF_r1 hF_r2 hF_try
  refine hsw.trans ((add_le_add hdw hp1).trans ?_)
  rw [add_add_add_comm]
  refine add_le_add le_rfl ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add]
  norm_num [ENNReal.toReal_inv]

/-! ## Squaring with separate weights for the closed form and the concrete threshold -/

private def weighted (a b c : ℕ) (x y z : ℝ≥0∞) : ℝ≥0∞ :=
  ((a + b + c : ℕ) : ℝ≥0∞) * (x / a + y / b + z / c)

/-- Weighted Cauchy–Schwarz. The inputs to `weighted` are the three squared amplitudes. -/
private theorem weighted_sq_le {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (x y z : ℝ≥0∞) :
    (x + y + z) ^ 2 ≤ weighted a b c (x ^ 2) (y ^ 2) (z ^ 2) := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · simp [weighted, ENNReal.top_div_of_ne_top, ENNReal.mul_top, ha.ne']
  rcases eq_or_ne y ⊤ with rfl | hy
  · simp [weighted, ENNReal.top_div_of_ne_top, ENNReal.mul_top, ha.ne']
  rcases eq_or_ne z ⊤ with rfl | hz
  · simp [weighted, ENNReal.top_div_of_ne_top, ENNReal.mul_top, ha.ne']
  unfold weighted
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_div, ENNReal.toReal_natCast, Nat.cast_add]
  set X := x.toReal
  set Y := y.toReal
  set Z := z.toReal
  have ha' : (0 : ℝ) < a := by positivity
  have hb' : (0 : ℝ) < b := by positivity
  have hc' : (0 : ℝ) < c := by positivity
  apply sub_nonneg.mp
  calc (0 : ℝ) ≤ (b * X - a * Y) ^ 2 / (a * b) + (c * X - a * Z) ^ 2 / (a * c) +
          (c * Y - b * Z) ^ 2 / (b * c) := by positivity
    _ = _ := by field_simp; ring

/-- Apply the inner weights only to Run 2. The outer weights keep the small switching and
fixed costs separate from the principal amplitude. -/
private def estimate (a b c n W q : ℕ) : ℝ≥0∞ :=
  weighted 1024 1 1
    (rate 96 * (depthAmp W q) ^ 2 +
      weighted a b c (rate2 96 * (depthAmp W q) ^ 2) (clearLoss n W) (codeLoss n W (n * 2 ^ 32)))
    ((((2 : ℝ≥0∞) ^ 10)⁻¹) ^ 2 * (depthAmp W q) ^ 2)
    (n * (5 * ((2 : ℝ≥0∞) ^ 54)⁻¹) ^ 2)

private theorem amp_sq_le_estimate {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (n W q s f : ℕ) (hs : s ≤ n * 2 ^ 32) (hf : 2 ^ 108 ≤ n * 2 ^ (2 * f)) :
    (mainAmp n W q s + ((2 : ℝ≥0∞) ^ 10)⁻¹ * depthAmp W q + 5 * ((2 : ℝ≥0∞) ^ f)⁻¹) ^ 2 ≤
      estimate a b c n W q := by
  have hrun : run2Main n W q s ^ 2 ≤
      weighted a b c (rate2 96 * (depthAmp W q) ^ 2) (clearLoss n W) (codeLoss n W s) := by
    unfold run2Main
    refine (weighted_sq_le ha hb hc _ _ _).trans_eq ?_
    rw [mul_pow, sq_rpow_inv_two, sq_rpow_inv_two, sq_rpow_inv_two]
  refine (weighted_sq_le (a := 1024) (b := 1) (c := 1) (by decide) (by decide) (by decide)
    _ _ _).trans ?_
  unfold mainAmp estimate
  rw [sq_rpow_inv_two, mul_pow, sq_rpow_inv_two, mul_pow]
  have hz : (5 * ((2 : ℝ≥0∞) ^ f)⁻¹) ^ 2 ≤ n * (5 * ((2 : ℝ≥0∞) ^ 54)⁻¹) ^ 2 := by
    rw [mul_pow, mul_pow, inv_two_pow_sq, inv_two_pow_sq, mul_left_comm (n : ℝ≥0∞)]
    refine mul_le_mul_right ?_ _
    rw [← one_div, ← div_eq_mul_inv]
    refine (ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (by finiteness))).mpr ?_
    rw [← ENNReal.mul_div_right_comm]
    refine (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))).mpr ?_
    exact_mod_cast hf
  have hcode : codeLoss n W s ≤ codeLoss n W (n * 2 ^ 32) := by unfold codeLoss; gcongr
  unfold weighted at hrun ⊢
  refine mul_le_mul_right (add_le_add (add_le_add ?_ le_rfl) (by gcongr)) _
  gcongr
  exact hrun.trans (by gcongr)

/-- Weights `195 : 214 : 91` balance the depth, signing-window and codeword terms.
The per-user fixed cost scales with the padded user count. -/
private theorem estimate_closed (n W q : ℕ) :
    estimate 195 214 91 n W q ≤
      ((343 * W * q + 2 ^ 28 * W : ℕ) : ℝ≥0∞) / 2 ^ 160 + n / 2 ^ 86 := by
  unfold estimate weighted rate rate2 clearLoss codeLoss
  rw [depthAmp_sq]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  norm_num [Spec.Gen.triesBound, H]
  linarith only [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) W,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) W) (Nat.cast_nonneg q)]

/-- At the given budgets depth dominates. Give it four of the six parts in Run 2. -/
private theorem estimate_half {n W q : ℕ} (hn : n ≤ 2 ^ 40) (hw : W ≤ 2 ^ 111) (hq : q ≤ 2 ^ 40) :
    estimate 4 1 1 n W q ≤ 1 / 2 := by
  calc _ ≤ estimate 4 1 1 (2 ^ 40) (2 ^ 111) (2 ^ 40) := by
          unfold estimate weighted clearLoss codeLoss
          rw [depthAmp_sq, depthAmp_sq]
          gcongr
    _ ≤ 1 / 2 := by
          unfold estimate weighted rate rate2 clearLoss codeLoss
          rw [depthAmp_sq]
          rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
          simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_pow,
            ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_natCast]
          norm_num [Spec.Gen.triesBound, H]

private theorem rpmWin_le_one (b : Fin (H + 1)) {n : ℕ} (a : Adversary Rpm n) :
    rpmWin b n a ≤ 1 := by
  unfold rpmWin
  exact (avg_mono fun w ↦ winOf_le_one _ _ a).trans_eq (avg_const 1)

/-- Above the work threshold, the linear term alone bounds every probability. -/
private theorem one_le_polynomial {W q : ℕ} (h : ¬ W ≤ 2 ^ 132) :
    1 ≤ ((343 * W * q + 2 ^ 28 * W : ℕ) : ℝ≥0∞) / 2 ^ 160 := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)), one_mul]
  have hge : 2 ^ 160 ≤ 343 * W * q + 2 ^ 28 * W := by
    have h1 : 2 ^ 132 ≤ W := by omega
    calc 2 ^ 160 = 2 ^ 28 * 2 ^ 132 := by norm_num
      _ ≤ 2 ^ 28 * W := Nat.mul_le_mul_left _ h1
      _ ≤ 343 * W * q + 2 ^ 28 * W := Nat.le_add_left _ _
  exact_mod_cast hge

/-- **Single-user closed-form QRPM bound** for all prunings `b`, work budgets `W`, and depths `q`. -/
theorem rpmWin_single_closed (b : Fin (H + 1)) (W q : ℕ) (a : Adversary Rpm 1)
    (ha : Bounded Sigma.fst a q (2 * W) (2 ^ 32)) :
    rpmWin b 1 a ≤ singleClosedBound W q := by
  by_cases hW : W ≤ 2 ^ 132
  · refine (sq_le_of_root_le (rpmWin_single_amp_le b hW a ha)).trans ?_
    refine (amp_sq_le_estimate (a := 195) (b := 214) (c := 91) (by decide) (by decide) (by decide)
      1 W q (2 ^ 32) 54 (by norm_num) (by norm_num)).trans ?_
    simpa only [singleClosedBound, Nat.cast_one] using estimate_closed 1 W q
  · exact (rpmWin_le_one b a).trans ((one_le_polynomial hW).trans le_self_add)

/-- **Single-user concrete `1/2` QRPM bound** at `q ≤ 2^40`, `W ≤ 2^111`. -/
theorem rpmWin_single_half (b : Fin (H + 1)) {W q : ℕ} (hq : q ≤ 2 ^ 40) (hw : W ≤ 2 ^ 111)
    (a : Adversary Rpm 1) (ha : Bounded Sigma.fst a q (2 * W) (2 ^ 32)) :
    rpmWin b 1 a ≤ 1 / 2 := by
  have hW : W ≤ 2 ^ 132 := hw.trans (by norm_num)
  refine (sq_le_of_root_le (rpmWin_single_amp_le b hW a ha)).trans ?_
  refine (amp_sq_le_estimate (a := 4) (b := 1) (c := 1) (by decide) (by decide) (by decide)
    1 W q (2 ^ 32) 54 (by norm_num) (by norm_num)).trans ?_
  exact estimate_half (by norm_num) hw hq

/-- **Multi-user closed-form QRPM bound** for all work and depth budgets with `s ≤ 2^72` signings. -/
theorem rpmWin_multi_closed (b : Fin (H + 1)) {W q s : ℕ} (hs : s ≤ 2 ^ 72)
    (a : Adversary Rpm (2 ^ 40)) (ha : Bounded Sigma.fst a q (2 * W) s) :
    rpmWin b (2 ^ 40) a ≤ multiClosedBound W q := by
  by_cases hW : W ≤ 2 ^ 132
  · refine (sq_le_of_root_le (rpmWin_multi_amp_le b hW hs a ha)).trans ?_
    refine (amp_sq_le_estimate (a := 195) (b := 214) (c := 91) (by decide) (by decide) (by decide)
      (2 ^ 40) W q s 34 (hs.trans (by norm_num)) (by norm_num)).trans ?_
    refine (estimate_closed _ _ _).trans (add_le_add le_rfl ?_)
    rw [div_eq_mul_inv, one_div]
    exact nat_mul_inv_two_pow_le (by norm_num) (by norm_num)
  · exact (rpmWin_le_one b a).trans ((one_le_polynomial hW).trans le_self_add)

/-- **Multi-user concrete `1/2` QRPM bound** at `q ≤ 2^40`, `W ≤ 2^111` and `s ≤ 2^72`. -/
theorem rpmWin_multi_half (b : Fin (H + 1)) {W q s : ℕ} (hs : s ≤ 2 ^ 72)
    (hq : q ≤ 2 ^ 40) (hw : W ≤ 2 ^ 111)
    (a : Adversary Rpm (2 ^ 40)) (ha : Bounded Sigma.fst a q (2 * W) s) :
    rpmWin b (2 ^ 40) a ≤ 1 / 2 := by
  have hW : W ≤ 2 ^ 132 := hw.trans (by norm_num)
  refine (sq_le_of_root_le (rpmWin_multi_amp_le b hW hs a ha)).trans ?_
  refine (amp_sq_le_estimate (a := 4) (b := 1) (c := 1) (by decide) (by decide) (by decide)
    (2 ^ 40) W q s 34 (hs.trans (by norm_num)) (by norm_num)).trans ?_
  exact estimate_half le_rfl hw hq

end

end leanXMSS.QuantumGame.Xmss.Ledger
