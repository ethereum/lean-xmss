module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Finite uniform averages and Jensen / square-root helpers

Small self-contained helpers for uniform expectations over finite types in `ℝ≥0∞`,
matching the averaging calculus used across the QRPM proof.
-/

@[expose] public section

open scoped ENNReal

namespace leanXMSS.QuantumGame

/-! ## Finite uniform average and indicator -/

/-- Uniform average of `f : T → ℝ≥0∞` over a finite type `T`. -/
noncomputable def avg {T : Type} [Fintype T] (f : T → ℝ≥0∞) : ℝ≥0∞ :=
  (Fintype.card T : ℝ≥0∞)⁻¹ * ∑ t : T, f t

/-- Indicator of a proposition in `ℝ≥0∞` (`1` if true, `0` if false). -/
noncomputable def flag (p : Prop) : ℝ≥0∞ := by
  classical exact if p then 1 else 0

theorem flag_true {p : Prop} (h : p) : flag p = 1 := by
  classical simp [flag, h]

theorem flag_false {p : Prop} (h : ¬p) : flag p = 0 := by
  classical simp [flag, h]

theorem flag_le_one (p : Prop) : flag p ≤ 1 := by
  classical by_cases h : p <;> simp [flag, h]

theorem flag_mono {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  classical by_cases hp : p
  · rw [flag_true hp, flag_true (h hp)]
  · rw [flag_false hp]; exact zero_le

theorem flag_or_le (p q : Prop) : flag (p ∨ q) ≤ flag p + flag q := by
  classical by_cases hp : p <;> by_cases hq : q <;> simp [flag, hp, hq]

theorem avg_congr {T : Type} [Fintype T] {f g : T → ℝ≥0∞} (h : ∀ t, f t = g t) :
    avg f = avg g := by
  simp only [avg, h]

theorem avg_mono {T : Type} [Fintype T] {f g : T → ℝ≥0∞} (h : ∀ t, f t ≤ g t) :
    avg f ≤ avg g :=
  mul_le_mul_right (Finset.sum_le_sum fun t _ ↦ h t) _

theorem avg_const {T : Type} [Fintype T] [Nonempty T] (c : ℝ≥0∞) :
    avg (fun _ : T ↦ c) = c := by
  rw [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    one_mul]

theorem avg_le {T : Type} [Fintype T] [Nonempty T] {f : T → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ t, f t ≤ c) :
    avg f ≤ c :=
  (avg_mono h).trans_eq (avg_const c)

theorem avg_add {T : Type} [Fintype T] (f g : T → ℝ≥0∞) :
    avg (fun t ↦ f t + g t) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, mul_add]

theorem avg_mul_left {T : Type} [Fintype T] (c : ℝ≥0∞) (f : T → ℝ≥0∞) :
    avg (fun t ↦ c * f t) = c * avg f := by
  simp only [avg, ← Finset.mul_sum, mul_left_comm]

theorem avg_mul_right {T : Type} [Fintype T] (f : T → ℝ≥0∞) (c : ℝ≥0∞) :
    avg (fun t ↦ f t * c) = avg f * c := by
  simp only [avg, ← Finset.sum_mul, mul_assoc]

theorem avg_finset_sum {T ι : Type} [Fintype T] (s : Finset ι) (f : ι → T → ℝ≥0∞) :
    avg (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, avg (f i) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem avg_comm {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℝ≥0∞) :
    (avg fun a ↦ avg fun b ↦ f a b) = avg fun b ↦ avg fun a ↦ f a b := by
  simp only [avg, ← Finset.mul_sum, mul_left_comm]
  congr 1
  rw [Finset.sum_comm]

theorem avg_prod {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ≥0∞) :
    avg f = avg fun a ↦ avg fun b ↦ f (a, b) := by
  simp only [avg, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem avg_equiv {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ≥0∞) :
    avg (fun a ↦ f (e a)) = avg f := by
  simp only [avg, Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e f

theorem avg_eq_val {T : Type} [Fintype T] [Nonempty T] (x : T) :
    avg (fun t : T ↦ flag (t = x)) = (Fintype.card T : ℝ≥0∞)⁻¹ := by
  classical
  rw [avg]
  have h : (∑ t : T, flag (t = x)) = 1 := by
    rw [Finset.sum_eq_single x]
    · exact flag_true rfl
    · intro b _ hb; exact flag_false hb
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [h, mul_one]

theorem avg_pair {ι S : Type} [Fintype ι] [DecidableEq ι] [Fintype S] [Nonempty S]
    {i j : ι} (hij : i ≠ j) :
    avg (fun z : ι → S ↦ flag (z i = z j)) = (Fintype.card S : ℝ≥0∞)⁻¹ := by
  classical
  let e : (ι → S) ≃ S × ({k : ι // k ≠ i} → S) :=
    { toFun := fun z ↦ (z i, fun k ↦ z k.1)
      invFun := fun p k ↦ if h : k = i then p.1 else p.2 ⟨k, h⟩
      left_inv := fun z ↦ funext fun k ↦ by dsimp only; split_ifs with h <;> simp [h]
      right_inv := fun ⟨a, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨k, hk⟩ ↦ by simp [hk]) }
  rw [← avg_equiv e.symm, avg_prod, avg_comm]
  have inner (g : {k : ι // k ≠ i} → S) :
      avg (fun a : S ↦ flag (e.symm (a, g) i = e.symm (a, g) j)) = (Fintype.card S : ℝ≥0∞)⁻¹ := by
    simp only [e, Equiv.coe_fn_symm_mk, ↓reduceDIte, hij.symm]
    exact avg_eq_val (g ⟨j, hij.symm⟩)
  simp only [inner]
  exact avg_const _

/-- A uniform vector of `n` values collides with probability at most `C(n, 2) / |S|`. -/
theorem avg_not_injective_pairs {S : Type} [Fintype S] [Nonempty S] (n : ℕ) :
    avg (fun z : Fin n → S ↦ flag (¬Function.Injective z)) ≤
      (n.choose 2 : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹ := by
  classical
  have point (z : Fin n → S) : flag (¬Function.Injective z) ≤
      ∑ j : Fin n, ∑ i ∈ Finset.Iio j, flag (z i = z j) := by
    by_cases hz : Function.Injective z
    · rw [flag_false (not_not.2 hz)]; exact zero_le
    rw [flag_true hz]
    obtain ⟨a, b, e, hab⟩ := Function.not_injective_iff.mp hz
    have one (i j : Fin n) (hij : i < j) (h : z i = z j) :
        1 ≤ ∑ j : Fin n, ∑ i ∈ Finset.Iio j, flag (z i = z j) := by
      calc (1 : ℝ≥0∞) = flag (z i = z j) := (flag_true h).symm
        _ ≤ ∑ i ∈ Finset.Iio j, flag (z i = z j) :=
            Finset.single_le_sum (f := fun i ↦ flag (z i = z j)) (fun _ _ ↦ zero_le)
              (Finset.mem_Iio.2 hij)
        _ ≤ _ := Finset.single_le_sum (f := fun j ↦ ∑ i ∈ Finset.Iio j, flag (z i = z j))
              (fun _ _ ↦ zero_le) (Finset.mem_univ j)
    rcases lt_or_gt_of_ne hab with h | h
    · exact one a b h e
    · exact one b a h e.symm
  calc avg (fun z : Fin n → S ↦ flag (¬Function.Injective z))
      ≤ avg (fun z : Fin n → S ↦ ∑ j : Fin n, ∑ i ∈ Finset.Iio j, flag (z i = z j)) :=
        avg_mono point
    _ = ∑ j : Fin n, ∑ i ∈ Finset.Iio j, avg (fun z : Fin n → S ↦ flag (z i = z j)) := by
        rw [avg_finset_sum]
        exact Finset.sum_congr rfl fun j _ ↦ avg_finset_sum _ _
    _ = ∑ j : Fin n, ∑ _i ∈ Finset.Iio j, (Fintype.card S : ℝ≥0∞)⁻¹ :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦
          avg_pair (Finset.mem_Iio.1 hi).ne
    _ = (n.choose 2 : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹ := by
        simp only [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul, ← Finset.sum_mul]
        congr 1
        rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun j ↦ j) n, Finset.sum_range_id,
          Nat.choose_two_right]

/-! ## Square-root inequalities in `ℝ≥0∞` -/

theorem root_add_le (a b : ℝ≥0∞) : (a + b) ^ (2⁻¹ : ℝ) ≤ a ^ (2⁻¹ : ℝ) + b ^ (2⁻¹ : ℝ) :=
  ENNReal.rpow_add_le_add_rpow a b (by norm_num) (by norm_num)

theorem root_add {a b c : ℝ≥0∞} (h : a ≤ b + c) :
    a ^ (2⁻¹ : ℝ) ≤ b ^ (2⁻¹ : ℝ) + c ^ (2⁻¹ : ℝ) :=
  (ENNReal.rpow_le_rpow h (by norm_num)).trans (root_add_le b c)

theorem root_mul (a b : ℝ≥0∞) : (a * b) ^ (2⁻¹ : ℝ) = a ^ (2⁻¹ : ℝ) * b ^ (2⁻¹ : ℝ) :=
  ENNReal.mul_rpow_of_nonneg a b (by norm_num)

theorem sq_root (a : ℝ≥0∞) : (a ^ (2⁻¹ : ℝ)) ^ 2 = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem root_sq (a : ℝ≥0∞) : (a ^ 2) ^ (2⁻¹ : ℝ) = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem le_sq_of_root_le {a b : ℝ≥0∞} (h : a ^ (2⁻¹ : ℝ) ≤ b) : a ≤ b ^ 2 := by
  rw [← sq_root a]
  exact pow_le_pow_left' h 2

/-- Cauchy-Schwarz for finite uniform averages: `avg (fun t ↦ √(g t)) ≤ √(avg g)`. -/
theorem avg_root_le {T : Type} [Fintype T] [Nonempty T] (g : T → ℝ≥0∞) :
    avg (fun t ↦ g t ^ (2⁻¹ : ℝ)) ≤ avg g ^ (2⁻¹ : ℝ) := by
  by_cases htop : ∃ t, g t = ⊤
  · obtain ⟨t, ht⟩ := htop
    have hsum : ∑ s : T, g s = ⊤ :=
      top_le_iff.mp (ht ▸ Finset.single_le_sum (f := g) (fun _ _ ↦ zero_le) (Finset.mem_univ t))
    have havg : avg g = ⊤ := by
      rw [avg, hsum, ENNReal.mul_top]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    rw [havg, ENNReal.top_rpow_of_pos (by norm_num)]
    exact le_top
  · push Not at htop
    have hfin : ∀ t, g t ^ (2⁻¹ : ℝ) ≠ ⊤ := fun t ↦ by
      rw [ne_eq, ENNReal.rpow_eq_top_iff]
      rintro (⟨_, h⟩ | ⟨ht, _⟩)
      · norm_num at h
      · exact htop t ht
    have hcs : (∑ t : T, (g t ^ (2⁻¹ : ℝ)).toReal) ^ 2 ≤
        (Fintype.card T : ℝ) * ∑ t : T, (g t).toReal := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : T ↦ (1 : ℝ))
        (fun t : T ↦ (g t ^ (2⁻¹ : ℝ)).toReal)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
      refine this.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← ENNReal.toReal_pow, sq_root]
    have hcs' : (∑ t : T, g t ^ (2⁻¹ : ℝ)) ^ 2 ≤ (Fintype.card T : ℝ≥0∞) * ∑ t : T, g t := by
      have := ENNReal.ofReal_le_ofReal hcs
      rw [ENNReal.ofReal_pow (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)] at this
      simpa only [ENNReal.ofReal_toReal (hfin _), ENNReal.ofReal_toReal (htop _)] using this
    have hsq : avg (fun t ↦ g t ^ (2⁻¹ : ℝ)) ^ 2 ≤ avg g := by
      rw [avg, mul_pow, avg]
      calc ((Fintype.card T : ℝ≥0∞)⁻¹) ^ 2 * (∑ t : T, g t ^ (2⁻¹ : ℝ)) ^ 2
          ≤ ((Fintype.card T : ℝ≥0∞)⁻¹) ^ 2 * ((Fintype.card T : ℝ≥0∞) * ∑ t : T, g t) :=
            mul_le_mul_right hcs' _
        _ = (((Fintype.card T : ℝ≥0∞)⁻¹ * (Fintype.card T : ℝ≥0∞)) * (Fintype.card T : ℝ≥0∞)⁻¹) *
              ∑ t : T, g t := by ring
        _ = (Fintype.card T : ℝ≥0∞)⁻¹ * ∑ t : T, g t := by
            rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
              (ENNReal.natCast_ne_top _), one_mul]
    rw [← root_sq (avg fun t ↦ g t ^ (2⁻¹ : ℝ))]
    exact ENNReal.rpow_le_rpow hsq (by norm_num)

/-- Minkowski / triangle inequality for `√(avg f)` when `√(f t) ≤ √(g t) + c`. -/
theorem avg_shift {T : Type} [Fintype T] [Nonempty T] (f g : T → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ t, f t ^ (2⁻¹ : ℝ) ≤ g t ^ (2⁻¹ : ℝ) + c) :
    avg f ^ (2⁻¹ : ℝ) ≤ avg g ^ (2⁻¹ : ℝ) + c := by
  have hsq : avg f ≤ (avg g ^ (2⁻¹ : ℝ) + c) ^ 2 := by
    calc avg f
        ≤ avg (fun t ↦ (g t ^ (2⁻¹ : ℝ) + c) ^ 2) := avg_mono fun t ↦ le_sq_of_root_le (h t)
      _ = avg (fun t ↦ g t + 2 * c * g t ^ (2⁻¹ : ℝ) + c ^ 2) := by
          refine avg_congr fun t ↦ ?_
          calc (g t ^ (2⁻¹ : ℝ) + c) ^ 2
              = (g t ^ (2⁻¹ : ℝ)) ^ 2 + 2 * c * g t ^ (2⁻¹ : ℝ) + c ^ 2 := by ring
            _ = g t + 2 * c * g t ^ (2⁻¹ : ℝ) + c ^ 2 := by rw [sq_root]
      _ = avg g + 2 * c * avg (fun t ↦ g t ^ (2⁻¹ : ℝ)) + c ^ 2 := by
          rw [avg_add, avg_add, avg_mul_left, avg_const]
      _ ≤ avg g + 2 * c * avg g ^ (2⁻¹ : ℝ) + c ^ 2 := by
          gcongr; exact avg_root_le g
      _ = (avg g ^ (2⁻¹ : ℝ) + c) ^ 2 := by
          calc avg g + 2 * c * avg g ^ (2⁻¹ : ℝ) + c ^ 2
              = (avg g ^ (2⁻¹ : ℝ)) ^ 2 + 2 * c * avg g ^ (2⁻¹ : ℝ) + c ^ 2 := by rw [sq_root]
            _ = (avg g ^ (2⁻¹ : ℝ) + c) ^ 2 := by ring
  rw [← root_sq (avg g ^ (2⁻¹ : ℝ) + c)]
  exact ENNReal.rpow_le_rpow hsq (by norm_num)

/-- `(a + b + c)^2 ≤ 3 a^2 + 3 b^2 + 3 c^2` in `ℝ≥0∞`. -/
theorem sq_add_three_le (a b c : ℝ≥0∞) :
    (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  have two_mul_le (x y : ℝ≥0∞) : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by
    rcases le_total x y with h | h
    · by_cases hx : x = ⊤
      · subst hx; simp [top_le_iff.mp h]
      by_cases hy : y = ⊤
      · subst hy
        by_cases hx0 : x = 0
        · simp [hx0]
        · simp [hx0]
      have := sq_nonneg (y.toReal - x.toReal)
      have hreal : 2 * (x.toReal * y.toReal) ≤ x.toReal ^ 2 + y.toReal ^ 2 := by nlinarith
      have := ENNReal.ofReal_le_ofReal hreal
      rwa [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx,
        ENNReal.ofReal_toReal hy, ENNReal.ofReal_ofNat] at this
    · by_cases hy : y = ⊤
      · subst hy; simp [top_le_iff.mp h]
      by_cases hx : x = ⊤
      · subst hx
        by_cases hy0 : y = 0
        · simp [hy0]
        · simp [hy0]
      have := sq_nonneg (x.toReal - y.toReal)
      have hreal : 2 * (x.toReal * y.toReal) ≤ x.toReal ^ 2 + y.toReal ^ 2 := by nlinarith
      have := ENNReal.ofReal_le_ofReal hreal
      rwa [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx,
        ENNReal.ofReal_toReal hy, ENNReal.ofReal_ofNat] at this
  calc (a + b + c) ^ 2
      = a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b) + 2 * (a * c) + 2 * (b * c) := by ring
    _ ≤ a ^ 2 + b ^ 2 + c ^ 2 + (a ^ 2 + b ^ 2) + (a ^ 2 + c ^ 2) + (b ^ 2 + c ^ 2) := by
        gcongr
        · exact two_mul_le a b
        · exact two_mul_le a c
        · exact two_mul_le b c
    _ = 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by ring

end leanXMSS.QuantumGame
