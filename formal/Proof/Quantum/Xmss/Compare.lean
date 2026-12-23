module

public import Proof.Quantum.Xmss.Parallel
public import Proof.Quantum.Hybrid.Mismatch
public import Proof.Quantum.Read.Weights
public import Proof.Spec.Counted
public import Proof.Spec.Fixed

@[expose] public section

/-!
# Game comparison, histories, and joint permutation switching

Provides the scheme-independent quantum O2H comparison and permutation-reprogramming engine for
`leanXMSS.QuantumGame`:

1. **Pointwise & averaged comparison (`compare_pointwise`, `compare_games`)**:
   via `Quantum.Xmss.Hybrid.rpow_inv_two_outcomeLawWith_le_graded`.
2. **Parallel support & histories (`support_rpmPAct`, `Histories`, `compare_histories`)**:
   connects single-query permutation change density `δ` to width-`m` parallel rounds and
   classical `Spec.Calls.Runs` traces (`trace`, `trace_preserves`, `trace_length_le_of_runs`).
3. **Joint permutation switching (`force`, `avg_force`, `avg_switch`, `reprogram`)**:
   forces a family of prescribed edges `u k v ↦ v` onto a uniform permutation `π` via a
   transposition chain, exposing independent visible projections `project e v` for any
   coordinate split `e : KeccakState ≃ A × B`.
-/

open IPFunctor Matrix MeasureTheory OracleComp OracleSpec
open scoped ENNReal Kronecker ComplexOrder

namespace leanXMSS.QuantumGame.Compare

open _root_.Quantum _root_.Quantum.Xmss.Hybrid Model Spec QuantumBridge Parallel

/-! ## Elementary square-root & diagonal-mass helpers -/

theorem root_mono {x y : ℝ≥0∞} (h : x ≤ y) : x ^ (2⁻¹ : ℝ) ≤ y ^ (2⁻¹ : ℝ) :=
  ENNReal.rpow_le_rpow h (by norm_num)

theorem root_add {x y z : ℝ≥0∞} (h : x ≤ y + z) :
    x ^ (2⁻¹ : ℝ) ≤ y ^ (2⁻¹ : ℝ) + z ^ (2⁻¹ : ℝ) :=
  (root_mono h).trans (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num))

theorem direct_cost (q δ : ℝ≥0∞) :
    (q * (4 * (q * δ))) ^ (2⁻¹ : ℝ) = 2 * q * δ ^ (2⁻¹ : ℝ) := by
  rw [show q * (4 * (q * δ)) = (2 * q) ^ 2 * δ by ring,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

theorem avg_mul_rpow_le {Θ : Type} [Fintype Θ] (a b : Θ → ℝ≥0∞) :
    avg (fun t ↦ a t ^ (2⁻¹ : ℝ) * b t ^ (2⁻¹ : ℝ)) ≤ avg a ^ (2⁻¹ : ℝ) * avg b ^ (2⁻¹ : ℝ) := by
  by_cases ha : avg a = ⊤
  · rw [ha, ENNReal.top_rpow_of_pos (by norm_num)]
    by_cases hb : avg b = 0
    · have hbz : ∀ t, b t = 0 := fun t ↦ by
        have h0 : ∑ x : Θ, b x = 0 := by
          have := mul_eq_zero.mp hb
          rcases this with hc | hs
          · exfalso
            have : (Fintype.card Θ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
            exact (ENNReal.inv_ne_zero.mpr this) hc
          · exact hs
        exact (Finset.sum_eq_zero_iff.mp h0) t (Finset.mem_univ t)
      have hz : avg (fun t ↦ a t ^ (2⁻¹ : ℝ) * b t ^ (2⁻¹ : ℝ)) = 0 := by
        simp [avg, hbz, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      rw [hz]; exact zero_le
    · rw [ENNReal.top_mul (by
        intro h0
        have := ENNReal.rpow_eq_zero_iff.mp h0
        rcases this with ⟨h, _⟩ | ⟨_, h⟩
        · exact hb h
        · norm_num at h)]
      exact le_top
  by_cases hb : avg b = ⊤
  · rw [hb, ENNReal.top_rpow_of_pos (by norm_num)]
    by_cases ha0 : avg a = 0
    · have haz : ∀ t, a t = 0 := fun t ↦ by
        have h0 : ∑ x : Θ, a x = 0 := by
          have := mul_eq_zero.mp ha0
          rcases this with hc | hs
          · exfalso
            have : (Fintype.card Θ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
            exact (ENNReal.inv_ne_zero.mpr this) hc
          · exact hs
        exact (Finset.sum_eq_zero_iff.mp h0) t (Finset.mem_univ t)
      have hz : avg (fun t ↦ a t ^ (2⁻¹ : ℝ) * b t ^ (2⁻¹ : ℝ)) = 0 := by
        simp [avg, haz, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      rw [hz]; exact zero_le
    · rw [ENNReal.mul_top (by
        intro h0
        have := ENNReal.rpow_eq_zero_iff.mp h0
        rcases this with ⟨h, _⟩ | ⟨_, h⟩
        · exact ha0 h
        · norm_num at h)]
      exact le_top
  have hfin_a : ∀ t, a t ≠ ⊤ := fun t ht ↦ ha (top_unique (by
    rw [avg]
    have hsum : ∑ x : Θ, a x = ⊤ :=
      top_unique (ht.ge.trans (Finset.single_le_sum (f := a) (fun _ _ ↦ zero_le) (Finset.mem_univ t)))
    rw [hsum, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))]))
  have hfin_b : ∀ t, b t ≠ ⊤ := fun t ht ↦ hb (top_unique (by
    rw [avg]
    have hsum : ∑ x : Θ, b x = ⊤ :=
      top_unique (ht.ge.trans (Finset.single_le_sum (f := b) (fun _ _ ↦ zero_le) (Finset.mem_univ t)))
    rw [hsum, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))]))
  have hcs : (∑ t : Θ, (a t).toReal ^ (2⁻¹ : ℝ) * (b t).toReal ^ (2⁻¹ : ℝ)) ^ 2 ≤
      (∑ t : Θ, (a t).toReal) * (∑ t : Θ, (b t).toReal) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun t : Θ ↦ (a t).toReal ^ (2⁻¹ : ℝ)) (fun t : Θ ↦ (b t).toReal ^ (2⁻¹ : ℝ))
    have hsq (x : ℝ) (hx : 0 ≤ x) : (x ^ (2⁻¹ : ℝ)) ^ 2 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Nat.cast_ofNat,
        inv_mul_cancel₀ (by norm_num), Real.rpow_one]
    simpa only [hsq _ ENNReal.toReal_nonneg] using h
  have hsqE : (∑ t : Θ, a t ^ (2⁻¹ : ℝ) * b t ^ (2⁻¹ : ℝ)) ^ 2 ≤
      (∑ t : Θ, a t) * (∑ t : Θ, b t) := by
    have hof := ENNReal.ofReal_le_ofReal hcs
    rw [ENNReal.ofReal_pow (Finset.sum_nonneg fun t _ ↦
          mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
            (Real.rpow_nonneg ENNReal.toReal_nonneg _)),
      ENNReal.ofReal_sum_of_nonneg (fun t _ ↦
          mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
            (Real.rpow_nonneg ENNReal.toReal_nonneg _)),
      ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)] at hof
    have hL : (∑ t : Θ, ENNReal.ofReal ((a t).toReal ^ (2⁻¹ : ℝ) * (b t).toReal ^ (2⁻¹ : ℝ))) =
        ∑ t : Θ, a t ^ (2⁻¹ : ℝ) * b t ^ (2⁻¹ : ℝ) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
        ENNReal.ofReal_toReal (hfin_a t), ENNReal.ofReal_toReal (hfin_b t)]
    have hRa : (∑ t : Θ, ENNReal.ofReal (a t).toReal) = ∑ t : Θ, a t :=
      Finset.sum_congr rfl fun t _ ↦ ENNReal.ofReal_toReal (hfin_a t)
    have hRb : (∑ t : Θ, ENNReal.ofReal (b t).toReal) = ∑ t : Θ, b t :=
      Finset.sum_congr rfl fun t _ ↦ ENNReal.ofReal_toReal (hfin_b t)
    rwa [hL, hRa, hRb] at hof
  have havgSq : avg (fun t ↦ a t ^ (2⁻¹ : ℝ) * b t ^ (2⁻¹ : ℝ)) ^ 2 ≤ avg a * avg b := by
    simp only [avg]
    calc ((Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ t : Θ, a t ^ (2⁻¹ : ℝ) * b t ^ (2⁻¹ : ℝ)) ^ 2
        = ((Fintype.card Θ : ℝ≥0∞)⁻¹) ^ 2 * (∑ t : Θ, a t ^ (2⁻¹ : ℝ) * b t ^ (2⁻¹ : ℝ)) ^ 2 :=
          mul_pow _ _ _
      _ ≤ ((Fintype.card Θ : ℝ≥0∞)⁻¹) ^ 2 * ((∑ t : Θ, a t) * (∑ t : Θ, b t)) :=
          mul_le_mul_right hsqE _
      _ = ((Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ t : Θ, a t) *
            ((Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ t : Θ, b t) := by ring
  have hr := root_mono havgSq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, Nat.cast_ofNat, mul_inv_cancel₀ (by norm_num), ENNReal.rpow_one] at hr
  exact hr

theorem avg_two {Θ : Type} [Fintype Θ] (f a b : Θ → ℝ≥0∞)
    (h : ∀ t, f t ^ (2⁻¹ : ℝ) ≤ a t ^ (2⁻¹ : ℝ) + b t ^ (2⁻¹ : ℝ)) :
    avg f ^ (2⁻¹ : ℝ) ≤ avg a ^ (2⁻¹ : ℝ) + avg b ^ (2⁻¹ : ℝ) := by
  have hsq (x y : ℝ≥0∞) : (x ^ (2⁻¹ : ℝ) + y ^ (2⁻¹ : ℝ)) ^ 2 =
      x + 2 * (x ^ (2⁻¹ : ℝ) * y ^ (2⁻¹ : ℝ)) + y := by
    calc (x ^ (2⁻¹ : ℝ) + y ^ (2⁻¹ : ℝ)) ^ 2
        = (x ^ (2⁻¹ : ℝ)) ^ 2 + 2 * (x ^ (2⁻¹ : ℝ) * y ^ (2⁻¹ : ℝ)) + (y ^ (2⁻¹ : ℝ)) ^ 2 := by
          ring
      _ = x + 2 * (x ^ (2⁻¹ : ℝ) * y ^ (2⁻¹ : ℝ)) + y := by
          rw [sq_root, sq_root]
  have hle : avg f ≤ (avg a ^ (2⁻¹ : ℝ) + avg b ^ (2⁻¹ : ℝ)) ^ 2 := by
    calc avg f
        ≤ avg (fun t ↦ (a t ^ (2⁻¹ : ℝ) + b t ^ (2⁻¹ : ℝ)) ^ 2) :=
          avg_mono fun t ↦ le_sq_of_root_le (h t)
      _ = avg (fun t ↦ a t + 2 * (a t ^ (2⁻¹ : ℝ) * b t ^ (2⁻¹ : ℝ)) + b t) :=
          avg_congr fun t ↦ hsq (a t) (b t)
      _ = avg a + 2 * avg (fun t ↦ a t ^ (2⁻¹ : ℝ) * b t ^ (2⁻¹ : ℝ)) + avg b := by
          rw [avg_add, avg_add, avg_mul_left]
      _ ≤ avg a + 2 * (avg a ^ (2⁻¹ : ℝ) * avg b ^ (2⁻¹ : ℝ)) + avg b := by
          gcongr; exact avg_mul_rpow_le a b
      _ = (avg a ^ (2⁻¹ : ℝ) + avg b ^ (2⁻¹ : ℝ)) ^ 2 := (hsq (avg a) (avg b)).symm
  have hr := root_mono hle
  rwa [root_sq] at hr

theorem avg_three {Θ : Type} [Fintype Θ] (f a b c : Θ → ℝ≥0∞)
    (h : ∀ t, f t ^ (2⁻¹ : ℝ) ≤ a t ^ (2⁻¹ : ℝ) + b t ^ (2⁻¹ : ℝ) + c t ^ (2⁻¹ : ℝ)) :
    avg f ^ (2⁻¹ : ℝ) ≤ avg a ^ (2⁻¹ : ℝ) + avg b ^ (2⁻¹ : ℝ) + avg c ^ (2⁻¹ : ℝ) := by
  let g (t : Θ) : ℝ≥0∞ := (a t ^ (2⁻¹ : ℝ) + b t ^ (2⁻¹ : ℝ)) ^ 2
  have hg1 : avg f ^ (2⁻¹ : ℝ) ≤ avg g ^ (2⁻¹ : ℝ) + avg c ^ (2⁻¹ : ℝ) :=
    avg_two f g c fun t ↦ by
      have : g t ^ (2⁻¹ : ℝ) = a t ^ (2⁻¹ : ℝ) + b t ^ (2⁻¹ : ℝ) := root_sq _
      rw [this]
      exact h t
  have hg2 : avg g ^ (2⁻¹ : ℝ) ≤ avg a ^ (2⁻¹ : ℝ) + avg b ^ (2⁻¹ : ℝ) :=
    avg_two g a b fun t ↦ (root_sq _).le
  exact hg1.trans (add_le_add hg2 le_rfl)

theorem diagMass_setOf_const {A : Type} [Fintype A] (P : Prop)
    {σ : Matrix A A ℂ} (hσ : σ.PosSemidef) :
    diagMass {_x : A | P} σ = flag P * ENNReal.ofReal σ.trace.re := by
  by_cases hP : P
  · rw [flag_true hP, one_mul]
    unfold diagMass
    have hset : ({_x : A | P} : Set A) = Set.univ := Set.eq_univ_iff_forall.2 fun _ ↦ hP
    rw [hset]
    simp only [Set.indicator_univ, Matrix.trace, Matrix.diag_apply]
    rw [Complex.re_sum, ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      (Complex.nonneg_iff.mp (hσ.diag_nonneg (i := x))).1]
  · rw [flag_false hP, zero_mul]
    unfold diagMass
    have hset : ({_x : A | P} : Set A) = ∅ := Set.eq_empty_iff_forall_notMem.2 fun _ ↦ hP
    rw [hset]
    simp

theorem sum_diagMass_le {A Θ : Type} [Fintype A] [Fintype Θ]
    (S : Θ → Set A) (c : ℝ≥0∞)
    (hS : ∀ a : A, ∑ t : Θ, (S t).indicator (fun _ ↦ (1 : ℝ≥0∞)) a ≤ c)
    {σ : Matrix A A ℂ} (hσ : σ.PosSemidef) :
    ∑ t : Θ, diagMass (S t) σ ≤ c * ENNReal.ofReal σ.trace.re := by
  unfold diagMass
  rw [Finset.sum_comm]
  calc ∑ a : A, ∑ t : Θ, (S t).indicator (fun x ↦ ENNReal.ofReal (σ x x).re) a
      = ∑ a : A, (∑ t : Θ, (S t).indicator (fun _ ↦ (1 : ℝ≥0∞)) a) *
          ENNReal.ofReal (σ a a).re := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases ha : a ∈ S t <;> simp [ha]
    _ ≤ ∑ a : A, c * ENNReal.ofReal (σ a a).re :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_left (hS a) _
    _ = c * ∑ a : A, ENNReal.ofReal (σ a a).re := (Finset.mul_sum ..).symm
    _ = c * ENNReal.ofReal σ.trace.re := by
        simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum,
          ENNReal.ofReal_sum_of_nonneg fun a _ ↦
            (Complex.nonneg_iff.mp (hσ.diag_nonneg (i := a))).1]

theorem avg_flag_list {Θ α : Type} [Fintype Θ] [Nonempty Θ] (L : List α) (P : α → Θ → Prop)
    {δ : ℝ≥0∞} (hP : ∀ x ∈ L, avg (fun θ ↦ flag (P x θ)) ≤ δ) :
    avg (fun θ ↦ flag (∃ x ∈ L, P x θ)) ≤ L.length * δ := by
  induction L with
  | nil =>
      simp [avg, flag_false]
  | cons a l ih =>
      have hsub : ∀ θ, flag (∃ x ∈ a :: l, P x θ) ≤
          flag (P a θ) + flag (∃ x ∈ l, P x θ) := fun θ ↦ by
        by_cases ha : P a θ
        · rw [flag_true ha]
          exact (flag_le_one _).trans le_self_add
        · by_cases hl : ∃ x ∈ l, P x θ
          · rw [flag_true hl]
            exact (flag_le_one _).trans le_add_self
          · have hno : ¬∃ x ∈ a :: l, P x θ := by
              rintro ⟨x, hx, hpx⟩
              rcases List.mem_cons.1 hx with rfl | hx
              · exact ha hpx
              · exact hl ⟨x, hx, hpx⟩
            rw [flag_false hno]
            exact zero_le
      calc avg (fun θ ↦ flag (∃ x ∈ a :: l, P x θ))
          ≤ avg (fun θ ↦ flag (P a θ) + flag (∃ x ∈ l, P x θ)) := avg_mono hsub
        _ = avg (fun θ ↦ flag (P a θ)) + avg (fun θ ↦ flag (∃ x ∈ l, P x θ)) := avg_add _ _
        _ ≤ δ + l.length * δ := add_le_add (hP a List.mem_cons_self)
            (ih fun x hx ↦ hP x (List.mem_cons_of_mem a hx))
        _ = (a :: l).length * δ := by
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-! ## Pointwise & averaged game comparison -/

section GameCompare

variable {J : Type} {T : J → QReg} {n : ℕ}

def cls : Port n J → Bool
  | .direct _ => false
  | .sign .. => true

abbrev Weight (n : ℕ) (T : J → QReg) := ∀ i : Port n J,
  Matrix ((spec T n).In i × U) ((spec T n).In i × U) ℂ → ℝ≥0∞

noncomputable def changed (A B : Action T) : Weight n T
  | .direct b => diagMass {p | A b p.1 ≠ B b p.1}
  | .sign .. => fun _ ↦ 0

noncomputable def differing (h g : Honest n) : Weight n T
  | .direct _ => fun _ ↦ 0
  | .sign u r => fun σ ↦ flag (h.sign u r ≠ g.sign u r) * ENNReal.ofReal σ.trace.re

noncomputable def tagged (A : Action T) (h : Honest n) : QuantumRuntime (spec T n) :=
  runtimeOf (unitaryOracle A) h.sign

noncomputable def total (A : Action T) (h : Honest n) (a : Adversary T n)
    (w : Weight n T) : ℝ≥0∞ :=
  (tagged A h).totalWeight .instruments w (logged (a h.pk))
    ((SubState.basis (A := U) ()).matrix ⊗ₖ (tagged A h).init.matrix)

noncomputable def event (A : Action T) (h : Honest n) (a : Adversary T n)
    (g : Honest n) : ℝ≥0∞ :=
  lawOf (unitaryOracle A) h a {o | Wins g o}

theorem charge_direct_eq :
    (charge (I := J) (R := T) (n := n) directPort :
        (A : QReg) → QuantumComp.Cmd .instruments (spec T n) A → ℕ) =
      _root_.Quantum.Sponge.portCharge fun i ↦ if cls i then 0 else 1 := by
  funext A c
  cases c with
  | prim o => rfl
  | query i E e => cases i <;> rfl

theorem isChargeBound_logSigns {X Y : QReg → Type} (leaf : ∀ u, X u → Log n → Y u)
    (c : Charge (spec T n)) :
    ∀ {A : QReg} (x : IFreeM (Cmds (spec T n)) X A) (log : Log n) {k : ℕ},
      IFreeM.IsChargeBound x c k → IFreeM.IsChargeBound (logSigns leaf x log) c k
  | _, .pure _, _, _, _ => trivial
  | _, .liftBind _a next, log, _, hx =>
      ⟨hx.1, fun b ↦ isChargeBound_logSigns leaf c (next b) (logAfter _ b log) (hx.2 b)⟩

noncomputable def kraus (A : Action T) (sg : Fin n → Req → Resp) :
    ∀ i : Port n J, (spec T n).Result i →
      Matrix ((spec T n).Out i × U) ((spec T n).In i × U) ℂ
  | .direct b, _ => basisMatrix (A b) ⊗ₖ (1 : Matrix U U ℂ)
  | .sign u r, ans => by
      classical
      exact if ans = sg u r then 1 else 0

theorem branch_eq_conj (A : Action T) (sg : Fin n → Req → Resp) (i : Port n J)
    (r : (spec T n).Result i) :
    ((runtimeOf (unitaryOracle A) sg).step i).branch r = MatrixMap.conj (kraus A sg i r) := by
  classical
  cases i with
  | direct b =>
      change ((SubInstrument.relabel (A b)).frame Unit).branch r = _
      rw [DSubInstrument.branch_frame_apply, SubInstrument.branch_relabel, MatrixMap.amplify_conj]
      rfl
  | sign u m =>
      change ((SubInstrument.pure (sg u m) : SubInstrument Unit Unit Resp).frame U).branch r = _
      rw [DSubInstrument.branch_frame_apply]
      by_cases hr : r = sg u m
      · subst hr
        rw [SubInstrument.branch_pure_self, MatrixMap.amplify_id]
        simp only [kraus, ↓reduceIte, MatrixMap.conj_one]
      · rw [SubInstrument.branch_pure_of_ne hr, MatrixMap.amplify_zero]
        simp only [kraus, hr, ↓reduceIte, MatrixMap.conj_zero]

def diffSet (h g : Honest n) : Port n J → Set Unit
  | .direct _ => ∅
  | .sign u r => {_x | h.sign u r ≠ g.sign u r}

theorem sum_kraus_direct (A : Action T) (b : J) :
    ∑ _r : Unit, (basisMatrix (A b) ⊗ₖ (1 : Matrix U U ℂ))ᴴ *
      (basisMatrix (A b) ⊗ₖ (1 : Matrix U U ℂ)) = 1 := by
  rw [Fintype.sum_unique, conjTranspose_kronecker, ← mul_kronecker_mul,
    conjTranspose_basisMatrix_mul_self (A b).injective, conjTranspose_one, Matrix.mul_one,
    one_kronecker_one]

theorem krausWeight_direct_le (A B : Action T) (sg sg' : Fin n → Req → Resp) (b : J)
    {σ : Matrix ((spec T n).In (Port.direct b) × U) ((spec T n).In (Port.direct b) × U) ℂ}
    (hσ : σ.PosSemidef) :
    QuantumRuntime.krausWeight (spec := spec T n) (D := U)
      (fun i r ↦ kraus A sg i r - kraus B sg' i r) (Port.direct b) σ ≤
        4 * changed A B (Port.direct b) σ :=
  tsum_ofReal_trace_conj_sub_le (ι := Unit) (fun _ ↦ basisMatrix (A b) ⊗ₖ (1 : Matrix U U ℂ))
    (fun _ ↦ basisMatrix (B b) ⊗ₖ (1 : Matrix U U ℂ)) (sum_kraus_direct A b)
    (sum_kraus_direct B b) {p | A b p.1 ≠ B b p.1}
    (fun _ ↦ sub_eq_sub_mul_setProj _ _ _ fun p j hj ↦ by
      obtain ⟨x, d⟩ := j
      have hx : A b x = B b x := by
        by_contra hne
        exact hj hne
      simp only [kroneckerMap_apply, basisMatrix_apply, hx]) hσ

theorem compare_pointwise (A B : Action T) (h g : Honest n) {a : Adversary T n} {q : ℕ}
    (ha : ∀ pk, IFreeM.IsChargeBound (a pk) (charge directPort) q) (hpk : h.pk = g.pk) :
    winOf (unitaryOracle B) g a ^ (2⁻¹ : ℝ) ≤ event A h a g ^ (2⁻¹ : ℝ) +
      ((q : ℝ≥0∞) * (4 * total A h a (changed A B))) ^ (2⁻¹ : ℝ) +
      total A h a (differing h g) ^ (2⁻¹ : ℝ) := by
  classical
  let : MeasurableSpace (Output n) := ⊤
  have hx : IFreeM.IsChargeBound (logged (a h.pk))
      (_root_.Quantum.Sponge.portCharge fun i ↦ if cls i then 0 else 1) q := by
    rw [← charge_direct_eq]
    exact isChargeBound_logSigns _ _ _ [] (ha h.pk)
  have hρ : ((SubState.basis (A := U) ()).matrix ⊗ₖ (tagged A h).init.matrix).PosSemidef :=
    ((SubState.basis (A := U) ()).prod (tagged A h).init).posSemidef
  have key0 := rpow_inv_two_outcomeLawWith_le_graded (L := LocalSig.instruments) .instruments
    (SubState.basis (A := U) ()) (branch_eq_conj A h.sign) (branch_eq_conj B g.sign)
    (cls := cls) (κ := fun _ ↦ ()) (F := fun _ _ _ ↦ ()) (S := diffSet h g)
    (fun _ _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ _ ↦ rfl)
    (fun i hi r o d' j d hd ↦ by
      cases i with
      | direct b => simp [cls] at hi
      | sign u m =>
          have hm : h.sign u m = g.sign u m := by
            by_contra hne
            exact hd hne
          simp only [kraus, hm])
    () (fun _ _ _ ↦ ⟨rfl, rfl⟩) (logged (a h.pk)) (SubState.basis ())
    (QuantumComp₂.leafEquiv U (Output n)).symm (s := {o | Wins g o})
    MeasurableSpace.measurableSet_top
  have hwin : winOf (unitaryOracle B) g a = (tagged B g).evalDistMap .instruments
      (logged (a h.pk)) (SubState.basis ()) (QuantumComp₂.leafEquiv U (Output n)).symm
      {o | Wins g o} := by
    change (tagged B g).evalDist₂ .instruments (logged (a g.pk)) (SubState.basis ())
      {o | Wins g o} = _
    rw [← hpk, QuantumRuntime.evalDist₂_eq_evalDistMap]
  have hev : event A h a g = (tagged A h).evalDistMap .instruments (logged (a h.pk))
      (SubState.basis ()) (QuantumComp₂.leafEquiv U (Output n)).symm {o | Wins g o} := by
    change (tagged A h).evalDist₂ .instruments (logged (a h.pk)) (SubState.basis ())
      {o | Wins g o} = _
    rw [QuantumRuntime.evalDist₂_eq_evalDistMap]
  rw [hwin, hev]
  refine key0.trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · let wt : ∀ i, Matrix ((spec T n).In i × (tagged A h).D)
        ((spec T n).In i × (tagged A h).D) ℂ → ℝ≥0∞ :=
      fun i σ ↦ if cls i then ⊤ else changed A B i σ
    have hkw : ∀ i (σ : Matrix ((spec T n).In i × (tagged A h).D)
        ((spec T n).In i × (tagged A h).D) ℂ), σ.PosSemidef →
        QuantumRuntime.krausWeight (fun i r ↦ kraus A h.sign i r - kraus B g.sign i r) i σ ≤
          4 * wt i σ := by
      intro i σ hσ
      cases i with
      | direct b => exact krausWeight_direct_le A B h.sign g.sign b hσ
      | sign u m =>
          exact le_top.trans (le_of_eq (ENNReal.mul_top (by norm_num : (4 : ℝ≥0∞) ≠ 0)).symm)
    have hw : (fun i σ ↦ if cls i then 0 else wt i σ :
        ∀ i, Matrix ((spec T n).In i × (tagged A h).D)
          ((spec T n).In i × (tagged A h).D) ℂ → ℝ≥0∞) = changed A B := by
      funext i σ
      cases i <;> rfl
    calc _ ≤ ∑' k, (4 * kindWeight (tagged A h) .instruments cls wt (logged (a h.pk))
          ((SubState.basis (A := U) ()).matrix ⊗ₖ (tagged A h).init.matrix) k) ^
            (2⁻¹ : ℝ) :=
          tsum_le_tsum fun k ↦ ENNReal.rpow_le_rpow
            ((kindWeight_mono _ _ _ hkw _ hρ k).trans_eq (kindWeight_const_mul _ _ _ 4 _ _ k))
            (by norm_num)
      _ ≤ _ := tsum_rpow_kindWeight_le (tagged A h) .instruments cls (logged (a h.pk)) hx _ 4
      _ = _ := congrArg (fun w ↦ ((q : ℝ≥0∞) * (4 * (tagged A h).totalWeight .instruments w
          (logged (a h.pk))
          ((SubState.basis (A := U) ()).matrix ⊗ₖ (tagged A h).init.matrix))) ^ (2⁻¹ : ℝ)) hw
  · refine ENNReal.rpow_le_rpow (totalWeight_le_totalWeight (tagged A h) .instruments
      (fun i σ hσ ↦ ?_) (logged (a h.pk)) hρ) (by norm_num)
    cases i with
    | direct b =>
        change (0 : ℝ≥0∞) ≤ 0
        exact le_rfl
    | sign u m =>
        change diagMass {_x | h.sign u m ≠ g.sign u m} σ ≤
          flag (h.sign u m ≠ g.sign u m) * ENNReal.ofReal σ.trace.re
        exact (diagMass_setOf_const _ hσ).le

private theorem charge_eq (cl : Port n J → Bool) :
    charge (I := J) (R := T) (n := n) (fun i ↦ if cl i then 0 else 1) =
      _root_.Quantum.Sponge.portCharge (L := .instruments) (spec := spec T n)
        fun i ↦ if cl i then 0 else 1 := by
  funext A c
  cases c <;> rfl

private theorem totalWeight_le (Rt : QuantumRuntime (spec T n)) {α : Type}
    (x : QComp (spec T n) U U α) (cl : Port n J → Bool) {k : ℕ}
    (hk : IFreeM.IsChargeBound x (charge fun i ↦ if cl i then 0 else 1) k)
    (w : ∀ i, Matrix ((spec T n).In i × Rt.D) ((spec T n).In i × Rt.D) ℂ → ℝ≥0∞)
    (c : ℝ≥0∞)
    (hw : ∀ i σ, σ.PosSemidef → w i σ ≤ c * if cl i then 0 else ENNReal.ofReal σ.trace.re) :
    Rt.totalWeight .instruments w x ((SubState.basis (A := U) ()).matrix ⊗ₖ Rt.init.matrix) ≤
      c * k := by
  have hρ : ((SubState.basis (A := U) ()).matrix ⊗ₖ Rt.init.matrix).PosSemidef :=
    (SubState.basis _).posSemidef.kronecker Rt.init.posSemidef
  have htr : ENNReal.ofReal ((SubState.basis (A := U) ()).matrix ⊗ₖ
      Rt.init.matrix).trace.re ≤ 1 := by
    rw [Matrix.trace_kronecker, SubState.trace_basis, one_mul]
    exact ENNReal.ofReal_le_one.2 Rt.init.trace_re_le_one
  rw [charge_eq] at hk
  calc Rt.totalWeight .instruments w x ((SubState.basis (A := U) ()).matrix ⊗ₖ Rt.init.matrix)
      ≤ Rt.totalWeight .instruments
          (fun i σ ↦ c * if cl i then 0 else ENNReal.ofReal σ.trace.re) x
          ((SubState.basis (A := U) ()).matrix ⊗ₖ Rt.init.matrix) :=
        totalWeight_le_totalWeight _ _ hw _ hρ
    _ = c * Rt.totalWeight .instruments
          (fun i σ ↦ if cl i then 0 else ENNReal.ofReal σ.trace.re) x
          ((SubState.basis (A := U) ()).matrix ⊗ₖ Rt.init.matrix) :=
        _root_.Quantum.Sponge.totalWeight_const_mul_weight _ _ c _ _ _
    _ ≤ c * (k * 1) := by
        gcongr
        exact (totalWeight_trace_le_of_isChargeBound _ _ cl _ hk hρ).trans
          (mul_le_mul_right htr _)
    _ = c * k := by rw [mul_one]

private theorem total_le (A : Action T) (h : Honest n) (a : Adversary T n)
    (cl : Port n J → Bool) {k : ℕ}
    (hk : IFreeM.IsChargeBound (a h.pk) (charge fun i ↦ if cl i then 0 else 1) k)
    (w : Weight n T) (c : ℝ≥0∞)
    (hw : ∀ i σ, σ.PosSemidef → w i σ ≤ c * if cl i then 0 else ENNReal.ofReal σ.trace.re) :
    total A h a w ≤ c * k :=
  totalWeight_le (tagged A h) (logged (a h.pk)) cl (isChargeBound_logSigns _ _ _ [] hk) w c hw

private theorem avg_total (A : Action T) (h : Honest n) (a : Adversary T n) {Θ : Type}
    [Fintype Θ] (w : Θ → Weight n T) :
    avg (fun t ↦ total A h a (w t)) =
      (Fintype.card Θ : ℝ≥0∞)⁻¹ * total A h a (fun i σ ↦ ∑ t, w t i σ) := by
  rw [avg]
  congr 1
  exact (totalWeight_fintype_sum (tagged A h) .instruments w (logged (a h.pk)) _).symm

private theorem sum_le_of_avg_le {Θ : Type} [Fintype Θ] [Nonempty Θ] {f : Θ → ℝ≥0∞}
    {δ : ℝ≥0∞} (hf : avg f ≤ δ) : ∑ t, f t ≤ Fintype.card Θ * δ := by
  calc ∑ t, f t = Fintype.card Θ * avg f := by
        rw [avg, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ ≤ _ := by gcongr

private theorem avg_le_of_total_le (A : Action T) (h : Honest n) (a : Adversary T n)
    {Θ : Type} [Fintype Θ] [Nonempty Θ] (w : Θ → Weight n T) {k : ℕ} {δ : ℝ≥0∞}
    (hw : total A h a (fun i σ ↦ ∑ t, w t i σ) ≤ (Fintype.card Θ * δ) * k) :
    avg (fun t ↦ total A h a (w t)) ≤ (k : ℝ≥0∞) * δ := by
  rw [avg_total]
  calc (Fintype.card Θ : ℝ≥0∞)⁻¹ * total A h a (fun i σ ↦ ∑ t, w t i σ)
      ≤ (Fintype.card Θ : ℝ≥0∞)⁻¹ * ((Fintype.card Θ * δ) * k) := by gcongr
    _ = k * δ := by
        rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul,
          mul_comm]

theorem avg_changed {Θ : Type} [Fintype Θ] [Nonempty Θ] (A : Action T) (B : Θ → Action T)
    (h : Honest n) {a : Adversary T n} {q : ℕ}
    (ha : ∀ pk, IFreeM.IsChargeBound (a pk) (charge directPort) q)
    {δ : ℝ≥0∞} (hb : ∀ i x, avg (fun t ↦ flag (A i x ≠ B t i x)) ≤ δ) :
    avg (fun t ↦ total A h a (changed A (B t))) ≤ (q : ℝ≥0∞) * δ := by
  refine avg_le_of_total_le A h a _ (total_le A h a cls ?_ _ _ fun i σ hσ ↦ ?_)
  · have hc : (fun i : Port n J ↦ if cls i then 0 else 1) = directPort :=
      funext fun i ↦ by cases i <;> rfl
    rw [hc]
    exact ha _
  · cases i with
    | sign u r => exact (Finset.sum_eq_zero fun _ _ ↦ rfl).trans_le zero_le
    | direct b =>
        refine sum_diagMass_le _ _ (fun p ↦ ?_) hσ
        refine le_of_eq_of_le (Finset.sum_congr rfl fun t _ ↦ ?_) (sum_le_of_avg_le (hb b p.1))
        by_cases hp : A b p.1 = B t b p.1
        · rw [flag_false (not_not.2 hp)]
          exact Set.indicator_of_notMem (not_not.2 hp) _
        · rw [flag_true hp]
          exact Set.indicator_of_mem hp _

theorem avg_differing {Θ : Type} [Fintype Θ] [Nonempty Θ] (A : Action T) (h : Honest n)
    (g : Θ → Honest n) {a : Adversary T n} {s : ℕ}
    (ha : ∀ pk, IFreeM.IsChargeBound (a pk) (charge signPort) s)
    {δ : ℝ≥0∞} (hb : ∀ u r, avg (fun t ↦ flag (h.sign u r ≠ (g t).sign u r)) ≤ δ) :
    avg (fun t ↦ total A h a (differing h (g t))) ≤ (s : ℝ≥0∞) * δ := by
  refine avg_le_of_total_le A h a _ (total_le A h a (fun i ↦ !cls i) ?_ _ _ fun i σ _ ↦ ?_)
  · have hc : (fun i : Port n J ↦ if !cls i then 0 else 1) = signPort :=
      funext fun i ↦ by cases i <;> rfl
    rw [hc]
    exact ha _
  · cases i with
    | direct b => exact (Finset.sum_eq_zero fun _ _ ↦ rfl).trans_le zero_le
    | sign u r =>
        change ∑ t, flag (h.sign u r ≠ (g t).sign u r) * ENNReal.ofReal σ.trace.re ≤
          _ * ENNReal.ofReal σ.trace.re
        rw [← Finset.sum_mul]
        gcongr
        exact sum_le_of_avg_le (hb u r)

private theorem lawOf_le (O : QuantumRuntime (directSpec T)) (h : Honest n)
    (a : Adversary T n) : lawOf O h a Set.univ ≤ 1 := by
  let : MeasurableSpace (Output n) := ⊤
  unfold lawOf QuantumRuntime.evalDist₂
  exact DSubInstrument.outcomeMeasure_apply_univ_le_one _ _

theorem avg_event {Θ : Type} [Fintype Θ] [Nonempty Θ] (A : Action T) (h : Honest n)
    (g : Θ → Honest n) (a : Adversary T n) {δ : ℝ≥0∞}
    (hv : ∀ f : Forgery n,
      avg (fun t ↦ flag (h.verify f.1 f.2.1 f.2.2 ≠ (g t).verify f.1 f.2.1 f.2.2)) ≤ δ) :
    avg (fun t ↦ event A h a (g t)) ≤ winOf (unitaryOracle A) h a + δ := by
  let : MeasurableSpace (Output n) := ⊤
  let μ : Measure (Output n) := lawOf (unitaryOracle A) h a
  let bad (t : Θ) :=
    {o : Output n | h.verify o.1.1 o.1.2.1 o.1.2.2 ≠ (g t).verify o.1.1 o.1.2.1 o.1.2.2}
  have hb : avg (fun t ↦ μ (bad t)) ≤ δ := by
    have hb' (t : Θ) : μ (bad t) =
        ∫⁻ o, flag (h.verify o.1.1 o.1.2.1 o.1.2.2 ≠ (g t).verify o.1.1 o.1.2.1 o.1.2.2) ∂μ := by
      rw [← lintegral_indicator_one (show MeasurableSet (bad t) from trivial)]
      apply lintegral_congr
      intro o
      by_cases e : h.verify o.1.1 o.1.2.1 o.1.2.2 = (g t).verify o.1.1 o.1.2.1 o.1.2.2
      · simp [bad, e, flag_false]
      · simp [bad, e, flag_true]
    simp only [hb', avg]
    have hm (f : Output n → ℝ≥0∞) : Measurable f := fun _ _ ↦ trivial
    rw [← lintegral_finsetSum _ (f := fun t (o : Output n) ↦
          flag (h.verify o.1.1 o.1.2.1 o.1.2.2 ≠ (g t).verify o.1.1 o.1.2.1 o.1.2.2))
          (fun _ _ ↦ hm _),
      ← lintegral_const_mul _ (hm _)]
    refine le_trans (lintegral_mono (μ := μ) (g := fun _ ↦ δ) fun o ↦ hv o.1) ?_
    rw [lintegral_const]
    exact mul_le_of_le_one_right zero_le (lawOf_le (unitaryOracle A) h a)
  refine le_trans ?_ (add_le_add le_rfl hb)
  rw [← avg_const (T := Θ) (winOf (unitaryOracle A) h a), ← avg_add]
  refine avg_mono fun t ↦ le_trans (measure_mono ?_) (measure_union_le {o | Wins h o} (bad t))
  intro o ho
  by_cases e : h.verify o.1.1 o.1.2.1 o.1.2.2 = (g t).verify o.1.1 o.1.2.1 o.1.2.2
  · exact Or.inl ⟨e.trans ho.1, ho.2⟩
  · exact Or.inr e

theorem compare_fixed_pk {Θ : Type} [Fintype Θ] [Nonempty Θ] (A : Action T) (B : Θ → Action T)
    (h : Honest n) (g : Θ → Honest n) {a : Adversary T n} {q s : ℕ}
    (ha : Bounded a q s) {δ η ν : ℝ≥0∞}
    (hb : ∀ i x, avg (fun t ↦ flag (A i x ≠ B t i x)) ≤ δ)
    (hp : ∀ t, h.pk = (g t).pk)
    (hs : ∀ u r, avg (fun t ↦ flag (h.sign u r ≠ (g t).sign u r)) ≤ η)
    (hv : ∀ f : Forgery n,
      avg (fun t ↦ flag (h.verify f.1 f.2.1 f.2.2 ≠ (g t).verify f.1 f.2.1 f.2.2)) ≤ ν) :
    avg (fun t ↦ winOf (unitaryOracle (B t)) (g t) a) ^ (2⁻¹ : ℝ) ≤
      winOf (unitaryOracle A) h a ^ (2⁻¹ : ℝ) + ν ^ (2⁻¹ : ℝ) + 2 * q * δ ^ (2⁻¹ : ℝ) +
        (s * η) ^ (2⁻¹ : ℝ) := by
  refine (avg_three _ _ _ _ fun t ↦
    compare_pointwise A (B t) h (g t) (fun pk ↦ (ha pk).1) (hp t)).trans ?_
  rw [avg_mul_left, avg_mul_left, ← direct_cost]
  refine add_le_add (add_le_add (root_add (avg_event A h g a hv)) (root_mono ?_))
    (root_mono (avg_differing A h g (fun pk ↦ (ha pk).2) hs))
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (avg_changed A B h (fun pk ↦ (ha pk).1) hb) zero_le) zero_le

theorem winOf_le_of_agree (A : Action T) (h g : Honest n) (a : Adversary T n)
    {bad : Prop} (e : ¬bad → h = g) :
    winOf (unitaryOracle A) h a ≤ winOf (unitaryOracle A) g a + flag bad := by
  by_cases b : bad
  · rw [flag_true b]; exact (winOf_le_one _ h a).trans le_add_self
  · rw [flag_false b, add_zero, e b]

theorem compare_games {Θ : Type} [Fintype Θ] [Nonempty Θ] (A : Action T) (B : Θ → Action T)
    (h : Honest n) (g : Θ → Honest n) {a : Adversary T n} {q s : ℕ}
    (ha : Bounded a q s) {δ η ν κ : ℝ≥0∞}
    (hb : ∀ i x, avg (fun t ↦ flag (A i x ≠ B t i x)) ≤ δ)
    (bad : Θ → Prop) (hk : avg (fun t ↦ flag (bad t)) ≤ κ)
    (hp : ∀ t, ¬bad t → h.pk = (g t).pk)
    (hs : ∀ u r, avg (fun t ↦ flag (¬bad t ∧ h.sign u r ≠ (g t).sign u r)) ≤ η)
    (hv : ∀ f : Forgery n,
      avg (fun t ↦ flag (¬bad t ∧ h.verify f.1 f.2.1 f.2.2 ≠ (g t).verify f.1 f.2.1 f.2.2)) ≤ ν) :
    avg (fun t ↦ winOf (unitaryOracle (B t)) (g t) a) ^ (2⁻¹ : ℝ) ≤
      winOf (unitaryOracle A) h a ^ (2⁻¹ : ℝ) + ν ^ (2⁻¹ : ℝ) + 2 * q * δ ^ (2⁻¹ : ℝ) +
        (s * η) ^ (2⁻¹ : ℝ) + κ ^ (2⁻¹ : ℝ) := by
  classical
  let G (t : Θ) := if bad t then h else g t
  have he : avg (fun t ↦ winOf (unitaryOracle (B t)) (g t) a) ≤
      avg (fun t ↦ winOf (unitaryOracle (B t)) (G t) a) + κ := by
    refine le_trans ?_ (add_le_add le_rfl hk)
    rw [← avg_add]
    exact avg_mono fun t ↦ winOf_le_of_agree _ _ _ _ fun ht ↦ by simp [G, ht]
  refine (root_add he).trans (add_le_add (compare_fixed_pk A B h G ha hb ?_ ?_ ?_) le_rfl)
  · intro t
    by_cases e : bad t
    · simp [G, e]
    · simpa only [G, ite_eq_right e] using hp t e
  · intro u r
    refine le_trans (avg_mono fun t ↦ flag_mono ?_) (hs u r)
    by_cases e : bad t <;> simp [G, e]
  · intro f
    refine le_trans (avg_mono fun t ↦ flag_mono ?_) (hv f)
    by_cases e : bad t <;> simp [G, e]

end GameCompare

/-! ## Parallel support, permutation histories, and `Spec.Calls.Runs` traces -/

section Histories

abbrev BasisQuery := Bool × KeccakState

def basisAnswer (σ : Equiv.Perm KeccakState) (t : BasisQuery) : KeccakState :=
  if t.1 then σ.symm t.2 else σ t.2

def Preserves (π τ : Equiv.Perm KeccakState) (L : List BasisQuery) : Prop :=
  ∀ t ∈ L, basisAnswer π t = basisAnswer τ t

theorem support_rpmPAct {Θ : Type} [Fintype Θ] [Nonempty Θ] (m : ℕ)
    (π : Equiv.Perm KeccakState) (τ : Θ → Equiv.Perm KeccakState) {δ : ℝ≥0∞}
    (hc : ∀ t, avg (fun θ ↦ flag (basisAnswer π t ≠ basisAnswer (τ θ) t)) ≤ δ)
    (b : Fin m → Bool) (x : (Rpm m b).carrier) :
    avg (fun θ ↦ flag (rpmPAct m π b x ≠ rpmPAct m (τ θ) b x)) ≤ m * δ := by
  have hslot (j : Fin m) :
      avg (fun θ ↦ flag (rpmAction π (b j) (x j) ≠ rpmAction (τ θ) (b j) (x j))) ≤ δ := by
    let t : BasisQuery := (b j, keccakStateEquiv.symm (x j).1)
    refine (avg_mono fun θ ↦ flag_mono ?_).trans (hc t)
    intro hne heq
    apply hne
    have hview : (if b j then (spongeView π).symm (x j).1 else spongeView π (x j).1) =
        (if b j then (spongeView (τ θ)).symm (x j).1 else spongeView (τ θ) (x j).1) := by
      cases hbj : b j
      · simp only [Bool.false_eq_true, ↓reduceIte, spongeView, Equiv.permCongr_apply]
        simp only [t, hbj, basisAnswer, Bool.false_eq_true, ↓reduceIte] at heq
        exact congrArg keccakStateEquiv heq
      · simp only [↓reduceIte, spongeView]
        simp only [t, hbj, basisAnswer, ↓reduceIte] at heq
        have h1 (σ : Equiv.Perm KeccakState) :
            (keccakStateEquiv.permCongr σ).symm (x j).1 =
              keccakStateEquiv (σ.symm (keccakStateEquiv.symm (x j).1)) := by
          apply (keccakStateEquiv.permCongr σ).symm_apply_eq.mpr
          simp [Equiv.permCongr_apply]
        rw [h1 π, h1 (τ θ)]
        exact congrArg keccakStateEquiv heq
    cases hbj : b j <;> simp_all [rpmAction, rpmAct, oracleEquiv]
  have hpoint (θ : Θ) : flag (rpmPAct m π b x ≠ rpmPAct m (τ θ) b x) ≤
      ∑ j : Fin m, flag (rpmAction π (b j) (x j) ≠ rpmAction (τ θ) (b j) (x j)) := by
    by_cases he : rpmPAct m π b x = rpmPAct m (τ θ) b x
    · rw [flag_false (not_not.2 he)]; exact zero_le
    · rw [flag_true he]
      obtain ⟨j, hj⟩ : ∃ j, rpmAction π (b j) (x j) ≠ rpmAction (τ θ) (b j) (x j) := by
        by_contra h
        push Not at h
        exact he (funext h)
      exact (flag_true hj).symm.trans_le
        (Finset.single_le_sum (f := fun j ↦ flag (rpmAction π (b j) (x j) ≠ rpmAction (τ θ) (b j) (x j)))
          (fun _ _ ↦ zero_le) (Finset.mem_univ j))
  calc avg (fun θ ↦ flag (rpmPAct m π b x ≠ rpmPAct m (τ θ) b x))
      ≤ avg (fun θ ↦ ∑ j : Fin m,
          flag (rpmAction π (b j) (x j) ≠ rpmAction (τ θ) (b j) (x j))) := avg_mono hpoint
    _ = ∑ j : Fin m,
          avg (fun θ ↦ flag (rpmAction π (b j) (x j) ≠ rpmAction (τ θ) (b j) (x j))) := by
        simp only [avg, Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ _j : Fin m, δ := Finset.sum_le_sum fun j _ ↦ hslot j
    _ = m * δ := by simp

/-- Cost of one joint permutation switch in square-root winning mass. -/
noncomputable def switchCost (m q s cKey cSign cVer : ℕ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  ((cVer : ℝ≥0∞) * δ) ^ (2⁻¹ : ℝ) + 2 * q * ((m : ℝ≥0∞) * δ) ^ (2⁻¹ : ℝ) +
    ((s : ℝ≥0∞) * ((cSign : ℝ≥0∞) * δ)) ^ (2⁻¹ : ℝ) + ((cKey : ℝ≥0∞) * δ) ^ (2⁻¹ : ℝ)

/-- Reference histories of an `n`-user honest interface at permutation `π`. -/
structure Histories (n cKey cSign cVer : ℕ) (π : Equiv.Perm KeccakState)
    (g : Equiv.Perm KeccakState → Honest n) where
  key : List BasisQuery
  sign : Fin n → Req → List BasisQuery
  verify : Forgery n → List BasisQuery
  key_length : key.length ≤ cKey
  sign_length : ∀ u r, (sign u r).length ≤ cSign
  verify_length : ∀ f, (verify f).length ≤ cVer
  pk : ∀ τ, Preserves π τ key → (g π).pk = (g τ).pk
  signed : ∀ u r τ, Preserves π τ key → Preserves π τ (sign u r) →
    (g π).sign u r = (g τ).sign u r
  checked : ∀ f τ, Preserves π τ key → Preserves π τ (verify f) →
    (g π).verify f.1 f.2.1 f.2.2 = (g τ).verify f.1 f.2.1 f.2.2

theorem prob_history {Θ : Type} [Fintype Θ] [Nonempty Θ]
    (π : Equiv.Perm KeccakState) (τ : Θ → Equiv.Perm KeccakState) {δ : ℝ≥0∞}
    (hc : ∀ t, avg (fun θ ↦ flag (basisAnswer π t ≠ basisAnswer (τ θ) t)) ≤ δ)
    {L : List BasisQuery} {k : ℕ} (hL : L.length ≤ k) {P : Θ → Prop}
    (hp : ∀ θ, Preserves π (τ θ) L → ¬P θ) :
    avg (fun θ ↦ flag (P θ)) ≤ k * δ := by
  refine le_trans ?_
    ((avg_flag_list L (fun t θ ↦ basisAnswer π t ≠ basisAnswer (τ θ) t) fun t _ ↦ hc t).trans
      (mul_le_mul_left (Nat.cast_le.mpr hL) _))
  refine avg_mono fun θ ↦ flag_mono fun h ↦ ?_
  by_contra hno
  push Not at hno
  exact hp θ hno h

theorem compare_histories {Θ : Type} [Fintype Θ] [Nonempty Θ]
    {n m q s cKey cSign cVer : ℕ}
    (π : Equiv.Perm KeccakState) (τ : Θ → Equiv.Perm KeccakState)
    (g : Equiv.Perm KeccakState → Honest n) (c : Histories n cKey cSign cVer π g)
    {a : Adversary (Rpm m) n} (ha : Bounded a q s) {δ : ℝ≥0∞}
    (hc : ∀ t, avg (fun θ ↦ flag (basisAnswer π t ≠ basisAnswer (τ θ) t)) ≤ δ) :
    avg (fun θ ↦ winOf (unitaryOracle (rpmPAct m (τ θ))) (g (τ θ)) a) ^ (2⁻¹ : ℝ) ≤
      winOf (unitaryOracle (rpmPAct m π)) (g π) a ^ (2⁻¹ : ℝ) +
        switchCost m q s cKey cSign cVer δ := by
  classical
  let bad (θ : Θ) := ¬Preserves π (τ θ) c.key
  have hk : avg (fun θ ↦ flag (bad θ)) ≤ cKey * δ :=
    prob_history π τ hc c.key_length (P := bad) (fun _ h hn ↦ hn h)
  have hs (u : Fin n) (r : Req) :
      avg (fun θ ↦ flag (¬bad θ ∧ (g π).sign u r ≠ (g (τ θ)).sign u r)) ≤ cSign * δ :=
    prob_history π τ hc (c.sign_length u r)
      (fun θ h hn ↦ hn.2 (c.signed u r (τ θ) (not_not.mp hn.1) h))
  have hv (f : Forgery n) :
      avg (fun θ ↦ flag (¬bad θ ∧
        (g π).verify f.1 f.2.1 f.2.2 ≠ (g (τ θ)).verify f.1 f.2.1 f.2.2)) ≤ cVer * δ :=
    prob_history π τ hc (c.verify_length f)
      (fun θ h hn ↦ hn.2 (c.checked f (τ θ) (not_not.mp hn.1) h))
  simpa only [switchCost, add_assoc, Function.comp_apply] using
    compare_games (rpmPAct m π) (fun θ ↦ rpmPAct m (τ θ)) (g π) (fun θ ↦ g (τ θ))
      ha (support_rpmPAct m π τ hc) bad hk (fun θ h ↦ c.pk (τ θ) (not_not.mp h)) hs hv

/-- Collect the exact sequence of permutation queries made by `Spec.runFixed σ c`. -/
def trace (σ : Equiv.Perm KeccakState) {α : Type} : Perm α → List BasisQuery :=
  OracleComp.construct (fun _ ↦ []) fun t _ next ↦ match t with
    | .inl n => next (0 : Fin (n + 1))
    | .inr (.forward x) => (false, x) :: next (σ x)
    | .inr (.inverse y) => (true, y) :: next (σ.symm y)

theorem trace_preserves (σ τ : Equiv.Perm KeccakState) {α : Type} (c : Perm α)
    (h : Preserves σ τ (trace σ c)) :
    Spec.runFixed σ c = Spec.runFixed τ c := by
  induction c using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
      cases t with
      | inl n => exact ih (0 : Fin (n + 1)) h
      | inr q =>
          cases q with
          | forward x =>
              have hx : σ x = τ x := h (false, x) List.mem_cons_self
              have hrest : Preserves σ τ (trace σ (k (σ x))) :=
                fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
              change Spec.runFixed σ (k (σ x)) = Spec.runFixed τ (k (τ x))
              rw [← hx]
              exact ih (σ x) hrest
          | inverse y =>
              have hy : σ.symm y = τ.symm y := h (true, y) List.mem_cons_self
              have hrest : Preserves σ τ (trace σ (k (σ.symm y))) :=
                fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
              change Spec.runFixed σ (k (σ.symm y)) = Spec.runFixed τ (k (τ.symm y))
              rw [← hy]
              exact ih (σ.symm y) hrest

theorem runFixed_withQueryCost_eq_trace_length (σ : Equiv.Perm KeccakState) {α : Type}
    (c : Perm α) :
    (Spec.runFixed σ (withQueryCost permutationCallCost c)).2 = (trace σ c).length := by
  induction c using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
      rw [Spec.Calls.withQueryCost_query_bind, Spec.runFixed_bind]
      cases t with
      | inl n =>
          have hq : Spec.runFixed σ (liftM (OracleSpec.query (spec := RandomPermutationOracles)
              (.inl n))) = (0 : Fin (n + 1)) := rfl
          rw [hq, Spec.runFixed_bind, Spec.runFixed_pure]
          change 0 + (Spec.runFixed σ (withQueryCost permutationCallCost (k (0 : Fin (n + 1))))).2 =
            (trace σ (k (0 : Fin (n + 1)))).length
          rw [zero_add]
          exact ih (0 : Fin (n + 1))
      | inr q =>
          cases q with
          | forward x =>
              have hq : Spec.runFixed σ (liftM (OracleSpec.query (spec := RandomPermutationOracles)
                  (.inr (.forward x)))) = σ x := rfl
              rw [hq, Spec.runFixed_bind, Spec.runFixed_pure]
              change 1 + (Spec.runFixed σ (withQueryCost permutationCallCost (k (σ x)))).2 =
                ((false, x) :: trace σ (k (σ x))).length
              rw [List.length_cons, ih (σ x), Nat.add_comm]
          | inverse y =>
              have hq : Spec.runFixed σ (liftM (OracleSpec.query (spec := RandomPermutationOracles)
                  (.inr (.inverse y)))) = σ.symm y := rfl
              rw [hq, Spec.runFixed_bind, Spec.runFixed_pure]
              change 1 + (Spec.runFixed σ (withQueryCost permutationCallCost (k (σ.symm y)))).2 =
                ((true, y) :: trace σ (k (σ.symm y))).length
              rw [List.length_cons, ih (σ.symm y), Nat.add_comm]

theorem mem_support_runFixed (σ : Equiv.Perm KeccakState) {α : Type} (c : Perm α) :
    Spec.runFixed σ c ∈ support c := by
  induction c using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
      cases t with
      | inl n =>
          change Spec.runFixed σ (k (0 : Fin (n + 1))) ∈
            support (liftM (OracleSpec.query (spec := RandomPermutationOracles) (.inl n)) >>= k)
          exact (mem_support_bind_iff _ _ _).2 ⟨(0 : Fin (n + 1)), by simp, ih (0 : Fin (n + 1))⟩
      | inr q =>
          cases q with
          | forward x =>
              change Spec.runFixed σ (k (σ x)) ∈
                support (liftM (OracleSpec.query (spec := RandomPermutationOracles)
                  (.inr (.forward x))) >>= k)
              exact (mem_support_bind_iff _ _ _).2 ⟨σ x, by simp, ih (σ x)⟩
          | inverse y =>
              change Spec.runFixed σ (k (σ.symm y)) ∈
                support (liftM (OracleSpec.query (spec := RandomPermutationOracles)
                  (.inr (.inverse y))) >>= k)
              exact (mem_support_bind_iff _ _ _).2 ⟨σ.symm y, by simp, ih (σ.symm y)⟩

theorem trace_length_of_runs (σ : Equiv.Perm KeccakState) {α : Type} {c : Perm α}
    {P : α → ℕ → Prop} (hr : Spec.Calls.Runs c P) :
    P (Spec.runFixed σ c) (trace σ c).length := by
  have hmem := mem_support_runFixed σ (withQueryCost permutationCallCost c)
  have hfst : (Spec.runFixed σ (withQueryCost permutationCallCost c)).1 = Spec.runFixed σ c := by
    have := congrArg (Spec.runFixed σ) (Spec.Calls.fst_map_withQueryCost permutationCallCost c)
    simpa [Spec.runFixed_map] using this
  have hsnd := runFixed_withQueryCost_eq_trace_length σ c
  have hres := hr _ hmem
  rwa [hfst, hsnd] at hres

end Histories

/-! ## Permutation forcing and joint multi-user switching -/

section Switch

variable {J S : Type}

def Good (u v : J → S) : Prop := Function.Injective u ∧ Function.Injective v

def Fits (u v : J → S) (π : Equiv.Perm S) : Prop := ∀ j, π (u j) = v j

def UniqueFit (u : (J → S) → J → S) : Prop :=
  ∀ v w π, Fits (u v) v π → Fits (u w) w π → v = w

section Chain
variable [DecidableEq S]

def swapChain (a b : J → S) : List J → Equiv.Perm S
  | [] => 1
  | j :: l => Equiv.swap (swapChain a b l (a j)) (b j) * swapChain a b l

theorem swapChain_moved (a b : J → S) (l : List J) {x : S} (hx : swapChain a b l x ≠ x) :
    (∃ j, a j = x) ∨ ∃ j, b j = x := by
  induction l with
  | nil => exact absurd rfl hx
  | cons j l ih =>
      by_cases h : swapChain a b l x = x
      · simp only [swapChain, Equiv.Perm.mul_apply] at hx
        rw [h] at hx
        rcases eq_or_ne x (swapChain a b l (a j)) with hc | hc
        · exact Or.inl ⟨j, (swapChain a b l).injective (hc.symm.trans h.symm)⟩
        · rcases eq_or_ne x (b j) with hb | hb
          · exact Or.inr ⟨j, hb.symm⟩
          · exact absurd (Equiv.swap_apply_of_ne_of_ne hc hb) hx
      · exact ih h

theorem swapChain_fits {a b : J → S} (ha : Function.Injective a) (hb : Function.Injective b)
    (l : List J) : ∀ j ∈ l, swapChain a b l (a j) = b j := by
  induction l with
  | nil => intro j hj; cases hj
  | cons i l ih =>
      intro j hj
      simp only [swapChain, Equiv.Perm.mul_apply]
      rcases List.mem_cons.1 hj with rfl | hj
      · exact Equiv.swap_apply_left _ _
      · have hl := ih j hj
        by_cases hij : i = j
        · subst hij
          rw [hl]
          exact Equiv.swap_apply_left _ _
        · rw [hl]
          refine Equiv.swap_apply_of_ne_of_ne (fun e ↦ hij ?_) (fun e ↦ hij (hb e).symm)
          exact ha ((swapChain a b l).injective (e.symm.trans hl.symm))

theorem swapChain_self (a : J → S) (l : List J) : swapChain a a l = 1 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
      rw [swapChain, ih, Equiv.Perm.one_apply, Equiv.swap_self, mul_one]
      rfl

private theorem moved_of_symm (σ π : Equiv.Perm S) {y : S}
    (hy : π.symm y ≠ (σ * π).symm y) : σ y ≠ y := by
  intro e
  apply hy
  rw [eq_comm, Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
  exact e.symm

end Chain

variable [Fintype J] [Fintype S] [DecidableEq J] [DecidableEq S] [Nonempty S]

noncomputable def force (u v : J → S) (π : Equiv.Perm S) : Equiv.Perm S := by
  classical
  exact if Good u v then swapChain (π ∘ u) v Finset.univ.toList * π else π

theorem force_good {u v : J → S} (h : Good u v) (π : Equiv.Perm S) :
    force u v π = swapChain (π ∘ u) v Finset.univ.toList * π := by
  unfold force; simp only [h, ↓reduceIte]

theorem force_bad {u v : J → S} (h : ¬Good u v) (π : Equiv.Perm S) : force u v π = π := by
  unfold force; simp only [h, ↓reduceIte]

theorem force_fits {u v : J → S} (h : Good u v) (π : Equiv.Perm S) : Fits u v (force u v π) := by
  intro j
  rw [force_good h, Equiv.Perm.mul_apply]
  exact swapChain_fits (π.injective.comp h.1) h.2 _ j (Finset.mem_toList.2 (Finset.mem_univ j))

theorem force_forward (u v : J → S) (π : Equiv.Perm S) (x : S) (hx : π x ≠ force u v π x) :
    (∃ j, u j = x) ∨ ∃ j, v j = π x := by
  by_cases h : Good u v
  · rw [force_good h, Equiv.Perm.mul_apply] at hx
    rcases swapChain_moved _ _ _ (Ne.symm hx) with ⟨j, hj⟩ | hj
    · exact Or.inl ⟨j, π.injective hj⟩
    · exact Or.inr hj
  · rw [force_bad h] at hx; exact absurd rfl hx

theorem force_inverse (u v : J → S) (π : Equiv.Perm S) (y : S)
    (hy : π.symm y ≠ (force u v π).symm y) : (∃ j, u j = π.symm y) ∨ ∃ j, v j = y := by
  by_cases h : Good u v
  · rw [force_good h] at hy
    rcases swapChain_moved _ _ _ (moved_of_symm _ _ hy) with ⟨j, hj⟩ | hj
    · exact Or.inl ⟨j, (Equiv.eq_symm_apply π).2 hj⟩
    · exact Or.inr hj
  · rw [force_bad h] at hy; exact absurd rfl hy

private theorem force_mul {u v : J → S} (π ρ : Equiv.Perm S) (hρ : ∀ j, ρ (u j) = u j) :
    force u v (π * ρ) = force u v π * ρ := by
  by_cases h : Good u v
  · have e : ⇑(π * ρ) ∘ u = ⇑π ∘ u := funext fun j ↦ by
      rw [Function.comp_apply, Function.comp_apply, Equiv.Perm.mul_apply, hρ j]
    rw [force_good h, force_good h, e, mul_assoc]
  · rw [force_bad h, force_bad h]

private noncomputable def stab (u : J → S) : Finset (Equiv.Perm S) := by
  classical exact Finset.univ.filter fun ρ ↦ ∀ j, ρ (u j) = u j

private noncomputable def fitting (u v : J → S) : Finset (Equiv.Perm S) := by
  classical exact Finset.univ.filter fun π ↦ ∀ j, π (u j) = v j

private theorem mem_stab {u : J → S} {ρ : Equiv.Perm S} : ρ ∈ stab u ↔ ∀ j, ρ (u j) = u j := by
  unfold stab; rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ ρ)

private theorem mem_fitting {u v : J → S} {π : Equiv.Perm S} : π ∈ fitting u v ↔ Fits u v π := by
  unfold fitting; rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ π)

private theorem sum_stab_shift {u v : J → S} {τ : Equiv.Perm S} (hτ : Fits u v τ)
    (g : Equiv.Perm S → ℝ≥0∞) : ∑ ρ ∈ stab u, g (τ * ρ) = ∑ σ ∈ fitting u v, g σ := by
  refine Finset.sum_nbij' (fun ρ ↦ τ * ρ) (fun σ ↦ τ⁻¹ * σ) ?_ ?_ ?_ ?_ ?_
  · intro ρ hρ
    rw [mem_stab] at hρ; rw [mem_fitting]
    intro j; rw [Equiv.Perm.mul_apply, hρ j]; exact hτ j
  · intro σ hσ
    rw [mem_fitting] at hσ; rw [mem_stab]
    intro j; rw [Equiv.Perm.mul_apply, hσ j, ← hτ j]; exact τ.symm_apply_apply (u j)
  · intro ρ _; exact inv_mul_cancel_left τ ρ
  · intro σ _; exact mul_inv_cancel_left τ σ
  · intro _ _; rfl

private theorem sum_flag_mul {T : Type} [Fintype T] (P : T → Prop) (s : Finset T)
    (hs : ∀ t, t ∈ s ↔ P t) (g : T → ℝ≥0∞) : ∑ t, flag (P t) * g t = ∑ t ∈ s, g t := by
  calc ∑ t, flag (P t) * g t = ∑ t ∈ s, flag (P t) * g t :=
        (Finset.sum_subset (Finset.subset_univ s) fun t _ ht ↦ by
          rw [flag_false fun hp ↦ ht ((hs t).2 hp), zero_mul]).symm
    _ = ∑ t ∈ s, g t := Finset.sum_congr rfl fun t ht ↦ by rw [flag_true ((hs t).1 ht), one_mul]

theorem avg_force {u v : J → S} (h : Good u v) (f : Equiv.Perm S → ℝ≥0∞) :
    avg (fun π ↦ flag (Fits u v π) * f π) =
      avg (fun π ↦ flag (Fits u v π)) * avg (fun π ↦ f (force u v π)) := by
  have hcard : ((stab u).card : ℝ≥0∞) = ((fitting u v).card : ℝ≥0∞) := by
    have h1 : ∀ s : Finset (Equiv.Perm S), ∑ _x ∈ s, (1 : ℝ≥0∞) = (s.card : ℝ≥0∞) := fun s ↦ by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← h1, ← h1]
    exact sum_stab_shift (force_fits h 1) fun _ ↦ 1
  have hcm : ((fitting u v).card : ℝ≥0∞) * ∑ π, f (force u v π) =
      (Fintype.card (Equiv.Perm S) : ℝ≥0∞) * ∑ σ ∈ fitting u v, f σ := by
    calc ((fitting u v).card : ℝ≥0∞) * ∑ π, f (force u v π)
        = ∑ _ρ ∈ stab u, ∑ π, f (force u v π) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ = ∑ ρ ∈ stab u, ∑ π, f (force u v (π * ρ)) :=
          Finset.sum_congr rfl fun ρ _ ↦ (Equiv.sum_comp (Equiv.mulRight ρ) _).symm
      _ = ∑ ρ ∈ stab u, ∑ π, f (force u v π * ρ) :=
          Finset.sum_congr rfl fun ρ hρ ↦ Finset.sum_congr rfl fun π _ ↦ by
            rw [force_mul π ρ (mem_stab.1 hρ)]
      _ = ∑ π, ∑ ρ ∈ stab u, f (force u v π * ρ) := Finset.sum_comm
      _ = ∑ _π : Equiv.Perm S, ∑ σ ∈ fitting u v, f σ :=
          Finset.sum_congr rfl fun π _ ↦ sum_stab_shift (force_fits h π) f
      _ = (Fintype.card (Equiv.Perm S) : ℝ≥0∞) * ∑ σ ∈ fitting u v, f σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hflag : ∑ π, flag (Fits u v π) = ((fitting u v).card : ℝ≥0∞) := by
    have h1 := sum_flag_mul (fun π ↦ Fits u v π) (fitting u v) (fun _ ↦ mem_fitting) (fun _ ↦ 1)
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  have h0 : (Fintype.card (Equiv.Perm S) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have ht : (Fintype.card (Equiv.Perm S) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [avg]
  rw [sum_flag_mul _ _ (fun _ ↦ mem_fitting) f, hflag, mul_mul_mul_comm,
    hcm, mul_assoc, ← mul_assoc _ _ (∑ σ ∈ fitting u v, f σ),
    ENNReal.inv_mul_cancel h0 ht, one_mul]

private theorem exists_perm_of_injective {a b : J → S} (ha : Function.Injective a)
    (hb : Function.Injective b) : ∃ σ : Equiv.Perm S, ∀ j, σ (a j) = b j := by
  classical
  let e : {x // x ∈ Set.range a} ≃ {x // x ∈ Set.range b} :=
    (Equiv.ofInjective a ha).symm.trans (Equiv.ofInjective b hb)
  refine ⟨e.extendSubtype, fun j ↦ ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (a j) ⟨j, rfl⟩]
  simp [e]

private theorem avg_fits_le (a b c : J → S) (ha : Function.Injective a)
    (hb : Function.Injective b) :
    avg (fun π : Equiv.Perm S ↦ flag (Fits a c π)) ≤
      avg (fun π : Equiv.Perm S ↦ flag (Fits a b π)) := by
  by_cases hc : Function.Injective c
  · obtain ⟨σ, hσ⟩ := exists_perm_of_injective hc hb
    rw [← avg_equiv (Equiv.mulLeft σ) (fun π ↦ flag (Fits a b π))]
    refine le_of_eq (avg_congr fun π ↦ congrArg flag (propext ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩))
    · simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply, h j, hσ]
    · apply σ.injective
      simp only [Equiv.coe_mulLeft] at h
      rw [← Equiv.Perm.mul_apply, h j, hσ]
  · refine le_trans (le_of_eq ?_) zero_le
    rw [avg_congr (g := fun _ ↦ 0) fun π ↦ flag_false fun h ↦ hc fun x y hxy ↦
      ha (π.injective (by rw [h x, h y]; exact hxy))]
    simp [avg]

private theorem inv_card_le_avg_fits (a b : J → S) (ha : Function.Injective a)
    (hb : Function.Injective b) :
    (Fintype.card (J → S) : ℝ≥0∞)⁻¹ ≤ avg (fun π : Equiv.Perm S ↦ flag (Fits a b π)) := by
  have one : ∀ π : Equiv.Perm S, ∑ c : J → S, flag (Fits a c π) = 1 := fun π ↦ by
    rw [Finset.sum_eq_single (fun j ↦ π (a j))
      (fun c _ hc ↦ flag_false fun h : Fits a c π ↦ hc (funext h).symm)
      (fun hn ↦ absurd (Finset.mem_univ _) hn)]
    exact flag_true fun _ ↦ rfl
  have h1 : 1 ≤ (Fintype.card (J → S) : ℝ≥0∞) *
      avg (fun π : Equiv.Perm S ↦ flag (Fits a b π)) := by
    calc (1 : ℝ≥0∞) = avg (fun π : Equiv.Perm S ↦ ∑ c : J → S, flag (Fits a c π)) := by
          rw [avg_congr one, avg_const]
      _ = ∑ c : J → S, avg (fun π : Equiv.Perm S ↦ flag (Fits a c π)) := by
          simp only [avg, Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ _c : J → S, avg (fun π : Equiv.Perm S ↦ flag (Fits a b π)) :=
          Finset.sum_le_sum fun c _ ↦ avg_fits_le a b c ha hb
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h0 : (Fintype.card (J → S) : ℝ≥0∞) ≠ 0 := by simp
  calc (Fintype.card (J → S) : ℝ≥0∞)⁻¹ = (Fintype.card (J → S) : ℝ≥0∞)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (Fintype.card (J → S) : ℝ≥0∞)⁻¹ * ((Fintype.card (J → S) : ℝ≥0∞) *
        avg (fun π : Equiv.Perm S ↦ flag (Fits a b π))) := mul_le_mul_right h1 _
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _), one_mul]

/-- Switching lemma: replaces a uniform permutation `π` by `force (u v) v π` for uniform `v`. -/
theorem avg_switch (u : (J → S) → J → S) (hu : UniqueFit u)
    (F : Equiv.Perm S → ℝ≥0∞) (G : (J → S) → Equiv.Perm S → ℝ≥0∞)
    (hF : ∀ π, F π ≤ 1) (hG : ∀ v π, G v π ≤ 1)
    (hFG : ∀ v π, Good (u v) v → Fits (u v) v π → F π = G v π) :
    avg F ≤ (avg fun v : J → S ↦ avg fun π ↦ G v (force (u v) v π)) +
      avg (fun v : J → S ↦ flag (¬Good (u v) v)) := by
  let c : ℝ≥0∞ := (Fintype.card (J → S) : ℝ≥0∞)⁻¹
  let X : ℝ≥0∞ := avg fun v : J → S ↦
    flag (Good (u v) v) * avg fun π ↦ 1 - G v (force (u v) v π)
  have hXg : X ≤ avg fun π ↦ 1 - F π := by
    calc X = ∑ v : J → S, c * (flag (Good (u v) v) *
          avg fun π ↦ 1 - G v (force (u v) v π)) := by
          simp only [X, c, avg, Finset.mul_sum]
      _ ≤ ∑ v : J → S, avg (fun π ↦ flag (Fits (u v) v π) * (1 - F π)) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          by_cases hv : Good (u v) v
          · rw [flag_true hv, one_mul]
            calc c * avg (fun π ↦ 1 - G v (force (u v) v π))
                ≤ avg (fun π : Equiv.Perm S ↦ flag (Fits (u v) v π)) *
                    avg (fun π ↦ 1 - G v (force (u v) v π)) :=
                  mul_le_mul_left (inv_card_le_avg_fits _ _ hv.1 hv.2) _
              _ = avg (fun π ↦ flag (Fits (u v) v π) * (1 - G v π)) :=
                  (avg_force hv (fun π ↦ 1 - G v π)).symm
              _ = _ := avg_congr fun π ↦ by
                  by_cases hp : Fits (u v) v π
                  · rw [hFG v π hv hp]
                  · rw [flag_false hp, zero_mul, zero_mul]
          · rw [flag_false hv, zero_mul, mul_zero]; exact zero_le
      _ = avg (fun π ↦ (∑ v : J → S, flag (Fits (u v) v π)) * (1 - F π)) := by
          simp only [avg, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
      _ ≤ avg fun π ↦ 1 * (1 - F π) := by
          refine avg_mono fun π ↦ mul_le_mul_left ?_ _
          by_cases hex : ∃ v, Fits (u v) v π
          · obtain ⟨v₀, hv₀⟩ := hex
            rw [Finset.sum_eq_single v₀
              (fun v _ hne ↦ flag_false fun h ↦ hne (hu v v₀ π h hv₀))
              (fun hn ↦ absurd (Finset.mem_univ _) hn)]
            exact (flag_true hv₀).le
          · push Not at hex
            rw [Finset.sum_eq_zero fun v _ ↦ flag_false (hex v)]
            exact zero_le
      _ = avg fun π ↦ 1 - F π := avg_congr fun _ ↦ one_mul _
  have h1 : ∀ v : J → S,
      (avg fun π ↦ G v (force (u v) v π)) + flag (¬Good (u v) v) +
        flag (Good (u v) v) * (avg fun π ↦ 1 - G v (force (u v) v π)) ≥ 1 := fun v ↦ by
    by_cases hv : Good (u v) v
    · rw [flag_false (not_not.2 hv), add_zero, flag_true hv, one_mul, ← avg_add]
      have hsum : avg (fun π ↦ G v (force (u v) v π) + (1 - G v (force (u v) v π))) = 1 := by
        rw [avg_congr fun π ↦ add_tsub_cancel_of_le (hG v _), avg_const]
      exact hsum.ge
    · rw [flag_true hv, flag_false hv, zero_mul, add_zero]
      exact le_add_self
  have havg1 : 1 ≤ (avg fun v ↦ avg fun π ↦ G v (force (u v) v π)) +
      avg (fun v ↦ flag (¬Good (u v) v)) + X := by
    calc (1 : ℝ≥0∞) = avg (fun _ : J → S ↦ (1 : ℝ≥0∞)) := (avg_const 1).symm
      _ ≤ avg (fun v ↦ (avg fun π ↦ G v (force (u v) v π)) + flag (¬Good (u v) v) +
            flag (Good (u v) v) * avg fun π ↦ 1 - G v (force (u v) v π)) := avg_mono h1
      _ = _ := by rw [avg_add, avg_add]
  have hFsum : avg F + avg (fun π ↦ 1 - F π) = 1 := by
    rw [← avg_add, avg_congr fun π ↦ add_tsub_cancel_of_le (hF π), avg_const]
  have hfin : avg (fun π ↦ 1 - F π) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by
      calc avg (fun π ↦ 1 - F π) ≤ avg (fun _ : Equiv.Perm S ↦ (1 : ℝ≥0∞)) :=
            avg_mono fun _ ↦ tsub_le_self
        _ = 1 := avg_const 1)
  have hXfin : X ≠ ⊤ := ne_top_of_le_ne_top hfin hXg
  have hadd : avg F + avg (fun π ↦ 1 - F π) ≤
      ((avg fun v ↦ avg fun π ↦ G v (force (u v) v π)) +
        avg (fun v ↦ flag (¬Good (u v) v))) + avg (fun π ↦ 1 - F π) := by
    rw [hFsum]
    exact havg1.trans (add_le_add le_rfl hXg)
  exact (ENNReal.add_le_add_iff_right hfin).mp hadd

end Switch

/-! ## Joint multi-user reprogramming theorem -/

section Reprogram

variable {K J A B : Type} [Fintype K] [Nonempty K] [Fintype J] [DecidableEq J]
  [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

def project (e : KeccakState ≃ A × B) (v : J → KeccakState) : J → A := fun j ↦ (e (v j)).1

def reassemble (e : KeccakState ≃ A × B) (r : J → A) (z : J → B) : J → KeccakState :=
  fun j ↦ e.symm (r j, z j)

theorem avg_expose_keys (e : KeccakState ≃ A × B)
    (f : K → (J → KeccakState) → Equiv.Perm KeccakState → ℝ≥0∞) :
    (avg fun s ↦ avg fun v ↦ avg (f s v)) =
      avg fun r : J → A ↦ avg fun π ↦ avg fun θ : K × (J → B) ↦
        f θ.1 (reassemble e r θ.2) π := by
  let split : (J → KeccakState) ≃ (J → A) × (J → B) :=
    { toFun := fun v ↦ (fun j ↦ (e (v j)).1, fun j ↦ (e (v j)).2)
      invFun := fun p ↦ reassemble e p.1 p.2
      left_inv := fun v ↦ funext fun j ↦ by simp [reassemble]
      right_inv := fun ⟨r, z⟩ ↦ Prod.ext (funext fun j ↦ by simp [reassemble])
        (funext fun j ↦ by simp [reassemble]) }
  have h1 : (avg fun s ↦ avg fun v ↦ avg (f s v)) =
      avg fun s ↦ avg fun r : J → A ↦ avg fun z : J → B ↦ avg (f s (reassemble e r z)) := by
    refine avg_congr fun s ↦ ?_
    rw [← avg_equiv split.symm, avg_prod]
    exact avg_congr fun r ↦ avg_congr fun z ↦ rfl
  rw [h1, avg_comm]
  refine avg_congr fun r ↦ ?_
  calc avg (fun s ↦ avg fun z ↦ avg (f s (reassemble e r z)))
      = avg fun s ↦ avg fun π ↦ avg fun z ↦ f s (reassemble e r z) π :=
        avg_congr fun s ↦ avg_comm _
    _ = avg fun π ↦ avg fun s ↦ avg fun z ↦ f s (reassemble e r z) π := avg_comm _
    _ = avg fun π ↦ avg fun θ : K × (J → B) ↦ f θ.1 (reassemble e r θ.2) π :=
        avg_congr fun π ↦ (avg_prod (fun θ : K × (J → B) ↦ f θ.1 (reassemble e r θ.2) π)).symm

noncomputable def swapAt (e : KeccakState ≃ A × B)
    (u : K → (J → KeccakState) → J → KeccakState) (r : J → A)
    (π : Equiv.Perm KeccakState) (θ : K × (J → B)) : Equiv.Perm KeccakState :=
  force (u θ.1 (reassemble e r θ.2)) (reassemble e r θ.2) π

/-- **Joint multi-user permutation switch.** Replaces a uniform permutation `π` coupled with
key vector `k : K` by an independent uniform permutation `π` and exposed outputs `r : J → A`. -/
theorem reprogram {n m q s cKey cSign cVer : ℕ}
    (e : KeccakState ≃ A × B)
    (u : K → (J → KeccakState) → J → KeccakState)
    (f : K → Equiv.Perm KeccakState → Honest n)
    (g : (J → A) → Equiv.Perm KeccakState → Honest n)
    {a : Adversary (Rpm m) n} (ha : Bounded a q s) {β δ : ℝ≥0∞}
    (unique : ∀ k, UniqueFit (u k))
    (agree : ∀ k v π, Fits (u k v) v π → f k π = g (project e v) π)
    (collision : avg (fun k ↦ avg fun v ↦ flag (¬Good (u k v) v)) ≤ β)
    (support : ∀ r π t,
      avg (fun θ ↦ flag (basisAnswer π t ≠ basisAnswer (swapAt e u r π θ) t)) ≤ δ)
    (hist : ∀ r π, Histories n cKey cSign cVer π (g r)) :
    (avg fun k ↦ avg fun π ↦ winOf (unitaryOracle (rpmPAct m π)) (f k π) a) ^ (2⁻¹ : ℝ) ≤
      (avg fun r ↦ avg fun π ↦ winOf (unitaryOracle (rpmPAct m π)) (g r π) a) ^ (2⁻¹ : ℝ) +
        switchCost m q s cKey cSign cVer δ + β ^ (2⁻¹ : ℝ) := by
  let W (r : J → A) (π : Equiv.Perm KeccakState) := winOf (unitaryOracle (rpmPAct m π)) (g r π) a
  have hsw (k : K) : (avg fun π ↦ winOf (unitaryOracle (rpmPAct m π)) (f k π) a) ≤
      (avg fun v ↦ avg fun π ↦ W (project e v) (force (u k v) v π)) +
        avg fun v ↦ flag (¬Good (u k v) v) := by
    refine avg_switch (u k) (unique k) _ (fun v ↦ W (project e v))
      (fun π ↦ winOf_le_one ..) (fun v π ↦ winOf_le_one ..) ?_
    intro v π _ hv
    simp only [W, agree k v π hv]
  have h := (avg_mono hsw).trans_eq (avg_add _ _) |>.trans (add_le_add le_rfl collision)
  rw [avg_expose_keys e] at h
  refine (root_add h).trans (add_le_add ?_ le_rfl)
  refine avg_shift _ _ _ fun r ↦ avg_shift _ _ _ fun π ↦ ?_
  have he (θ : K × (J → B)) : project e (reassemble e r θ.2) = r := by
    funext j; simp [project, reassemble]
  have hrw : (fun θ : K × (J → B) ↦
      W (project e (reassemble e r θ.2)) (force (u θ.1 (reassemble e r θ.2)) (reassemble e r θ.2) π)) =
      fun θ ↦ W r (swapAt e u r π θ) := funext fun θ ↦ by rw [he θ]; rfl
  rw [hrw]
  exact compare_histories π (swapAt e u r π) (g r) (hist r π) ha (support r π)

end Reprogram

end leanXMSS.QuantumGame.Compare
