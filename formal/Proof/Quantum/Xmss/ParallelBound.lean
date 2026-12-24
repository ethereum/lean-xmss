module

public import Proof.Quantum.Xmss.VerSuffix
public import Proof.Quantum.Xmss.UnopenedBound

@[expose] public section

/-!
# Run-2 Target-Mass Bound and Combined `detachedWinGood` Bound

Combines:
1. **Run 1 (`UnopenedBound.unopenedChainHit_bound`)**: bounds `UnopenedChainHit` forgeries.
2. **Run 2 (`VerSuffix` + `WindowCuts` + `VerifyBound`)**: bounds non-`UnopenedChainHit` forgeries
   by conditioning on the static public-tree view `W_tree = treeHw π P starts t₀` (under `GoodPerm π`,
   `GoodP P`, `Good7 π W_tree.toDbs`, and `DistinctChains (spongePerm t₀ π) P starts`), running the
   read-only verification suffix `verSuffix`, applying `evalRun_uncut_verSuffix_le_target`,
   switching to `cfgClean` via `evalRun_uncut_to_clean_bound` + `evalRun_clean_memoAbort_congr_some`,
   and tracking `diagMass (TargetBad7 π xmssOut (xmssTarget ... sm))` across `evalRun cfgClean`
   using `rpow_diagMass_layerBlock_le`, `sum_diagMass_readOptInst_empty_le`,
   `preSignGoodSet_targetBad7_subset`, `xmssTarget_updateSlotMemo_of_not_fresh`, and
   `not_mem_targetBad7_treeHw`. The per-round amplitude grows like the square root of the
   width. `cleanLayerAmp_step` combines the cost of the current round with the remaining
   rounds by Cauchy–Schwarz, using the product of depth and total slots.
-/

open IPFunctor Matrix MeasureTheory
open scoped ENNReal Kronecker ComplexOrder

namespace leanXMSS.QuantumGame.Xmss.ParallelBound

open Model Spec Keccak
open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Sponge.Short _root_.Quantum.QuantumRuntime
open _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly _root_.Quantum.Parallel
open leanXMSS.QuantumGame leanXMSS.QuantumGame.Parallel
open leanXMSS.QuantumGame.Parallel.Qrpm leanXMSS.QuantumGame.Parallel.Qrpm.Round
open leanXMSS.QuantumGame.Xmss
open leanXMSS.QuantumGame.Xmss.Schedule
open leanXMSS.QuantumGame.Xmss.MixBridge
open leanXMSS.QuantumGame.Xmss.CompileBridge
open leanXMSS.QuantumGame.Xmss.StaticTree
open leanXMSS.QuantumGame.Xmss.UnopenedBound
open leanXMSS.QuantumGame.Xmss.Window
open leanXMSS.QuantumGame.Xmss.WindowCut
open leanXMSS.QuantumGame.Xmss.WindowCuts
open leanXMSS.QuantumGame.Xmss.VerifyBound
open leanXMSS.QuantumGame.Xmss.VerSuffix QuantumBridge

/-! ## Section 1: Polymorphic `diagMass`, `TwinCompat`, and genuine-log helpers -/

section PolyHelpers

private theorem wt_retain_eq_diagMass {A : QReg} (S : Set A) (ρ : SubState A) :
    wt (Window.retain S ρ) = diagMass S ρ.matrix := by
  unfold wt Window.retain
  have htr : (MatrixMap.conj (setProj S) ρ.matrix).trace = (setProj S * ρ.matrix).trace := by
    rw [MatrixMap.trace_conj_apply, conjTranspose_setProj, setProj_mul_self]
  rw [htr, ofReal_trace_setProj_mul S ρ.posSemidef]

/-- `diagMass S` is `TwinCompat` for every register subset `S`. -/
theorem twinCompat_diagMass {A : QReg} (S : Set A) :
    TwinCompat (fun σ : SubState A ↦ diagMass S σ.matrix) := fun ρ σ ε h ↦ by
  dsimp only
  rw [← wt_retain_eq_diagMass, ← wt_retain_eq_diagMass]
  exact (h.both S).symm.wt

private theorem diagMass_le_wt_poly {A : QReg} (S : Set A) (ρ : SubState A) :
    diagMass S ρ.matrix ≤ wt ρ := by
  rw [← wt_retain_eq_diagMass]
  exact wt_retain_le S ρ

private theorem diagMass_retain_mono_of_subset {A : QReg} {G S₁ S₂ : Set A}
    (hsub : ∀ p ∈ G, p ∈ S₁ → p ∈ S₂) (ρ : SubState A) :
    diagMass S₁ (Window.retain G ρ).matrix ≤ diagMass S₂ ρ.matrix := by
  classical
  unfold diagMass Window.retain
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hentry : (MatrixMap.conj (setProj G) ρ.matrix) p p = if p ∈ G then ρ.matrix p p else 0 := by
    simp only [MatrixMap.conj_apply, Matrix.mul_apply, setProj, diagonal_apply, conjTranspose_apply]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single p]
      · by_cases hp : p ∈ G <;> simp [hp]
      · intro q _ hq; simp [Ne.symm hq]
      · intro h; exact absurd (Finset.mem_univ p) h
    · intro q _ hq; simp [Ne.symm hq]
    · intro h; exact absurd (Finset.mem_univ p) h
  by_cases hp1 : p ∈ S₁
  · rw [Set.indicator_of_mem hp1]
    change ENNReal.ofReal ((MatrixMap.conj (setProj G) ρ.matrix) p p).re ≤ _
    rw [hentry]
    by_cases hpG : p ∈ G
    · simp only [hpG, ↓reduceIte, Set.indicator_of_mem (hsub p hpG hp1)]
      exact le_rfl
    · simp [hpG]
  · rw [Set.indicator_of_notMem hp1]
    exact zero_le

private theorem diagMass_retain_le {A : QReg} (G S : Set A) (ρ : SubState A) :
    diagMass S (Window.retain G ρ).matrix ≤ diagMass S ρ.matrix :=
  diagMass_retain_mono_of_subset (fun _ _ h ↦ h) ρ

private theorem diagMass_relabel_eq_poly {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {A B : QReg} (ℓ : A ≃ B) (S : Set (HwReg X Z M0))
    (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))) :
    diagMass (liftHw (A := B) S)
        (((SubInstrument.relabel ℓ).frame (QReg.of (HwReg X Z M0))).post ρ ()).matrix =
      diagMass (liftHw (A := A) S) ρ.matrix := by
  classical
  unfold diagMass
  rw [DSubInstrument.matrix_post, SubInstrument.frame_relabel, SubInstrument.relabel_branch_apply]
  let e : (B × HwReg X Z M0) ≃ (A × HwReg X Z M0) := (ℓ.prodCongr (Equiv.refl _)).symm
  refine Fintype.sum_equiv e _ _ fun p ↦ ?_
  have hiff : p ∈ liftHw (A := B) S ↔ e p ∈ liftHw (A := A) S := Iff.rfl
  by_cases hp : p ∈ liftHw (A := B) S
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hiff.mp hp)]; rfl
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt hiff.mpr hp)]

private theorem tsum_diagMass_frame_le_poly {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {A : QReg} {Ω : Type} {nextO : Ω → QReg}
    (ins : DSubInstrument A Ω (fun ω ↦ (nextO ω).carrier))
    (S : Set (HwReg X Z M0))
    (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))) :
    (∑' ω : Ω, diagMass (liftHw (A := nextO ω) S)
        ((ins.frame (QReg.of (HwReg X Z M0))).post ρ ω).matrix) ≤
      diagMass (liftHw (A := A) S) ρ.matrix := by
  classical
  let dF : DSubInstrument (QReg.of (A × QReg.of (HwReg X Z M0))) Ω
      (fun ω ↦ (QReg.of (nextO ω × QReg.of (HwReg X Z M0))).carrier) :=
    ins.frame (QReg.of (HwReg X Z M0))
  have hproj (C : QReg) :
      setProj (liftHw (A := C) S) = (1 : Matrix C C ℂ) ⊗ₖ setProj S := by
    ext ⟨a₁, s₁⟩ ⟨a₂, s₂⟩
    simp only [setProj, diagonal_apply, kroneckerMap_apply, Matrix.one_apply, liftHw]
    by_cases h1 : a₁ = a₂
    · subst h1
      by_cases h2 : s₁ = s₂
      · subst h2; by_cases hs : s₁ ∈ S <;> simp [hs]
      · simp [h2]
    · simp [h1]
  have hcomm (ω : Ω) :
      Window.retain (liftHw (A := nextO ω) S) (dF.post ρ ω) =
        dF.post (Window.retain (liftHw (A := A) S) ρ) ω := by
    apply SubState.ext
    change MatrixMap.conj (setProj (liftHw (A := nextO ω) S))
        ((ins.branch ω).amplify (QReg.of (HwReg X Z M0)) ρ.matrix) =
      (ins.branch ω).amplify (QReg.of (HwReg X Z M0))
        (MatrixMap.conj (setProj (liftHw (A := A) S)) ρ.matrix)
    rw [hproj (nextO ω), hproj A]
    have h := LinearMap.congr_fun
      (MatrixMap.amplify_comp_amplifyLeft (ins.branch ω) (MatrixMap.conj (setProj S))) ρ.matrix
    simp only [LinearMap.comp_apply, MatrixMap.amplifyLeft_conj] at h
    exact h.symm
  have hterm (ω : Ω) :
      diagMass (liftHw (A := nextO ω) S) ((ins.frame (QReg.of (HwReg X Z M0))).post ρ ω).matrix =
        wt (A := QReg.of (nextO ω × QReg.of (HwReg X Z M0)))
          (dF.post (Window.retain (liftHw (A := A) S) ρ) ω) := by
    rw [← wt_retain_eq_diagMass, ← hcomm ω]
  simp_rw [hterm]
  rw [← wt_retain_eq_diagMass]
  exact tsum_wt_post_le (A := QReg.of (A × QReg.of (HwReg X Z M0)))
    (Y := fun ω ↦ QReg.of (nextO ω × QReg.of (HwReg X Z M0))) dF (Window.retain (liftHw (A := A) S) ρ)

/-- Shifting `a^(1/2) ≤ c^(1/2) + d` by an additive constant `b` inside the square root. -/
private theorem rpow_add_le_of_rpow_le_add {a b c d : ℝ≥0∞}
    (h : a ^ (2⁻¹ : ℝ) ≤ c ^ (2⁻¹ : ℝ) + d) :
    (a + b) ^ (2⁻¹ : ℝ) ≤ (c + b) ^ (2⁻¹ : ℝ) + d := by
  have ha : a ≤ (c ^ (2⁻¹ : ℝ) + d) ^ 2 := by
    have h2 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, show (2⁻¹ : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.rpow_two] at h2
    exact h2
  have hsq : (c ^ (2⁻¹ : ℝ) + d) ^ 2 + b ≤ ((c + b) ^ (2⁻¹ : ℝ) + d) ^ 2 := by
    have hsq1 : (c ^ (2⁻¹ : ℝ) + d) ^ 2 = c + 2 * c ^ (2⁻¹ : ℝ) * d + d ^ 2 := by
      have hc : (c ^ (2⁻¹ : ℝ)) ^ 2 = c := by
        rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2⁻¹ : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      calc (c ^ (2⁻¹ : ℝ) + d) ^ 2
          = (c ^ (2⁻¹ : ℝ)) ^ 2 + 2 * c ^ (2⁻¹ : ℝ) * d + d ^ 2 := by ring
        _ = c + 2 * c ^ (2⁻¹ : ℝ) * d + d ^ 2 := by rw [hc]
    have hsq2 : ((c + b) ^ (2⁻¹ : ℝ) + d) ^ 2 = (c + b) + 2 * (c + b) ^ (2⁻¹ : ℝ) * d + d ^ 2 := by
      have hcb : ((c + b) ^ (2⁻¹ : ℝ)) ^ 2 = c + b := by
        rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2⁻¹ : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      calc ((c + b) ^ (2⁻¹ : ℝ) + d) ^ 2
          = ((c + b) ^ (2⁻¹ : ℝ)) ^ 2 + 2 * (c + b) ^ (2⁻¹ : ℝ) * d + d ^ 2 := by ring
        _ = (c + b) + 2 * (c + b) ^ (2⁻¹ : ℝ) * d + d ^ 2 := by rw [hcb]
    rw [hsq1, hsq2]
    have hmono : c ^ (2⁻¹ : ℝ) ≤ (c + b) ^ (2⁻¹ : ℝ) := ENNReal.rpow_le_rpow le_self_add (by norm_num)
    calc (c + 2 * c ^ (2⁻¹ : ℝ) * d + d ^ 2) + b
        = (c + b) + 2 * c ^ (2⁻¹ : ℝ) * d + d ^ 2 := by ring
      _ ≤ (c + b) + 2 * (c + b) ^ (2⁻¹ : ℝ) * d + d ^ 2 := by gcongr
  have hle : a + b ≤ ((c + b) ^ (2⁻¹ : ℝ) + d) ^ 2 := (add_le_add ha le_rfl).trans hsq
  have hr := ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  rwa [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * 2⁻¹ = 1 by norm_num, ENNReal.rpow_one] at hr

private theorem mul_rpow_inv_two_eq' (E a : ℝ≥0∞) :
    E * a ^ (2⁻¹ : ℝ) = (E ^ 2 * a) ^ (2⁻¹ : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast E 2,
      ← ENNReal.rpow_mul]
  norm_num

private theorem rpow_inv_two_tsum_le_add_mul' {ι : Type} {f g w : ι → ℝ≥0∞} {E W : ℝ≥0∞}
    (h : ∀ i, f i ^ (2⁻¹ : ℝ) ≤ g i ^ (2⁻¹ : ℝ) + E * w i ^ (2⁻¹ : ℝ))
    (hw : ∑' i, w i ≤ W) :
    (∑' i, f i) ^ (2⁻¹ : ℝ) ≤ (∑' i, g i) ^ (2⁻¹ : ℝ) + E * W ^ (2⁻¹ : ℝ) := by
  have h' : ∀ i, f i ^ (2⁻¹ : ℝ) ≤ g i ^ (2⁻¹ : ℝ) + (E ^ 2 * w i) ^ (2⁻¹ : ℝ) := fun i ↦ by
    rw [← mul_rpow_inv_two_eq']; exact h i
  refine (rpow_inv_two_tsum_le_of_le_add h').trans (add_le_add le_rfl ?_)
  rw [ENNReal.tsum_mul_left, ← mul_rpow_inv_two_eq']
  exact mul_le_mul_right (ENNReal.rpow_le_rpow hw (by norm_num)) E

private theorem rpow_inv_two_sum_le_add_mul' {ι : Type} [Fintype ι] {f g w : ι → ℝ≥0∞} {E W : ℝ≥0∞}
    (h : ∀ i, f i ^ (2⁻¹ : ℝ) ≤ g i ^ (2⁻¹ : ℝ) + E * w i ^ (2⁻¹ : ℝ))
    (hw : ∑ i, w i ≤ W) :
    (∑ i, f i) ^ (2⁻¹ : ℝ) ≤ (∑ i, g i) ^ (2⁻¹ : ℝ) + E * W ^ (2⁻¹ : ℝ) := by
  simpa only [tsum_fintype] using rpow_inv_two_tsum_le_add_mul' h (by simpa only [tsum_fintype] using hw)

private theorem exists_of_mem_image_univ {α β : Type} [Fintype α] [DecidableEq β]
    {f : α → β} {b : β} (hb : b ∈ Finset.univ.image f) : ∃ a, f a = b := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
  exact ⟨a, rfl⟩

private theorem avg_image_partition {α β : Type} [Fintype α] [Nonempty α] [DecidableEq β]
    (f : α → β) (g : α → ℝ≥0∞) :
    (∑ b ∈ Finset.univ.image f, avg fun a ↦ flag (f a = b) * g a) = avg g := by
  rw [← avg_finset_sum]
  refine avg_congr fun a ↦ ?_
  rw [← Finset.sum_mul]
  have h1 : (∑ b ∈ Finset.univ.image f, flag (f a = b)) = 1 := by
    rw [Finset.sum_eq_single (f a)]
    · exact flag_true rfl
    · intro b _ hne; exact flag_false (Ne.symm hne)
    · intro h; exact absurd (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩) h
  rw [h1, one_mul]

private theorem avg_image_sum_flag {α β : Type} [Fintype α] [Nonempty α] [DecidableEq β]
    (f : α → β) :
    (∑ b ∈ Finset.univ.image f, avg fun a ↦ flag (f a = b)) = 1 := by
  have h := avg_image_partition f (fun _ ↦ (1 : ℝ≥0∞))
  simp only [mul_one, avg_const] at h
  exact h

private theorem avg_consistentT_congr {X Z : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] {L₁ L₂ : Hw X Z} (h : L₁ = L₂)
    (F : Triple X Z → ℝ≥0∞) :
    (avg fun t : ConsistentT X Z L₁ ↦ F t.val) = avg fun t : ConsistentT X Z L₂ ↦ F t.val := by
  subst h; rfl

private theorem avg_tree_split_fiber_poly {X Z γ α : Type}
    [Fintype X] [DecidableEq X] [AddCommGroup X] [Nonempty X]
    [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z]
    [Fintype γ] [Nonempty γ]
    {π : Equiv.Perm (X × Z)} {k : ℕ} (run : HwRun π α k) (G : γ → Triple X Z → ℝ≥0∞)
    (hG1 : ∀ r t, G r t ≤ 1)
    (Pbad : Triple X Z → Prop) [DecidablePred Pbad]
    (hfib : ∀ t₁ t₂, (run.run t₁ (hwEmpty X Z)).1 = (run.run t₂ (hwEmpty X Z)).1 → (Pbad t₁ ↔ Pbad t₂))
    (B : ℝ≥0∞)
    (hgood : ∀ t₀, ¬Pbad t₀ →
      (avg fun r : γ ↦ avg fun t : ConsistentT X Z (run.run t₀ (hwEmpty X Z)).1 ↦ G r t.val) ≤ B) :
    (avg fun t ↦ avg fun r ↦ G r t) ≤ avg (fun t ↦ flag (Pbad t)) + B := by
  let F : Triple X Z → ℝ≥0∞ := fun t ↦ avg fun r ↦ G r t
  have hF1 : ∀ t, F t ≤ 1 := fun t ↦ (avg_mono fun r ↦ hG1 r t).trans_eq (avg_const 1)
  let eEmpty : ConsistentT X Z (hwEmpty X Z) ≃ Triple X Z :=
    { toFun := ConsistentT.val
      invFun := fun t ↦ (⟨t.1, fun _ _ h ↦ nomatch h⟩, ⟨t.2.1, fun _ _ h ↦ nomatch h⟩, ⟨t.2.2, fun _ _ h ↦ nomatch h⟩)
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hdisj : ∀ W : Hw X Z, DisjointHw W (hwEmpty X Z) := fun _ ↦
    ⟨fun _ h ↦ h.2 rfl, fun _ h ↦ h.2 rfl, fun _ h ↦ h.2 rfl⟩
  have hunion : ∀ W : Hw X Z, unionHw W (hwEmpty X Z) = W := fun ⟨h, k, k'⟩ ↦ by
    simp [unionHw, hwEmpty]
  have hcond := run.avg_consistent_le_disjoint (hwEmpty X Z) F hF1
  dsimp only at hcond
  rw [show (avg fun t : ConsistentT X Z (hwEmpty X Z) ↦ F t.val) = avg F from avg_equiv eEmpty F] at hcond
  have hzero : avg (fun t : Triple X Z ↦ flag (¬DisjointHw (run.run t (hwEmpty X Z)).1 (hwEmpty X Z))) = 0 := by
    simpa only [flag_false (not_not.2 (hdisj _))] using avg_const (0 : ℝ≥0∞)
  rw [hzero, zero_add] at hcond
  let hwOf : Triple X Z → Hw X Z := fun t ↦ (run.run t (hwEmpty X Z)).1
  have hterm (W : Hw X Z) (hW : W ∈ Finset.univ.image hwOf) :
      avg (fun t : Triple X Z ↦ flag (hwOf t = W)) * flag (DisjointHw W (hwEmpty X Z)) *
        avg (fun t : ConsistentT X Z (unionHw W (hwEmpty X Z)) ↦ F t.val) ≤
      avg (fun t : Triple X Z ↦ flag (hwOf t = W) * flag (Pbad t)) +
        avg (fun t : Triple X Z ↦ flag (hwOf t = W)) * B := by
    rw [flag_true (hdisj W), mul_one, avg_consistentT_congr (hunion W) F]
    obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp hW
    by_cases hbad : Pbad t₀
    · have hle1 : avg (fun t : ConsistentT X Z (hwOf t₀) ↦ F t.val) ≤ 1 :=
        (avg_mono (T := ConsistentT X Z (hwOf t₀)) fun t ↦ hF1 t.val).trans_eq
          (avg_const (T := ConsistentT X Z (hwOf t₀)) 1)
      refine (mul_le_mul_right hle1 _).trans ?_
      rw [mul_one]
      refine (avg_mono fun t ↦ ?_).trans le_self_add
      by_cases heq : hwOf t = hwOf t₀
      · rw [flag_true heq, one_mul, flag_true ((hfib t t₀ heq).2 hbad)]
      · rw [flag_false heq, zero_mul]
    · refine (mul_le_mul_right ?_ _).trans le_add_self
      exact (avg_comm (fun (t : ConsistentT X Z (hwOf t₀)) (r : γ) ↦ G r t.val)).trans_le (hgood t₀ hbad)
  calc avg F
      ≤ ∑ W ∈ Finset.univ.image hwOf,
          avg (fun t : Triple X Z ↦ flag (hwOf t = W)) * flag (DisjointHw W (hwEmpty X Z)) *
            avg (fun t : ConsistentT X Z (unionHw W (hwEmpty X Z)) ↦ F t.val) := hcond
    _ ≤ ∑ W ∈ Finset.univ.image hwOf,
          (avg (fun t : Triple X Z ↦ flag (hwOf t = W) * flag (Pbad t)) +
           avg (fun t : Triple X Z ↦ flag (hwOf t = W)) * B) := Finset.sum_le_sum hterm
    _ = avg (fun t ↦ flag (Pbad t)) + B := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, avg_image_partition hwOf (fun t ↦ flag (Pbad t)),
              avg_image_sum_flag hwOf, one_mul]

private theorem dbEmpty_of_dbGrade_eq_zero {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {D : DbReg X Z} (h : dbGrade D = 0) :
    D = (Database.empty, Database.empty, Database.empty) := by
  rcases D with ⟨dh, dk, dk'⟩
  dsimp only [dbGrade] at h
  have h1 : dh.size = 0 := Nat.le_zero.mp (le_trans (le_max_left _ _) (le_of_eq h))
  have h2 : dk.size = 0 := Nat.le_zero.mp (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_eq h))
  have h3 : dk'.size = 0 := Nat.le_zero.mp (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_eq h))
  have hempty : ∀ {α β : Type} [Fintype α] [DecidableEq β] (d : Database α β),
      d.size = 0 → d = Database.empty := fun d hd ↦ by
    simp only [Database.size, Option.isSome_iff_ne_none] at hd
    funext k
    by_contra hne
    have hmem : k ∈ Finset.univ.filter (fun x ↦ d x ≠ none) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hpos : 0 < (Finset.univ.filter (fun x ↦ d x ≠ none)).card := Finset.card_pos.mpr ⟨k, hmem⟩
    exact absurd hd (Nat.ne_of_gt hpos)
  exact Prod.ext (hempty dh h1) (Prod.ext (hempty dk h2) (hempty dk' h3))

private theorem union_dbEmpty_poly {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (W : Hw X Z) :
    union W (Database.empty, Database.empty, Database.empty) = W.toDbs := by
  rcases W with ⟨wh, wk, wk'⟩
  cases h : union (wh, wk, wk') (Database.empty, Database.empty, Database.empty)
  simp only [union, hwView, DbReg.toDbs, Database.empty] at h ⊢
  injection h with h1 h2 h3
  subst h1; subst h2; subst h3
  congr 1
  · funext z; cases wh z <;> rfl
  · funext x; cases wk x <;> rfl
  · funext x; cases wk' x <;> rfl

/-- Every branch of `runtimeOf O sign` running `logSigns logLeaf x log` with an ungenuine log
entry vanishes identically. -/
private theorem branch_run_logSigns_eq_zero_of_not_genuine {I : Type} {R : I → QReg} {n : ℕ}
    (O : QuantumRuntime (directSpec R)) (sign : Fin n → Req → Resp) (o : Output n)
    (hbad : ¬∀ entry ∈ o.2, entry.2 = sign entry.1.1 entry.1.2) :
    ∀ {B : QReg} (x : QuantumComp LocalSig.instruments.{0} (spec R n) (QuantumComp₂.Leaf U (Forgery n)) B)
      (log : Log n),
      (∀ entry ∈ log, entry.2 = sign entry.1.1 entry.1.2) →
      ((runtimeOf O sign).run .instruments (logSigns logLeaf x log)).branch
        (⟨U, ⟨rfl, o⟩⟩ : Σ u, QuantumComp₂.Leaf U (Output n) u) = 0 := by
  intro B x
  induction x using IFreeM.inductionOn with
  | pure A v =>
      intro log hgen
      rcases v with ⟨hEq, fg⟩; subst hEq
      change ((runtimeOf O sign).run .instruments
        (QuantumComp.pure (L := LocalSig.instruments.{0}) (spec := spec R n)
          (X := QuantumComp₂.Leaf U (Output n)) (⟨rfl, (fg, log)⟩ : QuantumComp₂.Leaf U (Output n) U))).branch
        (⟨U, ⟨rfl, o⟩⟩ : Σ u, QuantumComp₂.Leaf U (Output n) u) = 0
      rw [QuantumRuntime.run_pure]
      refine DSubInstrument.branch_ret_of_ne _ fun heq ↦ hbad ?_
      have ho : o = (fg, log) := by
        have := congrArg (fun p : Σ u, QuantumComp₂.Leaf U (Output n) u ↦ p.2.2) heq
        exact this
      rw [ho]; exact hgen
  | liftBind B cmd next ih =>
      intro log hgen
      cases cmd with
      | prim op =>
          exact branch_run_liftBind_eq_zero (runtimeOf O sign) (.prim op) _
            (⟨U, ⟨rfl, o⟩⟩ : Σ u, QuantumComp₂.Leaf U (Output n) u)
            fun b ↦ ih b log hgen
      | query i E ℓ =>
          cases i with
          | direct d =>
              exact branch_run_liftBind_eq_zero (runtimeOf O sign) (.query (.direct d) E ℓ) _
                (⟨U, ⟨rfl, o⟩⟩ : Σ u, QuantumComp₂.Leaf U (Output n) u)
                fun b ↦ ih b log hgen
          | sign u r =>
              let k : Resp → DSubInstrument (QReg.of (QReg.of (U × E) × (runtimeOf O sign).D))
                  (Σ u, QuantumComp₂.Leaf U (Output n) u) (fun y ↦ (QReg.of (y.1 × (runtimeOf O sign).D)).carrier) :=
                fun ans ↦ (runtimeOf O sign).run .instruments
                  (logSigns logLeaf (next ⟨ans⟩) (log ++ [((u, r), ans)]))
              change (DSubInstrument.bind ((runtimeOf O sign).queryStep (.sign u r) E ℓ) k).branch
                (⟨U, ⟨rfl, o⟩⟩ : Σ u, QuantumComp₂.Leaf U (Output n) u) = 0
              ext ρ p q
              rw [DSubInstrument.branch_bind_apply, LinearMap.zero_apply]
              have hterm (ans : Resp) :
                  (k ans).branch (⟨U, ⟨rfl, o⟩⟩ : Σ u, QuantumComp₂.Leaf U (Output n) u)
                    (((runtimeOf O sign).queryStep (.sign u r) E ℓ).branch ans ρ) = 0 := by
                by_cases ha : ans = sign u r
                · subst ha
                  have hgen' : ∀ entry ∈ log ++ [((u, r), sign u r)], entry.2 = sign entry.1.1 entry.1.2 := by
                    intro entry hent
                    rcases List.mem_append.mp hent with h1 | h2
                    · exact hgen entry h1
                    · simp only [List.mem_singleton] at h2; subst h2; rfl
                  dsimp only [k]
                  have hzero := ih ⟨sign u r⟩ _ hgen'
                  exact congrArg (fun M ↦ M (((runtimeOf O sign).queryStep (.sign u r) E ℓ).branch (sign u r) ρ)) hzero
                · have hstep0 : ((runtimeOf O sign).queryStep (.sign u r) E ℓ).branch ans = 0 := by
                    change (SubInstrument.bind (SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ O.D))
                      fun _ ↦ SubInstrument.bind (((SubInstrument.pure (sign u r)).frame O.D).frame E)
                      fun a ↦ SubInstrument.bind (SubInstrument.relabel (QuantumRuntime.queryEquivOut U O.D E))
                      fun _ ↦ SubInstrument.pure a).branch ans = 0
                    rw [SubInstrument.frame_pure, SubInstrument.frame_pure, SubInstrument.pure_bind]
                    ext M x y
                    rw [DSubInstrument.branch_bind_apply, LinearMap.zero_apply]
                    have h1 : ∀ u' : Unit,
                        (SubInstrument.bind (SubInstrument.relabel (QuantumRuntime.queryEquivOut U O.D E))
                          fun _ ↦ SubInstrument.pure (sign u r)).branch ans
                          ((SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ O.D)).branch u' M) = 0 := fun u' ↦ by
                      rw [DSubInstrument.branch_bind_apply]
                      refine (tsum_congr fun _ ↦ ?_).trans tsum_zero
                      simp [SubInstrument.pure, ha]
                    rw [tsum_fintype, Fintype.sum_unique, h1 ()]
                  rw [hstep0, LinearMap.zero_apply, map_zero]
              simp [hterm]

/-- Monotonicity of `lawOf O h a` restricted to genuine signing logs. -/
private theorem lawOf_mono_of_genuine {I : Type} {R : I → QReg} {n : ℕ}
    (O : QuantumRuntime (directSpec R)) (h : Honest n) (a : Adversary R n)
    {E₁ E₂ : Set (Output n)}
    (hsub : ∀ o ∈ E₁, (∀ entry ∈ o.2, entry.2 = h.sign entry.1.1 entry.1.2) → o ∈ E₂) :
    let _ : MeasurableSpace (Output n) := ⊤
    lawOf O h a E₁ ≤ lawOf O h a E₂ := by
  dsimp only
  let _ : MeasurableSpace (Output n) := ⊤
  unfold lawOf QuantumRuntime.evalDist₂ QuantumRuntime.run₂
  refine (DSubInstrument.outcomeMeasure_apply _ _ MeasurableSpace.measurableSet_top).trans_le
    ((tsum_le_tsum fun o ↦ ?_).trans_eq
      (DSubInstrument.outcomeMeasure_apply _ _ MeasurableSpace.measurableSet_top).symm)
  by_cases ho1 : o ∈ E₁
  · by_cases hgen : ∀ entry ∈ o.2, entry.2 = h.sign entry.1.1 entry.1.2
    · have ho2 : o ∈ E₂ := hsub o ho1 hgen
      simp only [Set.indicator_of_mem ho1, Set.indicator_of_mem ho2]
      exact le_rfl
    · have h0 := branch_run_logSigns_eq_zero_of_not_genuine O h.sign o hgen (a h.pk) []
        (fun _ hm ↦ nomatch hm)
      have h0_mat : (((runtimeOf O h.sign).run .instruments (logged (a h.pk))).branch ⟨U, ⟨rfl, o⟩⟩)
          ((SubState.basis ()).prod (runtimeOf O h.sign).init).matrix = 0 :=
        congrArg (fun M ↦ M ((SubState.basis ()).prod (runtimeOf O h.sign).init).matrix) h0
      change ENNReal.ofReal
          ((((runtimeOf O h.sign).run .instruments (logged (a h.pk))).branch ⟨U, ⟨rfl, o⟩⟩)
            ((SubState.basis ()).prod (runtimeOf O h.sign).init).matrix).trace.re *
          (E₁.indicator 1 o) ≤ _
      rw [h0_mat, Matrix.trace_zero, Complex.zero_re, ENNReal.ofReal_zero, zero_mul]
      exact zero_le
  · simp only [Set.indicator_of_notMem ho1, mul_zero]
    exact zero_le

end PolyHelpers

/-! ## Section 2: Clean-window target-mass bound (`evalRun cfgClean`) -/

section CleanTargetBound

/-- Single-try empty-cell `TargetBad7` probability jump at database grade bound `T`. -/
noncomputable def cleanTryEps (T : ℕ) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ 160)⁻¹ + 2 * ((crossBound T : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)

/-- Single direct-query 6-sublayer `TargetBad7` square-root amplitude jump at grade bound `T`:
the `h` reads, two per lane in at most four sublayers, at the digest rate, and all six sublayers
at the capacity rate (`rpow_diagMass_layerBlock_le`). -/
noncomputable def cleanLayerAmp (m T : ℕ) : ℝ≥0∞ :=
  ((m : ℝ≥0∞) * (48 * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ) +
    6 * ((m : ℝ≥0∞) * (2496 * ((crossBound T : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹))) ^ (2⁻¹ : ℝ)

private theorem cleanTryEps_mono {T₁ T₂ : ℕ} (h : T₁ ≤ T₂) :
    cleanTryEps T₁ ≤ cleanTryEps T₂ := by
  have hcb : crossBound T₁ ≤ crossBound T₂ := by unfold crossBound; gcongr
  unfold cleanTryEps; gcongr

private theorem cleanLayerAmp_mono {m T₁ T₂ : ℕ} (h : T₁ ≤ T₂) :
    cleanLayerAmp m T₁ ≤ cleanLayerAmp m T₂ := by
  have hcb : crossBound T₁ ≤ crossBound T₂ := by unfold crossBound; gcongr
  unfold cleanLayerAmp; gcongr

private theorem evalTries_clean_target_rpow_le (b : Fin (H + 1)) {n : ℕ} (L A_cap : ℕ) (hL160 : L ≤ 2 ^ 160)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (hπ : PermGood π 18) (hS : SparseLines π)
    (P : Fin n → Word) (hP : GoodP P) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (sm : SlotMemo n) (u : Fin n) (r : Req) (w : Word) (E : QReg)
    (T_cap G_cap : ℕ) (hG_T : dbGrade W_tree + G_cap + 1 ≤ T_cap) (C_inner C_rest : ℝ≥0∞)
    (K : Option (Bytes × List ℕ) →
      SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞)
    (hK : ∀ (R_w h_w : Word) (G_end : ℕ)
      (σ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
      SupportedW W_tree G_end σ → G_end ≤ G_cap →
      K (some (R_w.toList, digitsOfWord h_w)) σ ^ (2⁻¹ : ℝ) ≤
        (diagMass (liftHw (A := QReg.of (U × E))
            {s | liveEv W_tree (TargetBad7 π xmssOut
              (xmssTarget b t₀ π P starts surr (updateSlotMemo sm u r.1 r.2 (some (R_w.toList, digitsOfWord h_w))))) s})
          σ.matrix + C_inner * wt σ) ^ (2⁻¹ : ℝ) + C_rest * wt σ ^ (2⁻¹ : ℝ)) :
    ∀ (rem c G : ℕ), rem + c ≤ L → G + 3 * rem ≤ G_cap →
      ∀ (ρ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
        SupportedW W_tree G ρ →
        QuerySupportedOn (fun p : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2)
          (ClearFrom P (fun u' ↦ rootVal b (spongePerm t₀ π) (P u') (starts u') (surr u')) W_tree u r.1 r.2 L c w) ρ.matrix →
        evalTries b cfgClean A_cap (decide (sm (u, r.1) = .fresh)) t₀ π P starts surr W_tree u r w E K rem c ρ ^ (2⁻¹ : ℝ) ≤
          (diagMass (liftHw (A := QReg.of (U × E))
              {s | liveEv W_tree (TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr sm)) s}) ρ.matrix +
            ((rem : ℝ≥0∞) * cleanTryEps T_cap + C_inner) * wt ρ) ^ (2⁻¹ : ℝ) +
          C_rest * wt ρ ^ (2⁻¹ : ℝ)
  | 0, _, _, _, _, _, _, _ => by
      dsimp only [evalTries, cfgClean]
      simp only [↓reduceIte, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      exact zero_le
  | rem + 1, c, G, hrcL, hT, ρ, hsupp, hclr => by
      classical
      let roots := fun u' ↦ rootVal b (spongePerm t₀ π) (P u') (starts u') (surr u')
      let R_w := shiftWord w c
      let x_c := digitsBlock (P u) (roots u) r.1 r.2 R_w
      let S7 := TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr sm)
      let B_sm : Set (HwReg QuantumBridge.X QuantumBridge.Z M0) := {s | liveEv W_tree S7 s}
      have hcL : c < L := by omega
      have hpb_k := portBound_xmssTarget b (t₀ := t₀) hπ hS P starts surr sm (dbGrade W_tree + G + 1)
      have hpb_k' := portBound_xmssTarget b (t₀ := t₀) hπ hS P starts surr sm (dbGrade W_tree + (G + 1) + 1)
      have hpb_h := portBound_xmssTarget b (t₀ := t₀) hπ hS P starts surr sm (dbGrade W_tree + (G + 1 + 1) + 1)
      have hcb_k : (crossBound (dbGrade W_tree + G + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤
          (crossBound T_cap : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
        unfold crossBound; gcongr; omega
      have hcb_k' : (crossBound (dbGrade W_tree + (G + 1) + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤
          (crossBound T_cap : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
        unfold crossBound; gcongr; omega
      have hempty_k : ∀ p q, ρ.matrix p q ≠ 0 → W_tree.2.1 x_c = none ∧ p.2.1.2.1 x_c = none ∧ q.2.1.2.1 x_c = none :=
        fun p q h ↦ let ⟨h1, h2⟩ := hclr p q h; ⟨(h1 c le_rfl hcL).1, (h1 c le_rfl hcL).2, (h2 c le_rfl hcL).2⟩
      dsimp only [evalTries, cfgClean]
      simp only [Bool.true_and]
      let dK := readOptInst (X := QuantumBridge.X) (Z := QuantumBridge.Z) (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')
      have hdm_k := sum_diagMass_readOptInst_empty_le (A := QReg.of (U × E)) W_tree S7 hpb_k
        (.readK x_c fun m' _ ↦ m') rfl hsupp hempty_k
      have hwt_k : ∑ ok : Option QuantumBridge.Z, wt (dK.post ρ ok) ≤ wt ρ := by
        simpa only [tsum_fintype] using tsum_wt_post_le dK ρ
      refine (rpow_inv_two_sum_le_add_mul'
        (g := fun ok ↦ diagMass (liftHw (A := QReg.of (U × E)) B_sm) (dK.post ρ ok).matrix +
          (((crossBound T_cap : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ + ((2 : ℝ≥0∞) ^ 160)⁻¹) +
            ((rem : ℝ≥0∞) * cleanTryEps T_cap + C_inner)) * wt (dK.post ρ ok))
        (w := fun ok ↦ wt (dK.post ρ ok)) (fun ok ↦ ?_) hwt_k).trans (add_le_add ?_ le_rfl)
      · let ρ1 := dK.post ρ ok
        have hsupp1 : SupportedW W_tree (G + 1) ρ1 := supportedW_readOptInst (.readK x_c fun m' _ ↦ m') rfl hsupp ok
        have hclr1 : QuerySupportedOn (fun p : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2)
            (ClearFrom P roots W_tree u r.1 r.2 L (c + 1) w) ρ1.matrix := by
          refine querySupportedOn_readOptInst (A := QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')
            (fun o' m' s' s hne hs c' hc' hc'L ↦ ?_) hclr ok
          have hne_xc : digitsBlock (P u) (roots u) r.1 r.2 (shiftWord w c') ≠ x_c := fun heq ↦ by
            have hsw := (digitsBlock_inj heq).2.2.2.2
            have h8N : 2 ^ (8 * N) = 2 ^ 160 := rfl
            have hc_eq := shiftWord_injective_c w (by omega : c' < 2 ^ (8 * N)) (by omega : c < 2 ^ (8 * N)) hsw
            omega
          obtain ⟨_, _, _, hdk_ne⟩ := readKrausK_keeps_dh_dk'_ne x_c (fun m' _ ↦ m') (o', m') hne
          exact ⟨(hs c' (by omega) hc'L).1, (hdk_ne _ hne_xc).trans (hs c' (by omega) hc'L).2⟩
        let p := π (x_c, ok.getD 0)
        let ρ1' := Window.retain (liftHwSet (A := QReg.of (U × E)) (emptyK'Set π W_tree x_c p.1)) ρ1
        have hsupp1' : SupportedW W_tree (G + 1) ρ1' := supportedW_retain hsupp1 _
        have hclr1' : QuerySupportedOn (fun p : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2)
            (ClearFrom P roots W_tree u r.1 r.2 L (c + 1) w) ρ1'.matrix :=
          querySupportedOn_retain (A := QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) hclr1
        have hempty_k' : ∀ q₁ q₂, ρ1'.matrix q₁ q₂ ≠ 0 → W_tree.2.2 p.1 = none ∧ q₁.2.1.2.2 p.1 = none ∧ q₂.2.1.2.2 p.1 = none := by
          intro q₁ q₂ hne
          have hmem := querySupportedOn_retain_mem
            (A := QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
            (liftHwSet (A := QReg.of (U × E)) (emptyK'Set π W_tree x_c p.1)) ρ1 q₁ q₂ hne
          exact ⟨hmem.1.1, hmem.1.2.1, hmem.2.2.1⟩
        let dK' := readOptInst (X := QuantumBridge.X) (Z := QuantumBridge.Z) (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')
        have hdm_k' := sum_diagMass_readOptInst_empty_le (A := QReg.of (U × E)) W_tree S7 hpb_k'
          (.readK' p.1 fun m' _ ↦ m') rfl hsupp1' hempty_k'
        have hwt_k' : ∑ ok' : Option QuantumBridge.Z, wt (dK'.post ρ1' ok') ≤ wt ρ1' := by
          simpa only [tsum_fintype] using tsum_wt_post_le dK' ρ1'
        have hwt1' : wt ρ1' ≤ wt ρ1 := wt_retain_le _ ρ1
        have hdm1' : diagMass (liftHw (A := QReg.of (U × E)) B_sm) ρ1'.matrix ≤
            diagMass (liftHw (A := QReg.of (U × E)) B_sm) ρ1.matrix := diagMass_retain_le _ _ ρ1
        refine le_trans ?_ (add_le_add
          (ENNReal.rpow_le_rpow (add_le_add hdm1' (mul_le_mul_right hwt1' _)) (by norm_num))
          (mul_le_mul_right (ENNReal.rpow_le_rpow hwt1' (by norm_num)) _))
        refine (rpow_inv_two_sum_le_add_mul'
          (g := fun ok' ↦ diagMass (liftHw (A := QReg.of (U × E)) B_sm) (dK'.post ρ1' ok').matrix +
            (((2 : ℝ≥0∞) ^ 160)⁻¹ + ((rem : ℝ≥0∞) * cleanTryEps T_cap + C_inner)) * wt (dK'.post ρ1' ok'))
          (w := fun ok' ↦ wt (dK'.post ρ1' ok')) (fun ok' ↦ ?_) hwt_k').trans (add_le_add ?_ le_rfl)
        · let ρ2 := dK'.post ρ1' ok'
          have hsupp2 : SupportedW W_tree (G + 1 + 1) ρ2 := supportedW_readOptInst (.readK' p.1 fun m' _ ↦ m') rfl hsupp1' ok'
          have hclr2 : QuerySupportedOn (fun p : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2)
              (ClearFrom P roots W_tree u r.1 r.2 L (c + 1) w) ρ2.matrix := by
            refine querySupportedOn_readOptInst (A := QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')
              (fun o' m' s' s hne hs c' hc' hc'L ↦ ?_) hclr1' ok'
            obtain ⟨_, hdk, _, _⟩ := readKrausK'_keeps_dh_dk_ne p.1 (fun m' _ ↦ m') (o', m') hne
            exact ⟨(hs c' hc' hc'L).1, by rw [hdk]; exact (hs c' hc' hc'L).2⟩
          let z_out := p.2 + ok'.getD 0
          let ρ2' := Window.retain (liftHwSet (A := QReg.of (U × E)) (freshHSet π W_tree p.1 z_out)) ρ2
          have hsupp2' : SupportedW W_tree (G + 1 + 1) ρ2' := supportedW_retain hsupp2 _
          have hclr2' : QuerySupportedOn (fun p : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2)
              (ClearFrom P roots W_tree u r.1 r.2 L (c + 1) w) ρ2'.matrix :=
            querySupportedOn_retain (A := QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) hclr2
          have hempty_h : ∀ q₁ q₂, ρ2'.matrix q₁ q₂ ≠ 0 → W_tree.1 z_out = none ∧ q₁.2.1.1 z_out = none ∧ q₂.2.1.1 z_out = none := by
            intro q₁ q₂ hne
            have hmem := querySupportedOn_retain_mem
              (A := QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
              (liftHwSet (A := QReg.of (U × E)) (freshHSet π W_tree p.1 z_out)) ρ2 q₁ q₂ hne
            exact ⟨hmem.1.1.1, hmem.1.1.2, hmem.2.1.2⟩
          let dH := readOptInst (X := QuantumBridge.X) (Z := QuantumBridge.Z) (QReg.of (U × E)) (.readH z_out fun m' _ ↦ m')
          have hdm_h := sum_diagMass_readOptInst_empty_le (A := QReg.of (U × E)) W_tree S7 hpb_h
            (.readH z_out fun m' _ ↦ m') rfl hsupp2' hempty_h
          have hwt_h : ∑ oh : Option QuantumBridge.X, wt (dH.post ρ2' oh) ≤ wt ρ2' := by
            simpa only [tsum_fintype] using tsum_wt_post_le dH ρ2'
          have hwt2' : wt ρ2' ≤ wt ρ2 := wt_retain_le _ ρ2
          have hdm2' : diagMass (liftHw (A := QReg.of (U × E)) B_sm) ρ2'.matrix ≤
              diagMass (liftHw (A := QReg.of (U × E)) B_sm) ρ2.matrix := diagMass_retain_le _ _ ρ2
          refine le_trans ?_ (add_le_add
            (ENNReal.rpow_le_rpow (add_le_add hdm2' (mul_le_mul_right hwt2' _)) (by norm_num))
            (mul_le_mul_right (ENNReal.rpow_le_rpow hwt2' (by norm_num)) _))
          refine (rpow_inv_two_sum_le_add_mul'
            (g := fun oh ↦ diagMass (liftHw (A := QReg.of (U × E)) B_sm) (dH.post ρ2' oh).matrix +
              ((rem : ℝ≥0∞) * cleanTryEps T_cap + C_inner) * wt (dH.post ρ2' oh))
            (w := fun oh ↦ wt (dH.post ρ2' oh)) (fun oh ↦ ?_) hwt_h).trans (add_le_add ?_ le_rfl)
          · let ρ3 := dH.post ρ2' oh
            have hsupp3 : SupportedW W_tree (G + 1 + 1 + 1) ρ3 := supportedW_readOptInst (.readH z_out fun m' _ ↦ m') rfl hsupp2' oh
            have hclr3 : QuerySupportedOn (fun p : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2)
                (ClearFrom P roots W_tree u r.1 r.2 L (c + 1) w) ρ3.matrix := by
              refine querySupportedOn_readOptInst (A := QReg.of (U × E)) (.readH z_out fun m' _ ↦ m')
                (fun o' m' s' s hne hs c' hc' hc'L ↦ ?_) hclr2' oh
              have hdk : s'.1.2.1 = s.1.2.1 := congrArg Prod.fst (readKrausH_keeps_dk_dk' z_out (fun m' _ ↦ m') (o', m') hne).1
              exact ⟨(hs c' hc' hc'L).1, by rw [hdk]; exact (hs c' hc' hc'L).2⟩
            let h_w := wordOf160 (truncate160 (p.1 + oh.getD 0))
            let digs := digitsOfWord h_w
            change (if digs.sum = T then K (some (R_w.toList, digs))
                  (optRetain (decide (sm (u, r.1) = .fresh)) (preSignGoodSet π P roots W_tree u r.1 x_c h_w) ρ3)
                else evalTries b cfgClean A_cap (decide (sm (u, r.1) = .fresh)) t₀ π P starts surr W_tree u r w E K rem (c + 1) ρ3) ^ (2⁻¹ : ℝ) ≤
              (diagMass (liftHw (A := QReg.of (U × E)) B_sm) ρ3.matrix +
                ((rem : ℝ≥0∞) * cleanTryEps T_cap + C_inner) * wt ρ3) ^ (2⁻¹ : ℝ) + C_rest * wt ρ3 ^ (2⁻¹ : ℝ)
            by_cases hsum : digs.sum = T
            · simp only [hsum, ↓reduceIte]
              let ρ3' := optRetain (decide (sm (u, r.1) = .fresh)) (preSignGoodSet π P roots W_tree u r.1 x_c h_w) ρ3
              have hsupp3' : SupportedW W_tree (G + 1 + 1 + 1) ρ3' := supportedW_optRetain _ _ hsupp3
              have hwt3' : wt ρ3' ≤ wt ρ3 := wt_optRetain_le _ _ ρ3
              have hdm3' : diagMass (liftHw (A := QReg.of (U × E))
                    {s | liveEv W_tree (TargetBad7 π xmssOut
                      (xmssTarget b t₀ π P starts surr (updateSlotMemo sm u r.1 r.2 (some (R_w.toList, digs))))) s}) ρ3'.matrix ≤
                  diagMass (liftHw (A := QReg.of (U × E)) B_sm) ρ3.matrix := by
                by_cases hfr : sm (u, r.1) = .fresh
                · simp only [ρ3', hfr, decide_true, optRetain, ↓reduceIte]
                  exact diagMass_retain_mono_of_subset
                    (fun q hq hmem ↦ preSignGoodSet_targetBad7_subset hP hfr hq hmem) ρ3
                · simp only [ρ3', hfr, decide_false, optRetain, Bool.false_eq_true, ↓reduceIte]
                  rw [xmssTarget_updateSlotMemo_of_not_fresh b t₀ π hP starts surr sm u r.1 r.2 _ hfr]
              refine (hK R_w h_w (G + 1 + 1 + 1) ρ3' hsupp3' (by omega)).trans ?_
              have hle1 : diagMass (liftHw (A := QReg.of (U × E))
                    {s | liveEv W_tree (TargetBad7 π xmssOut
                      (xmssTarget b t₀ π P starts surr (updateSlotMemo sm u r.1 r.2 (some (R_w.toList, digs))))) s}) ρ3'.matrix +
                    C_inner * wt ρ3' ≤
                  diagMass (liftHw (A := QReg.of (U × E)) B_sm) ρ3.matrix +
                    ((rem : ℝ≥0∞) * cleanTryEps T_cap + C_inner) * wt ρ3 := by
                calc _ ≤ diagMass (liftHw (A := QReg.of (U × E)) B_sm) ρ3.matrix + C_inner * wt ρ3 :=
                      add_le_add hdm3' (mul_le_mul_right hwt3' _)
                  _ ≤ _ := add_le_add le_rfl (mul_le_mul_left le_add_self _)
              exact add_le_add (ENNReal.rpow_le_rpow hle1 (by norm_num)) (mul_le_mul_right (ENNReal.rpow_le_rpow hwt3' (by norm_num)) _)
            · simp only [hsum, ↓reduceIte]
              exact evalTries_clean_target_rpow_le b L A_cap hL160 t₀ π hπ hS P hP starts surr W_tree sm u r w E T_cap G_cap hG_T C_inner C_rest K hK
                rem (c + 1) (G + 1 + 1 + 1) (by omega) (by omega) ρ3 hsupp3 hclr3
          · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            calc (∑ oh, diagMass (liftHw (A := QReg.of (U × E)) B_sm) (dH.post ρ2' oh).matrix) +
                  ((rem : ℝ≥0∞) * cleanTryEps T_cap + C_inner) * ∑ oh, wt (dH.post ρ2' oh)
                ≤ (diagMass (liftHw (A := QReg.of (U × E)) B_sm) ρ2'.matrix + ((2 : ℝ≥0∞) ^ 160)⁻¹ * wt ρ2') +
                  ((rem : ℝ≥0∞) * cleanTryEps T_cap + C_inner) * wt ρ2' :=
                    add_le_add hdm_h (mul_le_mul_right hwt_h _)
              _ = diagMass (liftHw (A := QReg.of (U × E)) B_sm) ρ2'.matrix +
                  (((2 : ℝ≥0∞) ^ 160)⁻¹ + ((rem : ℝ≥0∞) * cleanTryEps T_cap + C_inner)) * wt ρ2' := by ring
        · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          calc (∑ ok', diagMass (liftHw (A := QReg.of (U × E)) B_sm) (dK'.post ρ1' ok').matrix) +
                (((2 : ℝ≥0∞) ^ 160)⁻¹ + ((rem : ℝ≥0∞) * cleanTryEps T_cap + C_inner)) * ∑ ok', wt (dK'.post ρ1' ok')
              ≤ (diagMass (liftHw (A := QReg.of (U × E)) B_sm) ρ1'.matrix +
                  ((crossBound (dbGrade W_tree + (G + 1) + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) * wt ρ1') +
                (((2 : ℝ≥0∞) ^ 160)⁻¹ + ((rem : ℝ≥0∞) * cleanTryEps T_cap + C_inner)) * wt ρ1' :=
                  add_le_add hdm_k' (mul_le_mul_right hwt_k' _)
            _ ≤ (diagMass (liftHw (A := QReg.of (U × E)) B_sm) ρ1'.matrix +
                  ((crossBound T_cap : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) * wt ρ1') +
                (((2 : ℝ≥0∞) ^ 160)⁻¹ + ((rem : ℝ≥0∞) * cleanTryEps T_cap + C_inner)) * wt ρ1' := by
                  gcongr
            _ = diagMass (liftHw (A := QReg.of (U × E)) B_sm) ρ1'.matrix +
                (((crossBound T_cap : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ + ((2 : ℝ≥0∞) ^ 160)⁻¹) +
                  ((rem : ℝ≥0∞) * cleanTryEps T_cap + C_inner)) * wt ρ1' := by ring
      · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        calc (∑ ok, diagMass (liftHw (A := QReg.of (U × E)) B_sm) (dK.post ρ ok).matrix) +
              (((crossBound T_cap : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ + ((2 : ℝ≥0∞) ^ 160)⁻¹) +
                ((rem : ℝ≥0∞) * cleanTryEps T_cap + C_inner)) * ∑ ok, wt (dK.post ρ ok)
            ≤ (diagMass (liftHw (A := QReg.of (U × E)) B_sm) ρ.matrix +
                ((crossBound (dbGrade W_tree + G + 1) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) * wt ρ) +
              (((crossBound T_cap : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ + ((2 : ℝ≥0∞) ^ 160)⁻¹) +
                ((rem : ℝ≥0∞) * cleanTryEps T_cap + C_inner)) * wt ρ :=
                add_le_add hdm_k (mul_le_mul_right hwt_k _)
          _ ≤ (diagMass (liftHw (A := QReg.of (U × E)) B_sm) ρ.matrix +
                ((crossBound T_cap : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) * wt ρ) +
              (((crossBound T_cap : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ + ((2 : ℝ≥0∞) ^ 160)⁻¹) +
                ((rem : ℝ≥0∞) * cleanTryEps T_cap + C_inner)) * wt ρ := by
                gcongr
          _ = diagMass (liftHw (A := QReg.of (U × E)) B_sm) ρ.matrix +
              (((rem + 1 : ℕ) : ℝ≥0∞) * cleanTryEps T_cap + C_inner) * wt ρ := by
                simp only [Nat.cast_add, Nat.cast_one, cleanTryEps]; ring

/-- Cauchy–Schwarz for this round and its continuation, with their actual slot budgets. -/
private theorem cleanLayerAmp_step (T : ℕ) {q slots m : ℕ} (hq : 1 ≤ q) (hm : m ≤ slots) :
    cleanLayerAmp m T + cleanLayerAmp ((q - 1) * (slots - m)) T ≤
      cleanLayerAmp (q * slots) T := by
  have hcs := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin 2))
    (f := ![(1 : ℝ), ↑(q - 1 : ℕ)]) (g := ![(m : ℝ), ↑(slots - m : ℕ)])
    (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)
  have hd : 1 + ((q - 1 : ℕ) : ℝ) = q := by exact_mod_cast Nat.add_sub_of_le hq
  have hw : (m : ℝ) + ((slots - m : ℕ) : ℝ) = slots := by exact_mod_cast Nat.add_sub_of_le hm
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sqrt_one,
    one_mul, hd, hw] at hcs
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (Nat.cast_nonneg _)] at hcs
  have h : (m : ℝ≥0∞) ^ (2⁻¹ : ℝ) + (((q - 1) * (slots - m) : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤
      ((q * slots : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simpa only [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_mul, Real.sqrt_eq_rpow,
      one_div] using hcs
  unfold cleanLayerAmp
  generalize (48 * ((2 : ℝ≥0∞) ^ 160)⁻¹) = R₁
  generalize (2496 * ((crossBound T : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) = R₂
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  set x := R₁ ^ (2⁻¹ : ℝ)
  set y := R₂ ^ (2⁻¹ : ℝ)
  calc _ = ((m : ℝ≥0∞) ^ (2⁻¹ : ℝ) + (((q - 1) * (slots - m) : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ)) * x +
        6 * (((m : ℝ≥0∞) ^ (2⁻¹ : ℝ) + (((q - 1) * (slots - m) : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ)) * y) := by
          ring
    _ ≤ ((q * slots : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) * x + 6 * (((q * slots : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) * y) := by
          gcongr
    _ = _ := by ring

private theorem evalRun_clean_target_aux (b : Fin (H + 1)) {n : ℕ} {α : Type} (L A_cap : ℕ) (hL160 : L ≤ 2 ^ 160)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (hπ : PermGood π 18) (hS : SparseLines π)
    (P : Fin n → Word) (hP : GoodP P) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z) (T_cap : ℕ) :
    let F_clean : Option α → SlotMemo n →
        SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞ :=
      fun oa sm σ ↦ match oa with
        | none => 0
        | some _ => diagMass (liftHw (A := U)
            {s | liveEv W_tree (TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr sm)) s}) σ.matrix
    ∀ {B : QReg} (x : QuantumComp LocalSig.instruments.{0} (spec Rpm n) (QuantumComp₂.Leaf U (Option α)) B)
      (q slots s G : ℕ),
      IFreeM.IsChargeBound x (charge directPort) q →
      IFreeM.IsChargeBound x (charge slotPort) slots →
      IFreeM.IsChargeBound x (charge signPort) s →
      dbGrade W_tree + G + 6 * slots + 3 * s * L + 1 ≤ T_cap →
      ∀ (sm : SlotMemo n) (ρ : SubState (QReg.of (B × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
        SupportedW W_tree G ρ →
        evalRun b cfgClean L A_cap t₀ π P starts surr W_tree F_clean x sm ρ ^ (2⁻¹ : ℝ) ≤
          (diagMass (liftHw (A := B)
              {s | liveEv W_tree (TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr sm)) s}) ρ.matrix +
            ((s * L : ℕ) : ℝ≥0∞) * cleanTryEps T_cap * wt ρ) ^ (2⁻¹ : ℝ) +
          cleanLayerAmp (q * slots) T_cap * wt ρ ^ (2⁻¹ : ℝ) := by
  intro F_clean B x
  induction x using IFreeM.inductionOn with
  | pure A v =>
      intro q slots s G _ _ _ _ sm ρ _
      rcases v with ⟨hEq, oa⟩; subst hEq
      cases oa with
      | none =>
          change (0 : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤ _
          rw [ENNReal.zero_rpow_of_pos (by norm_num)]
          exact zero_le
      | some a =>
          change diagMass (liftHw (A := U)
            {s | liveEv W_tree (TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr sm)) s}) ρ.matrix ^ (2⁻¹ : ℝ) ≤ _
          exact (ENNReal.rpow_le_rpow le_self_add (by norm_num)).trans le_self_add
  | liftBind B cmd next ih =>
      intro q slots s G hq hw hs hT sm ρ hsupp
      have hq' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hq
      have hw' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hw
      have hs' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hs
      let B_sm : Set (HwReg QuantumBridge.X QuantumBridge.Z M0) :=
        {s | liveEv W_tree (TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr sm)) s}
      cases cmd with
      | prim op =>
          rcases op with ⟨Ω, nextO, ins⟩
          let dF : DSubInstrument (QReg.of (B × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) Ω
              (fun ω ↦ (QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))).carrier) :=
            ins.frame (QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))
          have hwt := tsum_wt_post_le (A := QReg.of (B × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
            (Y := fun ω ↦ QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) dF ρ
          have hdm := tsum_diagMass_frame_le_poly ins B_sm ρ
          refine (rpow_inv_two_tsum_le_add_mul'
            (g := fun ω ↦ diagMass (liftHw (A := nextO ω) B_sm) (dF.post ρ ω).matrix +
              ((s * L : ℕ) : ℝ≥0∞) * cleanTryEps T_cap *
                wt (A := QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) (dF.post ρ ω))
            (w := fun ω ↦ wt (A := QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) (dF.post ρ ω))
            (fun ω ↦ ih ⟨ω⟩ q slots s G
              (by simpa [charge, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hq'.2 ⟨ω⟩)
              (by simpa [charge, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hw'.2 ⟨ω⟩)
              (by simpa [charge, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hs'.2 ⟨ω⟩)
              hT sm (dF.post ρ ω) (supportedW_frame ins hsupp ω)) hwt).trans (add_le_add ?_ le_rfl)
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          rw [tsum_add, ENNReal.tsum_mul_left]
          exact add_le_add hdm (mul_le_mul_right hwt _)
      | query i E ℓ =>
          cases i with
          | direct batch =>
              obtain ⟨m, d⟩ := batch
              have hq1 : 1 ≤ q := by simpa [charge, directPort] using hq'.1
              have hq_next : IFreeM.IsChargeBound (next ⟨()⟩) (charge directPort) (q - 1) := by
                simpa [charge, directPort, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hq'.2 ⟨()⟩
              have hm : m ≤ slots := by simpa [charge, slotPort, workPort] using hw'.1
              have hw_next : IFreeM.IsChargeBound (next ⟨()⟩) (charge slotPort) (slots - m) := by
                simpa [charge, slotPort, workPort, QuantumComp.toIPFunctor, QuantumComp.onDown,
                  QuantumComp.Cmd.next] using hw'.2 ⟨()⟩
              have hs_next : IFreeM.IsChargeBound (next ⟨()⟩) (charge signPort) s := by
                simpa [charge, signPort, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hs'.2 ⟨()⟩
              have hT' : dbGrade W_tree + (G + 6 * m) + 6 * (slots - m) + 3 * s * L + 1 ≤ T_cap := by
                omega
              let blk := layerBlock Unit Unit π d E ℓ
              let A' := QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E)
              let ρ' : SubState (QReg.of (A' × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) :=
                (((mixR QuantumBridge.X QuantumBridge.Z m0).run .instruments blk).post
                  ρ ⟨A', ⟨rfl, ()⟩⟩)
              have hih := ih ⟨()⟩ (q - 1) (slots - m) s (G + 6 * m) hq_next hw_next hs_next hT' sm ρ'
                (supportedW_layerBlock π d E ℓ hsupp)
              have hwt' : wt (A := QReg.of (A' × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) ρ' ≤
                  wt (A := QReg.of (B × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) ρ :=
                wt_layerBlock_le π d E ℓ ρ
              have hlay : diagMass (liftHw (A := QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E)) B_sm) ρ'.matrix ^ (2⁻¹ : ℝ) ≤
                  diagMass (liftHw (A := B) B_sm) ρ.matrix ^ (2⁻¹ : ℝ) + cleanLayerAmp m T_cap * wt ρ ^ (2⁻¹ : ℝ) := by
                have h0 := rpow_diagMass_layerBlock_le b (t₀ := t₀) hπ hS P starts surr W_tree sm d E ℓ hsupp
                refine h0.trans (add_le_add le_rfl ?_)
                have hT_lay : dbGrade W_tree + G + 6 * m + 1 ≤ T_cap := by
                  omega
                have hmono := cleanLayerAmp_mono (m := m) hT_lay
                exact mul_le_mul_left hmono _
              have hshift := rpow_add_le_of_rpow_le_add (b := ((s * L : ℕ) : ℝ≥0∞) * cleanTryEps T_cap * wt ρ) hlay
              have h1 : (diagMass (liftHw (A := QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E)) B_sm) ρ'.matrix +
                    ((s * L : ℕ) : ℝ≥0∞) * cleanTryEps T_cap * wt ρ') ^ (2⁻¹ : ℝ) ≤
                  (diagMass (liftHw (A := B) B_sm) ρ.matrix +
                    ((s * L : ℕ) : ℝ≥0∞) * cleanTryEps T_cap * wt ρ) ^ (2⁻¹ : ℝ) +
                  cleanLayerAmp m T_cap * wt ρ ^ (2⁻¹ : ℝ) :=
                (ENNReal.rpow_le_rpow (add_le_add le_rfl (mul_le_mul_right hwt' _)) (by norm_num)).trans hshift
              have h2 : cleanLayerAmp ((q - 1) * (slots - m)) T_cap * wt ρ' ^ (2⁻¹ : ℝ) ≤
                  cleanLayerAmp ((q - 1) * (slots - m)) T_cap * wt ρ ^ (2⁻¹ : ℝ) :=
                mul_le_mul_right (ENNReal.rpow_le_rpow hwt' (by norm_num)) _
              calc evalRun b cfgClean L A_cap t₀ π P starts surr W_tree F_clean (IFreeM.liftBind (.query (.direct ⟨m, d⟩) E ℓ) next) sm ρ ^ (2⁻¹ : ℝ)
                  ≤ (diagMass (liftHw (A := QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E)) B_sm) ρ'.matrix +
                      ((s * L : ℕ) : ℝ≥0∞) * cleanTryEps T_cap * wt ρ') ^ (2⁻¹ : ℝ) +
                    cleanLayerAmp ((q - 1) * (slots - m)) T_cap * wt ρ' ^ (2⁻¹ : ℝ) := hih
                _ ≤ ((diagMass (liftHw (A := B) B_sm) ρ.matrix +
                      ((s * L : ℕ) : ℝ≥0∞) * cleanTryEps T_cap * wt ρ) ^ (2⁻¹ : ℝ) +
                    cleanLayerAmp m T_cap * wt ρ ^ (2⁻¹ : ℝ)) +
                    cleanLayerAmp ((q - 1) * (slots - m)) T_cap * wt ρ ^ (2⁻¹ : ℝ) := add_le_add h1 h2
                _ ≤ _ := by
                    rw [add_assoc, ← add_mul]
                    exact add_le_add le_rfl (mul_le_mul_left (cleanLayerAmp_step T_cap hq1 hm) _)
          | sign u r =>
              have hs1 : 1 ≤ s := by simpa [charge, signPort] using hs'.1
              have hq_next (ans : Resp) : IFreeM.IsChargeBound (next ⟨ans⟩) (charge directPort) q := by
                simpa [charge, directPort, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hq'.2 ⟨ans⟩
              have hw_next (ans : Resp) : IFreeM.IsChargeBound (next ⟨ans⟩) (charge slotPort) slots := by
                simpa [charge, slotPort, workPort, QuantumComp.toIPFunctor, QuantumComp.onDown,
                  QuantumComp.Cmd.next] using hw'.2 ⟨ans⟩
              have hs_next (ans : Resp) : IFreeM.IsChargeBound (next ⟨ans⟩) (charge signPort) (s - 1) := by
                simpa [charge, signPort, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hs'.2 ⟨ans⟩
              let roots := fun u' ↦ rootVal b (spongePerm t₀ π) (P u') (starts u') (surr u')
              let ρ0 : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) :=
                ((SubInstrument.relabel (B := QReg.of (U × E)) ℓ).frame
                  (QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))).post ρ ()
              have hwt0 : wt (A := QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) ρ0 =
                  wt (A := QReg.of (B × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) ρ :=
                wt_relabel_eq (B := QReg.of (U × E)) (D := QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)) ℓ ρ
              have hdm0 : diagMass (liftHw (A := QReg.of (U × E)) B_sm) ρ0.matrix =
                  diagMass (liftHw (A := B) B_sm) ρ.matrix :=
                diagMass_relabel_eq_poly (B := QReg.of (U × E)) ℓ B_sm ρ
              have hsupp0 : SupportedW W_tree G ρ0 := supportedW_relabel (B := QReg.of (U × E)) ℓ hsupp
              change (avg fun w : Word ↦
                  evalTries b cfgClean A_cap (decide (sm (u, r.1) = .fresh)) t₀ π P starts surr W_tree u r w E
                    (fun res ρ_end ↦ evalRun b cfgClean L A_cap t₀ π P starts surr W_tree F_clean
                      (next ⟨res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2⟩)
                      (updateSlotMemo sm u r.1 r.2 res) ρ_end)
                    L 0 (Window.retain (liftHwSet (A := QReg.of (U × E)) (clearWindowSet P roots W_tree u r.1 r.2 L w)) ρ0)) ^ (2⁻¹ : ℝ) ≤ _
              have hper_w (w : Word) :
                  evalTries b cfgClean A_cap (decide (sm (u, r.1) = .fresh)) t₀ π P starts surr W_tree u r w E
                    (fun res ρ_end ↦ evalRun b cfgClean L A_cap t₀ π P starts surr W_tree F_clean
                      (next ⟨res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2⟩)
                      (updateSlotMemo sm u r.1 r.2 res) ρ_end)
                    L 0 (Window.retain (liftHwSet (A := QReg.of (U × E)) (clearWindowSet P roots W_tree u r.1 r.2 L w)) ρ0) ^ (2⁻¹ : ℝ) ≤
                  (diagMass (liftHw (A := B) B_sm) ρ.matrix +
                    ((s * L : ℕ) : ℝ≥0∞) * cleanTryEps T_cap * wt ρ) ^ (2⁻¹ : ℝ) +
                  cleanLayerAmp (q * slots) T_cap * wt ρ ^ (2⁻¹ : ℝ) := by
                let ρ0' := Window.retain (liftHwSet (A := QReg.of (U × E)) (clearWindowSet P roots W_tree u r.1 r.2 L w)) ρ0
                have hsupp0' : SupportedW W_tree G ρ0' := supportedW_retain hsupp0 _
                have hclr0' : QuerySupportedOn (fun p : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2)
                    (ClearFrom P roots W_tree u r.1 r.2 L 0 w) ρ0'.matrix := fun q₁ q₂ hne ↦ by
                  have hmem := querySupportedOn_retain_mem
                    (A := QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
                    (liftHwSet (A := QReg.of (U × E)) (clearWindowSet P roots W_tree u r.1 r.2 L w)) ρ0 q₁ q₂ hne
                  exact ⟨fun c _ hcL ↦ hmem.1 c hcL, fun c _ hcL ↦ hmem.2 c hcL⟩
                have hT_tries : dbGrade W_tree + (G + 3 * L) + 1 ≤ T_cap := by
                  have h1 := Nat.sub_add_cancel hs1; nlinarith
                have htr := evalTries_clean_target_rpow_le b L A_cap hL160 t₀ π hπ hS P hP starts surr W_tree sm u r w E
                  T_cap (G + 3 * L) hT_tries (((s - 1) * L : ℕ) * cleanTryEps T_cap) (cleanLayerAmp (q * slots) T_cap)
                  (fun res ρ_end ↦ evalRun b cfgClean L A_cap t₀ π P starts surr W_tree F_clean
                    (next ⟨res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2⟩)
                    (updateSlotMemo sm u r.1 r.2 res) ρ_end)
                  (fun R_w h_w G_end σ hsupp_e hG_e ↦ by
                    have hT_next : dbGrade W_tree + G_end + 6 * slots + 3 * (s - 1) * L + 1 ≤ T_cap := by
                      have h1 := Nat.sub_add_cancel hs1; nlinarith
                    exact ih ⟨some (assembleSig b t₀ π P starts surr u r.1 R_w.toList (digitsOfWord h_w))⟩
                      q slots (s - 1) G_end (hq_next _) (hw_next _) (hs_next _) hT_next
                      (updateSlotMemo sm u r.1 r.2 (some (R_w.toList, digitsOfWord h_w))) σ hsupp_e)
                  L 0 G (by omega) (by omega) ρ0' hsupp0' hclr0'
                have hsL_eq : (L : ℝ≥0∞) * cleanTryEps T_cap + (((s - 1) * L : ℕ) : ℝ≥0∞) * cleanTryEps T_cap =
                    ((s * L : ℕ) : ℝ≥0∞) * cleanTryEps T_cap := by
                  rw [← add_mul, ← Nat.cast_add]; congr 2
                  have h1 := Nat.sub_add_cancel hs1; nlinarith
                have hwt0' : wt ρ0' ≤ wt ρ := (wt_retain_le _ ρ0).trans_eq hwt0
                have hdm0' : diagMass (liftHw (A := QReg.of (U × E)) B_sm) ρ0'.matrix ≤
                    diagMass (liftHw (A := B) B_sm) ρ.matrix := (diagMass_retain_le _ _ ρ0).trans_eq hdm0
                rw [hsL_eq] at htr
                exact htr.trans (add_le_add
                  (ENNReal.rpow_le_rpow (add_le_add hdm0' (mul_le_mul_right hwt0' _)) (by norm_num))
                  (mul_le_mul_right (ENNReal.rpow_le_rpow hwt0' (by norm_num)) _))
              have hsq : ∀ w : Word,
                  evalTries b cfgClean A_cap (decide (sm (u, r.1) = .fresh)) t₀ π P starts surr W_tree u r w E
                    (fun res ρ_end ↦ evalRun b cfgClean L A_cap t₀ π P starts surr W_tree F_clean
                      (next ⟨res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2⟩)
                      (updateSlotMemo sm u r.1 r.2 res) ρ_end)
                    L 0 (Window.retain (liftHwSet (A := QReg.of (U × E)) (clearWindowSet P roots W_tree u r.1 r.2 L w)) ρ0) ≤
                  ((diagMass (liftHw (A := B) B_sm) ρ.matrix +
                    ((s * L : ℕ) : ℝ≥0∞) * cleanTryEps T_cap * wt ρ) ^ (2⁻¹ : ℝ) +
                   cleanLayerAmp (q * slots) T_cap * wt ρ ^ (2⁻¹ : ℝ)) ^ 2 := fun w ↦ by
                have h2 := ENNReal.rpow_le_rpow (hper_w w) (by norm_num : (0 : ℝ) ≤ 2)
                rwa [← ENNReal.rpow_mul, show (2⁻¹ : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
                    ENNReal.rpow_two] at h2
              have havg := (avg_mono hsq).trans_eq (avg_const _)
              have hr := ENNReal.rpow_le_rpow havg (by norm_num : (0 : ℝ) ≤ 2⁻¹)
              rwa [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * 2⁻¹ = 1 by norm_num, ENNReal.rpow_one] at hr

end CleanTargetBound

/-! ## Section 3: Run-2 master bound and combined `detachedWinGood_le` -/

section CombinedBound

/-- Run-2 amplitude upper bound (for fixed `GoodPerm π`, `GoodP P`, `Good7`, `DistinctChains`)
using `W_max := n * (254 * 2 ^ H)` and `T_ver := W_max + 6 * slots + 3 * s * ATTEMPTS + verReads + 1`. -/
noncomputable def run2Amp (n slots q s : ℕ) : ℝ≥0∞ :=
  let L := Spec.Gen.triesBound
  let W_max := n * (254 * 2 ^ H)
  let T_tot := W_max + 6 * slots + 3 * s * ATTEMPTS
  let T_ver := T_tot + verReads + 1
  verErr T_ver +
  (((L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ * ((W_max : ℝ≥0∞) + ((6 * slots : ℕ) : ℝ≥0∞))) ^ (2⁻¹ : ℝ) +
   ((s * L : ℝ≥0∞) * (((36 * T_tot : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ^ (2⁻¹ : ℝ) +
   ((s * L : ℝ≥0∞) * (((2 * T_tot : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ^ (2⁻¹ : ℝ) +
   ((((W_max : ℝ≥0∞) + ((6 * slots + s * L : ℕ) : ℝ≥0∞)) * (Spec.Gen.codeWords : ℝ≥0∞)⁻¹ +
     (s : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ)) +
  (((s * L : ℕ) : ℝ≥0∞) * cleanTryEps T_ver) ^ (2⁻¹ : ℝ) +
  cleanLayerAmp (q * slots) T_ver

private theorem diagMass_initAt_treeHw_eq_zero (b : Fin (H + 1)) {n : ℕ}
    {t₀ : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {P : Fin n → Word} (hP : GoodP P) {starts : Fin n → Idx → Fin V → Word}
    {surr : Fin n → Fin H → Word}
    (hG : Good7 π (treeHw b π P starts surr t₀).toDbs) :
    let W_tree := treeHw b π P starts surr t₀
    diagMass (liftHw (A := U)
        {s | liveEv W_tree (TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr (initSlotMemo n))) s})
      ((SubState.basis ()).prod (initAt W_tree)).matrix = 0 := by
  classical
  dsimp only
  let W_tree := treeHw b π P starts surr t₀
  let B0 : Set (HwReg QuantumBridge.X QuantumBridge.Z M0) :=
    {s | liveEv W_tree (TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr (initSlotMemo n))) s}
  have hnot : ((Database.empty, Database.empty, Database.empty), W_tree, m0) ∉ B0 := by
    intro hmem
    have hbad : union W_tree (Database.empty, Database.empty, Database.empty) ∈
        TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr (initSlotMemo n)) := hmem
    rw [union_dbEmpty_poly] at hbad
    exact not_mem_targetBad7_treeHw hP hG hbad
  unfold diagMass
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases hp : p = ((), ((Database.empty, Database.empty, Database.empty), W_tree, m0))
  · subst hp
    rw [Set.indicator_of_notMem (show ((), ((Database.empty, Database.empty, Database.empty), W_tree, m0)) ∉ liftHw (A := U) B0 from hnot)]
  · have h0 : ((SubState.basis ()).prod (initAt W_tree)).matrix p p = 0 := by
      have hsupp := supportedW_initAt W_tree
      by_contra hne
      have hs := (hsupp p p hne).1
      have hdb0 : p.2.1 = (Database.empty, Database.empty, Database.empty) :=
        dbEmpty_of_dbGrade_eq_zero (Nat.le_zero.mp hs.2.2)
      exact hp (Prod.ext (Subsingleton.elim _ _) (Prod.ext hdb0 (Prod.ext hs.1 hs.2.1)))
    by_cases hmem : p ∈ liftHw (A := U) B0
    · rw [Set.indicator_of_mem hmem, h0, Complex.zero_re, ENNReal.ofReal_zero]
    · rw [Set.indicator_of_notMem hmem]

private theorem evalDist₂_strip_eq_pruneOutOfRange (b : Fin (H + 1)) {n : ℕ}
    (O : QuantumRuntime (directSpec Rpm)) (sign : Fin n → Req → QuantumGame.Resp)
    (hnone : ∀ u r, 2 ^ b.val ≤ r.1.val → sign u r = none)
    (x : QComp (spec Rpm n) U U (Forgery n)) (E : Set (Output n)) :
    let _ : MeasurableSpace (Output n) := ⊤
    (runtimeOf O sign).evalDist₂ .instruments (logged x) (SubState.basis ())
        {o | (o.1, stripOutOfRangeLog b o.2) ∈ E} =
      (runtimeOf O sign).evalDist₂ .instruments (logged (pruneOutOfRange b x)) (SubState.basis ()) E := by
  dsimp only
  let _ : MeasurableSpace (Output n) := ⊤
  let _ : MeasurableSpace (Σ u, QuantumComp₂.Leaf U (Output n) u) := ⊤
  let x0 : QuantumComp LocalSig.instruments (spec Rpm n) (QuantumComp₂.Leaf U (Forgery n)) U := x
  have h := evalDistMap_logSigns_strip_eq_pruneOutOfRange b O sign hnone E x0 []
    ((SubState.basis ()).prod O.init)
  have hnil : stripOutOfRangeLog b ([] : Log n) = [] := rfl
  rw [hnil] at h
  let e : Output n ≃ Σ u, QuantumComp₂.Leaf U (Output n) u :=
    { toFun := fun o ↦ ⟨U, ⟨rfl, o⟩⟩
      invFun := fun p ↦ p.2.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨u, ⟨hEq, o⟩⟩ ↦ by subst hEq; rfl }
  have hconv (prog : QuantumComp LocalSig.instruments (spec Rpm n) (QuantumComp₂.Leaf U (Output n)) U)
      (S : Set (Output n)) :
      (runtimeOf O sign).evalDist₂ .instruments prog (SubState.basis ()) S =
        ((runtimeOf O sign).run .instruments prog).outcomeMeasure
          ((SubState.basis ()).prod O.init) {p | p.2.2 ∈ S} := by
    unfold QuantumRuntime.evalDist₂
    rw [DSubInstrument.outcomeMeasure_apply _ _ MeasurableSpace.measurableSet_top,
        DSubInstrument.outcomeMeasure_apply _ _ MeasurableSpace.measurableSet_top]
    exact Equiv.tsum_eq e fun p ↦
      ENNReal.ofReal ((((runtimeOf O sign).run .instruments prog).branch p
        ((SubState.basis ()).prod O.init).matrix).trace.re) *
      ({q | q.2.2 ∈ S} : Set _).indicator 1 p
  exact (hconv (logged x0) _).trans (h.trans (hconv (logged (pruneOutOfRange b x0)) E).symm)

/-- Fixed-`W_tree` Run-2 bound for any `GoodPerm π`, `GoodP P`, `Good7 π W_tree.toDbs`, and
`DistinctChains b (spongePerm t₀ π) P starts`. -/
private theorem fixed_treeHw_run2_bound (b : Fin (H + 1)) {n slots q s : ℕ}
    (a : Adversary Rpm n) (ha : Bounded Sigma.fst a q slots s)
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)} (hπ : GoodPerm π)
    {P : Fin n → Word} (hP : GoodP P) {starts : Fin n → Idx → Fin V → Word}
    {surr : Fin n → Fin H → Word}
    {t₀ : Triple QuantumBridge.X QuantumBridge.Z}
    (hG : Good7 π (treeHw b π P starts surr t₀).toDbs)
    (hDC : DistinctChains b (spongePerm t₀ π) P starts) :
    let _ : MeasurableSpace (Output n) := ⊤
    let W_tree := treeHw b π P starts surr t₀
    (avg fun R0 : Fin n → Idx → Msg → Word ↦
      avg fun t : ConsistentT QuantumBridge.X QuantumBridge.Z W_tree ↦
        lawOf (unitaryOracle (rpmPAct (spongeViewInv (spongePerm t.val π))))
          (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t.val π))) a
          {o | Wins (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t.val π))) o ∧
               ¬UnopenedChainHit b (spongePerm t.val π) (P, starts, surr, R0) o}) ≤
      (run2Amp n slots q s) ^ 2 := by
  let _ : MeasurableSpace (Output n) := ⊤
  let W_tree := treeHw b π P starts surr t₀
  let pk₀ : Fin n → PK := fun u ↦ (P u).toList ++ (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)).toList
  let x := pruneOutOfRange b (a pk₀)
  have hvalid : OnlyValidSign b x := onlyValidSign_pruneOutOfRange b (a pk₀)
  have hvalid_log : OnlyValidSign b (logged x) := onlyValidSign_logSigns b x [] hvalid
  have hq : IFreeM.IsChargeBound x (charge directPort) q :=
    isChargeBound_pruneOutOfRange_direct b (fun _ ↦ 1) (a pk₀) q (ha pk₀).1
  have hw : IFreeM.IsChargeBound x (charge slotPort) slots :=
    isChargeBound_pruneOutOfRange_direct b Sigma.fst (a pk₀) slots (ha pk₀).2.1
  have hs : IFreeM.IsChargeBound x (charge signPort) s :=
    isChargeBound_pruneOutOfRange_sign b (a pk₀) s (ha pk₀).2.2
  have hq_log : IFreeM.IsChargeBound (logged x) (charge directPort) q :=
    Compare.isChargeBound_logSigns _ _ _ [] hq
  have hw_log : IFreeM.IsChargeBound (logged x) (charge slotPort) slots :=
    Compare.isChargeBound_logSigns _ _ _ [] hw
  have hs_log : IFreeM.IsChargeBound (logged x) (charge signPort) s :=
    Compare.isChargeBound_logSigns _ _ _ [] hs
  -- Step 1: On every `(R0, t : ConsistentT W_tree)`, `pk_t = pk₀`, out-of-range signs return `none`,
  -- and `Wins ∧ ¬UnopenedChainHit` on `o` implies `verPred = true` on `(o.1, stripOutOfRangeLog b o.2)`
  have hstep1 (R0 : Fin n → Idx → Msg → Word) (t : ConsistentT QuantumBridge.X QuantumBridge.Z W_tree) :
      lawOf (unitaryOracle (rpmPAct (spongeViewInv (spongePerm t.val π))))
        (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t.val π))) a
        {o | Wins (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t.val π))) o ∧
             ¬UnopenedChainHit b (spongePerm t.val π) (P, starts, surr, R0) o} ≤
      (runtimeOf (unitaryOracle (rpmPAct (spongeViewInv (spongePerm t.val π))))
        (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t.val π))).sign).evalDist₂
        .instruments (logged x) (SubState.basis ()) {o | verPred b t₀ π P starts surr t.val o = true} := by
    have hact_root : IsActiveNode b H 0 := by
      by_cases hbh : b.val = H
      · left; exact ⟨by omega, by simp [hbh]⟩
      · right; have := b.isLt; exact ⟨by omega, le_rfl, rfl⟩
    have hpk : (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t.val π))).pk = pk₀ := by
      funext u
      have hrt := (treeHw_vals_eq t.consistent u).2 H 0 (Or.inl hact_root)
      simp only [detachedHonest, pk₀]
      rw [(runFixed_treeFromStarts_eq b (spongeViewInv (spongePerm t.val π)) (P u) (starts u) (surr u)).1,
          spongeView_spongeViewInv]
      exact congrArg (fun r : Word ↦ (P u).toList ++ r.toList) hrt
    have hnone : ∀ u r, 2 ^ b.val ≤ r.1.val →
        (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t.val π))).sign u r = none := by
      intro u r hge
      simp only [detachedHonest, detachedSign, hge, ↓reduceIte]
      rfl
    have hmono := lawOf_mono_of_genuine
      (unitaryOracle (rpmPAct (spongeViewInv (spongePerm t.val π))))
      (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t.val π))) a
      (E₁ := {o | Wins (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t.val π))) o ∧
                  ¬UnopenedChainHit b (spongePerm t.val π) (P, starts, surr, R0) o})
      (E₂ := {o | verPred b t₀ π P starts surr t.val (o.1, stripOutOfRangeLog b o.2) = true})
      (fun o ⟨hwin, hnoU⟩ hgen ↦ by
        have hgen' : ∀ entry ∈ stripOutOfRangeLog b o.2, entry.2 =
            (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t.val π))).sign entry.1.1 entry.1.2 :=
          fun entry hent ↦ hgen entry (List.mem_of_mem_filter hent)
        have hwin' : Wins (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t.val π)))
            (o.1, stripOutOfRangeLog b o.2) := by
          refine ⟨hwin.1, ?_, ?_⟩
          · exact hwin.2.1.sublist ((List.filter_sublist.filter _).map _)
          · rintro ⟨x, hx, h1, h2, h3⟩
            exact hwin.2.2 ⟨x, List.mem_of_mem_filter hx, h1, h2, h3⟩
        have hnoU' : ¬UnopenedChainHit b (spongePerm t.val π) (P, starts, surr, R0)
            (o.1, stripOutOfRangeLog b o.2) := by
          rintro ⟨he_lt, i, d, hval, hall⟩
          apply hnoU
          refine ⟨he_lt, i, d, hval, fun entry hent hu he sig_s hsig ↦ ?_⟩
          have hent' : entry ∈ stripOutOfRangeLog b o.2 :=
            List.mem_filter.mpr ⟨hent, by simp [he, he_lt]⟩
          exact hall entry hent' hu he sig_s hsig
        exact verPred_eq_true_of_win_not_unopened b t.consistent hDC (o.1, stripOutOfRangeLog b o.2)
          hgen' hwin' hnoU')
    refine hmono.trans_eq ?_
    unfold lawOf
    rw [hpk]
    exact evalDist₂_strip_eq_pruneOutOfRange b _ _ hnone (a pk₀)
      {o | verPred b t₀ π P starts surr t.val o = true}
  -- Step 2: Apply `window_clean_bound_hle_uncut` with `post := verSuffix` and `g := verPred`
  let ρ₀ : SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) :=
    (SubState.basis ()).prod (initAt W_tree)
  let x' := memoAbort (logged x) (fun _ ↦ none)
  let L := Spec.Gen.triesBound
  let postOpt : Option (Output n) → QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit) U U Bool :=
    fun oo ↦ match oo with
      | none => IFreeM.pure ⟨rfl, true⟩
      | some o => verSuffix b t₀ π P starts surr o
  let F_uncut : Option (Output n) → SlotMemo n →
      SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞ :=
    fun oo _ σ ↦ wt (A := QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
      (((mixR QuantumBridge.X QuantumBridge.Z m0).run .instruments (postOpt oo)).post σ ⟨U, ⟨rfl, true⟩⟩)
  let F_target : Option (Output n) → SlotMemo n →
      SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞ :=
    fun oo sm σ ↦ match oo with
      | none => wt σ
      | some _ => diagMass (liftHw (A := U)
          {s | liveEv W_tree (TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr sm)) s}) σ.matrix
  let F_clean : Option (Output n) → SlotMemo n →
      SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞ :=
    fun oo sm σ ↦ match oo with
      | none => 0
      | some _ => diagMass (liftHw (A := U)
          {s | liveEv W_tree (TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr sm)) s}) σ.matrix
  have h2 := window_clean_bound_hle_uncut (α := Output n) b t₀ π P starts surr (logged x) hvalid_log
    (verSuffix b t₀ π P starts surr) (verPred b t₀ π P starts surr)
    (fun o ↦ onlyPorts_verSuffix b t₀ π P starts surr o)
    (fun t o ↦ detOn_verSuffix b t₀ t.val π P starts surr o)
  have h12_1 : (avg fun R0 : Fin n → Idx → Msg → Word ↦
        avg fun t : ConsistentT QuantumBridge.X QuantumBridge.Z W_tree ↦
          lawOf (unitaryOracle (rpmPAct (spongeViewInv (spongePerm t.val π))))
            (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t.val π))) a
            {o | Wins (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t.val π))) o ∧
                 ¬UnopenedChainHit b (spongePerm t.val π) (P, starts, surr, R0) o}) ≤
      (avg fun R0 : Fin n → Idx → Msg → Word ↦
        avg fun t : ConsistentT QuantumBridge.X QuantumBridge.Z W_tree ↦
          (runtimeOf (unitaryOracle (rpmPAct (spongeViewInv (spongePerm t.val π))))
            (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t.val π))).sign).evalDist₂
            .instruments (logged x) (SubState.basis ()) {o | verPred b t₀ π P starts surr t.val o = true}) :=
    avg_mono fun R0 ↦ avg_mono fun t ↦ hstep1 R0 t
  have h12 : (avg fun R0 : Fin n → Idx → Msg → Word ↦
        avg fun t : ConsistentT QuantumBridge.X QuantumBridge.Z W_tree ↦
          lawOf (unitaryOracle (rpmPAct (spongeViewInv (spongePerm t.val π))))
            (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t.val π))) a
            {o | Wins (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t.val π))) o ∧
                 ¬UnopenedChainHit b (spongePerm t.val π) (P, starts, surr, R0) o}) ≤
      evalRun b cfgUncut L ATTEMPTS t₀ π P starts surr W_tree F_uncut x' (initSlotMemo n) ρ₀ := by
    refine h12_1.trans ?_
    refine h2.trans_eq ?_
    refine congrArg (fun F ↦ evalRun b cfgUncut L ATTEMPTS t₀ π P starts surr W_tree F x' (initSlotMemo n) ρ₀) ?_
    funext oa _ σ; cases oa <;> rfl
  -- Step 3: Take `^ (1/2)` and chain `evalRun_uncut_verSuffix_le_target`, `evalRun_uncut_to_clean_bound`,
  -- `evalRun_clean_memoAbort_congr_some`, and `evalRun_clean_target_aux`!
  have h3 := evalRun_uncut_verSuffix_le_target b t₀ π hπ.1 hπ.2 P hP starts surr hDC x slots s hw hs hvalid
  have hL160 : L ≤ 2 ^ 160 := by norm_num [L, Spec.Gen.triesBound]
  have hLA : L ≤ ATTEMPTS := by norm_num [L, Spec.Gen.triesBound, ATTEMPTS]
  have hF_tw : ∀ oa sm, TwinCompat (F_target oa sm) := fun oa sm ↦ by
    cases oa with
    | none => exact twinCompat_wt
    | some _ => exact twinCompat_diagMass _
  have hF_le : ∀ oa sm σ, F_target oa sm σ ≤ wt σ := fun oa sm σ ↦ by
    cases oa with
    | none => exact le_rfl
    | some _ => exact diagMass_le_wt_poly _ σ
  have h4 := evalRun_uncut_to_clean_bound b L ATTEMPTS hL160 hLA t₀ π hπ.1 P hP starts surr W_tree
    F_target hF_tw hF_le (logged x) slots s hw_log hs_log
  have h5 : evalRun b cfgClean L ATTEMPTS t₀ π P starts surr W_tree F_target x' (initSlotMemo n) ρ₀ =
      evalRun b cfgClean L ATTEMPTS t₀ π P starts surr W_tree F_clean x' (initSlotMemo n) ρ₀ :=
    evalRun_clean_memoAbort_congr_some b L ATTEMPTS t₀ π P starts surr W_tree F_target F_clean
      (fun _ _ _ ↦ rfl) (logged x) (fun _ ↦ none) (initSlotMemo n) ρ₀
  let W_max := n * (254 * 2 ^ H)
  let T_tot := W_max + 6 * slots + 3 * s * ATTEMPTS
  let T_ver := T_tot + verReads + 1
  have hW_hw : hwGrade W_tree ≤ W_max := treeHw_hwGrade_le b π P starts surr t₀
  have hW_db : dbGrade W_tree ≤ W_max := treeHw_dbGrade_le b π P starts surr t₀
  have hw' := isChargeBound_memoAbort_direct Sigma.fst (logged x) (fun _ ↦ none) slots hw_log
  have hq' := isChargeBound_memoAbort_direct (fun _ ↦ 1) (logged x) (fun _ ↦ none) q hq_log
  have hs' := isChargeBound_memoAbort_sign (logged x) (fun _ ↦ none) s hs_log
  have h6 := evalRun_clean_target_aux (α := Output n) b L ATTEMPTS hL160 t₀ π hπ.1 hπ.2 P hP starts surr W_tree T_ver
    x' q slots s 0 hq' hw' hs' (by
      have h3L : 3 * s * L ≤ 3 * s * ATTEMPTS := Nat.mul_le_mul_left _ hLA
      dsimp only [T_ver, T_tot]; omega) (initSlotMemo n) ρ₀ (supportedW_initAt W_tree)
  have hdm_init : diagMass (liftHw (A := U)
      {s | liveEv W_tree (TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr (initSlotMemo n))) s}) ρ₀.matrix = 0 :=
    diagMass_initAt_treeHw_eq_zero b hP hG
  have hwt_init : wt ρ₀ = 1 := wt_initAt_prod W_tree
  rw [hdm_init, hwt_init, zero_add, mul_one, ENNReal.one_rpow, mul_one] at h6
  -- Combine all square-root amplitude inequalities and bound `W_tree` grades by `W_max`
  have hamp :
      (avg fun R0 : Fin n → Idx → Msg → Word ↦
        avg fun t : ConsistentT QuantumBridge.X QuantumBridge.Z W_tree ↦
          lawOf (unitaryOracle (rpmPAct (spongeViewInv (spongePerm t.val π))))
            (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t.val π))) a
            {o | Wins (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t.val π))) o ∧
                 ¬UnopenedChainHit b (spongePerm t.val π) (P, starts, surr, R0) o}) ^ (2⁻¹ : ℝ) ≤
      run2Amp n slots q s := by
    have hver_mono : verErr (dbGrade W_tree + (6 * slots + 3 * s * ATTEMPTS) + verReads + 1) ≤ verErr T_ver := by
      have hle : dbGrade W_tree + (6 * slots + 3 * s * ATTEMPTS) + verReads + 1 ≤ T_ver := by
        dsimp only [T_ver, T_tot]; omega
      have hcb : crossBound (dbGrade W_tree + (6 * slots + 3 * s * ATTEMPTS) + verReads + 1) ≤ crossBound T_ver := by
        unfold crossBound; gcongr
      have hstep : verStepEps (dbGrade W_tree + (6 * slots + 3 * s * ATTEMPTS) + verReads + 1) ≤ verStepEps T_ver := by
        unfold verStepEps; exact max_le_max le_rfl (by gcongr)
      have hkc : keepCost QuantumBridge.X QuantumBridge.Z (verStepEps (dbGrade W_tree + (6 * slots + 3 * s * ATTEMPTS) + verReads + 1)) ≤
          keepCost QuantumBridge.X QuantumBridge.Z (verStepEps T_ver) := by
        unfold keepCost; exact add_le_add (add_le_add hstep le_rfl) le_rfl
      unfold verErr; gcongr
    have h4_mono :
        (((L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ * ((hwGrade W_tree : ℝ≥0∞) + ((6 * slots : ℕ) : ℝ≥0∞))) ^ (2⁻¹ : ℝ) +
         ((s * L : ℝ≥0∞) * (((36 * (hwGrade W_tree + 6 * slots + 3 * s * ATTEMPTS) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ^ (2⁻¹ : ℝ) +
         ((s * L : ℝ≥0∞) * (((2 * (hwGrade W_tree + 6 * slots + 3 * s * ATTEMPTS) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ^ (2⁻¹ : ℝ) +
         ((((hwGrade W_tree : ℝ≥0∞) + ((6 * slots + s * L : ℕ) : ℝ≥0∞)) * (Spec.Gen.codeWords : ℝ≥0∞)⁻¹ +
           (s : ℝ≥0∞) * qFail ^ L)) ^ (2⁻¹ : ℝ)) ≤
        (((L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ * ((W_max : ℝ≥0∞) + ((6 * slots : ℕ) : ℝ≥0∞))) ^ (2⁻¹ : ℝ) +
         ((s * L : ℝ≥0∞) * (((36 * T_tot : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ^ (2⁻¹ : ℝ) +
         ((s * L : ℝ≥0∞) * (((2 * T_tot : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ^ (2⁻¹ : ℝ) +
         ((((W_max : ℝ≥0∞) + ((6 * slots + s * L : ℕ) : ℝ≥0∞)) * (Spec.Gen.codeWords : ℝ≥0∞)⁻¹ +
           (s : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ)) := by
      have hqf := qFail_pow_triesBound_le
      have hT_le : hwGrade W_tree + 6 * slots + 3 * s * ATTEMPTS ≤ T_tot := by
        dsimp only [T_tot]; omega
      gcongr
    have h6' : evalRun b cfgClean L ATTEMPTS t₀ π P starts surr W_tree F_clean x' (initSlotMemo n) ρ₀ ^ (2⁻¹ : ℝ) ≤
        (((s * L : ℕ) : ℝ≥0∞) * cleanTryEps T_ver) ^ (2⁻¹ : ℝ) + cleanLayerAmp (q * slots) T_ver := by
      refine (congrArg (fun F ↦ evalRun b cfgClean L ATTEMPTS t₀ π P starts surr W_tree F x' (initSlotMemo n) ρ₀ ^ (2⁻¹ : ℝ))
        (by funext oa sm σ; cases oa <;> rfl)).trans_le h6
    calc _ ≤ evalRun b cfgUncut L ATTEMPTS t₀ π P starts surr W_tree F_uncut x' (initSlotMemo n) ρ₀ ^ (2⁻¹ : ℝ) :=
            ENNReal.rpow_le_rpow h12 (by norm_num)
      _ ≤ evalRun b cfgUncut L ATTEMPTS t₀ π P starts surr W_tree F_target x' (initSlotMemo n) ρ₀ ^ (2⁻¹ : ℝ) +
            verErr (dbGrade W_tree + (6 * slots + 3 * s * ATTEMPTS) + verReads + 1) := h3
      _ ≤ (evalRun b cfgClean L ATTEMPTS t₀ π P starts surr W_tree F_target x' (initSlotMemo n) ρ₀ ^ (2⁻¹ : ℝ) + _) +
            verErr T_ver := add_le_add h4 hver_mono
      _ ≤ ((((s * L : ℕ) : ℝ≥0∞) * cleanTryEps T_ver) ^ (2⁻¹ : ℝ) +
            cleanLayerAmp (q * slots) T_ver + _) + verErr T_ver := by
            rw [h5]; exact add_le_add (add_le_add h6' h4_mono) le_rfl
      _ = run2Amp n slots q s := by
            unfold run2Amp; ring
  have hsq := ENNReal.rpow_le_rpow hamp (by norm_num : (0 : ℝ) ≤ 2)
  rwa [← ENNReal.rpow_mul, show (2⁻¹ : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.rpow_two] at hsq

/-- **Run-2 Master Bound**: probability in the detached world (conditioned on `GoodP P`) that
the adversary wins WITHOUT triggering `UnopenedChainHit`. -/
theorem not_unopenedChainHit_bound (b : Fin (H + 1)) {n slots q s : ℕ} (a : Adversary Rpm n) (ha : Bounded Sigma.fst a q slots s) :
    detachedEventWin b n a (fun k φ o ↦
        Wins (detachedHonest b n k (spongeViewInv φ)) o ∧ ¬UnopenedChainHit b φ k o) ≤
      ((2 : ℝ≥0∞) ^ 777)⁻¹ + ((2 : ℝ≥0∞) ^ 1856)⁻¹ +
      ((n * (254 * 2 ^ H) : ℕ) : ℝ≥0∞) *
        ((2 * crossBound (n * (254 * 2 ^ H)) : ℕ) * ((2 : ℝ≥0∞) ^ 512)⁻¹) +
      ((n * 2 ^ H * V : ℕ) : ℝ≥0∞) *
        ((6 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ + ((6 * crossBound 3 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) +
      (run2Amp n slots q s) ^ 2 := by
  let _ : MeasurableSpace (Output n) := ⊤
  set C_good7 : ℝ≥0∞ :=
    ((n * (254 * 2 ^ H) : ℕ) : ℝ≥0∞) * ((2 * crossBound (n * (254 * 2 ^ H)) : ℕ) * ((2 : ℝ≥0∞) ^ 512)⁻¹)
  set C_dc : ℝ≥0∞ :=
    ((n * 2 ^ H * V : ℕ) : ℝ≥0∞) *
      ((6 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ + ((6 * crossBound 3 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)
  -- Step 1: Rewrite `detachedEventWin` via `avg_perm_eq_spongePerm`
  have h1 : detachedEventWin b n a (fun k φ o ↦
        Wins (detachedHonest b n k (spongeViewInv φ)) o ∧ ¬UnopenedChainHit b φ k o) =
      avg (fun π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z) ↦
        avg (fun P : Fin n → Word ↦
          flag (GoodP P) *
          avg (fun starts : Fin n → Idx → Fin V → Word ↦
            avg (fun surr : Fin n → Fin H → Word ↦
              avg (fun t : Triple QuantumBridge.X QuantumBridge.Z ↦
                avg (fun R0 : Fin n → Idx → Msg → Word ↦
                  lawOf (unitaryOracle (rpmPAct (spongeViewInv (spongePerm t π))))
                    (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t π))) a
                    {o | Wins (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t π))) o ∧
                         ¬UnopenedChainHit b (spongePerm t π) (P, starts, surr, R0) o})))))) := by
    unfold detachedEventWin
    rw [avg_prod, avg_perm_eq_spongePerm]
    refine avg_congr fun π ↦ ?_
    rw [avg_comm]
    simp_rw [avg_mul_left]
    rw [avg_prod (f := fun k : DetachedKey n ↦ _)]
    refine avg_congr fun P ↦ ?_
    dsimp only
    rw [avg_mul_left]
    congr 1
    rw [avg_prod (f := fun p : (Fin n → Idx → Fin V → Word) × (Fin n → Fin H → Word) × (Fin n → Idx → Msg → Word) ↦ _)]
    refine avg_congr fun starts ↦ ?_
    rw [avg_prod (f := fun p : (Fin n → Fin H → Word) × (Fin n → Idx → Msg → Word) ↦ _)]
    refine avg_congr fun surr ↦ ?_
    rw [avg_comm]
    refine avg_congr fun t ↦ avg_congr fun R0 ↦ ?_
    rw [spongeView_spongeViewInv]
  -- Step 2: For fixed `GoodPerm π`, `GoodP P`, `starts`, `surr`, decompose `avg t` by `treeHw b π P starts surr`
  have hinner (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (hπ : GoodPerm π)
      (P : Fin n → Word) (hP : GoodP P) (starts : Fin n → Idx → Fin V → Word)
      (surr : Fin n → Fin H → Word) :
      avg (fun t : Triple QuantumBridge.X QuantumBridge.Z ↦
        avg (fun R0 : Fin n → Idx → Msg → Word ↦
          lawOf (unitaryOracle (rpmPAct (spongeViewInv (spongePerm t π))))
            (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t π))) a
            {o | Wins (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t π))) o ∧
                 ¬UnopenedChainHit b (spongePerm t π) (P, starts, surr, R0) o})) ≤
        C_good7 + C_dc + (run2Amp n slots q s) ^ 2 := by
    let G (R0 : Fin n → Idx → Msg → Word) (t : Triple QuantumBridge.X QuantumBridge.Z) : ℝ≥0∞ :=
      lawOf (unitaryOracle (rpmPAct (spongeViewInv (spongePerm t π))))
        (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t π))) a
        {o | Wins (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t π))) o ∧
             ¬UnopenedChainHit b (spongePerm t π) (P, starts, surr, R0) o}
    have hG1 (R0 : Fin n → Idx → Msg → Word) (t : Triple QuantumBridge.X QuantumBridge.Z) : G R0 t ≤ 1 :=
      lawOf_le_one _ _ _ _
    let Pbad (t : Triple QuantumBridge.X QuantumBridge.Z) : Prop :=
      ¬Good7 π (treeHw b π P starts surr t).toDbs ∨ ¬DistinctChains b (spongePerm t π) P starts
    have hfib (t₁ t₂ : Triple QuantumBridge.X QuantumBridge.Z)
        (heq : treeHw b π P starts surr t₁ = treeHw b π P starts surr t₂) : Pbad t₁ ↔ Pbad t₂ := by
      have hcons : Consistent (treeHw b π P starts surr t₂) t₁ :=
        ((treeRun b π P starts surr).hw_eq_iff_consistent t₂ t₁).1 heq
      have hdc : DistinctChains b (spongePerm t₁ π) P starts ↔ DistinctChains b (spongePerm t₂ π) P starts := by
        have hch (u : Fin n) (e : Idx) (he : e.val < 2 ^ b.val) (i : Fin V) (j : Fin 4) :
            chainVal (spongePerm t₁ π) (P u) (starts u) e i j.val =
            chainVal (spongePerm t₂ π) (P u) (starts u) e i j.val :=
          (treeHw_vals_eq hcons u).1 e he i j
        constructor <;> intro h u e he i j₁ j₂
        · rw [← hch u e he i j₁, ← hch u e he i j₂]; exact h u e he i j₁ j₂
        · rw [hch u e he i j₁, hch u e he i j₂]; exact h u e he i j₁ j₂
      simp only [Pbad, heq, hdc]
    have hsplit := @avg_tree_split_fiber_poly QuantumBridge.X QuantumBridge.Z
      (Fin n → Idx → Msg → Word) _ _ _ _ _ _ _ _ _ _ _
      π _ (treeRun b π P starts surr) G hG1 Pbad (Classical.decPred Pbad) hfib ((run2Amp n slots q s) ^ 2)
      (fun t₀ hnotbad ↦ by
        have hG : Good7 π (treeHw b π P starts surr t₀).toDbs := by
          by_contra h; exact hnotbad (Or.inl h)
        have hDC : DistinctChains b (spongePerm t₀ π) P starts := by
          by_contra h; exact hnotbad (Or.inr h)
        exact fixed_treeHw_run2_bound b a ha hπ hP hG hDC)
    have hbad_le : avg (fun t ↦ flag (Pbad t)) ≤ C_good7 + C_dc := by
      have hpt (t : Triple QuantumBridge.X QuantumBridge.Z) :
          flag (Pbad t) ≤ flag (¬Good7 π (treeHw b π P starts surr t).toDbs) +
            flag (¬DistinctChains b (spongePerm t π) P starts) := by
        by_cases h1 : ¬Good7 π (treeHw b π P starts surr t).toDbs
        · rw [flag_true (Or.inl h1), flag_true h1]; exact le_self_add
        · by_cases h2 : ¬DistinctChains b (spongePerm t π) P starts
          · rw [flag_true (Or.inr h2), flag_true h2]; exact le_add_self
          · rw [flag_false (by intro h; rcases h with h | h <;> contradiction)]; exact zero_le
      calc avg (fun t ↦ flag (Pbad t))
          ≤ avg (fun t ↦ flag (¬Good7 π (treeHw b π P starts surr t).toDbs) +
              flag (¬DistinctChains b (spongePerm t π) P starts)) := avg_mono hpt
        _ = avg (fun t ↦ flag (¬Good7 π (treeHw b π P starts surr t).toDbs)) +
              avg (fun t ↦ flag (¬DistinctChains b (spongePerm t π) P starts)) := avg_add _ _
        _ ≤ C_good7 + C_dc := add_le_add (avg_not_good7_treeHw_le b hπ.1 hπ.2 P starts surr)
              (avg_not_distinctChains_le b hπ.1 hπ.2 P starts)
    exact hsplit.trans (add_le_add hbad_le le_rfl)
  -- Step 3: Average over `surr`, `starts`, `P`, and `π`
  rw [h1]
  have hpi (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) :
      avg (fun P : Fin n → Word ↦
        flag (GoodP P) *
        avg (fun starts : Fin n → Idx → Fin V → Word ↦
          avg (fun surr : Fin n → Fin H → Word ↦
            avg (fun t : Triple QuantumBridge.X QuantumBridge.Z ↦
              avg (fun R0 : Fin n → Idx → Msg → Word ↦
                lawOf (unitaryOracle (rpmPAct (spongeViewInv (spongePerm t π))))
                  (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t π))) a
                  {o | Wins (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t π))) o ∧
                       ¬UnopenedChainHit b (spongePerm t π) (P, starts, surr, R0) o}))))) ≤
      flag (¬GoodPerm π) + (C_good7 + C_dc + (run2Amp n slots q s) ^ 2) := by
    by_cases hπ : GoodPerm π
    · rw [flag_false (not_not.2 hπ), zero_add]
      calc avg (fun P : Fin n → Word ↦ flag (GoodP P) * _)
          ≤ avg (fun _ : Fin n → Word ↦ C_good7 + C_dc + (run2Amp n slots q s) ^ 2) := avg_mono fun P ↦ by
            by_cases hP : GoodP P
            · rw [flag_true hP, one_mul]
              exact (avg_mono fun starts ↦ (avg_mono fun surr ↦ hinner π hπ P hP starts surr).trans_eq (avg_const _)).trans_eq (avg_const _)
            · rw [flag_false hP, zero_mul]; exact zero_le
        _ = C_good7 + C_dc + (run2Amp n slots q s) ^ 2 := avg_const _
    · rw [flag_true hπ]
      refine le_trans ?_ le_self_add
      refine (avg_mono fun P ↦ ?_).trans_eq (avg_const 1)
      calc flag (GoodP P) * _
          ≤ 1 * 1 := mul_le_mul' (flag_le_one _)
            ((avg_mono fun _ ↦ (avg_mono fun _ ↦ (avg_mono fun _ ↦ (avg_mono fun _ ↦ lawOf_le_one _ _ _ _).trans_eq (avg_const 1)).trans_eq (avg_const 1)).trans_eq (avg_const 1)).trans_eq (avg_const 1))
        _ = 1 := mul_one 1
  calc avg _
      ≤ avg (fun π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z) ↦
          flag (¬GoodPerm π) + (C_good7 + C_dc + (run2Amp n slots q s) ^ 2)) := avg_mono hpi
    _ = avg (fun π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z) ↦ flag (¬GoodPerm π)) +
        (C_good7 + C_dc + (run2Amp n slots q s) ^ 2) := by rw [avg_add, avg_const]
    _ ≤ (((2 : ℝ≥0∞) ^ 777)⁻¹ + ((2 : ℝ≥0∞) ^ 1856)⁻¹) + (C_good7 + C_dc + (run2Amp n slots q s) ^ 2) :=
          add_le_add avg_not_goodPerm_le le_rfl
    _ = _ := by ring

/-- **Combined Parallel QRPM Bound (`detachedWinGood_le`)**:
Splits any winning forgery in the detached world (under `GoodP P`) into `UnopenedChainHit`
(Run 1: `unopenedChainHit_bound`) and `¬UnopenedChainHit` (Run 2: `not_unopenedChainHit_bound`). -/
theorem detachedWinGood_le (b : Fin (H + 1)) {n slots q s : ℕ} (a : Adversary Rpm n) (ha : Bounded Sigma.fst a q slots s) :
    detachedWinGood b n a ≤
      (((2 : ℝ≥0∞) ^ 777)⁻¹ + ((2 : ℝ≥0∞) ^ 1856)⁻¹ +
       (19 * (n * 2 ^ H * V * 3) ^ 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ +
       ((n * (14 * 2 ^ H) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ +
       (19 * (n * 2 ^ H * V * 3) * (n * (14 * 2 ^ H)) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ +
       (((240 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ) +
        (4 * ((6 * q : ℕ) * (((2 * slots : ℕ) : ℝ≥0∞) *
          (((2 : ℝ≥0∞) ^ 160)⁻¹ + (36 * (n * 2 ^ H * V * 3) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)))) ^ (2⁻¹ : ℝ) +
        (((3 * s * ATTEMPTS : ℕ) : ℝ≥0∞) *
          ((18 * (n * 2 ^ H * V * 3) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ^ (2⁻¹ : ℝ)) ^ 2) +
      (((2 : ℝ≥0∞) ^ 777)⁻¹ + ((2 : ℝ≥0∞) ^ 1856)⁻¹ +
       ((n * (254 * 2 ^ H) : ℕ) : ℝ≥0∞) *
         ((2 * crossBound (n * (254 * 2 ^ H)) : ℕ) * ((2 : ℝ≥0∞) ^ 512)⁻¹) +
       ((n * 2 ^ H * V : ℕ) : ℝ≥0∞) *
         ((6 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ + ((6 * crossBound 3 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) +
       (run2Amp n slots q s) ^ 2) := by
  let _ : MeasurableSpace (Output n) := ⊤
  have hsplit : detachedWinGood b n a ≤
      detachedEventWin b n a (fun k φ o ↦ UnopenedChainHit b φ k o) +
      detachedEventWin b n a (fun k φ o ↦
        Wins (detachedHonest b n k (spongeViewInv φ)) o ∧ ¬UnopenedChainHit b φ k o) := by
    unfold detachedWinGood detachedEventWin DetachedWorld
    rw [← avg_add]
    refine avg_mono fun ⟨σ, k⟩ ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    unfold winOf
    have hsub : {o : Output n | Wins (detachedHonest b n k σ) o} ⊆
        {o : Output n | UnopenedChainHit b (spongeView σ) k o} ∪
        {o : Output n | Wins (detachedHonest b n k (spongeViewInv (spongeView σ))) o ∧
                        ¬UnopenedChainHit b (spongeView σ) k o} := fun o ho ↦ by
      rw [spongeViewInv_spongeView]
      by_cases hU : UnopenedChainHit b (spongeView σ) k o
      · exact Or.inl hU
      · exact Or.inr ⟨ho, hU⟩
    exact (measure_mono hsub).trans (measure_union_le _ _)
  exact hsplit.trans (add_le_add (unopenedChainHit_bound b a ha) (not_unopenedChainHit_bound b a ha))

end CombinedBound

end leanXMSS.QuantumGame.Xmss.ParallelBound
