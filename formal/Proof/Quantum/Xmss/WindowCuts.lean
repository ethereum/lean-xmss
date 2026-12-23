module

public import Proof.Quantum.Xmss.WindowCut

@[expose] public section

/-!
# The four orthogonal-projection cuts and the Run-2 clean window master bound

Completes the signing-window reduction from `evalRun cfgUncut` to `evalRun cfgClean`:

1. **Polymorphic Twin, support, and `countPot` combinators (`TwinTools`)**:
   `TwinCompat`, finite-sum and `avg` amplitude-triangle lemmas, `leafInst` (universe-0 wrapper
   for `mixR.run` on `Leaf`), `SupportedW` preservation under `retain`, `optRetain`, `frame`,
   `relabel`, `readOptInst`, `layerBlock`, and `mixRandomizerAux`, plus `evalTries_le_wt` /
   `evalRun_le_wt`.
2. **Exact empty-cell read mass (`EmptyReadMass`)**:
   lifts `Window.trace_diag_conj_read{K,K',H}_empty` to `readOptInst` for diagonal mass, `wt`,
   and `countPot`, and records concrete Keccak rate/capacity/codeword cardinalities.
3. **Cut 1 (`evalRun_cut1_win`: `cfgUncut → cfgWin`)** and **Cut 2 (`evalRun_cut2_freshK'`:
   `cfgWin → cfgFreshK'`)**:
   - Cut 1 projects onto `clearWindowSet` with amortized credit
     `(L / 2^160) * (countK (unsignedUEM seen) W_tree.2.1 * wt + countPot (unsignedUEM seen) + 6 m q * wt)`.
   - Cut 2 projects onto `emptyK'Set` (using `PermGood.rate`) with credit
     `s * L * (36 * T_tot / 2^512) * wt`.
4. **Cut 3 (`evalRun_cut3_freshH`: `cfgFreshK' → cfgFreshH`)** and **Cut 4
   (`evalRun_cut4_clean`: `cfgFreshH → cfgClean`)**:
   - Cut 3 projects onto `freshHSet` with credit `s * L * (2 * T_tot / 2^512) * wt`.
   - Cut 4 proves `preSignGoodSet` invariance under `readKrausH z_out` (using Cut 2 + Cut 3),
     projects onto `preSignGoodSet` on fresh slots, and drops the `rem = 0` tail with geometric-series
     credit `(countK (unsignedUE sm) W_tree.2.1 * wt + countPot (unsignedUE sm) + (6 m q + s L) * wt) / codeWords + s * qFail^L * wt`.
5. **Run-2 master bridge (`WindowCleanMaster`)**:
   `evalRun_clean_memoAbort_none_eq_zero`, `evalRun_uncut_to_clean_bound`, and
   `window_clean_bound` (combining `memoAbort_coupling`, `evalDistMap_pre_compileMix_post_fnMixR`,
   `avg_consistent_fnMixR_eq_mixR_initAt`, `avg_R0_mixR_eq_evalRun_uncut`, and Cuts 1–4 at
   `L = Spec.Gen.triesBound`, `A_cap = ATTEMPTS`).
-/

open IPFunctor Matrix Finset MeasureTheory
open scoped ENNReal Kronecker ComplexOrder

namespace leanXMSS.QuantumGame.Xmss.WindowCuts

open Model Spec Keccak
open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Sponge.Short _root_.Quantum.QuantumRuntime
open _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly _root_.Quantum.Parallel
open leanXMSS.QuantumGame leanXMSS.QuantumGame.Parallel
open leanXMSS.QuantumGame.Parallel.Qrpm leanXMSS.QuantumGame.Parallel.Qrpm.Round
open leanXMSS.QuantumGame.Xmss leanXMSS.QuantumGame.Xmss.Schedule
open leanXMSS.QuantumGame.Xmss.MixBridge leanXMSS.QuantumGame.Xmss.CompileBridge
open leanXMSS.QuantumGame.Xmss.StaticTree leanXMSS.QuantumGame.Xmss.UnopenedBound
open leanXMSS.QuantumGame.Xmss.Window leanXMSS.QuantumGame.Xmss.WindowCut QuantumBridge

/-! ## Section 1: Polymorphic Twin, support, and `countPot` combinators -/

section TwinTools

/-- A functional on substates is compatible with the `Twin` invariant if `Twin ρ σ ε` controls the
square-root amplitude difference `f ρ ^ (1/2) ≤ f σ ^ (1/2) + ε ^ (1/2)`. -/
def TwinCompat {A : QReg} (f : SubState A → ℝ≥0∞) : Prop :=
  ∀ (ρ σ : SubState A) (ε : ℝ≥0∞), Twin ρ σ ε →
    f ρ ^ (2⁻¹ : ℝ) ≤ f σ ^ (2⁻¹ : ℝ) + ε ^ (2⁻¹ : ℝ)

theorem twinCompat_wt {A : QReg} : TwinCompat (wt (A := A)) :=
  fun _ _ _ h ↦ h.symm.wt

theorem twinCompat_zero {A : QReg} : TwinCompat (fun _ : SubState A ↦ (0 : ℝ≥0∞)) := by
  intro _ _ _ _
  simp

theorem twinCompat_branch_wt {A : QReg} {ι : Type} {Y : ι → QReg}
    (d : DSubInstrument A ι (fun i ↦ (Y i).carrier)) (i₀ : ι) :
    TwinCompat (fun ρ ↦ wt (A := Y i₀) (d.post ρ i₀)) := by
  intro ρ σ ε h
  obtain ⟨e, he, ht⟩ := h.post d
  have h1 := (ht i₀).symm.wt
  refine h1.trans (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
  exact (le_tsum e i₀).trans he

theorem twinCompat_post {A : QReg} {ι : Type} {Y : ι → QReg}
    (d : DSubInstrument A ι (fun i ↦ (Y i).carrier))
    (f : (i : ι) → SubState (Y i) → ℝ≥0∞) (hf : ∀ i, TwinCompat (f i)) :
    TwinCompat (fun ρ ↦ ∑' i, f i (d.post ρ i)) := by
  intro ρ σ ε h
  have hpc := Twin.paired_credit d h (fun _ ↦ 0) (fun i ↦ f i (d.post ρ i))
    (fun i ↦ f i (d.post σ i)) fun i e ht ↦ by
      simpa only [add_zero] using hf i _ _ e ht
  simpa only [tsum_zero, add_zero] using hpc

/-- Universe-0 wrapper turning a `QuantumRuntime.run` output on `Leaf C α` into a `SubInstrument`
with outcome type `α : Type 0`, so `Twin.post` applies directly. -/
noncomputable def leafInst {A C D : QReg} {α : Type}
    (d : DSubInstrument (QReg.of (A × D)) (Σ u, QuantumComp₂.Leaf C α u) (fun p ↦ p.1 × D)) :
    SubInstrument (QReg.of (A × D)) (QReg.of (C × D)) α :=
  d.bind fun p ↦ match p with
    | ⟨_, ⟨hEq, a⟩⟩ => by cases hEq; exact DSubInstrument.ret (fun _ ↦ (QReg.of (C × D)).carrier) a

theorem post_leafInst {A C D : QReg} {α : Type}
    (d : DSubInstrument (QReg.of (A × D)) (Σ u, QuantumComp₂.Leaf C α u) (fun p ↦ p.1 × D))
    (ρ : SubState (QReg.of (A × D))) (a : α) :
    (leafInst d).post ρ a = d.post ρ ⟨C, ⟨rfl, a⟩⟩ := by
  apply SubState.ext
  change ((leafInst d).branch a ρ.matrix) = d.branch ⟨C, ⟨rfl, a⟩⟩ ρ.matrix
  dsimp only [leafInst]
  rw [DSubInstrument.branch_bind_apply]
  rw [tsum_eq_single (⟨C, ⟨rfl, a⟩⟩ : Σ u, QuantumComp₂.Leaf C α u)]
  · simp [DSubInstrument.branch_ret_self]
  · rintro ⟨_, ⟨hEq, a'⟩⟩ hne
    cases hEq
    have ha : a ≠ a' := fun h ↦ hne (by subst h; rfl)
    simp [DSubInstrument.branch_ret_of_ne _ ha]

/-- Finite-sum amplitude triangle inequality (corollary of `rpow_inv_two_tsum_le_of_le_add`). -/
theorem rpow_inv_two_sum_le_of_le_add {ι : Type} [Fintype ι] {f g e : ι → ℝ≥0∞}
    (h : ∀ i, f i ^ (2⁻¹ : ℝ) ≤ g i ^ (2⁻¹ : ℝ) + e i ^ (2⁻¹ : ℝ)) :
    (∑ i, f i) ^ (2⁻¹ : ℝ) ≤ (∑ i, g i) ^ (2⁻¹ : ℝ) + (∑ i, e i) ^ (2⁻¹ : ℝ) := by
  have key := rpow_inv_two_tsum_le_of_le_add h
  simpa only [tsum_fintype] using key

/-- Uniform-average amplitude triangle inequality. -/
theorem rpow_inv_two_avg_le_of_le_add {ι : Type} [Fintype ι] [Nonempty ι] {f g e : ι → ℝ≥0∞}
    (h : ∀ i, f i ^ (2⁻¹ : ℝ) ≤ g i ^ (2⁻¹ : ℝ) + e i ^ (2⁻¹ : ℝ)) :
    (avg f) ^ (2⁻¹ : ℝ) ≤ (avg g) ^ (2⁻¹ : ℝ) + (avg e) ^ (2⁻¹ : ℝ) := by
  unfold avg
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_add]
  exact mul_le_mul_right (rpow_inv_two_sum_le_of_le_add h) _

/-- Finite-sum version of `Twin.paired_credit`. -/
theorem Twin.paired_sum_credit {A : QReg} {ι : Type} [Fintype ι] {Y : ι → QReg}
    {ρ σ : SubState A} {ε : ℝ≥0∞}
    (d : DSubInstrument A ι (fun i ↦ (Y i).carrier)) (h : Twin ρ σ ε)
    (C f g : ι → ℝ≥0∞)
    (hfg : ∀ i e, Twin (A := Y i) (d.post ρ i) (d.post σ i) e →
      f i ^ (2⁻¹ : ℝ) ≤ g i ^ (2⁻¹ : ℝ) + (e + C i) ^ (2⁻¹ : ℝ)) :
    (∑ i, f i) ^ (2⁻¹ : ℝ) ≤ (∑ i, g i) ^ (2⁻¹ : ℝ) + (ε + ∑ i, C i) ^ (2⁻¹ : ℝ) := by
  have hpc := Twin.paired_credit d h C f g hfg
  simpa only [tsum_fintype] using hpc

/-- Single-outcome subinstrument preserves `Twin` without increasing `ε`. -/
theorem Twin.post_unique {A B : QReg} {ι : Type} [Unique ι] {ρ σ : SubState A} {ε : ℝ≥0∞}
    (d : SubInstrument A B ι) (h : Twin ρ σ ε) (i₀ : ι) :
    Twin (d.post ρ i₀) (d.post σ i₀) ε := by
  obtain ⟨e, he, ht⟩ := h.post d
  exact (ht i₀).mono ((le_tsum e i₀).trans he)

/-- Applying the same `optRetain` to both twins costs `0`. -/
theorem Twin.paired_optRetain {A : QReg}
    {ρ σ : SubState (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))}
    {ε : ℝ≥0∞} (h : Twin ρ σ ε) (flag : Bool)
    (S : Set (HwReg QuantumBridge.X QuantumBridge.Z M0)) :
    Twin (optRetain flag S ρ) (optRetain flag S σ) ε := by
  cases flag
  · simpa [optRetain] using h
  · simpa [optRetain] using h.both (liftHwSet (A := A) S)

/-- `wt` never increases under `Window.retain`. -/
theorem wt_retain_le {A : QReg} (G : Set A) (ρ : SubState A) :
    wt (Window.retain G ρ) ≤ wt ρ := by
  unfold wt Window.retain
  have htr : (MatrixMap.conj (setProj G) ρ.matrix).trace = (setProj G * ρ.matrix).trace := by
    rw [MatrixMap.trace_conj_apply, conjTranspose_setProj, setProj_mul_self]
  rw [htr, ofReal_trace_setProj_mul G ρ.posSemidef]
  exact diagMass_le G ρ.posSemidef

/-- `wt` never increases under `optRetain`. -/
theorem wt_optRetain_le {A : QReg} (flag : Bool)
    (S : Set (HwReg QuantumBridge.X QuantumBridge.Z M0))
    (ρ : SubState (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))) :
    wt (optRetain flag S ρ) ≤ wt ρ := by
  cases flag
  · simp [optRetain]
  · simpa [optRetain] using wt_retain_le (liftHwSet (A := A) S) ρ

/-- `SubInstrument.relabel` preserves `wt` exactly. -/
theorem wt_relabel_eq {A B D : QReg} (ℓ : A ≃ B) (ρ : SubState (QReg.of (A × D))) :
    wt (A := QReg.of (B × D)) (((SubInstrument.relabel ℓ).frame D).post ρ ()) = wt ρ := by
  unfold wt
  congr 2
  rw [DSubInstrument.matrix_post, SubInstrument.frame_relabel, SubInstrument.relabel_branch_apply]
  simp only [Matrix.trace, Matrix.diag]
  let e : (B × D) ≃ (A × D) := (ℓ.prodCongr (Equiv.refl D)).symm
  exact Fintype.sum_equiv e
    (fun p ↦ (ρ.matrix.submatrix e e) p p) (fun q ↦ ρ.matrix q q) (fun _ ↦ rfl)

/-- A state supported on `W`, `m0`, and `dbGrade ≤ G`. -/
def SupportedW {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {A : QReg} (W : Hw X Z) (G : ℕ)
    (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))) : Prop :=
  QuerySupportedOn (fun p : A × HwReg X Z M0 ↦ p.2)
    {s | s.2.1 = W ∧ s.2.2 = m0 ∧ dbGrade s.1 ≤ G} ρ.matrix

section PolySupp

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Nonempty X]
  [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z]

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem SupportedW.mono {A : QReg} {W : Hw X Z} {G₁ G₂ : ℕ} (hG : G₁ ≤ G₂)
    {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))} (h : SupportedW W G₁ ρ) :
    SupportedW W G₂ ρ := fun p q hpq ↦
  let ⟨h1, h2⟩ := h p q hpq
  ⟨⟨h1.1, h1.2.1, h1.2.2.trans hG⟩, ⟨h2.1, h2.2.1, h2.2.2.trans hG⟩⟩

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem supportedW_initAt (W : Hw X Z) :
    SupportedW (A := U) W 0 ((SubState.basis ()).prod (initAt W)) := by
  intro p q hne
  simp only [SubState.matrix_prod, initAt, SubState.matrix_basis, kroneckerMap_apply,
    Matrix.single_apply] at hne
  split_ifs at hne with h1 h2
  · have hgr : dbGrade ((Database.empty : Database Z X), (Database.empty : Database X Z),
        (Database.empty : Database X Z)) = 0 := by
      simp [dbGrade, Database.size, Database.empty]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · dsimp only; rw [← h2.1]
    · dsimp only; rw [← h2.1]
    · dsimp only; rw [← h2.1]; exact hgr.le
    · dsimp only; rw [← h2.2]
    · dsimp only; rw [← h2.2]
    · dsimp only; rw [← h2.2]; exact hgr.le
  all_goals simp at hne

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem querySupportedOn_retain {A : QReg} {S : Set A} {α : Type} {f : A → α} {T : Set α}
    {ρ : SubState A} (hρ : QuerySupportedOn f T ρ.matrix) :
    QuerySupportedOn f T (Window.retain S ρ).matrix := by
  intro p q hne
  change (MatrixMap.conj (setProj S) ρ.matrix) p q ≠ 0 at hne
  simp only [MatrixMap.conj_apply, Matrix.mul_apply, conjTranspose_apply, setProj, diagonal_apply] at hne
  rw [Finset.sum_eq_single q (fun x _ hne' ↦ by simp [Ne.symm hne']) (by simp),
      Finset.sum_eq_single p (fun x _ hne' ↦ by simp [Ne.symm hne']) (by simp)] at hne
  have hρ0 : ρ.matrix p q ≠ 0 := by
    intro h0; simp [h0] at hne
  exact hρ p q hρ0

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem querySupportedOn_retain_mem {A : QReg} (S : Set A) (ρ : SubState A) :
    QuerySupportedOn id S (Window.retain S ρ).matrix := by
  intro p q hne
  change (MatrixMap.conj (setProj S) ρ.matrix) p q ≠ 0 at hne
  simp only [MatrixMap.conj_apply, Matrix.mul_apply, conjTranspose_apply, setProj, diagonal_apply] at hne
  rw [Finset.sum_eq_single q (fun x _ hne' ↦ by simp [Ne.symm hne']) (by simp),
      Finset.sum_eq_single p (fun x _ hne' ↦ by simp [Ne.symm hne']) (by simp)] at hne
  by_cases hp : p ∈ S <;> by_cases hq : q ∈ S
  · exact ⟨hp, hq⟩
  · simp [hp, hq] at hne
  · simp [hp, hq] at hne
  · simp [hp, hq] at hne

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem supportedW_retain {A : QReg} {W : Hw X Z} {G : ℕ}
    {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))} (hρ : SupportedW W G ρ)
    (S : Set (QReg.of (A × QReg.of (HwReg X Z M0)))) :
    SupportedW W G (Window.retain S ρ) :=
  querySupportedOn_retain (A := QReg.of (A × QReg.of (HwReg X Z M0))) hρ

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem supportedW_frame {A : QReg} {Ω : Type} {nextO : Ω → QReg}
    (ins : DSubInstrument A Ω (fun ω ↦ (nextO ω).carrier))
    {W : Hw X Z} {G : ℕ} {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (hρ : SupportedW W G ρ) (ω : Ω) :
    SupportedW (A := nextO ω) W G ((ins.frame (QReg.of (HwReg X Z M0))).post ρ ω) := by
  intro q₁ q₂ hq
  change ((ins.frame (QReg.of (HwReg X Z M0))).branch ω ρ.matrix) q₁ q₂ ≠ 0 at hq
  rw [DSubInstrument.branch_frame_apply, MatrixMap.amplify_apply] at hq
  by_cases hzero : ρ.matrix.submatrix (fun a ↦ (a, q₁.2)) (fun a ↦ (a, q₂.2)) = 0
  · rw [hzero, map_zero] at hq; exact absurd rfl hq
  · obtain ⟨a₁, a₂, ha⟩ : ∃ a₁ a₂, ρ.matrix (a₁, q₁.2) (a₂, q₂.2) ≠ 0 := by
      by_contra hall; push Not at hall; apply hzero; ext a₁ a₂; exact hall a₁ a₂
    exact hρ (a₁, q₁.2) (a₂, q₂.2) ha

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem supportedW_relabel {A B : QReg} (ℓ : A ≃ B) {W : Hw X Z} {G : ℕ}
    {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))} (hρ : SupportedW W G ρ) :
    SupportedW (A := B) W G (((SubInstrument.relabel ℓ).frame (QReg.of (HwReg X Z M0))).post ρ ()) :=
  supportedW_frame (SubInstrument.relabel ℓ) hρ ()

omit [AddCommGroup X] [AddCommGroup Z] in
theorem supportedW_readOptInst {A : QReg} (c : HwRead X Z M0)
    (hupd : match c with
      | .readH _ upd => upd = fun m _ ↦ m
      | .readK _ upd => upd = fun m _ ↦ m
      | .readK' _ upd => upd = fun m _ ↦ m)
    {W : Hw X Z} {G : ℕ} {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (hρ : SupportedW W G ρ) (o : hwReadOptResult c) :
    SupportedW W (G + 1) ((readOptInst A c).post ρ o) :=
  readOptInst_preserves_hwLab_m0 A c hupd hρ o

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem countPot_retain_le {A : QReg} (sel : X → Prop)
    (S : Set (QReg.of (A × QReg.of (HwReg X Z M0))))
    (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))) :
    countPot sel (Window.retain S ρ).matrix ≤ countPot sel ρ.matrix :=
  countPot_setProj_le sel S ρ.posSemidef

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem tsum_countPot_frame_le {A : QReg} {Ω : Type} {nextO : Ω → QReg}
    (sel : X → Prop) (ins : DSubInstrument A Ω (fun ω ↦ (nextO ω).carrier))
    (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))) :
    ∑' ω : Ω, countPot sel ((ins.frame (QReg.of (HwReg X Z M0))).post ρ ω).matrix ≤
      countPot sel ρ.matrix := by
  simp_rw [countPot_eq_potential]
  exact tsum_potential_frame_le (countDiagSqrt (M := M0) sel) ins ρ.posSemidef

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem countPot_relabel_eq {A B : QReg} (sel : X → Prop) (ℓ : A ≃ B)
    (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))) :
    countPot sel (((SubInstrument.relabel ℓ).frame (QReg.of (HwReg X Z M0))).post ρ ()).matrix =
      countPot sel ρ.matrix := by
  unfold countPot
  congr 1
  rw [trace_countDiag_eq_sum, trace_countDiag_eq_sum]
  let e : (B × HwReg X Z M0) ≃ (A × HwReg X Z M0) := (ℓ.prodCongr (Equiv.refl _)).symm
  refine Fintype.sum_equiv e _ _ fun p ↦ ?_
  have hmat : (((SubInstrument.relabel ℓ).frame (QReg.of (HwReg X Z M0))).post ρ ()).matrix p p =
      ρ.matrix (e p) (e p) := by
    rw [DSubInstrument.matrix_post, SubInstrument.frame_relabel, SubInstrument.relabel_branch_apply]
    rfl
  rw [hmat]; rfl

omit [AddCommGroup X] [AddCommGroup Z] in
/-- Any `HwReg`-predicate preserved by `hwReadMat c` is preserved by `readOptInst`. -/
theorem querySupportedOn_readOptInst {A : QReg} (c : HwRead X Z M0)
    {P Q : Set (HwReg X Z M0)}
    (hstep : ∀ o m' s' s, hwReadMat c (hwReadPair c o m') s' s ≠ 0 → s ∈ P → s' ∈ Q)
    {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (hρ : QuerySupportedOn (fun p : A × HwReg X Z M0 ↦ p.2) P ρ.matrix)
    (o : hwReadOptResult c) :
    QuerySupportedOn (fun p : A × HwReg X Z M0 ↦ p.2) Q ((readOptInst A c).post ρ o).matrix := by
  intro p₁ p₂ hne
  rw [matrix_post_readOptInst, Matrix.sum_apply] at hne
  obtain ⟨m', _, hm'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [matrix_post_readInst] at hm'
  simp only [MatrixMap.conj_apply, Matrix.mul_apply, conjTranspose_apply] at hm'
  obtain ⟨q₂, _, hq₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm'
  obtain ⟨q₁, _, hq₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hq₂)
  obtain ⟨h1, h2⟩ := hρ q₁ q₂ (right_ne_zero_of_mul hq₁)
  have hk1 : hwReadMat c (hwReadPair c o m') p₁.2 q₁.2 ≠ 0 := by
    have h := left_ne_zero_of_mul hq₁
    simp only [kroneckerMap_apply, mul_ne_zero_iff] at h
    exact h.2
  have hk2 : hwReadMat c (hwReadPair c o m') p₂.2 q₂.2 ≠ 0 := by
    have h := star_ne_zero.mp (right_ne_zero_of_mul hq₂)
    simp only [kroneckerMap_apply, mul_ne_zero_iff] at h
    exact h.2
  exact ⟨hstep o m' p₁.2 q₁.2 hk1 h1, hstep o m' p₂.2 q₂.2 hk2 h2⟩

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
/-- `readKrausH` never changes `D.k` or `D.k'`. -/
theorem readKrausH_keeps_dk_dk' (z : Z) (upd : M0 → Option X → M0) (r : Option X × M0)
    {s' s : HwReg X Z M0} (h : readKrausH z upd r s' s ≠ 0) :
    s'.1.2 = s.1.2 ∧ s'.2.1 = s.2.1 := by
  simp only [readKrausH, clsKraus, of_apply, kroneckerMap_apply, Matrix.one_apply] at h
  split_ifs at h with hc h12
  · exact ⟨h12, by rw [hc.2]⟩
  all_goals simp at h

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
/-- `readKrausH z` only modifies `D.h` at `z`. -/
theorem readKrausH_keeps_dh_ne (z : Z) (upd : M0 → Option X → M0) (r : Option X × M0)
    {s' s : HwReg X Z M0} (h : readKrausH z upd r s' s ≠ 0) {z' : Z} (hz' : z' ≠ z) :
    s'.1.1 z' = s.1.1 z' := by
  simp only [readKrausH, clsKraus, of_apply, kroneckerMap_apply, Matrix.one_apply] at h
  have hcell : cellRead s.2.1.1 z r.1 s'.1.1 s.1.1 ≠ 0 := by
    split_ifs at h <;> simp_all
  exact cellRead_apply_ne_zero hcell z' hz'

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
/-- `readKrausK'` never changes `D.h` or `D.k`, and only modifies `D.k'` at `x`. -/
theorem readKrausK'_keeps_dh_dk_ne (x : X) (upd : M0 → Option Z → M0) (r : Option Z × M0)
    {s' s : HwReg X Z M0} (h : readKrausK' x upd r s' s ≠ 0) :
    s'.1.1 = s.1.1 ∧ s'.1.2.1 = s.1.2.1 ∧ s'.2.1 = s.2.1 ∧
      ∀ x', x' ≠ x → s'.1.2.2 x' = s.1.2.2 x' := by
  simp only [readKrausK', clsKraus, of_apply, kroneckerMap_apply, Matrix.one_apply] at h
  split_ifs at h with hc h1 h2
  · have hcell : cellRead s.2.1.2.2 x r.1 s'.1.2.2 s.1.2.2 ≠ 0 := by
      simpa using h
    exact ⟨h1, h2, by rw [hc.2], fun x' hx' ↦ cellRead_apply_ne_zero hcell x' hx'⟩
  all_goals simp at h

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
/-- `readKrausK` never changes `D.h` or `D.k'`, and only modifies `D.k` at `x`. -/
theorem readKrausK_keeps_dh_dk'_ne (x : X) (upd : M0 → Option Z → M0) (r : Option Z × M0)
    {s' s : HwReg X Z M0} (h : readKrausK x upd r s' s ≠ 0) :
    s'.1.1 = s.1.1 ∧ s'.1.2.2 = s.1.2.2 ∧ s'.2.1 = s.2.1 ∧
      ∀ x', x' ≠ x → s'.1.2.1 x' = s.1.2.1 x' := by
  simp only [readKrausK, clsKraus, of_apply, kroneckerMap_apply, Matrix.one_apply] at h
  split_ifs at h with hc h1 h3
  · have hcell : cellRead s.2.1.2.1 x r.1 s'.1.2.1 s.1.2.1 ≠ 0 := by
      simpa using h
    exact ⟨h1, h3, by rw [hc.2], fun x' hx' ↦ cellRead_apply_ne_zero hcell x' hx'⟩
  all_goals simp at h

end PolySupp

theorem supportedW_optRetain {A : QReg} (flag : Bool)
    (S : Set (HwReg QuantumBridge.X QuantumBridge.Z M0))
    {W : Hw QuantumBridge.X QuantumBridge.Z} {G : ℕ}
    {ρ : SubState (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))}
    (hρ : SupportedW W G ρ) :
    SupportedW W G (optRetain flag S ρ) := by
  cases flag
  · simpa [optRetain] using hρ
  · simpa [optRetain] using supportedW_retain hρ (liftHwSet (A := A) S)

theorem countPot_optRetain_le {A : QReg} (sel : QuantumBridge.X → Prop) (flag : Bool)
    (S : Set (HwReg QuantumBridge.X QuantumBridge.Z M0))
    (ρ : SubState (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))) :
    countPot sel (optRetain flag S ρ).matrix ≤ countPot sel ρ.matrix := by
  cases flag
  · simp [optRetain]
  · simpa [optRetain] using countPot_retain_le sel (liftHwSet (A := A) S) ρ

theorem supportedW_layerBlock {m : ℕ} (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (d : Fin m → Bool) (E : QReg) {A : QReg}
    (ℓ : A ≃ reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E)
    {W : Hw QuantumBridge.X QuantumBridge.Z} {G : ℕ}
    {ρ : SubState (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))}
    (hρ : SupportedW W G ρ) :
    SupportedW W (G + 6 * m)
      (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
        (layerBlock Unit Unit (m := m) π d E ℓ)).post
        ρ ⟨QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E), ⟨rfl, ()⟩⟩) := by
  have hports : OnlyPorts (LayerOnlyPort (X := QuantumBridge.X) (Z := QuantumBridge.Z) (m := m))
      (layerBlock Unit Unit (m := m) π d E ℓ) :=
    onlyPorts_mono (fun i hi ↦ by cases i <;> first | exact trivial | exact hi.elim)
      (onlyPorts_isLayerPort_layerBlock (S := Unit) (M' := Unit) π d E ℓ)
  have hchg : IFreeM.IsChargeBound (layerBlock Unit Unit (m := m) π d E ℓ)
      (portCharge (layerClock (X := QuantumBridge.X) (Z := QuantumBridge.Z) (m := m))) 6 := by
    simpa only [mul_one] using
      layerBlock_charge (S := Unit) (M' := Unit)
        (κ := layerClock (X := QuantumBridge.X) (Z := QuantumBridge.Z) (m := m))
        (c₀ := 1) (fun _ ↦ le_rfl) π d E ℓ
  exact supported_hwLab_m0_dbGrade_mixR_layer (layerBlock Unit Unit (m := m) π d E ℓ)
    hports hchg hρ _

theorem countPot_layerBlock_le {m : ℕ} (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (d : Fin m → Bool) (E : QReg) {A : QReg}
    (ℓ : A ≃ reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E)
    (sel : QuantumBridge.X → Prop)
    (ρ : SubState (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))) :
    countPot sel (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
        (layerBlock Unit Unit (m := m) π d E ℓ)).post
        ρ ⟨QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E), ⟨rfl, ()⟩⟩).matrix ≤
      countPot sel ρ.matrix + ((6 * m : ℕ) : ℝ≥0∞) * wt ρ := by
  have hports : OnlyPorts (LayerOnlyPort (X := QuantumBridge.X) (Z := QuantumBridge.Z) (m := m))
      (layerBlock Unit Unit (m := m) π d E ℓ) :=
    onlyPorts_mono (fun i hi ↦ by cases i <;> first | exact trivial | exact hi.elim)
      (onlyPorts_isLayerPort_layerBlock (S := Unit) (M' := Unit) π d E ℓ)
  have hchg : IFreeM.IsChargeBound (layerBlock Unit Unit (m := m) π d E ℓ)
      (portCharge (layerClock (X := QuantumBridge.X) (Z := QuantumBridge.Z) (m := m))) 6 := by
    simpa only [mul_one] using
      layerBlock_charge (S := Unit) (M' := Unit)
        (κ := layerClock (X := QuantumBridge.X) (Z := QuantumBridge.Z) (m := m))
        (c₀ := 1) (fun _ ↦ le_rfl) π d E ℓ
  have htsum := tsum_countPot_mixR_layer_le sel (layerBlock Unit Unit (m := m) π d E ℓ)
    hports hchg ρ
  have hle := le_tsum (fun y ↦ countPot sel (((mixR QuantumBridge.X QuantumBridge.Z m m0).run
    .instruments (layerBlock Unit Unit (m := m) π d E ℓ)).post ρ y).matrix)
    ⟨QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E), ⟨rfl, ()⟩⟩
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hle.trans htsum

theorem wt_layerBlock_le {m : ℕ} (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (d : Fin m → Bool) (E : QReg) {A : QReg}
    (ℓ : A ≃ reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E)
    (ρ : SubState (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))) :
    wt (A := QReg.of (QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E) ×
        QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
      (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
        (layerBlock Unit Unit (m := m) π d E ℓ)).post
        ρ ⟨QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E), ⟨rfl, ()⟩⟩) ≤
      wt ρ := by
  let di := leafInst ((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
    (layerBlock Unit Unit (m := m) π d E ℓ))
  have hrew : (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
      (layerBlock Unit Unit (m := m) π d E ℓ)).post ρ
        ⟨QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E), ⟨rfl, ()⟩⟩) =
      di.post ρ () := (post_leafInst _ ρ ()).symm
  rw [hrew]
  exact (le_tsum (fun u : Unit ↦ wt (di.post ρ u)) ()).trans (tsum_wt_post_le di ρ)

private theorem qcomp_bind_congr_wc {m : ℕ} {α β : Type}
    (x : QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U α)
    {k₁ k₂ : α → QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U β}
    (h : ∀ a, k₁ a = k₂ a) : x.bind k₁ = x.bind k₂ :=
  congrArg (QuantumComp₂.bind x) (funext h)

private theorem qcomp_bind_assoc_wc {m : ℕ} {α β γ : Type}
    (x : QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U α)
    (k : α → QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U β)
    (l : β → QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U γ) :
    (x.bind k).bind l = x.bind (fun a ↦ (k a).bind l) :=
  FreeM₂.bind_assoc x k l

private theorem posSemidef_eq_zero_of_diag_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) {p : α} (hp : M p p = 0) (q : α) :
    M p q = 0 ∧ M q p = 0 := by
  have hherm : M q p = star (M p q) := by
    simpa [conjTranspose_apply] using (congrFun (congrFun hM.isHermitian q) p).symm
  have h1 : M p q = 0 := by
    by_contra hne
    by_cases hpq : p = q
    · exact hne (hpq ▸ hp)
    · have hquad (t : ℝ) : 0 ≤ t * 2 + t ^ 2 * (M q q).re := by
        let z : ℂ := (t : ℂ) * star (M p q)
        let v : α → ℂ := fun a ↦ if a = p then 1 else if a = q then z else 0
        have hnn := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 v)).1
        have hmv (a : α) : (M *ᵥ v) a = M a p + z * M a q := by
          simp only [Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_add p q hpq (fun k _ hk ↦ by simp [v, hk.1, hk.2])
              (fun h ↦ absurd (Finset.mem_univ p) h) (fun h ↦ absurd (Finset.mem_univ q) h)]
          simp [v, Ne.symm hpq, mul_comm]
        have hdot : (star v ⬝ᵥ (M *ᵥ v)) =
            (t : ℂ) * (star (M p q) * M p q + M p q * star (M p q)) +
              ((t : ℂ) ^ 2 * (M p q * star (M p q))) * M q q := by
          simp only [dotProduct]
          rw [Finset.sum_eq_add p q hpq (fun k _ hk ↦ by simp [v, hk.1, hk.2])
              (fun h ↦ absurd (Finset.mem_univ p) h) (fun h ↦ absurd (Finset.mem_univ q) h)]
          rw [hmv p, hmv q]
          simp only [Pi.star_apply, v, z, ↓reduceIte, Ne.symm hpq, star_one, one_mul, hp, zero_add,
            star_mul', Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply, hherm]
          ring
        have hre : (star v ⬝ᵥ (M *ᵥ v)).re =
            Complex.normSq (M p q) * (t * 2 + t ^ 2 * (M q q).re) := by
          have hns : M p q * star (M p q) = (Complex.normSq (M p q) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj]
          have hns' : star (M p q) * M p q = (Complex.normSq (M p q) : ℂ) := by
            rw [mul_comm, hns]
          rw [hdot, hns, hns', ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
              ← Complex.ofReal_mul]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          ring
        rw [hre] at hnn
        exact nonneg_of_mul_nonneg_right hnn (Complex.normSq_pos.mpr hne)
      have hqq : 0 ≤ (M q q).re := (Complex.nonneg_iff.mp (hM.diag_nonneg (i := q))).1
      set d := (M q q).re
      have hd1 : 0 < d + 1 := by linarith
      have hbad := hquad (-(1 / (d + 1)))
      have hcalc : -(1 / (d + 1)) * 2 + (-(1 / (d + 1))) ^ 2 * d < 0 := by
        have h1' : (-(1 / (d + 1))) ^ 2 * d ≤ (-(1 / (d + 1))) ^ 2 * (d + 1) := by nlinarith
        have h2' : -(1 / (d + 1)) * 2 + (-(1 / (d + 1))) ^ 2 * (d + 1) = -(1 / (d + 1)) := by
          field_simp; ring
        have h3' : 0 < 1 / (d + 1) := by positivity
        linarith
      linarith
  exact ⟨h1, by rw [hherm, h1, star_zero]⟩

private noncomputable abbrev qcompPure {X Z S M' : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M']
    {m : ℕ} {α : Type} (a : α) : QComp (mixSpec X Z S M' m) U U α :=
  IFreeM.pure ⟨rfl, a⟩

private theorem mixSpongeHash_singleton_bind {X Z S M' : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] [AddCommGroup X] [AddCommGroup Z]
    [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] {m : ℕ} {β : Type}
    (π : Equiv.Perm (X × Z)) (x : X) (k : X → QComp (mixSpec X Z S M' m) U U β) :
    (mixSpongeHash π [x]).bind k =
      (mixReadK x fun m' _ ↦ m').bind fun ok ↦
        let p := π (x, ok.getD 0)
        (mixReadK' p.1 fun m' _ ↦ m').bind fun ok' ↦
          (mixReadH (p.2 + ok'.getD 0) fun m' _ ↦ m').bind fun oh ↦
            k (p.1 + oh.getD 0) := by
  unfold mixSpongeHash mixReadAbsorb mixReadStep
  simp only [zero_add]
  refine (FreeM₂.bind_assoc _ _ _).trans ?_
  refine (FreeM₂.bind_assoc _ _ _).trans ?_
  refine (FreeM₂.bind_assoc _ _ _).trans ?_
  refine congrArg _ (funext fun ok ↦ ?_)
  refine (FreeM₂.bind_assoc _ _ _).trans ?_
  refine congrArg _ (funext fun ok' ↦ ?_)
  refine (FreeM₂.bind_assoc _ _ _).trans ?_
  refine congrArg _ (funext fun oh ↦ ?_)
  rfl

/-- One-step unfolding of `mixRandomizerAux` into `mixReadK`, `mixReadK'`, `mixReadH`. -/
private theorem mixRandomizerAux_unfold {m : ℕ}
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P root : Word) (e : Idx) (msg : Msg) (w : Word) (attempts c : ℕ) :
    mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π P root e.val msg
      (Spec.toNat w.toList) (attempts + 1) c =
      let x_c := digitsBlock P root e msg (shiftWord w c)
      (mixReadK x_c fun m' _ ↦ m').bind fun ok ↦
        let p := π (x_c, ok.getD 0)
        (mixReadK' p.1 fun m' _ ↦ m').bind fun ok' ↦
          (mixReadH (p.2 + ok'.getD 0) fun m' _ ↦ m').bind fun oh ↦
            if (digitsOfWord (wordOf160 (truncate160 (p.1 + oh.getD 0)))).sum = T then
              qcompPure (some ((shiftWord w c).toList,
                digitsOfWord (wordOf160 (truncate160 (p.1 + oh.getD 0)))))
            else mixRandomizerAux π P root e.val msg (Spec.toNat w.toList) attempts (c + 1) := by
  have h1 : mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π P root e.val msg
      (Spec.toNat w.toList) (attempts + 1) c =
      (mixRandStep (S := Unit) (M' := Unit) (m := m) π P root e.val msg (Spec.toNat w.toList) c).bind fun res ↦
        match res with
        | some a => qcompPure (some a)
        | none => mixRandomizerAux π P root e.val msg (Spec.toNat w.toList) attempts (c + 1) := by
    unfold mixRandomizerAux
    rw [mixRetry]
    refine qcomp_bind_congr_wc _ fun res ↦ by cases res <;> rfl
  rw [h1]
  unfold mixRandStep
  have hRw : be N ((Spec.toNat w.toList + c) % 2 ^ (8 * N)) = (shiftWord w c).toList :=
    (shiftWord_toList w c).symm
  dsimp only
  rw [hRw, blocks_digitsInput_eq_singleton]
  refine (qcomp_bind_assoc_wc _ _ _).trans ?_
  refine (mixSpongeHash_singleton_bind π _ _).trans ?_
  refine qcomp_bind_congr_wc _ fun ok ↦ qcomp_bind_congr_wc _ fun ok' ↦ qcomp_bind_congr_wc _ fun oh ↦ ?_
  generalize digitsOfWord (wordOf160 (truncate160 ((π (digitsBlock P root e msg (shiftWord w c), ok.getD 0)).1 + oh.getD 0))) = ds
  by_cases hsum : ds.sum = T
  · simp only [hsum, ↓reduceIte]; rfl
  · simp only [hsum, ↓reduceIte]; rfl

private theorem diagMass_sum_eq {A : QReg} {ι : Type} [Fintype ι] (S : Set A)
    (σ : SubState A) (τ : ι → SubState A) (hsum : σ.matrix = ∑ i, (τ i).matrix) :
    diagMass S σ.matrix = ∑ i, diagMass S (τ i).matrix := by
  classical
  unfold diagMass
  have hpt (a : A) : S.indicator (fun p ↦ ENNReal.ofReal (σ.matrix p p).re) a =
      ∑ i : ι, S.indicator (fun p ↦ ENNReal.ofReal ((τ i).matrix p p).re) a := by
    by_cases ha : a ∈ S
    · simp only [Set.indicator_of_mem ha, hsum, Matrix.sum_apply, Complex.re_sum]
      exact ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (Complex.nonneg_iff.mp (τ i).posSemidef.diag_nonneg).1
    · simp [Set.indicator_of_notMem ha]
  simp_rw [hpt]
  rw [Finset.sum_comm]

/-- `mixRandomizerAux` grows `dbGrade` by at most `3 * attempts` and preserves `W` and `m0`. -/
theorem supportedW_mixRandomizerAux {m : ℕ}
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P root : Word) (e : Idx) (msg : Msg) (w : Word) (E : QReg)
    {W : Hw QuantumBridge.X QuantumBridge.Z} :
    ∀ (attempts c G : ℕ)
      {ρ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))},
      SupportedW W G ρ →
      ∀ res : Option (Bytes × List ℕ),
        SupportedW W (G + 3 * attempts)
          (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
            (frameComp E (mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π P root e.val msg
              (Spec.toNat w.toList) attempts c))).post
            ρ ⟨QReg.of (U × E), ⟨rfl, res⟩⟩)
  | 0, c, G, ρ, hρ, res => by
      intro p₁ p₂ hne
      have h0 : mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π P root e.val msg
          (Spec.toNat w.toList) 0 c =
          (QuantumComp.pure ⟨rfl, none⟩ : QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U _) := by
        unfold mixRandomizerAux; rw [mixRetry]; rfl
      rw [h0] at hne
      rcases p₁ with ⟨⟨u₁, e₁⟩, s₁⟩
      rcases p₂ with ⟨⟨u₂, e₂⟩, s₂⟩
      have hu₁ : u₁ = () := Subsingleton.elim _ _; subst hu₁
      have hu₂ : u₂ = () := Subsingleton.elim _ _; subst hu₂
      have hbr := run_frameComp_branch_apply (mixR QuantumBridge.X QuantumBridge.Z m m0) E
        (QuantumComp.pure ⟨rfl, none⟩ : QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U (Option (Bytes × List ℕ)))
        res ρ.matrix () () e₁ e₂ s₁ s₂
      change (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
        (frameComp E (QuantumComp.pure ⟨rfl, none⟩ : QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U (Option (Bytes × List ℕ))))).branch
        ⟨QReg.of (U × E), ⟨rfl, res⟩⟩ ρ.matrix) (((), e₁), s₁) (((), e₂), s₂) ≠ 0 at hne
      rw [hbr] at hne
      have hpure := QuantumRuntime.run_pure (X := QuantumComp₂.Leaf U (Option (Bytes × List ℕ)))
        (mixR QuantumBridge.X QuantumBridge.Z m m0) .instruments
        (⟨rfl, none⟩ : QuantumComp₂.Leaf U (Option (Bytes × List ℕ)) U)
      have hne1 : (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
        (QuantumComp.pure ⟨rfl, none⟩ : QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U (Option (Bytes × List ℕ)))).branch
        ⟨U, ⟨rfl, res⟩⟩ (ρ.matrix.submatrix (fun q ↦ ((q.1, e₁), q.2)) (fun q ↦ ((q.1, e₂), q.2))))
        ((), s₁) ((), s₂) ≠ 0 := hne
      rw [hpure] at hne1
      by_cases hr : res = none
      · subst hr
        rw [DSubInstrument.branch_ret_self, LinearMap.id_apply] at hne1
        simpa only [Nat.mul_zero, Nat.add_zero] using hρ (((), e₁), s₁) (((), e₂), s₂) hne1
      · have hne' : (⟨U, ⟨rfl, res⟩⟩ : Σ u, QuantumComp₂.Leaf U (Option (Bytes × List ℕ)) u) ≠ ⟨U, ⟨rfl, none⟩⟩ :=
          fun h ↦ hr (by cases h; rfl)
        rw [DSubInstrument.branch_ret_of_ne _ hne'] at hne1
        exact absurd rfl hne1
  | attempts + 1, c, G, ρ, hρ, res => by
      let bad (s : HwReg QuantumBridge.X QuantumBridge.Z M0) : Prop :=
        ¬(s.2.1 = W ∧ s.2.2 = m0 ∧ dbGrade s.1 ≤ G + 3 * (attempts + 1))
      let Sbad : Set (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) :=
        liftHwSet (A := QReg.of (U × E)) {s | bad s}
      let F (b : Option (Bytes × List ℕ))
          (σ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))) : ℝ≥0∞ :=
        if b = res then diagMass Sbad σ.matrix else 0
      have hF0 : ∀ b σ, σ.matrix = 0 → F b σ = 0 := fun b σ h0 ↦ by
        dsimp only [F]; split_ifs <;> simp [h0, diagMass]
      have hFadd : ∀ b σ {ι : Type} [Fintype ι] (τ : ι → _), σ.matrix = ∑ i, (τ i).matrix →
          F b σ = ∑ i, F b (τ i) := fun b σ _ _ τ hsum ↦ by
        dsimp only [F]
        by_cases hb : b = res
        · simp only [hb, ↓reduceIte]; exact diagMass_sum_eq Sbad σ τ hsum
        · simp only [hb, ↓reduceIte, Finset.sum_const_zero]
      have hdm_zero : ∀ (σ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))))
          {G' : ℕ}, SupportedW W G' σ → G' ≤ G + 3 * (attempts + 1) → diagMass Sbad σ.matrix = 0 := by
        intro σ G' hσ hle
        unfold diagMass
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        by_cases hp : p ∈ Sbad
        · rw [Set.indicator_of_mem hp]
          have h0 : σ.matrix p p = 0 := by
            by_contra hne
            have hs := (hσ p p hne).1
            exact hp ⟨hs.1, hs.2.1, hs.2.2.trans hle⟩
          simp [h0]
        · rw [Set.indicator_of_notMem hp]
      let x_c := digitsBlock P root e msg (shiftWord w c)
      have hzero : (∑' b : Option (Bytes × List ℕ),
          F b (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
            (frameComp E (mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π P root e.val msg
              (Spec.toNat w.toList) (attempts + 1) c))).post ρ ⟨QReg.of (U × E), ⟨rfl, b⟩⟩)) = 0 := by
        rw [mixRandomizerAux_unfold π P root e msg w attempts c, tsum_post_frameComp_bind E _ _ F hFadd ρ]
        refine Finset.sum_eq_zero fun ok _ ↦ ?_
        rw [post_frameComp_mixReadK, tsum_post_frameComp_bind E _ _ F hFadd _]
        have hρ1 := supportedW_readOptInst (.readK x_c fun m' _ ↦ m') rfl hρ ok
        refine Finset.sum_eq_zero fun ok' _ ↦ ?_
        rw [post_frameComp_mixReadK', tsum_post_frameComp_bind E _ _ F hFadd _]
        have hρ2 := supportedW_readOptInst (.readK' (π (x_c, ok.getD 0)).1 fun m' _ ↦ m') rfl hρ1 ok'
        refine Finset.sum_eq_zero fun oh _ ↦ ?_
        rw [post_frameComp_mixReadH]
        have hρ3 := supportedW_readOptInst (.readH ((π (x_c, ok.getD 0)).2 + ok'.getD 0) fun m' _ ↦ m') rfl hρ2 oh
        by_cases hsum : (digitsOfWord (wordOf160 (truncate160 ((π (digitsBlock P root e msg (shiftWord w c), ok.getD 0)).1 + oh.getD 0)))).sum = T
        · rw [ite_eq_left hsum]
          change (∑' b : Option (Bytes × List ℕ), F b (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
            (frameComp E (IFreeM.pure ⟨rfl, some _⟩))).post _ ⟨QReg.of (U × E), ⟨rfl, b⟩⟩)) = 0
          rw [tsum_post_frameComp_pure E _ F hF0 _]
          dsimp only [F]
          by_cases hb : some ((shiftWord w c).toList,
              digitsOfWord (wordOf160 (truncate160 ((π (digitsBlock P root e msg (shiftWord w c), ok.getD 0)).1 + oh.getD 0)))) = res
          · simp only [hb, ↓reduceIte]; exact hdm_zero _ hρ3 (by omega)
          · simp only [hb, ↓reduceIte]
        · rw [ite_eq_right hsum]
          refine tsum_eq_zero_iff.mpr fun b ↦ ?_
          have hih := supportedW_mixRandomizerAux (m := m) π P root e msg w E attempts (c + 1) (G + 1 + 1 + 1) hρ3 b
          dsimp only [F]
          by_cases hb : b = res
          · simp only [hb, ↓reduceIte]; exact hdm_zero _ hih (by omega)
          · simp only [hb, ↓reduceIte]
      set σ := ((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
        (frameComp E (mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π P root e.val msg
          (Spec.toNat w.toList) (attempts + 1) c))).post ρ ⟨QReg.of (U × E), ⟨rfl, res⟩⟩
      have hres0 : diagMass Sbad σ.matrix = 0 := by
        have h := (tsum_eq_zero_iff.mp hzero) res
        simpa only [F, ↓reduceIte] using h
      have hdiag0 (p : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0) (hp : bad p.2) :
          σ.matrix p p = 0 := by
        unfold diagMass at hres0
        have hle := Finset.single_le_sum (f := fun q ↦ Sbad.indicator (fun a ↦ ENNReal.ofReal (σ.matrix a a).re) q)
          (fun _ _ ↦ zero_le) (Finset.mem_univ p)
        rw [hres0, Set.indicator_of_mem (show p ∈ Sbad from hp)] at hle
        have hre0 : (σ.matrix p p).re = 0 :=
          le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm hle zero_le))
            (Complex.nonneg_iff.mp σ.posSemidef.diag_nonneg).1
        have him0 : (σ.matrix p p).im = 0 :=
          (Complex.nonneg_iff.mp σ.posSemidef.diag_nonneg).2.symm
        exact Complex.ext hre0 him0
      intro p₁ p₂ hne
      constructor
      · by_contra hbad; exact hne (posSemidef_eq_zero_of_diag_eq_zero σ.posSemidef (hdiag0 p₁ hbad) p₂).1
      · by_contra hbad; exact hne (posSemidef_eq_zero_of_diag_eq_zero σ.posSemidef (hdiag0 p₂ hbad) p₁).2

/-- `mixRandomizerAux` preserves `countPot sel` whenever `sel` is disjoint from all `DIGITS` blocks
of `(P, root, e, msg)`. -/
theorem tsum_countPot_mixRandomizerAux_eq {m : ℕ}
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P root : Word) (e : Idx) (msg : Msg) (w : Word) (E : QReg)
    (sel : QuantumBridge.X → Prop)
    (hdisj : ∀ R : Word, ¬sel (digitsBlock P root e msg R)) :
    ∀ (attempts c : ℕ)
      (ρ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
      (∑' res : Option (Bytes × List ℕ),
        countPot sel (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
          (frameComp E (mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π P root e.val msg
            (Spec.toNat w.toList) attempts c))).post
          ρ ⟨QReg.of (U × E), ⟨rfl, res⟩⟩).matrix) =
      countPot sel ρ.matrix
  | 0, c, ρ => by
      have h0 : mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π P root e.val msg
          (Spec.toNat w.toList) 0 c =
          (IFreeM.pure ⟨rfl, none⟩ : QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U _) := by
        unfold mixRandomizerAux; rw [mixRetry]
      rw [h0]
      exact tsum_post_frameComp_pure E (none : Option (Bytes × List ℕ))
        (fun _ σ ↦ countPot sel σ.matrix) (fun _ σ h ↦ by simp [h, countPot]) ρ
  | attempts + 1, c, ρ => by
      let x_c := digitsBlock P root e msg (shiftWord w c)
      have hadd : ∀ (_ : Option (Bytes × List ℕ))
          (σ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))))
          {ι : Type} [Fintype ι]
          (τ : ι → SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
          σ.matrix = ∑ i, (τ i).matrix →
          countPot sel σ.matrix = ∑ i, countPot sel (τ i).matrix := fun _ σ _ _ τ h ↦ by
        rw [h]; exact countPot_tsum sel _ fun i ↦ (τ i).posSemidef
      rw [mixRandomizerAux_unfold π P root e msg w attempts c,
          tsum_post_frameComp_bind E _ _ (fun _ σ ↦ countPot sel σ.matrix) hadd ρ]
      refine (Finset.sum_congr rfl fun ok _ ↦ ?_).trans
        (sum_countPot_readOptInst_k_eq (QReg.of (U × E)) sel x_c (hdisj (shiftWord w c)) (fun m' _ ↦ m') ρ)
      rw [post_frameComp_mixReadK, tsum_post_frameComp_bind E _ _ (fun _ σ ↦ countPot sel σ.matrix) hadd _]
      refine (Finset.sum_congr rfl fun ok' _ ↦ ?_).trans
        (sum_countPot_readOptInst_k'_eq (QReg.of (U × E)) sel (π (x_c, ok.getD 0)).1 (fun m' _ ↦ m') _)
      rw [post_frameComp_mixReadK', tsum_post_frameComp_bind E _ _ (fun _ σ ↦ countPot sel σ.matrix) hadd _]
      refine (Finset.sum_congr rfl fun oh _ ↦ ?_).trans
        (sum_countPot_readOptInst_h_eq (QReg.of (U × E)) sel ((π (x_c, ok.getD 0)).2 + ok'.getD 0) (fun m' _ ↦ m') _)
      rw [post_frameComp_mixReadH]
      by_cases hsum : (digitsOfWord (wordOf160 (truncate160 ((π (digitsBlock P root e msg (shiftWord w c), ok.getD 0)).1 + oh.getD 0)))).sum = T
      · rw [ite_eq_left hsum]
        dsimp only [qcompPure]
        exact tsum_post_frameComp_pure E _ (fun _ σ ↦ countPot sel σ.matrix)
          (fun _ σ h ↦ by simp [h, countPot]) _
      · rw [ite_eq_right hsum]
        exact tsum_countPot_mixRandomizerAux_eq π P root e msg w E sel hdisj attempts (c + 1) _

/-- `evalTries` is bounded by `wt ρ` whenever the continuation `K` is bounded by `wt`. -/
theorem evalTries_le_wt (b : Fin (H + 1)) {n m : ℕ} (cfg : RunCfg) (A : ℕ) (isFresh : Bool)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (u : Fin n) (r : Req) (w : Word) (E : QReg)
    (K : Option (Bytes × List ℕ) →
      SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞)
    (hK : ∀ res σ, K res σ ≤ wt σ) :
    ∀ (rem c : ℕ) (ρ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
      evalTries (m := m) b cfg A isFresh t₀ π P starts surr W_tree u r w E K rem c ρ ≤ wt ρ
  | 0, c, ρ => by
      dsimp only [evalTries]
      split_ifs
      · exact zero_le
      · let d := (mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
          (frameComp E (mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π (P u)
            (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)) r.1.val r.2 (Spec.toNat w.toList) (A - c) c))
        let d0 := leafInst d
        have hpost (res : Option (Bytes × List ℕ)) :
            d.post ρ ⟨QReg.of (U × E), ⟨rfl, res⟩⟩ = d0.post ρ res := (post_leafInst d ρ res).symm
        refine (tsum_le_tsum fun res ↦ by rw [hpost res]; exact hK res _).trans (tsum_wt_post_le d0 ρ)
  | rem + 1, c, ρ => by
      dsimp only [evalTries]
      let x_c := digitsBlock (P u) (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)) r.1 r.2 (shiftWord w c)
      have hwtK : (∑ ok : Option QuantumBridge.Z,
          wt ((readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok)) ≤ wt ρ := by
        have h := tsum_wt_post_le (readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')) ρ
        rwa [tsum_fintype] at h
      refine (Finset.sum_le_sum fun ok _ ↦ ?_).trans hwtK
      let p := π (x_c, ok.getD 0)
      let ρ1' := optRetain cfg.cutK' (emptyK'Set π W_tree x_c p.1)
        ((readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok)
      have hwtK' : (∑ ok' : Option QuantumBridge.Z,
          wt ((readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')).post ρ1' ok')) ≤ wt ρ1' := by
        have h := tsum_wt_post_le (readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')) ρ1'
        rwa [tsum_fintype] at h
      refine (Finset.sum_le_sum fun ok' _ ↦ ?_).trans (hwtK'.trans (wt_optRetain_le _ _ _))
      let z_out := p.2 + ok'.getD 0
      let ρ2' := optRetain cfg.cutH (freshHSet π W_tree p.1 z_out)
        ((readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')).post ρ1' ok')
      have hwtH : (∑ oh : Option QuantumBridge.X,
          wt ((readOptInst (QReg.of (U × E)) (.readH z_out fun m' _ ↦ m')).post ρ2' oh)) ≤ wt ρ2' := by
        have h := tsum_wt_post_le (readOptInst (QReg.of (U × E)) (.readH z_out fun m' _ ↦ m')) ρ2'
        rwa [tsum_fintype] at h
      refine (Finset.sum_le_sum fun oh _ ↦ ?_).trans (hwtH.trans (wt_optRetain_le _ _ _))
      by_cases hsum : (digitsOfWord (wordOf160 (truncate160 (p.1 + oh.getD 0)))).sum = T
      · rw [ite_eq_left hsum]
        exact (hK _ _).trans (wt_optRetain_le _ _ _)
      · rw [ite_eq_right hsum]
        exact evalTries_le_wt b cfg A isFresh t₀ π P starts surr W_tree u r w E K hK rem (c + 1) _

/-- `evalRun` is bounded by `wt ρ` whenever the leaf functional `F` is bounded by `wt`. -/
theorem evalRun_le_wt (b : Fin (H + 1)) {n m : ℕ} {α : Type} (cfg : RunCfg) (L A : ℕ)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (F : Option α → SlotMemo n →
      SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞)
    (hF : ∀ a sm σ, F a sm σ ≤ wt σ) :
    ∀ {B : QReg}
      (x : QuantumComp LocalSig.instruments.{0} (spec (Rpm m) n) (QuantumComp₂.Leaf U (Option α)) B)
      (sm : SlotMemo n)
      (ρ : SubState (QReg.of (B × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
      evalRun (m := m) b cfg L A t₀ π P starts surr W_tree F x sm ρ ≤ wt ρ := by
  intro B x
  induction x using QuantumComp.inductionOn with
  | pure C v =>
      rcases v with ⟨hEq, a⟩; subst hEq
      intro sm ρ; exact hF a sm ρ
  | primBind C o next ih =>
      rcases o with ⟨Ω, nextO, ins⟩
      intro sm ρ
      let dF : DSubInstrument (QReg.of (C × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) Ω
          (fun ω ↦ (QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))).carrier) :=
        ins.frame (QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))
      rw [evalRun_primBind]
      exact (tsum_le_tsum fun ω ↦ ih ω sm (dF.post ρ ω)).trans
        (tsum_wt_post_le (A := QReg.of (C × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
          (Y := fun ω ↦ QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) dF ρ)
  | queryBind C i E ℓ next ih =>
      intro sm ρ
      cases i with
      | direct d =>
          rw [evalRun_queryBind_direct]
          exact (ih () sm _).trans (wt_layerBlock_le π d E ℓ ρ)
      | sign u r =>
          rw [evalRun_queryBind_sign]
          refine (avg_mono fun w ↦ (evalTries_le_wt (m := m) b cfg A _ t₀ π P starts surr W_tree u r w E _
            (fun res σ ↦ ih _ _ σ) L 0 _).trans (wt_optRetain_le _ _ _)).trans ?_
          rw [avg_const]
          exact (wt_relabel_eq (B := QReg.of (U × E)) (D := QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)) ℓ ρ).le

end TwinTools

/-! ## Section 2: Empty-cell read mass on `readOptInst` and concrete Keccak cardinalities -/

section EmptyReadMass

section PolyEmpty

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Nonempty X]
  [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z]

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
private theorem trace_diag_mul_sum {A : Type} [Fintype A] [DecidableEq A]
    (f : HwReg X Z M0 → ℝ) {ι : Type} [Fintype ι]
    (M : ι → Matrix (A × HwReg X Z M0) (A × HwReg X Z M0) ℂ) :
    (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M0 ↦ (f r : ℂ)) * ∑ i : ι, M i).trace.re =
      ∑ i : ι, (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M0 ↦ (f r : ℂ)) * M i).trace.re := by
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem ofReal_trace_diag_ind_eq_diagMass {A : QReg} (S : Set (HwReg X Z M0))
    [DecidablePred (· ∈ S)] (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))) :
    ENNReal.ofReal (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M0 ↦
        (Complex.ofReal (if r ∈ S then (1 : ℝ) else 0))) * ρ.matrix).trace.re =
      diagMass {p : A × HwReg X Z M0 | p.2 ∈ S} ρ.matrix := by
  classical
  unfold diagMass
  have h1 : (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M0 ↦
        (Complex.ofReal (if r ∈ S then (1 : ℝ) else 0))) * ρ.matrix).trace.re =
      ∑ p : A × HwReg X Z M0, if p.2 ∈ S then (ρ.matrix p p).re else 0 := by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hentry : (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M0 ↦
        (Complex.ofReal (if r ∈ S then (1 : ℝ) else 0))) * ρ.matrix) p p =
        (Complex.ofReal (if p.2 ∈ S then (1 : ℝ) else 0)) * ρ.matrix p p := by
      simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, diagonal_apply]
      rw [Finset.sum_eq_single p (fun q _ hne ↦ by
        by_cases h1 : p.1 = q.1
        · have h2 : p.2 ≠ q.2 := fun h2 ↦ hne (Prod.ext h1.symm h2.symm)
          simp [h2]
        · simp [h1]) (by simp)]
      simp
    rw [hentry]
    by_cases hp : p.2 ∈ S
    · simp only [hp, ↓reduceIte, Complex.ofReal_one, one_mul]
    · simp only [hp, ↓reduceIte, Complex.ofReal_zero, zero_mul, Complex.zero_re]
  rw [h1, ENNReal.ofReal_sum_of_nonneg fun p _ ↦ by
    by_cases hp : p.2 ∈ S
    · simp only [hp, ↓reduceIte]; exact (Complex.nonneg_iff.mp ρ.posSemidef.diag_nonneg).1
    · simp [hp]]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p.2 ∈ S
  · simp [hp, Set.indicator_of_mem]
  · simp [hp, Set.indicator_of_notMem]

omit [AddCommGroup X] [AddCommGroup Z] in
theorem ofReal_trace_diag_readOptInst_k_empty {A : QReg} (x : X) (upd : M0 → Option Z → M0)
    (o : Option Z) (f : HwReg X Z M0 → ℝ)
    (hf : ∀ r' r m', readKrausK x upd (o, m') r' r ≠ 0 → f r' = f r)
    {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (hempty : ∀ p q, ρ.matrix p q ≠ 0 → p.2.2.1.2.1 x = none ∧ p.2.1.2.1 x = none ∧
      q.2.2.1.2.1 x = none ∧ q.2.1.2.1 x = none) :
    ENNReal.ofReal (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M0 ↦ (f r : ℂ)) *
        ((readOptInst A (.readK x upd)).post ρ o).matrix).trace.re =
      (if o.isSome then (Fintype.card Z : ℝ≥0∞)⁻¹ else 0) *
        ENNReal.ofReal (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M0 ↦ (f r : ℂ)) *
          ρ.matrix).trace.re := by
  have htr : (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M0 ↦ (f r : ℂ)) *
        ((readOptInst A (.readK x upd)).post ρ o).matrix).trace.re =
      (if o.isSome then ((Fintype.card Z : ℝ)⁻¹) else 0) *
        (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M0 ↦ (f r : ℂ)) * ρ.matrix).trace.re := by
    rw [matrix_post_readOptInst, trace_diag_mul_sum]
    have hterm (m' : M0) : (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M0 ↦ (f r : ℂ)) *
        ((readInst A (.readK x upd)).post ρ (hwReadPair (.readK x upd) o m')).matrix).trace.re =
        (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M0 ↦ (f r : ℂ)) *
          MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ readKrausK x upd (o, m')) ρ.matrix).trace.re := by
      rw [matrix_post_readInst]; rfl
    simp_rw [hterm]
    refine (trace_diag_conj_readK_empty x upd o f hf hempty).trans ?_
    cases o <;> simp
  rw [htr]
  by_cases ho : o.isSome
  · simp only [ho, ↓reduceIte, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]
  · simp only [ho, Bool.false_eq_true, ↓reduceIte, zero_mul, ENNReal.ofReal_zero]

omit [AddCommGroup X] [AddCommGroup Z] in
theorem ofReal_trace_diag_readOptInst_k'_empty {A : QReg} (x : X) (upd : M0 → Option Z → M0)
    (o : Option Z) (f : HwReg X Z M0 → ℝ)
    (hf : ∀ r' r m', readKrausK' x upd (o, m') r' r ≠ 0 → f r' = f r)
    {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (hempty : ∀ p q, ρ.matrix p q ≠ 0 → p.2.2.1.2.2 x = none ∧ p.2.1.2.2 x = none ∧
      q.2.2.1.2.2 x = none ∧ q.2.1.2.2 x = none) :
    ENNReal.ofReal (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M0 ↦ (f r : ℂ)) *
        ((readOptInst A (.readK' x upd)).post ρ o).matrix).trace.re =
      (if o.isSome then (Fintype.card Z : ℝ≥0∞)⁻¹ else 0) *
        ENNReal.ofReal (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M0 ↦ (f r : ℂ)) *
          ρ.matrix).trace.re := by
  have htr : (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M0 ↦ (f r : ℂ)) *
        ((readOptInst A (.readK' x upd)).post ρ o).matrix).trace.re =
      (if o.isSome then ((Fintype.card Z : ℝ)⁻¹) else 0) *
        (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M0 ↦ (f r : ℂ)) * ρ.matrix).trace.re := by
    rw [matrix_post_readOptInst, trace_diag_mul_sum]
    have hterm (m' : M0) : (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M0 ↦ (f r : ℂ)) *
        ((readInst A (.readK' x upd)).post ρ (hwReadPair (.readK' x upd) o m')).matrix).trace.re =
        (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M0 ↦ (f r : ℂ)) *
          MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ readKrausK' x upd (o, m')) ρ.matrix).trace.re := by
      rw [matrix_post_readInst]; rfl
    simp_rw [hterm]
    refine (trace_diag_conj_readK'_empty x upd o f hf hempty).trans ?_
    cases o <;> simp
  rw [htr]
  by_cases ho : o.isSome
  · simp only [ho, ↓reduceIte, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]
  · simp only [ho, Bool.false_eq_true, ↓reduceIte, zero_mul, ENNReal.ofReal_zero]

omit [AddCommGroup X] [AddCommGroup Z] in
theorem ofReal_trace_diag_readOptInst_h_empty {A : QReg} (z : Z) (upd : M0 → Option X → M0)
    (o : Option X) (f : HwReg X Z M0 → ℝ)
    (hf : ∀ r' r m', readKrausH z upd (o, m') r' r ≠ 0 → f r' = f r)
    {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (hempty : ∀ p q, ρ.matrix p q ≠ 0 → p.2.2.1.1 z = none ∧ p.2.1.1 z = none ∧
      q.2.2.1.1 z = none ∧ q.2.1.1 z = none) :
    ENNReal.ofReal (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M0 ↦ (f r : ℂ)) *
        ((readOptInst A (.readH z upd)).post ρ o).matrix).trace.re =
      (if o.isSome then (Fintype.card X : ℝ≥0∞)⁻¹ else 0) *
        ENNReal.ofReal (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M0 ↦ (f r : ℂ)) *
          ρ.matrix).trace.re := by
  have htr : (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M0 ↦ (f r : ℂ)) *
        ((readOptInst A (.readH z upd)).post ρ o).matrix).trace.re =
      (if o.isSome then ((Fintype.card X : ℝ)⁻¹) else 0) *
        (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M0 ↦ (f r : ℂ)) * ρ.matrix).trace.re := by
    rw [matrix_post_readOptInst, trace_diag_mul_sum]
    have hterm (m' : M0) : (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M0 ↦ (f r : ℂ)) *
        ((readInst A (.readH z upd)).post ρ (hwReadPair (.readH z upd) o m')).matrix).trace.re =
        (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M0 ↦ (f r : ℂ)) *
          MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ readKrausH z upd (o, m')) ρ.matrix).trace.re := by
      rw [matrix_post_readInst]; rfl
    simp_rw [hterm]
    refine (trace_diag_conj_readH_empty z upd o f hf hempty).trans ?_
    cases o <;> simp
  rw [htr]
  by_cases ho : o.isSome
  · simp only [ho, ↓reduceIte, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]
  · simp only [ho, Bool.false_eq_true, ↓reduceIte, zero_mul, ENNReal.ofReal_zero]

omit [AddCommGroup X] [AddCommGroup Z] in
theorem diagMass_readOptInst_k_empty {A : QReg} (x : X) (upd : M0 → Option Z → M0)
    (o : Option Z) (S : Set (HwReg X Z M0))
    (hS : ∀ r' r m', readKrausK x upd (o, m') r' r ≠ 0 → (r' ∈ S ↔ r ∈ S))
    {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (hempty : ∀ p q, ρ.matrix p q ≠ 0 → p.2.2.1.2.1 x = none ∧ p.2.1.2.1 x = none ∧
      q.2.2.1.2.1 x = none ∧ q.2.1.2.1 x = none) :
    diagMass {p : A × HwReg X Z M0 | p.2 ∈ S} ((readOptInst A (.readK x upd)).post ρ o).matrix =
      (if o.isSome then (Fintype.card Z : ℝ≥0∞)⁻¹ else 0) *
        diagMass {p : A × HwReg X Z M0 | p.2 ∈ S} ρ.matrix := by
  let inst : DecidablePred (· ∈ S) := Classical.decPred (· ∈ S)
  let f : HwReg X Z M0 → ℝ := fun r ↦ @ite ℝ (r ∈ S) (inst r) 1 0
  have h1 := ofReal_trace_diag_readOptInst_k_empty x upd o f
    (fun r' r m' h ↦ by
      dsimp only [f]
      by_cases hr : r ∈ S
      · rw [ite_eq_left hr, ite_eq_left ((hS r' r m' h).mpr hr)]
      · rw [ite_eq_right hr, ite_eq_right (mt (hS r' r m' h).mp hr)]) hempty
  have hL := @ofReal_trace_diag_ind_eq_diagMass X Z _ _ _ _ A S inst ((readOptInst A (.readK x upd)).post ρ o)
  have hR := @ofReal_trace_diag_ind_eq_diagMass X Z _ _ _ _ A S inst ρ
  exact hL.symm.trans (h1.trans (congrArg _ hR))

omit [AddCommGroup X] [AddCommGroup Z] in
theorem diagMass_readOptInst_k'_empty {A : QReg} (x : X) (upd : M0 → Option Z → M0)
    (o : Option Z) (S : Set (HwReg X Z M0))
    (hS : ∀ r' r m', readKrausK' x upd (o, m') r' r ≠ 0 → (r' ∈ S ↔ r ∈ S))
    {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (hempty : ∀ p q, ρ.matrix p q ≠ 0 → p.2.2.1.2.2 x = none ∧ p.2.1.2.2 x = none ∧
      q.2.2.1.2.2 x = none ∧ q.2.1.2.2 x = none) :
    diagMass {p : A × HwReg X Z M0 | p.2 ∈ S} ((readOptInst A (.readK' x upd)).post ρ o).matrix =
      (if o.isSome then (Fintype.card Z : ℝ≥0∞)⁻¹ else 0) *
        diagMass {p : A × HwReg X Z M0 | p.2 ∈ S} ρ.matrix := by
  let inst : DecidablePred (· ∈ S) := Classical.decPred (· ∈ S)
  let f : HwReg X Z M0 → ℝ := fun r ↦ @ite ℝ (r ∈ S) (inst r) 1 0
  have h1 := ofReal_trace_diag_readOptInst_k'_empty x upd o f
    (fun r' r m' h ↦ by
      dsimp only [f]
      by_cases hr : r ∈ S
      · rw [ite_eq_left hr, ite_eq_left ((hS r' r m' h).mpr hr)]
      · rw [ite_eq_right hr, ite_eq_right (mt (hS r' r m' h).mp hr)]) hempty
  have hL := @ofReal_trace_diag_ind_eq_diagMass X Z _ _ _ _ A S inst ((readOptInst A (.readK' x upd)).post ρ o)
  have hR := @ofReal_trace_diag_ind_eq_diagMass X Z _ _ _ _ A S inst ρ
  exact hL.symm.trans (h1.trans (congrArg _ hR))

omit [AddCommGroup X] [AddCommGroup Z] in
theorem diagMass_readOptInst_h_empty {A : QReg} (z : Z) (upd : M0 → Option X → M0)
    (o : Option X) (S : Set (HwReg X Z M0))
    (hS : ∀ r' r m', readKrausH z upd (o, m') r' r ≠ 0 → (r' ∈ S ↔ r ∈ S))
    {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (hempty : ∀ p q, ρ.matrix p q ≠ 0 → p.2.2.1.1 z = none ∧ p.2.1.1 z = none ∧
      q.2.2.1.1 z = none ∧ q.2.1.1 z = none) :
    diagMass {p : A × HwReg X Z M0 | p.2 ∈ S} ((readOptInst A (.readH z upd)).post ρ o).matrix =
      (if o.isSome then (Fintype.card X : ℝ≥0∞)⁻¹ else 0) *
        diagMass {p : A × HwReg X Z M0 | p.2 ∈ S} ρ.matrix := by
  let inst : DecidablePred (· ∈ S) := Classical.decPred (· ∈ S)
  let f : HwReg X Z M0 → ℝ := fun r ↦ @ite ℝ (r ∈ S) (inst r) 1 0
  have h1 := ofReal_trace_diag_readOptInst_h_empty z upd o f
    (fun r' r m' h ↦ by
      dsimp only [f]
      by_cases hr : r ∈ S
      · rw [ite_eq_left hr, ite_eq_left ((hS r' r m' h).mpr hr)]
      · rw [ite_eq_right hr, ite_eq_right (mt (hS r' r m' h).mp hr)]) hempty
  have hL := @ofReal_trace_diag_ind_eq_diagMass X Z _ _ _ _ A S inst ((readOptInst A (.readH z upd)).post ρ o)
  have hR := @ofReal_trace_diag_ind_eq_diagMass X Z _ _ _ _ A S inst ρ
  exact hL.symm.trans (h1.trans (congrArg _ hR))

omit [AddCommGroup X] [AddCommGroup Z] in
theorem diagMass_readOptInst_h_empty_on_supp {A : QReg} (z : Z) (upd : M0 → Option X → M0)
    (o : Option X) (P S : Set (HwReg X Z M0))
    (hP_pres : ∀ o' r' r m', readKrausH z upd (o', m') r' r ≠ 0 → (r' ∈ P ↔ r ∈ P))
    (hS : ∀ r' r m', r ∈ P → readKrausH z upd (o, m') r' r ≠ 0 → (r' ∈ S ↔ r ∈ S))
    {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (hP : QuerySupportedOn (fun p : A × HwReg X Z M0 ↦ p.2) P ρ.matrix)
    (hempty : ∀ p q, ρ.matrix p q ≠ 0 → p.2.2.1.1 z = none ∧ p.2.1.1 z = none ∧
      q.2.2.1.1 z = none ∧ q.2.1.1 z = none) :
    diagMass {p : A × HwReg X Z M0 | p.2 ∈ S} ((readOptInst A (.readH z upd)).post ρ o).matrix =
      (if o.isSome then (Fintype.card X : ℝ≥0∞)⁻¹ else 0) *
        diagMass {p : A × HwReg X Z M0 | p.2 ∈ S} ρ.matrix := by
  have hP_post : QuerySupportedOn (fun p : A × HwReg X Z M0 ↦ p.2) P
      ((readOptInst A (.readH z upd)).post ρ o).matrix :=
    querySupportedOn_readOptInst (A := A) (.readH z upd)
      (fun o' m' s' s h hs ↦ (hP_pres o' s' s m' (by simpa [hwReadMat, hwReadPair] using h)).mpr hs) hP o
  have hdm_eq (σ : SubState (QReg.of (A × QReg.of (HwReg X Z M0))))
      (hσP : QuerySupportedOn (fun p : A × HwReg X Z M0 ↦ p.2) P σ.matrix) :
      diagMass {p : A × HwReg X Z M0 | p.2 ∈ S} σ.matrix =
        diagMass {p : A × HwReg X Z M0 | p.2 ∈ P ∩ S} σ.matrix := by
    unfold diagMass
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h0 : σ.matrix p p = 0
    · by_cases h1 : p ∈ {p : A × HwReg X Z M0 | p.2 ∈ S} <;>
        by_cases h2 : p ∈ {p : A × HwReg X Z M0 | p.2 ∈ P ∩ S}
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, h0, Complex.zero_re, ENNReal.ofReal_zero]
      · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, h0, Complex.zero_re, ENNReal.ofReal_zero]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, h0, Complex.zero_re, ENNReal.ofReal_zero]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · have hpP : p.2 ∈ P := (hσP p p h0).1
      by_cases hpS : p.2 ∈ S
      · rw [Set.indicator_of_mem (show p ∈ {p : A × HwReg X Z M0 | p.2 ∈ S} from hpS),
            Set.indicator_of_mem (show p ∈ {p : A × HwReg X Z M0 | p.2 ∈ P ∩ S} from ⟨hpP, hpS⟩)]
      · rw [Set.indicator_of_notMem (show p ∉ {p : A × HwReg X Z M0 | p.2 ∈ S} from hpS),
            Set.indicator_of_notMem (show p ∉ {p : A × HwReg X Z M0 | p.2 ∈ P ∩ S} from fun h ↦ hpS h.2)]
  rw [hdm_eq _ hP_post, hdm_eq _ hP]
  refine diagMass_readOptInst_h_empty z upd o (P ∩ S) (fun r' r m' h ↦ ?_) hempty
  have hpp := hP_pres o r' r m' h
  exact ⟨fun ⟨hp', hs'⟩ ↦ ⟨hpp.mp hp', (hS r' r m' (hpp.mp hp') h).mp hs'⟩,
         fun ⟨hp, hs⟩ ↦ ⟨hpp.mpr hp, (hS r' r m' hp h).mpr hs⟩⟩

omit [AddCommGroup X] [AddCommGroup Z] in
theorem wt_readOptInst_h_empty {A : QReg} (z : Z) (upd : M0 → Option X → M0) (o : Option X)
    {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (hempty : ∀ p q, ρ.matrix p q ≠ 0 → p.2.2.1.1 z = none ∧ p.2.1.1 z = none ∧
      q.2.2.1.1 z = none ∧ q.2.1.1 z = none) :
    wt ((readOptInst A (.readH z upd)).post ρ o) =
      (if o.isSome then (Fintype.card X : ℝ≥0∞)⁻¹ else 0) * wt ρ := by
  have h1 := ofReal_trace_diag_readOptInst_h_empty z upd o (fun _ ↦ 1) (fun _ _ _ _ ↦ rfl) hempty
  have hdiag : ((1 : Matrix A A ℂ) ⊗ₖ diagonal fun _ : HwReg X Z M0 ↦ ((1 : ℝ) : ℂ)) = 1 := by
    simp [Matrix.diagonal_one]
  simpa only [wt, hdiag, Matrix.one_mul] using h1

omit [AddCommGroup X] [AddCommGroup Z] in
theorem countPot_readOptInst_h_empty {A : QReg} (sel : X → Prop) (z : Z)
    (upd : M0 → Option X → M0) (o : Option X)
    {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (hempty : ∀ p q, ρ.matrix p q ≠ 0 → p.2.2.1.1 z = none ∧ p.2.1.1 z = none ∧
      q.2.2.1.1 z = none ∧ q.2.1.1 z = none) :
    countPot sel ((readOptInst A (.readH z upd)).post ρ o).matrix =
      (if o.isSome then (Fintype.card X : ℝ≥0∞)⁻¹ else 0) *
        countPot sel ρ.matrix :=
  ofReal_trace_diag_readOptInst_h_empty z upd o (fun r ↦ (countK sel r.1.2.1 : ℝ))
    (fun r' r m' h ↦ by
      have hdk : r'.1.2.1 = r.1.2.1 := congrArg Prod.fst (readKrausH_keeps_dk_dk' z upd (o, m') h).1
      rw [hdk]) hempty

/-- Polymorphic cardinality of fibers of an equivalence `e : X ≃ W × U`. -/
private theorem card_fiber_prod_equiv {X' W' U' : Type} [Fintype X'] [DecidableEq X']
    [Fintype W'] [DecidableEq W'] [Fintype U'] [DecidableEq U']
    (e : X' ≃ W' × U') (w₀ : W') :
    (Finset.univ.filter fun y : X' ↦ (e y).1 = w₀).card = Fintype.card U' := by
  refine Finset.card_bij (fun y _ ↦ (e y).2) (fun _ _ ↦ Finset.mem_univ _)
    (fun y₁ h₁ y₂ h₂ hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact e.injective (Prod.ext (h₁.trans h₂.symm) hu))
    (fun u _ ↦ ⟨e.symm (w₀, u), by simp, by simp⟩)

/-- Polymorphic cardinality of preimage of a predicate `p : W' → Prop` under `e : X' ≃ W' × U'`. -/
private theorem card_pred_prod_equiv {X' W' U' : Type} [Fintype X'] [DecidableEq X']
    [Fintype W'] [DecidableEq W'] [Fintype U'] [DecidableEq U']
    (e : X' ≃ W' × U') (p : W' → Prop) [DecidablePred p] :
    (Finset.univ.filter fun y : X' ↦ p (e y).1).card =
      (Finset.univ.filter p).card * Fintype.card U' := by
  have h1 : (Finset.univ.filter fun y : X' ↦ p (e y).1).card =
      ((Finset.univ.filter p) ×ˢ (Finset.univ : Finset U')).card := by
    refine Finset.card_bij (fun y _ ↦ e y)
      (fun y hy ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hy ⊢
        exact ⟨hy, trivial⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun q hq ↦ ⟨e.symm q, by
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hq ⊢
        simpa using hq, e.apply_symm_apply q⟩)
  rw [h1, Finset.card_product, Finset.card_univ]

/-- Polymorphic counting helper for `emptyK'Set` (avoids expanding concrete `X`/`Z` in the kernel). -/
private theorem card_bad_emptyK'Set_poly {X' Z' : Type} [Fintype X'] [DecidableEq X']
    [Fintype Z'] [DecidableEq Z'] [Zero Z']
    (π : Equiv.Perm (X' × Z')) (hπ : ∀ x1 x2, (Finset.univ.filter fun z : Z' ↦ (π (x1, z)).1 = x2).card ≤ 18)
    (wk wk' dk dk' : Database X' Z') (x_c : X') (G_w G_cur : ℕ)
    (hw1 : domCard wk ≤ G_w) (hw2 : domCard wk' ≤ G_w)
    (hd1 : dk.size ≤ G_cur) (hd2 : dk'.size ≤ G_cur) :
    let bad (z : Z') : Prop :=
      wk' (π (x_c, z)).1 ≠ none ∨ dk' (π (x_c, z)).1 ≠ none ∨
      ∃ x' k_o, x' ≠ x_c ∧ ((wk x').or (dk x')) = some k_o ∧ (π (x', k_o)).1 = (π (x_c, z)).1
    letI := Classical.decPred bad
    (Finset.univ.filter bad).card ≤ 36 * (G_w + G_cur) := by
  classical
  intro bad
  have hEq : (@Finset.filter _ bad (Classical.decPred bad) Finset.univ) = Finset.univ.filter bad := by
    ext z; simp
  rw [hEq]
  let S1 : Finset X' := Finset.univ.filter fun x ↦ wk' x ≠ none
  let S2 : Finset X' := Finset.univ.filter fun x ↦ dk' x ≠ none
  let S3 : Finset X' := (Finset.univ.filter fun x' ↦ wk x' ≠ none).image fun x' ↦ (π (x', (wk x').getD 0)).1
  let S4 : Finset X' := (Finset.univ.filter fun x' ↦ dk x' ≠ none).image fun x' ↦ (π (x', (dk x').getD 0)).1
  have hsub : Finset.univ.filter bad ⊆
      (S1 ∪ S2 ∪ S3 ∪ S4).biUnion (fun x2 ↦ Finset.univ.filter fun z : Z' ↦ (π (x_c, z)).1 = x2) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad] at hz
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(π (x_c, z)).1, ?_, rfl⟩
    rcases hz with h1 | h2 | ⟨x', k_o, _, hk_o, hp1⟩
    · exact Or.inl (Or.inl (Or.inl (by simp [S1, h1])))
    · exact Or.inl (Or.inl (Or.inr (by simp [S2, h2])))
    · cases hw : wk x' with
      | some v =>
          rw [hw, Option.some_or] at hk_o; cases hk_o
          exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨x', by simp [hw], by simp [hw, hp1]⟩))
      | none =>
          rw [hw, Option.none_or] at hk_o
          exact Or.inr (Finset.mem_image.mpr ⟨x', by simp [hk_o], by simp [hk_o, hp1]⟩)
  have hbi := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum_le : (∑ x2 ∈ S1 ∪ S2 ∪ S3 ∪ S4,
      (Finset.univ.filter fun z : Z' ↦ (π (x_c, z)).1 = x2).card) ≤
      (S1 ∪ S2 ∪ S3 ∪ S4).card * 18 :=
    (Finset.sum_le_sum fun x2 _ ↦ hπ x_c x2).trans (by simp [Finset.sum_const, smul_eq_mul])
  have hS1 : S1.card ≤ G_w := by
    have : S1.card = domCard wk' := by simp [S1, domCard, Option.isSome_iff_ne_none]
    omega
  have hS2 : S2.card ≤ G_cur := by
    have : S2.card = dk'.size := by simp [S2, Database.size, Option.isSome_iff_ne_none]
    omega
  have hS3 : S3.card ≤ G_w :=
    Finset.card_image_le.trans (by
      have : (Finset.univ.filter fun x' ↦ wk x' ≠ none).card = domCard wk := by
        simp [domCard, Option.isSome_iff_ne_none]
      omega)
  have hS4 : S4.card ≤ G_cur :=
    Finset.card_image_le.trans (by
      have : (Finset.univ.filter fun x' ↦ dk x' ≠ none).card = dk.size := by
        simp [Database.size, Option.isSome_iff_ne_none]
      omega)
  have hunion : (S1 ∪ S2 ∪ S3 ∪ S4).card ≤ 2 * (G_w + G_cur) := by
    have h1 := Finset.card_union_le (S1 ∪ S2 ∪ S3) S4
    have h2 := Finset.card_union_le (S1 ∪ S2) S3
    have h3 := Finset.card_union_le S1 S2
    omega
  exact hbi.trans (hsum_le.trans (by omega))

/-- Polymorphic counting helper for `freshHSet` (avoids expanding concrete `X`/`Z` in the kernel). -/
private theorem card_bad_freshHSet_poly {X' Z' : Type} [Fintype X'] [DecidableEq X']
    [Fintype Z'] [DecidableEq Z'] [AddCommGroup Z']
    (π : Equiv.Perm (X' × Z')) (wh : Database Z' X') (wk wk' : Database X' Z')
    (dh : Database Z' X') (dk dk' : Database X' Z') (p1 : X') (p2 : Z') (G_w G_cur : ℕ)
    (hw1 : domCard wh ≤ G_w) (hw2 : domCard wk ≤ G_w)
    (hd1 : dh.size ≤ G_cur) (hd2 : dk.size ≤ G_cur) :
    let bad (z' : Z') : Prop :=
      wh (p2 + z') ≠ none ∨ dh (p2 + z') ≠ none ∨
      ∃ x' k_o k'_o, ((wk x').or (dk x')) = some k_o ∧
        ((wk' (π (x', k_o)).1).or (dk' (π (x', k_o)).1)) = some k'_o ∧
        (π (x', k_o)).1 ≠ p1 ∧ (π (x', k_o)).2 + k'_o = p2 + z'
    letI := Classical.decPred bad
    (Finset.univ.filter bad).card ≤ 2 * (G_w + G_cur) := by
  classical
  intro bad
  have hEq : (@Finset.filter _ bad (Classical.decPred bad) Finset.univ) = Finset.univ.filter bad := by
    ext z'; simp
  rw [hEq]
  let S1 : Finset Z' := (Finset.univ.filter fun z ↦ wh z ≠ none).image (fun z ↦ z - p2)
  let S2 : Finset Z' := (Finset.univ.filter fun z ↦ dh z ≠ none).image (fun z ↦ z - p2)
  let f (x' : X') : Z' :=
    let k_o := ((wk x').or (dk x')).getD 0
    let p' := π (x', k_o)
    let k'_o := ((wk' p'.1).or (dk' p'.1)).getD 0
    p'.2 + k'_o - p2
  let S3 : Finset Z' := (Finset.univ.filter fun x' ↦ wk x' ≠ none).image f
  let S4 : Finset Z' := (Finset.univ.filter fun x' ↦ dk x' ≠ none).image f
  have hsub : Finset.univ.filter bad ⊆ S1 ∪ S2 ∪ S3 ∪ S4 := by
    intro z' hz'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad] at hz'
    simp only [Finset.mem_union]
    rcases hz' with h1 | h2 | ⟨x', k_o, k'_o, hk, hk', _, heq⟩
    · exact Or.inl (Or.inl (Or.inl (Finset.mem_image.mpr ⟨p2 + z', by simp [h1], add_sub_cancel_left p2 z'⟩)))
    · exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨p2 + z', by simp [h2], add_sub_cancel_left p2 z'⟩)))
    · have hfx : f x' = z' := by
        simp only [f, hk, Option.getD_some, hk', heq, add_sub_cancel_left]
      cases hw : wk x' with
      | some v => exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨x', by simp [hw], hfx⟩))
      | none =>
          rw [hw, Option.none_or] at hk
          exact Or.inr (Finset.mem_image.mpr ⟨x', by simp [hk], hfx⟩)
  have hS1 : S1.card ≤ G_w :=
    Finset.card_image_le.trans (by simpa [domCard, Option.isSome_iff_ne_none] using hw1)
  have hS2 : S2.card ≤ G_cur :=
    Finset.card_image_le.trans (by simpa [Database.size, Option.isSome_iff_ne_none] using hd1)
  have hS3 : S3.card ≤ G_w :=
    Finset.card_image_le.trans (by simpa [domCard, Option.isSome_iff_ne_none] using hw2)
  have hS4 : S4.card ≤ G_cur :=
    Finset.card_image_le.trans (by simpa [Database.size, Option.isSome_iff_ne_none] using hd2)
  have h1 := Finset.card_union_le (S1 ∪ S2 ∪ S3) S4
  have h2 := Finset.card_union_le (S1 ∪ S2) S3
  have h3 := Finset.card_union_le S1 S2
  exact (Finset.card_le_card hsub).trans (by omega)

/-- Polymorphic counting helper for `preSignGoodSet` (at most `countK sel wk + countK sel dk` bad words). -/
private theorem card_bad_preSign_poly {X' Z' W' : Type} [Fintype X'] [DecidableEq X']
    [Fintype Z'] [DecidableEq Z'] [Fintype W'] [DecidableEq W']
    (sel : X' → Prop) (hFn : X' → Option W') (wk dk : Database X' Z')
    (hsupp : ∀ x' h, hFn x' = some h → wk x' ≠ none ∨ dk x' ≠ none) :
    let bad (h : W') : Prop := ∃ x', sel x' ∧ hFn x' = some h
    letI := Classical.decPred bad
    (Finset.univ.filter bad).card ≤ countK sel wk + countK sel dk := by
  classical
  intro bad
  have hEq : (@Finset.filter _ bad (Classical.decPred bad) Finset.univ) = Finset.univ.filter bad := by
    ext h; simp
  rw [hEq]
  let A1 : Finset X' := Finset.univ.filter fun x' ↦ sel x' ∧ wk x' ≠ none
  let A2 : Finset X' := Finset.univ.filter fun x' ↦ sel x' ∧ dk x' ≠ none
  have hsub : Finset.univ.filter bad ⊆ (A1 ∪ A2).biUnion (fun x' ↦ (hFn x').toFinset) := by
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad] at hh
    obtain ⟨x', hsel, hfn⟩ := hh
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Option.mem_toFinset, A1, A2]
    refine ⟨x', ?_, hfn⟩
    rcases hsupp x' h hfn with h1 | h2
    · exact Or.inl ⟨hsel, h1⟩
    · exact Or.inr ⟨hsel, h2⟩
  have hbi := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hper : ∀ x' ∈ A1 ∪ A2, ((hFn x').toFinset).card ≤ 1 := fun x' _ ↦ by
    cases hFn x' <;> simp
  have hsum : (∑ x' ∈ A1 ∪ A2, ((hFn x').toFinset).card) ≤ (A1 ∪ A2).card :=
    (Finset.sum_le_sum hper).trans (by simp)
  have hu := Finset.card_union_le A1 A2
  have hA1 : A1.card = countK sel wk := by
    unfold countK; congr 1; ext x; simp [A1]
  have hA2 : A2.card = countK sel dk := by
    unfold countK; congr 1; ext x; simp [A2]
  omega

private theorem option_orElse_eq_or {α : Type} (a b : Option α) : (a <|> b) = a.or b := by
  cases a <;> rfl

end PolyEmpty

theorem card_X_eq : Fintype.card QuantumBridge.X = 2 ^ 1088 := by
  change Fintype.card (Fin 1088 → ZMod 2) = 2 ^ 1088
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem card_Z_eq : Fintype.card QuantumBridge.Z = 2 ^ 512 := by
  change Fintype.card (Fin 512 → ZMod 2) = 2 ^ 512
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem card_upper928_eq : Fintype.card Upper928 = 2 ^ 928 := by
  change Fintype.card (Fin 928 → ZMod 2) = 2 ^ 928
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Exact preimage count of `y ↦ wordOf160 (truncate160 (p1 + y))`: every `Word` has `2^928`
preimages in `QuantumBridge.X`. -/
theorem card_preimage_h160 (p1 : QuantumBridge.X) (h : Word) :
    (Finset.univ.filter fun y : QuantumBridge.X ↦ wordOf160 (truncate160 (p1 + y)) = h).card =
      2 ^ 928 := by
  have h1 := card_fiber_prod_equiv ((Equiv.addLeft p1).trans rateSplitEquiv) h
  rw [card_upper928_eq] at h1
  have hfilt : (Finset.univ.filter fun y : QuantumBridge.X ↦ wordOf160 (truncate160 (p1 + y)) = h) =
      (Finset.univ.filter fun y : QuantumBridge.X ↦
        (((Equiv.addLeft p1).trans rateSplitEquiv) y).1 = h) :=
    Finset.ext fun y ↦ by
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Equiv.trans_apply, Equiv.coe_addLeft, rateSplitEquiv_fst]
  rw [hfilt, h1]

private theorem card_pred_not_prod_equiv {X' W' U' : Type} [Fintype X'] [DecidableEq X']
    [Fintype W'] [DecidableEq W'] [Fintype U'] [DecidableEq U']
    (e : X' ≃ W' × U') (p : W' → Prop) [DecidablePred p]
    (q : X' → Prop) [DecidablePred q] (hq : ∀ x, q x ↔ ¬p (e x).1) :
    (Finset.univ.filter q).card =
      (Fintype.card W' - (Finset.univ.filter p).card) * Fintype.card U' := by
  have h1 : (Finset.univ.filter q).card =
      (Finset.univ.filter fun x : X' ↦ ¬p (e x).1).card :=
    congrArg Finset.card (Finset.ext fun x ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hq])
  have h2 := card_pred_prod_equiv e (fun w : W' ↦ ¬p w)
  have hcompl := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W')) (p := p)
  rw [Finset.card_univ] at hcompl
  rw [h1, h2, Nat.eq_sub_of_add_eq' hcompl]

private theorem card_filter_le_card_poly {α : Type} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card ≤ Fintype.card α :=
  (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- Exact count of `y : QuantumBridge.X` whose output word is NOT a codeword (`digs.sum ≠ T`):
`(2^160 - Spec.Gen.codeWords) * 2^928`. -/
theorem card_nonCodeword_X (p1 : QuantumBridge.X) :
    (Finset.univ.filter fun y : QuantumBridge.X ↦
        (digitsOfWord (wordOf160 (truncate160 (p1 + y)))).sum ≠ T).card =
      (2 ^ 160 - Spec.Gen.codeWords) * 2 ^ 928 := by
  have h1 := @card_pred_not_prod_equiv QuantumBridge.X Word Upper928 _ _ _ _ _ _
    ((Equiv.addLeft p1).trans rateSplitEquiv)
    (fun w : Word ↦ (digitsOfWord w).sum = T)
    (fun w ↦ instDecidableEqNat _ _)
    (fun y : QuantumBridge.X ↦ (digitsOfWord (wordOf160 (truncate160 (p1 + y)))).sum ≠ T)
    _ (fun y ↦ by simp only [Equiv.trans_apply, Equiv.coe_addLeft, rateSplitEquiv_fst, ne_eq])
  rw [card_word, card_codeWords_word, card_upper928_eq] at h1
  exact h1

/-- Single-try failure probability `qFail = 1 - codeWords / 2^160` in `ℝ≥0∞`. -/
noncomputable def qFail : ℝ≥0∞ :=
  ENNReal.ofReal (1 - (Spec.Gen.codeWords : ℝ) / (2 : ℝ) ^ 160)

theorem codeWords_le_two_pow_160 : Spec.Gen.codeWords ≤ 2 ^ 160 := by
  have hle := @card_filter_le_card_poly Word _
    (fun w : Word ↦ (digitsOfWord w).sum = T)
    (fun w ↦ instDecidableEqNat _ _)
  rw [card_codeWords_word, card_word] at hle
  exact hle

theorem codeWords_pos : 0 < Spec.Gen.codeWords := by
  norm_num [Spec.Gen.codeWords]

theorem qFail_eq_div :
    qFail = ((2 ^ 160 - Spec.Gen.codeWords : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
  have hle : Spec.Gen.codeWords ≤ 2 ^ 160 := codeWords_le_two_pow_160
  have hreal : (1 : ℝ) - (Spec.Gen.codeWords : ℝ) / (2 : ℝ) ^ 160 =
      ((2 ^ 160 - Spec.Gen.codeWords : ℕ) : ℝ) * ((2 : ℝ) ^ 160)⁻¹ := by
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  unfold qFail
  rw [hreal, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]

theorem qFail_mul_card_X :
    (((2 ^ 160 - Spec.Gen.codeWords) * 2 ^ 928 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 1088)⁻¹ = qFail := by
  rw [qFail_eq_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ≥0∞) ^ 1088 = (2 : ℝ≥0∞) ^ 928 * (2 : ℝ≥0∞) ^ 160 := by rw [← pow_add]
  have h928_0 : ((2 : ℝ≥0∞) ^ 928) ≠ 0 := by positivity
  have h928_t : ((2 : ℝ≥0∞) ^ 928) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [hpow, ENNReal.mul_inv (Or.inl h928_0) (Or.inl h928_t), mul_assoc,
      ← mul_assoc ((2 : ℝ≥0∞) ^ 928), ENNReal.mul_inv_cancel h928_0 h928_t, one_mul]

/-- Geometric series bound: `(∑ i < rem, qFail ^ i) * (2^160)⁻¹ ≤ (Spec.Gen.codeWords : ℝ≥0∞)⁻¹`. -/
theorem geom_qFail_mul_inv_le (rem : ℕ) :
    (∑ i ∈ Finset.range rem, qFail ^ i) * ((2 : ℝ≥0∞) ^ 160)⁻¹ ≤
      (Spec.Gen.codeWords : ℝ≥0∞)⁻¹ := by
  have hreal_nonneg : 0 ≤ (1 : ℝ) - (Spec.Gen.codeWords : ℝ) / (2 : ℝ) ^ 160 := by
    have hle : (Spec.Gen.codeWords : ℝ) ≤ (2 : ℝ) ^ 160 := by exact_mod_cast codeWords_le_two_pow_160
    have hdiv : (Spec.Gen.codeWords : ℝ) / (2 : ℝ) ^ 160 ≤ 1 := (div_le_one (by positivity)).mpr hle
    linarith
  have hsum_real : (∑ i ∈ Finset.range rem, (1 - (Spec.Gen.codeWords : ℝ) / (2 : ℝ) ^ 160) ^ i) *
      ((2 : ℝ) ^ 160)⁻¹ ≤ (Spec.Gen.codeWords : ℝ)⁻¹ := by
    set p : ℝ := (Spec.Gen.codeWords : ℝ) / (2 : ℝ) ^ 160
    have hgeom : (∑ i ∈ Finset.range rem, (1 - p) ^ i) * p = 1 - (1 - p) ^ rem := by
      have h1 := geom_sum_mul (1 - p) rem
      have h2 : (1 - p) - 1 = -p := by ring
      rw [h2] at h1
      linarith
    have hpow_nn : 0 ≤ (1 - p) ^ rem := pow_nonneg hreal_nonneg rem
    have hle1 : (∑ i ∈ Finset.range rem, (1 - p) ^ i) * p ≤ 1 := by linarith
    have hcw_pos : (0 : ℝ) < Spec.Gen.codeWords := Nat.cast_pos.mpr codeWords_pos
    rw [← one_div (Spec.Gen.codeWords : ℝ), le_div_iff₀ hcw_pos]
    calc (∑ i ∈ Finset.range rem, (1 - p) ^ i) * ((2 : ℝ) ^ 160)⁻¹ * Spec.Gen.codeWords
        = (∑ i ∈ Finset.range rem, (1 - p) ^ i) * p := by dsimp only [p]; field_simp
      _ ≤ 1 := hle1
  have hcast : (∑ i ∈ Finset.range rem, qFail ^ i) * ((2 : ℝ≥0∞) ^ 160)⁻¹ =
      ENNReal.ofReal ((∑ i ∈ Finset.range rem, (1 - (Spec.Gen.codeWords : ℝ) / (2 : ℝ) ^ 160) ^ i) *
        ((2 : ℝ) ^ 160)⁻¹) := by
    rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hreal_nonneg _),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ pow_nonneg hreal_nonneg _),
        ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (ENNReal.ofReal_pow hreal_nonneg i).symm
  rw [hcast]
  refine (ENNReal.ofReal_le_ofReal hsum_real).trans ?_
  rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr codeWords_pos), ENNReal.ofReal_natCast]

theorem qFail_pow_triesBound_le : qFail ^ Spec.Gen.triesBound ≤ ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
  have hreal_nn : 0 ≤ (1 : ℝ) - (Spec.Gen.codeWords : ℝ) / (2 : ℝ) ^ 160 := by
    have hle : (Spec.Gen.codeWords : ℝ) ≤ (2 : ℝ) ^ 160 := by exact_mod_cast codeWords_le_two_pow_160
    have hdiv : (Spec.Gen.codeWords : ℝ) / (2 : ℝ) ^ 160 ≤ 1 := (div_le_one (by positivity)).mpr hle
    linarith
  rw [qFail, ← ENNReal.ofReal_pow hreal_nn]
  refine (ENNReal.ofReal_le_ofReal truncFail_pow_le).trans_eq ?_
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

end EmptyReadMass

/-! ## Section 3: Cut 1 (`cfgUncut → cfgWin`) and Cut 2 (`cfgWin → cfgFreshK'`) -/

section Cuts1And2

/-- Average complement mass of `clearWindowSet` over uniform `w : Word`. -/
private theorem avg_diagMass_clearWindowSet_compl_le {n : ℕ} {A : QReg}
    (P roots : Fin n → Word) (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (u : Fin n) (e : Idx) (msg : Msg) (L : ℕ)
    (ρ : SubState (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))) :
    avg (fun w : Word ↦
      diagMass (liftHwSet (A := A) (clearWindowSet P roots W_tree u e msg L w))ᶜ ρ.matrix) ≤
    (L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
      ((countK (isDigitsUEM P roots u e msg) W_tree.2.1 : ℝ≥0∞) * wt ρ +
       countPot (isDigitsUEM P roots u e msg) ρ.matrix) := by
  classical
  unfold avg
  rw [card_word, Nat.cast_pow, Nat.cast_ofNat]
  have hsum_w : (∑ w : Word,
      diagMass (liftHwSet (A := A) (clearWindowSet P roots W_tree u e msg L w))ᶜ ρ.matrix) =
      ∑ p : A × HwReg QuantumBridge.X QuantumBridge.Z M0,
        ((Finset.univ.filter fun w : Word ↦
          ∃ c < L,
            W_tree.2.1 (digitsBlock (P u) (roots u) e msg (shiftWord w c)) ≠ none ∨
            p.2.1.2.1 (digitsBlock (P u) (roots u) e msg (shiftWord w c)) ≠ none).card : ℝ≥0∞) *
        ENNReal.ofReal (ρ.matrix p p).re := by
    have hdiag (w : Word) :
        diagMass (liftHwSet (A := A) (clearWindowSet P roots W_tree u e msg L w))ᶜ ρ.matrix =
        ∑ p : A × HwReg QuantumBridge.X QuantumBridge.Z M0,
          if ∃ c < L,
              W_tree.2.1 (digitsBlock (P u) (roots u) e msg (shiftWord w c)) ≠ none ∨
              p.2.1.2.1 (digitsBlock (P u) (roots u) e msg (shiftWord w c)) ≠ none
          then ENNReal.ofReal (ρ.matrix p p).re else 0 := by
      unfold diagMass
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hiff : p ∈ (liftHwSet (A := A) (clearWindowSet P roots W_tree u e msg L w))ᶜ ↔
          ∃ c < L,
            W_tree.2.1 (digitsBlock (P u) (roots u) e msg (shiftWord w c)) ≠ none ∨
            p.2.1.2.1 (digitsBlock (P u) (roots u) e msg (shiftWord w c)) ≠ none := by
        simp only [Set.mem_compl_iff, liftHwSet, clearWindowSet, Set.mem_ofPred_eq, not_forall,
          not_and_or, ne_eq]
        exact ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, hc, h⟩, fun ⟨c, hc, h⟩ ↦ ⟨c, hc, h⟩⟩
      by_cases hp : p ∈ (liftHwSet (A := A) (clearWindowSet P roots W_tree u e msg L w))ᶜ
      · rw [Set.indicator_of_mem hp, ite_eq_left (hiff.mp hp)]
      · rw [Set.indicator_of_notMem hp, ite_eq_right (fun h ↦ hp (hiff.mpr h))]
    simp_rw [hdiag]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_w]
  have hle_sum : (∑ p : A × HwReg QuantumBridge.X QuantumBridge.Z M0,
      ((Finset.univ.filter fun w : Word ↦
        ∃ c < L,
          W_tree.2.1 (digitsBlock (P u) (roots u) e msg (shiftWord w c)) ≠ none ∨
          p.2.1.2.1 (digitsBlock (P u) (roots u) e msg (shiftWord w c)) ≠ none).card : ℝ≥0∞) *
      ENNReal.ofReal (ρ.matrix p p).re) ≤
      (L : ℝ≥0∞) * ((countK (isDigitsUEM P roots u e msg) W_tree.2.1 : ℝ≥0∞) * wt ρ +
        countPot (isDigitsUEM P roots u e msg) ρ.matrix) := by
    have hwt : wt ρ = ∑ p : A × HwReg QuantumBridge.X QuantumBridge.Z M0, ENNReal.ofReal (ρ.matrix p p).re := by
      unfold wt
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
      exact ENNReal.ofReal_sum_of_nonneg fun p _ ↦ (Complex.nonneg_iff.mp ρ.posSemidef.diag_nonneg).1
    have hcp : countPot (isDigitsUEM P roots u e msg) ρ.matrix =
        ∑ p : A × HwReg QuantumBridge.X QuantumBridge.Z M0,
          (countK (isDigitsUEM P roots u e msg) p.2.1.2.1 : ℝ≥0∞) * ENNReal.ofReal (ρ.matrix p p).re := by
      unfold countPot
      rw [trace_countDiag_eq_sum,
          ENNReal.ofReal_sum_of_nonneg fun p _ ↦
            mul_nonneg (Nat.cast_nonneg _) (Complex.nonneg_iff.mp ρ.posSemidef.diag_nonneg).1]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [hwt, hcp, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [← add_mul, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    have hc := card_winContact_le P roots u e msg L W_tree.2.1 p.2.1.2.1
    have hEq : (@Finset.filter _ (fun w : Word ↦
        ∃ c < L,
          W_tree.2.1 (digitsBlock (P u) (roots u) e msg (shiftWord w c)) ≠ none ∨
          p.2.1.2.1 (digitsBlock (P u) (roots u) e msg (shiftWord w c)) ≠ none)
        (Classical.decPred _) Finset.univ) =
        (Finset.univ.filter fun w : Word ↦
          ∃ c < L,
            W_tree.2.1 (digitsBlock (P u) (roots u) e msg (shiftWord w c)) ≠ none ∨
            p.2.1.2.1 (digitsBlock (P u) (roots u) e msg (shiftWord w c)) ≠ none) := by ext w; simp
    rw [← hEq]
    exact_mod_cast hc
  calc ((2 : ℝ≥0∞) ^ 160)⁻¹ * _
      ≤ ((2 : ℝ≥0∞) ^ 160)⁻¹ * ((L : ℝ≥0∞) *
          ((countK (isDigitsUEM P roots u e msg) W_tree.2.1 : ℝ≥0∞) * wt ρ +
            countPot (isDigitsUEM P roots u e msg) ρ.matrix)) := mul_le_mul_right hle_sum _
    _ = (L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
          ((countK (isDigitsUEM P roots u e msg) W_tree.2.1 : ℝ≥0∞) * wt ρ +
            countPot (isDigitsUEM P roots u e msg) ρ.matrix) := by ring

/-- Helper for Cut 1 inside `evalTries`: `cfgUncut` and `cfgWin` run the exact same tries
with `cutK' = cutH = cutPre = dropTail = false`, preserving linear credit in `(wt, countPot sel)`
whenever `sel` is disjoint from `(P u, roots u, r.1, r.2)`. -/
private theorem evalTries_uncut_vs_win (b : Fin (H + 1)) {n m : ℕ} (A_cap : ℕ) (isFresh : Bool)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (u : Fin n) (r : Req) (w : Word) (E : QReg)
    (sel : QuantumBridge.X → Prop)
    (hdisj : ∀ R : Word, ¬sel (digitsBlock (P u) (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)) r.1 r.2 R))
    (A_wt B_cp : ℝ≥0∞)
    (K1 K2 : Option (Bytes × List ℕ) →
      SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞)
    (hK : ∀ res ρ' σ' e', Twin ρ' σ' e' →
      K1 res ρ' ^ (2⁻¹ : ℝ) ≤ K2 res σ' ^ (2⁻¹ : ℝ) +
        (e' + (A_wt * wt ρ' + B_cp * countPot sel ρ'.matrix)) ^ (2⁻¹ : ℝ)) :
    ∀ (rem c : ℕ)
      (ρ σ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))))
      (ε : ℝ≥0∞),
      Twin ρ σ ε →
      evalTries (m := m) b cfgUncut A_cap isFresh t₀ π P starts surr W_tree u r w E K1 rem c ρ ^ (2⁻¹ : ℝ) ≤
        evalTries (m := m) b cfgWin A_cap isFresh t₀ π P starts surr W_tree u r w E K2 rem c σ ^ (2⁻¹ : ℝ) +
        (ε + (A_wt * wt ρ + B_cp * countPot sel ρ.matrix)) ^ (2⁻¹ : ℝ)
  | 0, c, ρ, σ, ε, htw => by
      dsimp only [evalTries, cfgUncut, cfgWin]
      simp only [Bool.false_eq_true, ↓reduceIte]
      let d := (mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
        (frameComp E (mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π (P u)
          (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)) r.1.val r.2 (Spec.toNat w.toList) (A_cap - c) c))
      let d0 := leafInst d
      have hpost (τ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))))
          (res : Option (Bytes × List ℕ)) :
          d.post τ ⟨QReg.of (U × E), ⟨rfl, res⟩⟩ = d0.post τ res := (post_leafInst d τ res).symm
      obtain ⟨e, he, ht⟩ := htw.post d0
      have hterm (res : Option (Bytes × List ℕ)) :
          K1 res (d.post ρ ⟨QReg.of (U × E), ⟨rfl, res⟩⟩) ^ (2⁻¹ : ℝ) ≤
          K2 res (d.post σ ⟨QReg.of (U × E), ⟨rfl, res⟩⟩) ^ (2⁻¹ : ℝ) +
            (e res + (A_wt * wt (d0.post ρ res) +
               B_cp * countPot sel (d.post ρ ⟨QReg.of (U × E), ⟨rfl, res⟩⟩).matrix)) ^ (2⁻¹ : ℝ) := by
        rw [hpost ρ res, hpost σ res]
        exact hK res _ _ _ (ht res)
      refine (rpow_inv_two_tsum_le_of_le_add hterm).trans
        (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
      rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      have hwt_sum : (∑' res : Option (Bytes × List ℕ), wt (d0.post ρ res)) ≤ wt ρ :=
        tsum_wt_post_le d0 ρ
      have hcp_sum : (∑' res : Option (Bytes × List ℕ),
          countPot sel (d.post ρ ⟨QReg.of (U × E), ⟨rfl, res⟩⟩).matrix) = countPot sel ρ.matrix :=
        tsum_countPot_mixRandomizerAux_eq π (P u) (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u))
          r.1 r.2 w E sel hdisj (A_cap - c) c ρ
      rw [hcp_sum]
      exact add_le_add he (add_le_add (mul_le_mul_right hwt_sum _) le_rfl)
  | rem + 1, c, ρ, σ, ε, htw => by
      dsimp only [evalTries, cfgUncut, cfgWin, optRetain]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      let x_c := digitsBlock (P u) (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)) r.1 r.2 (shiftWord w c)
      refine (Twin.paired_sum_credit (readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')) htw
        (fun ok ↦ A_wt * wt ((readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok) +
          B_cp * countPot sel ((readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok).matrix)
        _ _ fun ok e1 ht1 ↦ ?_).trans (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
      · let p := π (x_c, ok.getD 0)
        let ρ1 := (readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok
        refine (Twin.paired_sum_credit (readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')) ht1
          (fun ok' ↦ A_wt * wt ((readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')).post ρ1 ok') +
            B_cp * countPot sel ((readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')).post ρ1 ok').matrix)
          _ _ fun ok' e2 ht2 ↦ ?_).trans (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
        · let z_out := p.2 + ok'.getD 0
          let ρ2 := (readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')).post ρ1 ok'
          refine (Twin.paired_sum_credit (readOptInst (QReg.of (U × E)) (.readH z_out fun m' _ ↦ m')) ht2
            (fun oh ↦ A_wt * wt ((readOptInst (QReg.of (U × E)) (.readH z_out fun m' _ ↦ m')).post ρ2 oh) +
              B_cp * countPot sel ((readOptInst (QReg.of (U × E)) (.readH z_out fun m' _ ↦ m')).post ρ2 oh).matrix)
            _ _ fun oh e3 ht3 ↦ ?_).trans (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
          · by_cases hsum : (digitsOfWord (wordOf160 (truncate160 (p.1 + oh.getD 0)))).sum = T
            · rw [ite_eq_left hsum, ite_eq_left hsum]
              exact hK _ _ _ e3 ht3
            · rw [ite_eq_right hsum, ite_eq_right hsum]
              exact evalTries_uncut_vs_win b A_cap isFresh t₀ π P starts surr W_tree u r w E sel hdisj
                A_wt B_cp K1 K2 hK rem (c + 1) _ _ e3 ht3
          · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                sum_countPot_readOptInst_h_eq]
            refine add_le_add le_rfl (add_le_add (mul_le_mul_right ?_ _) le_rfl)
            exact (tsum_fintype _).symm.trans_le (tsum_wt_post_le (readOptInst (QReg.of (U × E)) (.readH z_out fun m' _ ↦ m')) ρ2)
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              sum_countPot_readOptInst_k'_eq]
          refine add_le_add le_rfl (add_le_add (mul_le_mul_right ?_ _) le_rfl)
          exact (tsum_fintype _).symm.trans_le (tsum_wt_post_le (readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')) ρ1)
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            sum_countPot_readOptInst_k_eq (QReg.of (U × E)) sel x_c (hdisj (shiftWord w c))]
        refine add_le_add le_rfl (add_le_add (mul_le_mul_right ?_ _) le_rfl)
        exact (tsum_fintype _).symm.trans_le (tsum_wt_post_le (readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')) ρ)

private theorem countK_mono_poly {X' Z' : Type} [Fintype X'] [DecidableEq X']
    (s₁ s₂ : X' → Prop) (hsub : ∀ x, s₁ x → s₂ x) (dk : Database X' Z') :
    countK s₁ dk ≤ countK s₂ dk := by
  classical
  unfold countK
  exact Finset.card_le_card fun x hx ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hsub x hx.1, hx.2⟩

private theorem countK_add_le_of_disjoint_sub {X' Z' : Type} [Fintype X'] [DecidableEq X']
    (s₁ s₂ s₃ : X' → Prop) (hdisj : ∀ x, ¬(s₁ x ∧ s₂ x)) (hsub : ∀ x, s₁ x ∨ s₂ x → s₃ x)
    (dk : Database X' Z') :
    countK s₁ dk + countK s₂ dk ≤ countK s₃ dk := by
  classical
  have h1 := (countK_disjoint_union s₁ s₂ hdisj dk).symm
  rw [h1]; unfold countK
  exact Finset.card_le_card fun x hx ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hsub x hx.1, hx.2⟩

private theorem ennreal_alg_cut1 (e c k1 k2 w p1 p2 m : ℝ≥0∞) :
    e + c * (k1 * w + p1) + (c * (k2 + m) * w + c * p2) =
    e + c * ((k1 + k2) * w + (p1 + p2) + m * w) := by ring

private theorem evalRun_cut1_win_sign_calc {n m : ℕ} {A E : QReg} (L : ℕ)
    (P roots : Fin n → Word) (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (u : Fin n) (r : Req) (ℓ : A.carrier ≃ U.carrier × E.carrier)
    (seen : Set (Fin n × Idx × Msg)) (hnot : (u, r.1, r.2) ∉ seen)
    (hP : GoodP P) (q : ℕ)
    (ρ : SubState (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))))
    (ε : ℝ≥0∞) :
    let cWin : ℝ≥0∞ := (L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹
    let seen' := insert (u, r.1, r.2) seen
    let sel_rem := unsignedUEM P roots seen'
    let dRel : DSubInstrument (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) PUnit
        (fun _ ↦ (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))).carrier) :=
      (SubInstrument.relabel (B := QReg.of (U × E)) ℓ).frame (QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))
    let ρ0 := dRel.post ρ ()
    avg (fun w : Word ↦
      (ε + diagMass (liftHwSet (A := QReg.of (U × E)) (clearWindowSet P roots W_tree u r.1 r.2 L w))ᶜ ρ0.matrix) +
        (cWin * ((countK sel_rem W_tree.2.1 : ℝ≥0∞) + ((6 * m * q : ℕ) : ℝ≥0∞)) * wt ρ0 +
          cWin * countPot sel_rem ρ0.matrix)) ≤
      ε + cWin * ((countK (unsignedUEM P roots seen) W_tree.2.1 : ℝ≥0∞) * wt ρ +
        countPot (unsignedUEM P roots seen) ρ.matrix + ((6 * m * q : ℕ) : ℝ≥0∞) * wt ρ) := by
  intro cWin seen' sel_rem dRel ρ0
  let sel_cur := isDigitsUEM P roots u r.1 r.2
  have hdisj_sr : ∀ x, ¬(sel_cur x ∧ sel_rem x) := by
    rintro x ⟨h1, ⟨u', e', m', hne', h2⟩⟩
    exact isDigitsUEM_disjoint hP (fun heq ↦ hne' (heq ▸ Set.mem_insert _ _)) x ⟨h1, h2⟩
  have hsub_u : ∀ x, (sel_cur x ∨ sel_rem x) → unsignedUEM P roots seen x := by
    rintro x (h1 | ⟨u', e', m', hne', h2⟩)
    · exact ⟨u, r.1, r.2, hnot, h1⟩
    · exact ⟨u', e', m', fun hm ↦ hne' (Set.mem_insert_of_mem _ hm), h2⟩
  have hK_split : countK sel_cur W_tree.2.1 + countK sel_rem W_tree.2.1 ≤
      countK (unsignedUEM P roots seen) W_tree.2.1 :=
    countK_add_le_of_disjoint_sub sel_cur sel_rem (unsignedUEM P roots seen) hdisj_sr hsub_u W_tree.2.1
  have hcp_split : countPot sel_cur ρ0.matrix + countPot sel_rem ρ0.matrix ≤
      countPot (unsignedUEM P roots seen) ρ0.matrix := by
    rw [← countPot_disjoint_union sel_cur sel_rem hdisj_sr ρ0.posSemidef]
    exact countPot_mono hsub_u ρ0.posSemidef
  rw [avg_add, avg_add, avg_const, avg_const]
  have havg_dm := avg_diagMass_clearWindowSet_compl_le P roots W_tree u r.1 r.2 L ρ0
  have hwt0 : wt ρ0 = wt ρ :=
    wt_relabel_eq (B := QReg.of (U × E)) (D := QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)) ℓ ρ
  have hcp0 : countPot (unsignedUEM P roots seen) ρ0.matrix =
      countPot (unsignedUEM P roots seen) ρ.matrix :=
    countPot_relabel_eq (B := QReg.of (U × E)) _ ℓ ρ
  calc ε + avg (fun w : Word ↦ diagMass (liftHwSet (A := QReg.of (U × E))
          (clearWindowSet P roots W_tree u r.1 r.2 L w))ᶜ ρ0.matrix) +
        (cWin * ((countK sel_rem W_tree.2.1 : ℝ≥0∞) + ((6 * m * q : ℕ) : ℝ≥0∞)) * wt ρ0 +
          cWin * countPot sel_rem ρ0.matrix)
      ≤ ε + cWin * ((countK sel_cur W_tree.2.1 : ℝ≥0∞) * wt ρ0 + countPot sel_cur ρ0.matrix) +
        (cWin * ((countK sel_rem W_tree.2.1 : ℝ≥0∞) + ((6 * m * q : ℕ) : ℝ≥0∞)) * wt ρ0 +
          cWin * countPot sel_rem ρ0.matrix) :=
          add_le_add (add_le_add le_rfl havg_dm) le_rfl
    _ = ε + cWin * (((countK sel_cur W_tree.2.1 + countK sel_rem W_tree.2.1 : ℕ) : ℝ≥0∞) * wt ρ0 +
          (countPot sel_cur ρ0.matrix + countPot sel_rem ρ0.matrix) +
          ((6 * m * q : ℕ) : ℝ≥0∞) * wt ρ0) := by
          rw [Nat.cast_add]
          exact ennreal_alg_cut1 _ _ _ _ _ _ _ _
    _ ≤ ε + cWin * ((countK (unsignedUEM P roots seen) W_tree.2.1 : ℝ≥0∞) * wt ρ0 +
          countPot (unsignedUEM P roots seen) ρ0.matrix + ((6 * m * q : ℕ) : ℝ≥0∞) * wt ρ0) := by
          have hK' : ((countK sel_cur W_tree.2.1 + countK sel_rem W_tree.2.1 : ℕ) : ℝ≥0∞) ≤
              (countK (unsignedUEM P roots seen) W_tree.2.1 : ℝ≥0∞) := Nat.cast_le.mpr hK_split
          exact add_le_add le_rfl (mul_le_mul_right
            (add_le_add (add_le_add (mul_le_mul_left hK' _) hcp_split) le_rfl) _)
    _ = ε + cWin * ((countK (unsignedUEM P roots seen) W_tree.2.1 : ℝ≥0∞) * wt ρ +
          countPot (unsignedUEM P roots seen) ρ.matrix + ((6 * m * q : ℕ) : ℝ≥0∞) * wt ρ) := by
          rw [hwt0, hcp0]

/-- **Cut 1 (`cfgUncut → cfgWin`)**: projecting every signing request onto `clearWindowSet` adds
at most `(L / 2^160) * (countK (unsignedUEM seen) W_tree.2.1 * wt + countPot (unsignedUEM seen) + 6 m q * wt)`
to the squared Twin error. -/
theorem evalRun_cut1_win (b : Fin (H + 1)) {n m : ℕ} {α : Type} (L A_cap : ℕ)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (hP : GoodP P) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (F : Option α → SlotMemo n →
      SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞)
    (hF : ∀ a sm, TwinCompat (F a sm)) :
    ∀ {B : QReg}
      (x : QuantumComp LocalSig.instruments.{0} (spec (Rpm m) n) (QuantumComp₂.Leaf U (Option α)) B)
      (seen : Set (Fin n × Idx × Msg)) (_ : FreshSigns x seen) (sm : SlotMemo n) (q : ℕ)
      (_ : IFreeM.IsChargeBound x (charge directPort) q)
      (ρ σ : SubState (QReg.of (B × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))))
      (ε : ℝ≥0∞) (_ : Twin ρ σ ε),
      let roots := fun u' ↦ rootVal b (spongePerm t₀ π) (P u') (starts u') (surr u')
      evalRun (m := m) b cfgUncut L A_cap t₀ π P starts surr W_tree F x sm ρ ^ (2⁻¹ : ℝ) ≤
        evalRun (m := m) b cfgWin L A_cap t₀ π P starts surr W_tree F x sm σ ^ (2⁻¹ : ℝ) +
        (ε + (L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
          ((countK (unsignedUEM P roots seen) W_tree.2.1 : ℝ≥0∞) * wt ρ +
           countPot (unsignedUEM P roots seen) ρ.matrix +
           ((6 * m * q : ℕ) : ℝ≥0∞) * wt ρ)) ^ (2⁻¹ : ℝ)
  | B, x, seen, hfresh, sm, q, hq, ρ, σ, ε, htw => by
      let roots := fun u' ↦ rootVal b (spongePerm t₀ π) (P u') (starts u') (surr u')
      let cWin : ℝ≥0∞ := (L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹
      induction x using QuantumComp.inductionOn generalizing seen sm q ε with
      | pure A v =>
          rcases v with ⟨hEq, a⟩; subst hEq
          exact (hF a sm ρ σ ε htw).trans
            (add_le_add le_rfl (ENNReal.rpow_le_rpow le_self_add (by norm_num)))
      | primBind A o next ih =>
          rcases o with ⟨Ω, nextO, ins⟩
          have hq' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hq
          let dF : DSubInstrument (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) Ω
              (fun ω ↦ (QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))).carrier) :=
            ins.frame (QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))
          change (∑' ω : Ω, evalRun (m := m) b cfgUncut L A_cap t₀ π P starts surr W_tree F (next ω) sm (dF.post ρ ω)) ^ (2⁻¹ : ℝ) ≤ _
          refine (Twin.paired_credit dF htw
            (fun ω ↦ cWin * ((countK (unsignedUEM P roots seen) W_tree.2.1 : ℝ≥0∞) *
                wt (A := QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) (dF.post ρ ω) +
              countPot (unsignedUEM P roots seen) (dF.post ρ ω).matrix +
              ((6 * m * q : ℕ) : ℝ≥0∞) *
                wt (A := QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) (dF.post ρ ω)))
            _ _ fun ω e ht ↦
              ih ω seen (hfresh ⟨ω⟩) sm q (by simpa [charge, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hq'.2 ⟨ω⟩) _ _ e ht).trans
            (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
          refine add_le_add le_rfl ?_
          rw [ENNReal.tsum_mul_left]
          refine mul_le_mul_right ?_ cWin
          rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
          have hwt := tsum_wt_post_le (A := QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
            (Y := fun ω ↦ QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) dF ρ
          have hcp := tsum_countPot_frame_le (unsignedUEM P roots seen) ins ρ
          exact add_le_add (add_le_add (mul_le_mul_right hwt _) hcp) (mul_le_mul_right hwt _)
      | queryBind A i E ℓ next ih =>
          cases i with
          | direct d =>
              have hq' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hq
              have hq1 : 1 ≤ q := by simpa [charge, directPort] using hq'.1
              have hq_next : IFreeM.IsChargeBound (next ()) (charge directPort) (q - 1) := by
                simpa [charge, directPort, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hq'.2 ⟨()⟩
              let d_run : DSubInstrument (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
                  (Σ u, QuantumComp₂.Leaf (QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E)) Unit u)
                  (fun p ↦ p.1 × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)) :=
                (mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
                  (layerBlock Unit Unit (m := m) π d E ℓ)
              let dl := leafInst d_run
              have htw' : Twin (dl.post ρ ()) (dl.post σ ()) ε := Twin.post_unique dl htw ()
              dsimp only [dl] at htw'
              rw [post_leafInst, post_leafInst] at htw'
              refine (ih () seen (hfresh ⟨()⟩) sm (q - 1) hq_next _ _ ε htw').trans
                (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
              refine add_le_add le_rfl (mul_le_mul_right ?_ cWin)
              have hwt := wt_layerBlock_le π d E ℓ ρ
              have hcp := countPot_layerBlock_le π d E ℓ (unsignedUEM P roots seen) ρ
              have hmq : ((6 * m : ℕ) : ℝ≥0∞) + ((6 * m * (q - 1) : ℕ) : ℝ≥0∞) = ((6 * m * q : ℕ) : ℝ≥0∞) := by
                rw [← Nat.cast_add]; congr 1
                have h := Nat.sub_add_cancel hq1; nlinarith
              calc (countK (unsignedUEM P roots seen) W_tree.2.1 : ℝ≥0∞) * wt _ +
                    countPot (unsignedUEM P roots seen) _ + ((6 * m * (q - 1) : ℕ) : ℝ≥0∞) * wt _
                  ≤ (countK (unsignedUEM P roots seen) W_tree.2.1 : ℝ≥0∞) * wt ρ +
                    (countPot (unsignedUEM P roots seen) ρ.matrix + ((6 * m : ℕ) : ℝ≥0∞) * wt ρ) +
                    ((6 * m * (q - 1) : ℕ) : ℝ≥0∞) * wt ρ :=
                      add_le_add (add_le_add (mul_le_mul_right hwt _) hcp) (mul_le_mul_right hwt _)
                _ = (countK (unsignedUEM P roots seen) W_tree.2.1 : ℝ≥0∞) * wt ρ +
                    countPot (unsignedUEM P roots seen) ρ.matrix +
                    (((6 * m : ℕ) : ℝ≥0∞) + ((6 * m * (q - 1) : ℕ) : ℝ≥0∞)) * wt ρ := by ring
                _ = (countK (unsignedUEM P roots seen) W_tree.2.1 : ℝ≥0∞) * wt ρ +
                    countPot (unsignedUEM P roots seen) ρ.matrix + ((6 * m * q : ℕ) : ℝ≥0∞) * wt ρ := by
                      rw [hmq]
          | sign u r =>
              have hq' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hq
              have hnot : (u, r.1, r.2) ∉ seen := hfresh.1
              let seen' := insert (u, r.1, r.2) seen
              let sel_cur := isDigitsUEM P roots u r.1 r.2
              let sel_rem := unsignedUEM P roots seen'
              have hdisj_sr : ∀ x, ¬(sel_cur x ∧ sel_rem x) := by
                rintro x ⟨h1, ⟨u', e', m', hne', h2⟩⟩
                exact isDigitsUEM_disjoint hP (fun heq ↦ hne' (heq ▸ Set.mem_insert _ _)) x ⟨h1, h2⟩
              let dRel : DSubInstrument (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) PUnit
                  (fun _ ↦ (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))).carrier) :=
                (SubInstrument.relabel (B := QReg.of (U × E)) ℓ).frame (QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))
              let ρ0 := dRel.post ρ ()
              let σ0 := dRel.post σ ()
              have htw0 : Twin ρ0 σ0 ε := Twin.post_unique dRel htw ()
              have hper_w (w : Word) :
                  evalTries (m := m) b cfgUncut A_cap (decide (sm (u, r.1) = .fresh)) t₀ π P starts surr W_tree u r w E
                    (fun res ρ_end ↦ evalRun (m := m) b cfgUncut L A_cap t₀ π P starts surr W_tree F
                      (next (res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2))
                      (updateSlotMemo sm u r.1 r.2 res) ρ_end)
                    L 0 ρ0 ^ (2⁻¹ : ℝ) ≤
                  evalTries (m := m) b cfgWin A_cap (decide (sm (u, r.1) = .fresh)) t₀ π P starts surr W_tree u r w E
                    (fun res ρ_end ↦ evalRun (m := m) b cfgWin L A_cap t₀ π P starts surr W_tree F
                      (next (res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2))
                      (updateSlotMemo sm u r.1 r.2 res) ρ_end)
                    L 0 (Window.retain (liftHwSet (A := QReg.of (U × E)) (clearWindowSet P roots W_tree u r.1 r.2 L w)) σ0) ^ (2⁻¹ : ℝ) +
                  ((ε + diagMass (liftHwSet (A := QReg.of (U × E)) (clearWindowSet P roots W_tree u r.1 r.2 L w))ᶜ ρ0.matrix) +
                    (cWin * ((countK sel_rem W_tree.2.1 : ℝ≥0∞) + ((6 * m * q : ℕ) : ℝ≥0∞)) * wt ρ0 +
                     cWin * countPot sel_rem ρ0.matrix)) ^ (2⁻¹ : ℝ) := by
                have htw_w := htw0.retain (liftHwSet (A := QReg.of (U × E)) (clearWindowSet P roots W_tree u r.1 r.2 L w))
                refine evalTries_uncut_vs_win b A_cap (decide (sm (u, r.1) = .fresh)) t₀ π P starts surr W_tree u r w E
                  sel_rem (fun R h ↦ hdisj_sr _ ⟨⟨R, rfl⟩, h⟩)
                  (cWin * ((countK sel_rem W_tree.2.1 : ℝ≥0∞) + ((6 * m * q : ℕ) : ℝ≥0∞))) cWin _ _
                  (fun res ρ' σ' e' ht' ↦ ?_) L 0 ρ0 _ _ htw_w
                have hih := ih (res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2) seen'
                  (hfresh.2 ⟨_⟩) (updateSlotMemo sm u r.1 r.2 res) q
                  (by simpa [charge, directPort, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hq'.2 ⟨_⟩) ρ' σ' e' ht'
                refine hih.trans (add_le_add le_rfl (ENNReal.rpow_le_rpow (le_of_eq ?_) (by norm_num)))
                congr 1; ring
              rw [evalRun_queryBind_sign, evalRun_queryBind_sign]
              simp only [cfgUncut, cfgWin, optRetain, Bool.false_eq_true, ↓reduceIte]
              refine (rpow_inv_two_avg_le_of_le_add hper_w).trans
                (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
              exact evalRun_cut1_win_sign_calc (m := m) L P roots W_tree u r ℓ seen hnot hP q ρ ε

/-- Remaining-window emptiness predicate starting at try `c`. -/
def ClearFrom {n : ℕ} (P roots : Fin n → Word) (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (u : Fin n) (e : Idx) (msg : Msg) (L c : ℕ) (w : Word) :
    Set (HwReg QuantumBridge.X QuantumBridge.Z M0) :=
  {r | ∀ c', c ≤ c' → c' < L →
    W_tree.2.1 (digitsBlock (P u) (roots u) e msg (shiftWord w c')) = none ∧
    r.1.2.1 (digitsBlock (P u) (roots u) e msg (shiftWord w c')) = none}

/-- Concrete `emptyK'Set` bad-count bound (thin wrapper over `card_bad_emptyK'Set_poly`). -/
private theorem card_bad_emptyK'Set_le (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (hπ : PermGood π 18) (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (x_c : QuantumBridge.X) (r : HwReg QuantumBridge.X QuantumBridge.Z M0) {G_cur : ℕ}
    (hG : dbGrade r.1 ≤ G_cur) :
    letI := Classical.decPred fun z : QuantumBridge.Z ↦ r ∉ emptyK'Set π W_tree x_c (π (x_c, z)).1
    (Finset.univ.filter fun z : QuantumBridge.Z ↦ r ∉ emptyK'Set π W_tree x_c (π (x_c, z)).1).card ≤
      36 * (hwGrade W_tree + G_cur) := by
  classical
  have h1 := card_bad_emptyK'Set_poly π (fun x1 x2 ↦ hπ.rate x1 x2) W_tree.2.1 W_tree.2.2
    r.1.2.1 r.1.2.2 x_c (hwGrade W_tree) G_cur
    (by unfold hwGrade; omega) (by unfold hwGrade; omega)
    (by unfold dbGrade at hG; omega) (by unfold dbGrade at hG; omega)
  refine le_of_eq_of_le (congrArg Finset.card ?_) h1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, emptyK'Set, Set.mem_ofPred_eq,
    not_and_or, not_forall, not_not, ne_eq, unionDbs, option_orElse_eq_or]
  exact or_congr Iff.rfl (or_congr Iff.rfl (exists_congr fun x' ↦ exists_congr fun k_o ↦
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩))

/-- Sum over `ok : Option Z` of complement mass of `emptyK'Set` after `readOptInst (.readK x_c)`
when `x_c` is empty on `ρ`. -/
private theorem sum_diagMass_emptyK'Set_compl_le {A : QReg}
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (hπ : PermGood π 18)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z) (x_c : QuantumBridge.X) {G_cur : ℕ}
    {ρ : SubState (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))}
    (hsupp : SupportedW W_tree G_cur ρ)
    (hempty : ∀ p q, ρ.matrix p q ≠ 0 → W_tree.2.1 x_c = none ∧ p.2.1.2.1 x_c = none ∧
      q.2.1.2.1 x_c = none) :
    (∑ ok : Option QuantumBridge.Z,
      diagMass (liftHwSet (A := A) (emptyK'Set π W_tree x_c (π (x_c, ok.getD 0)).1))ᶜ
        ((readOptInst A (.readK x_c fun m' _ ↦ m')).post ρ ok).matrix) ≤
    ((36 * (hwGrade W_tree + G_cur) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ * wt ρ := by
  classical
  have hempty' : ∀ p q, ρ.matrix p q ≠ 0 → p.2.2.1.2.1 x_c = none ∧ p.2.1.2.1 x_c = none ∧
      q.2.2.1.2.1 x_c = none ∧ q.2.1.2.1 x_c = none := fun p q h ↦ by
    obtain ⟨h1, h2⟩ := hsupp p q h
    obtain ⟨hW, hp, hq⟩ := hempty p q h
    exact ⟨h1.1 ▸ hW, hp, h2.1 ▸ hW, hq⟩
  have hpres (p1 : QuantumBridge.X) (ok : Option QuantumBridge.Z)
      (r' r : HwReg QuantumBridge.X QuantumBridge.Z M0)
      (m' : M0) (h : readKrausK x_c (fun m' _ ↦ m') (ok, m') r' r ≠ 0) :
      r' ∈ (emptyK'Set π W_tree x_c p1)ᶜ ↔ r ∈ (emptyK'Set π W_tree x_c p1)ᶜ := by
    obtain ⟨_, hdk', _, hdk_ne⟩ := readKrausK_keeps_dh_dk'_ne x_c (fun m' _ ↦ m') (ok, m') h
    refine not_congr ?_
    simp only [emptyK'Set, Set.mem_ofPred_eq, hdk']
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x' ↦ forall_congr' fun k_o ↦
      forall_congr' fun hx' ↦ ?_))
    have hun : (unionDbs W_tree r'.1).2.1 x' = (unionDbs W_tree r.1).2.1 x' := by
      simp only [unionDbs, hdk_ne x' hx']
    rw [hun]
  have hstep (ok : Option QuantumBridge.Z) :
      diagMass (liftHwSet (A := A) (emptyK'Set π W_tree x_c (π (x_c, ok.getD 0)).1))ᶜ
        ((readOptInst A (.readK x_c fun m' _ ↦ m')).post ρ ok).matrix =
      (if ok.isSome then ((2 : ℝ≥0∞) ^ 512)⁻¹ else 0) *
        diagMass (liftHwSet (A := A) (emptyK'Set π W_tree x_c (π (x_c, ok.getD 0)).1))ᶜ ρ.matrix := by
    have h1 := diagMass_readOptInst_k_empty x_c (fun m' _ ↦ m') ok
      (emptyK'Set π W_tree x_c (π (x_c, ok.getD 0)).1)ᶜ (hpres _ ok) hempty'
    have hcompl : {p : A × HwReg QuantumBridge.X QuantumBridge.Z M0 |
        p.2 ∈ (emptyK'Set π W_tree x_c (π (x_c, ok.getD 0)).1)ᶜ} =
        (liftHwSet (A := A) (emptyK'Set π W_tree x_c (π (x_c, ok.getD 0)).1))ᶜ := rfl
    rw [← hcompl, h1, card_Z_eq, Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [hstep]
  rw [Fintype.sum_option]
  simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
  rw [← Finset.mul_sum]
  have hgetD : (∑ z : QuantumBridge.Z,
      diagMass (liftHwSet (A := A) (emptyK'Set π W_tree x_c (π (x_c, (some z).getD 0)).1))ᶜ ρ.matrix) =
      ∑ z : QuantumBridge.Z,
        diagMass (liftHwSet (A := A) (emptyK'Set π W_tree x_c (π (x_c, z)).1))ᶜ ρ.matrix := rfl
  rw [hgetD]
  have hswap : (∑ z : QuantumBridge.Z,
      diagMass (liftHwSet (A := A) (emptyK'Set π W_tree x_c (π (x_c, z)).1))ᶜ ρ.matrix) =
      ∑ p : A × HwReg QuantumBridge.X QuantumBridge.Z M0,
        ((Finset.univ.filter fun z : QuantumBridge.Z ↦ p.2 ∉ emptyK'Set π W_tree x_c (π (x_c, z)).1).card : ℝ≥0∞) *
        ENNReal.ofReal (ρ.matrix p p).re := by
    have hpt (z : QuantumBridge.Z) :
        diagMass (liftHwSet (A := A) (emptyK'Set π W_tree x_c (π (x_c, z)).1))ᶜ ρ.matrix =
        ∑ p : A × HwReg QuantumBridge.X QuantumBridge.Z M0,
          if p.2 ∉ emptyK'Set π W_tree x_c (π (x_c, z)).1 then ENNReal.ofReal (ρ.matrix p p).re else 0 := by
      unfold diagMass
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.2 ∉ emptyK'Set π W_tree x_c (π (x_c, z)).1
      · rw [Set.indicator_of_mem (show p ∈ (liftHwSet (A := A) (emptyK'Set π W_tree x_c (π (x_c, z)).1))ᶜ from hp),
            ite_eq_left hp]
      · rw [Set.indicator_of_notMem (show p ∉ (liftHwSet (A := A) (emptyK'Set π W_tree x_c (π (x_c, z)).1))ᶜ from hp),
            ite_eq_right hp]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hwt : wt ρ = ∑ p : A × HwReg QuantumBridge.X QuantumBridge.Z M0, ENNReal.ofReal (ρ.matrix p p).re := by
    unfold wt; simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    exact ENNReal.ofReal_sum_of_nonneg fun p _ ↦ (Complex.nonneg_iff.mp ρ.posSemidef.diag_nonneg).1
  rw [hwt, mul_comm _ ((2 : ℝ≥0∞) ^ 512)⁻¹, mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases h0 : ρ.matrix p p = 0
  · rw [h0, Complex.zero_re, ENNReal.ofReal_zero, mul_zero]; exact zero_le
  · refine mul_le_mul_left ?_ _
    have hGp : dbGrade p.2.1 ≤ G_cur := (hsupp p p h0).1.2.2
    have hc := card_bad_emptyK'Set_le π hπ W_tree x_c p.2 hGp
    have hEq : (@Finset.filter _ (fun z : QuantumBridge.Z ↦ p.2 ∉ emptyK'Set π W_tree x_c (π (x_c, z)).1)
        (Classical.decPred _) Finset.univ) =
        (Finset.univ.filter fun z : QuantumBridge.Z ↦ p.2 ∉ emptyK'Set π W_tree x_c (π (x_c, z)).1) := by
      ext z; simp
    rw [← hEq]
    exact_mod_cast hc

/-- Helper for Cut 2 inside `evalTries` (`cfgWin → cfgFreshK'`). -/
private theorem evalTries_win_vs_freshK' (b : Fin (H + 1)) {n m : ℕ} (L A_cap : ℕ) (hL160 : L ≤ 2 ^ 160) (isFresh : Bool)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (hπ : PermGood π 18)
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (u : Fin n) (r : Req) (w : Word) (E : QReg)
    (G_max : ℕ) (A_wt : ℝ≥0∞)
    (K1 K2 : Option (Bytes × List ℕ) →
      SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞)
    (hK : ∀ res G_end ρ' σ' e', SupportedW W_tree G_end ρ' →
      G_end ≤ G_max → Twin ρ' σ' e' →
      K1 res ρ' ^ (2⁻¹ : ℝ) ≤ K2 res σ' ^ (2⁻¹ : ℝ) + (e' + A_wt * wt ρ') ^ (2⁻¹ : ℝ)) :
    ∀ (rem c G_cur : ℕ) (_hrcL : rem + c ≤ L) (_hLA : L ≤ A_cap)
      (_hGT : G_cur + 3 * (A_cap - c) ≤ G_max)
      (ρ σ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))))
      (_hsupp : SupportedW W_tree G_cur ρ)
      (_hclr : QuerySupportedOn (fun p : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2)
        (ClearFrom P (fun u' ↦ rootVal b (spongePerm t₀ π) (P u') (starts u') (surr u')) W_tree u r.1 r.2 L c w) ρ.matrix)
      (ε : ℝ≥0∞) (_htw : Twin ρ σ ε),
      evalTries (m := m) b cfgWin A_cap isFresh t₀ π P starts surr W_tree u r w E K1 rem c ρ ^ (2⁻¹ : ℝ) ≤
        evalTries (m := m) b cfgFreshK' A_cap isFresh t₀ π P starts surr W_tree u r w E K2 rem c σ ^ (2⁻¹ : ℝ) +
        (ε + A_wt * wt ρ +
          (rem : ℝ≥0∞) * (((36 * (hwGrade W_tree + G_max) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) * wt ρ) ^ (2⁻¹ : ℝ)
  | 0, c, G_cur, _, _, hGT, ρ, σ, hsupp, _, ε, htw => by
      dsimp only [evalTries, cfgWin, cfgFreshK']
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
      let d := (mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
        (frameComp E (mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π (P u)
          (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)) r.1.val r.2 (Spec.toNat w.toList) (A_cap - c) c))
      let d0 := leafInst d
      have hpost (τ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))))
          (res : Option (Bytes × List ℕ)) :
          d.post τ ⟨QReg.of (U × E), ⟨rfl, res⟩⟩ = d0.post τ res := (post_leafInst d τ res).symm
      obtain ⟨e, he, ht⟩ := htw.post d0
      have hterm (res : Option (Bytes × List ℕ)) :
          K1 res (d.post ρ ⟨QReg.of (U × E), ⟨rfl, res⟩⟩) ^ (2⁻¹ : ℝ) ≤
          K2 res (d.post σ ⟨QReg.of (U × E), ⟨rfl, res⟩⟩) ^ (2⁻¹ : ℝ) +
            (e res + A_wt * wt (d0.post ρ res)) ^ (2⁻¹ : ℝ) := by
        have hsp := supportedW_mixRandomizerAux (m := m) π (P u) (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u))
          r.1 r.2 w E (A_cap - c) c G_cur hsupp res
        rw [hpost ρ res, hpost σ res]
        exact hK res (G_cur + 3 * (A_cap - c)) _ _ _ (by rwa [← hpost ρ res]) hGT (ht res)
      refine (rpow_inv_two_tsum_le_of_le_add hterm).trans
        (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
      rw [tsum_add, ENNReal.tsum_mul_left]
      exact add_le_add he (mul_le_mul_right (tsum_wt_post_le d0 ρ) _)
  | rem + 1, c, G_cur, hrcL, hLA, hGT, ρ, σ, hsupp, hclr, ε, htw => by
      dsimp only [evalTries, cfgWin, cfgFreshK', optRetain]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      let roots := fun u' ↦ rootVal b (spongePerm t₀ π) (P u') (starts u') (surr u')
      let x_c := digitsBlock (P u) (roots u) r.1 r.2 (shiftWord w c)
      let cK' : ℝ≥0∞ := ((36 * (hwGrade W_tree + G_max) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹
      have hcL : c < L := by omega
      have hempty_xc : ∀ p q, ρ.matrix p q ≠ 0 → W_tree.2.1 x_c = none ∧ p.2.1.2.1 x_c = none ∧
          q.2.1.2.1 x_c = none := fun p q h ↦ by
        obtain ⟨h1, h2⟩ := hclr p q h
        exact ⟨(h1 c le_rfl hcL).1, (h1 c le_rfl hcL).2, (h2 c le_rfl hcL).2⟩
      have hclr_next_k (ok : Option QuantumBridge.Z) :
          QuerySupportedOn (fun p : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2)
            (ClearFrom P roots W_tree u r.1 r.2 L (c + 1) w)
            ((readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok).matrix := by
        refine querySupportedOn_readOptInst (A := QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')
          (fun o' m' s' s hne hs c' hc' hc'L ↦ ?_) hclr ok
        have hne_xc : digitsBlock (P u) (roots u) r.1 r.2 (shiftWord w c') ≠ x_c := fun heq ↦ by
          have hsw := (digitsBlock_inj heq).2.2.2.2
          have h8N : 2 ^ (8 * N) = 2 ^ 160 := rfl
          have hc_eq := shiftWord_injective_c w (by omega : c' < 2 ^ (8 * N)) (by omega : c < 2 ^ (8 * N)) hsw
          omega
        obtain ⟨_, _, _, hdk_ne⟩ := readKrausK_keeps_dh_dk'_ne x_c (fun m' _ ↦ m') (o', m') hne
        exact ⟨(hs c' (by omega) hc'L).1, (hdk_ne _ hne_xc).trans (hs c' (by omega) hc'L).2⟩
      refine (Twin.paired_sum_credit (readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')) htw
        (fun ok ↦
          diagMass (liftHwSet (A := QReg.of (U × E)) (emptyK'Set π W_tree x_c (π (x_c, ok.getD 0)).1))ᶜ
            ((readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok).matrix +
          (A_wt + (rem : ℝ≥0∞) * cK') *
            wt ((readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok))
        _ _ fun ok e1 ht1 ↦ ?_).trans (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
      · let p := π (x_c, ok.getD 0)
        let ρ1 := (readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok
        have hsupp1 : SupportedW W_tree (G_cur + 1) ρ1 := supportedW_readOptInst _ rfl hsupp ok
        have hclr1 := hclr_next_k ok
        have ht1' := ht1.retain (liftHwSet (A := QReg.of (U × E)) (emptyK'Set π W_tree x_c p.1))
        refine (Twin.paired_sum_credit (readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')) ht1'
          (fun ok' ↦ (A_wt + (rem : ℝ≥0∞) * cK') *
            wt ((readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')).post ρ1 ok'))
          _ _ fun ok' e2 ht2 ↦ ?_).trans (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
        · let z_out := p.2 + ok'.getD 0
          let ρ2 := (readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')).post ρ1 ok'
          have hsupp2 : SupportedW W_tree (G_cur + 1 + 1) ρ2 := supportedW_readOptInst _ rfl hsupp1 ok'
          have hclr2 : QuerySupportedOn (fun p : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2)
              (ClearFrom P roots W_tree u r.1 r.2 L (c + 1) w) ρ2.matrix :=
            querySupportedOn_readOptInst (A := QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')
              (fun o' m' s' s hne hs c' hc' hc'L ↦ by
                have hdk := (readKrausK'_keeps_dh_dk_ne p.1 (fun m' _ ↦ m') (o', m') hne).2.1
                exact ⟨(hs c' hc' hc'L).1, by rw [hdk]; exact (hs c' hc' hc'L).2⟩) hclr1 ok'
          refine (Twin.paired_sum_credit (readOptInst (QReg.of (U × E)) (.readH z_out fun m' _ ↦ m')) ht2
            (fun oh ↦ (A_wt + (rem : ℝ≥0∞) * cK') *
              wt ((readOptInst (QReg.of (U × E)) (.readH z_out fun m' _ ↦ m')).post ρ2 oh))
            _ _ fun oh e3 ht3 ↦ ?_).trans (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
          · let ρ3 := (readOptInst (QReg.of (U × E)) (.readH z_out fun m' _ ↦ m')).post ρ2 oh
            have hsupp3 : SupportedW W_tree (G_cur + 1 + 1 + 1) ρ3 := supportedW_readOptInst _ rfl hsupp2 oh
            have hclr3 : QuerySupportedOn (fun p : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2)
                (ClearFrom P roots W_tree u r.1 r.2 L (c + 1) w) ρ3.matrix :=
              querySupportedOn_readOptInst (A := QReg.of (U × E)) (.readH z_out fun m' _ ↦ m')
                (fun o' m' s' s hne hs c' hc' hc'L ↦ by
                  have hdk : s'.1.2.1 = s.1.2.1 :=
                    congrArg Prod.fst (readKrausH_keeps_dk_dk' z_out _ (o', m') (by simpa [hwReadMat, hwReadPair] using hne)).1
                  exact ⟨(hs c' hc' hc'L).1, by rw [hdk]; exact (hs c' hc' hc'L).2⟩) hclr2 oh
            by_cases hsum : (digitsOfWord (wordOf160 (truncate160 (p.1 + oh.getD 0)))).sum = T
            · rw [ite_eq_left hsum, ite_eq_left hsum]
              refine (hK _ (G_cur + 1 + 1 + 1) ρ3 _ e3 hsupp3 (by omega) ht3).trans
                (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
              rw [add_mul]; exact add_le_add le_rfl le_self_add
            · rw [ite_eq_right hsum, ite_eq_right hsum]
              have hih := evalTries_win_vs_freshK' (m := m) b L A_cap hL160 isFresh t₀ π hπ P starts surr W_tree u r w E
                G_max A_wt K1 K2 hK rem (c + 1) (G_cur + 1 + 1 + 1) (by omega) hLA (by omega)
                ρ3 _ hsupp3 hclr3 e3 ht3
              refine hih.trans (add_le_add le_rfl (ENNReal.rpow_le_rpow (le_of_eq ?_) (by norm_num)))
              ring
          · rw [← Finset.mul_sum]
            refine add_le_add le_rfl (mul_le_mul_right ?_ _)
            exact (tsum_fintype _).symm.trans_le (tsum_wt_post_le (readOptInst (QReg.of (U × E)) (.readH z_out fun m' _ ↦ m')) ρ2)
        · rw [← Finset.mul_sum, add_assoc]
          refine add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_right ?_ _))
          exact (tsum_fintype _).symm.trans_le (tsum_wt_post_le (readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')) ρ1)
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hdm := sum_diagMass_emptyK'Set_compl_le π hπ W_tree x_c hsupp hempty_xc
        have hG_le : ((36 * (hwGrade W_tree + G_cur) : ℕ) : ℝ≥0∞) ≤
            ((36 * (hwGrade W_tree + G_max) : ℕ) : ℝ≥0∞) := by
          exact_mod_cast (show 36 * (hwGrade W_tree + G_cur) ≤ 36 * (hwGrade W_tree + G_max) by omega)
        have hdm' : (∑ ok : Option QuantumBridge.Z,
            diagMass (liftHwSet (A := QReg.of (U × E)) (emptyK'Set π W_tree x_c (π (x_c, ok.getD 0)).1))ᶜ
              ((readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok).matrix) ≤
            cK' * wt ρ :=
          hdm.trans (mul_le_mul_left (mul_le_mul_left hG_le _) _)
        have hwt_k : (∑ ok : Option QuantumBridge.Z,
            wt ((readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok)) ≤ wt ρ :=
          (tsum_fintype _).symm.trans_le (tsum_wt_post_le (readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')) ρ)
        calc ε + ((∑ ok : Option QuantumBridge.Z,
                diagMass (liftHwSet (A := QReg.of (U × E)) (emptyK'Set π W_tree x_c (π (x_c, ok.getD 0)).1))ᶜ
                  ((readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok).matrix) +
              (A_wt + (rem : ℝ≥0∞) * cK') *
                ∑ ok : Option QuantumBridge.Z,
                  wt ((readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok))
            ≤ ε + (cK' * wt ρ + (A_wt + (rem : ℝ≥0∞) * cK') * wt ρ) :=
                add_le_add le_rfl (add_le_add hdm' (mul_le_mul_right hwt_k _))
          _ = ε + A_wt * wt ρ + (((rem + 1 : ℕ) : ℝ≥0∞) * cK' * wt ρ) := by
                rw [Nat.cast_add, Nat.cast_one]; ring

/-- **Cut 2 (`cfgWin → cfgFreshK'`)**: projecting every try onto `emptyK'Set` adds at most
`s * L * (36 * T_tot / 2^512) * wt ρ` to the squared Twin error. -/
theorem evalRun_cut2_freshK' (b : Fin (H + 1)) {n m : ℕ} {α : Type} (L A_cap : ℕ) (hL160 : L ≤ 2 ^ 160) (hLA : L ≤ A_cap)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (hπ : PermGood π 18)
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (F : Option α → SlotMemo n →
      SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞)
    (hF : ∀ a sm, TwinCompat (F a sm)) (T_tot : ℕ) :
    ∀ {B : QReg}
      (x : QuantumComp LocalSig.instruments.{0} (spec (Rpm m) n) (QuantumComp₂.Leaf U (Option α)) B)
      (sm : SlotMemo n) (q s G : ℕ)
      (_ : IFreeM.IsChargeBound x (charge directPort) q)
      (_ : IFreeM.IsChargeBound x (charge signPort) s)
      (_ : hwGrade W_tree + G + 6 * m * q + 3 * s * A_cap ≤ T_tot)
      (ρ σ : SubState (QReg.of (B × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))))
      (_ : SupportedW W_tree G ρ) (ε : ℝ≥0∞) (_ : Twin ρ σ ε),
      evalRun (m := m) b cfgWin L A_cap t₀ π P starts surr W_tree F x sm ρ ^ (2⁻¹ : ℝ) ≤
        evalRun (m := m) b cfgFreshK' L A_cap t₀ π P starts surr W_tree F x sm σ ^ (2⁻¹ : ℝ) +
        (ε + (s * L : ℝ≥0∞) * (((36 * T_tot : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) * wt ρ) ^ (2⁻¹ : ℝ)
  | B, x, sm, q, s, G, hq, hs, hT, ρ, σ, hsupp, ε, htw => by
      let cK' : ℝ≥0∞ := ((36 * T_tot : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹
      induction x using QuantumComp.inductionOn generalizing sm q s G ε with
      | pure A v =>
          rcases v with ⟨hEq, a⟩; subst hEq
          exact (hF a sm ρ σ ε htw).trans
            (add_le_add le_rfl (ENNReal.rpow_le_rpow le_self_add (by norm_num)))
      | primBind A o next ih =>
          rcases o with ⟨Ω, nextO, ins⟩
          have hq' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hq
          have hs' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hs
          let dF : DSubInstrument (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) Ω
              (fun ω ↦ (QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))).carrier) :=
            ins.frame (QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))
          change (∑' ω : Ω, evalRun (m := m) b cfgWin L A_cap t₀ π P starts surr W_tree F (next ω) sm (dF.post ρ ω)) ^ (2⁻¹ : ℝ) ≤ _
          refine (Twin.paired_credit dF htw
            (fun ω ↦ (s * L : ℝ≥0∞) * cK' *
              wt (A := QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) (dF.post ρ ω))
            _ _ fun ω e ht ↦
              ih ω sm q s G
                (by simpa [charge, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hq'.2 ⟨ω⟩)
                (by simpa [charge, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hs'.2 ⟨ω⟩) hT
                _ _ (supportedW_frame ins hsupp ω) e ht).trans
            (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
          rw [ENNReal.tsum_mul_left]
          exact add_le_add le_rfl (mul_le_mul_right
            (tsum_wt_post_le (A := QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
              (Y := fun ω ↦ QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) dF ρ) _)
      | queryBind A i E ℓ next ih =>
          cases i with
          | direct d =>
              have hq' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hq
              have hs' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hs
              have hq1 : 1 ≤ q := by simpa [charge, directPort] using hq'.1
              let d_run : DSubInstrument (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
                  (Σ u, QuantumComp₂.Leaf (QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E)) Unit u)
                  (fun p ↦ p.1 × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)) :=
                (mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
                  (layerBlock Unit Unit (m := m) π d E ℓ)
              let dl := leafInst d_run
              have htw' : Twin (dl.post ρ ()) (dl.post σ ()) ε := Twin.post_unique dl htw ()
              dsimp only [dl] at htw'
              rw [post_leafInst, post_leafInst] at htw'
              have hsupp' := supportedW_layerBlock π d E ℓ hsupp
              have hT' : hwGrade W_tree + (G + 6 * m) + 6 * m * (q - 1) + 3 * s * A_cap ≤ T_tot := by
                have h := Nat.sub_add_cancel hq1; nlinarith
              refine (ih () sm (q - 1) s (G + 6 * m)
                (by simpa [charge, directPort, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hq'.2 ⟨()⟩)
                (by simpa [charge, signPort, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hs'.2 ⟨()⟩) hT' _ _ hsupp' ε htw').trans
                (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
              exact add_le_add le_rfl (mul_le_mul_right (wt_layerBlock_le π d E ℓ ρ) _)
          | sign u r =>
              have hq' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hq
              have hs' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hs
              have hs1 : 1 ≤ s := by simpa [charge, signPort] using hs'.1
              let roots := fun u' ↦ rootVal b (spongePerm t₀ π) (P u') (starts u') (surr u')
              let dRel : DSubInstrument (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) PUnit
                  (fun _ ↦ (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))).carrier) :=
                (SubInstrument.relabel (B := QReg.of (U × E)) ℓ).frame (QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))
              let ρ0 := dRel.post ρ ()
              let σ0 := dRel.post σ ()
              have htw0 : Twin ρ0 σ0 ε := Twin.post_unique dRel htw ()
              have hsupp0 : SupportedW W_tree G ρ0 := supportedW_relabel (B := QReg.of (U × E)) ℓ hsupp
              rw [evalRun_queryBind_sign, evalRun_queryBind_sign]
              simp only [cfgWin, cfgFreshK', optRetain, ↓reduceIte]
              have hper_w (w : Word) :
                  evalTries (m := m) b cfgWin A_cap (decide (sm (u, r.1) = .fresh)) t₀ π P starts surr W_tree u r w E
                    (fun res ρ_end ↦ evalRun (m := m) b cfgWin L A_cap t₀ π P starts surr W_tree F
                      (next (res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2))
                      (updateSlotMemo sm u r.1 r.2 res) ρ_end) L 0
                    (Window.retain (liftHwSet (A := QReg.of (U × E)) (clearWindowSet P roots W_tree u r.1 r.2 L w)) ρ0) ^ (2⁻¹ : ℝ) ≤
                  evalTries (m := m) b cfgFreshK' A_cap (decide (sm (u, r.1) = .fresh)) t₀ π P starts surr W_tree u r w E
                    (fun res ρ_end ↦ evalRun (m := m) b cfgFreshK' L A_cap t₀ π P starts surr W_tree F
                      (next (res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2))
                      (updateSlotMemo sm u r.1 r.2 res) ρ_end) L 0
                    (Window.retain (liftHwSet (A := QReg.of (U × E)) (clearWindowSet P roots W_tree u r.1 r.2 L w)) σ0) ^ (2⁻¹ : ℝ) +
                  (ε + (((s - 1 : ℕ) : ℝ≥0∞) * (L : ℝ≥0∞) * cK') * wt ρ0 +
                    (L : ℝ≥0∞) * cK' * wt ρ0) ^ (2⁻¹ : ℝ) := by
                have hclr0 : QuerySupportedOn (fun p : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2)
                    (ClearFrom P roots W_tree u r.1 r.2 L 0 w)
                    (Window.retain (liftHwSet (A := QReg.of (U × E)) (clearWindowSet P roots W_tree u r.1 r.2 L w)) ρ0).matrix := by
                  intro p q hne
                  obtain ⟨hp, hq_m⟩ := querySupportedOn_retain_mem _ ρ0 p q hne
                  exact ⟨fun c' _ hc'L ↦ hp c' hc'L, fun c' _ hc'L ↦ hq_m c' hc'L⟩
                have htr := evalTries_win_vs_freshK' (m := m) b L A_cap hL160 (decide (sm (u, r.1) = .fresh)) t₀ π hπ
                  P starts surr W_tree u r w E (G + 3 * A_cap) (((s - 1 : ℕ) : ℝ≥0∞) * (L : ℝ≥0∞) * cK') _ _
                  (fun res G_end ρ' σ' e' hsupp' hG_end ht' ↦ by
                    have hT_end : hwGrade W_tree + G_end + 6 * m * q + 3 * (s - 1) * A_cap ≤ T_tot := by
                      have h := Nat.sub_add_cancel hs1; nlinarith
                    exact ih (res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2)
                      (updateSlotMemo sm u r.1 r.2 res) q (s - 1) G_end
                      (by simpa [charge, directPort, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hq'.2 ⟨_⟩)
                      (by simpa [charge, signPort, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hs'.2 ⟨_⟩) hT_end ρ' σ' hsupp' e' ht')
                  L 0 G (by omega) hLA (by omega) _ _
                  (supportedW_retain hsupp0 _) hclr0 ε (htw0.both _)
                refine htr.trans (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
                have hwt_r := wt_retain_le (liftHwSet (A := QReg.of (U × E)) (clearWindowSet P roots W_tree u r.1 r.2 L w)) ρ0
                have hT_le : ((36 * (hwGrade W_tree + (G + 3 * A_cap)) : ℕ) : ℝ≥0∞) ≤ ((36 * T_tot : ℕ) : ℝ≥0∞) := by
                  have h := Nat.sub_add_cancel hs1
                  exact_mod_cast (show 36 * (hwGrade W_tree + (G + 3 * A_cap)) ≤ 36 * T_tot by nlinarith)
                have hc_le : ((36 * (hwGrade W_tree + (G + 3 * A_cap)) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤ cK' :=
                  mul_le_mul_left hT_le _
                exact add_le_add (add_le_add le_rfl (mul_le_mul_right hwt_r _))
                  (mul_le_mul (mul_le_mul_right hc_le _) hwt_r zero_le zero_le)
              refine (rpow_inv_two_avg_le_of_le_add hper_w).trans
                (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
              have hwt0 : wt ρ0 = wt ρ :=
                wt_relabel_eq (B := QReg.of (U × E)) (D := QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)) ℓ ρ
              rw [avg_const, hwt0]
              have hs_cast : ((s - 1 : ℕ) : ℝ≥0∞) + 1 = (s : ℝ≥0∞) := by
                rw [← Nat.cast_one (R := ℝ≥0∞), ← Nat.cast_add, Nat.sub_add_cancel hs1]
              refine le_of_eq ?_
              calc ε + ((s - 1 : ℕ) : ℝ≥0∞) * (L : ℝ≥0∞) * cK' * wt ρ + (L : ℝ≥0∞) * cK' * wt ρ
                  = ε + (((s - 1 : ℕ) : ℝ≥0∞) + 1) * (L : ℝ≥0∞) * cK' * wt ρ := by ring
                _ = ε + (s * L : ℝ≥0∞) * cK' * wt ρ := by rw [hs_cast]

end Cuts1And2

/-! ## Section 4: Cut 3 (`cfgFreshK' → cfgFreshH`) and Cut 4 (`cfgFreshH → cfgClean`) -/

section Cuts3And4

/-- Concrete `freshHSet` bad-count bound (thin wrapper over `card_bad_freshHSet_poly`). -/
private theorem card_bad_freshHSet_le (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z) (p1 : QuantumBridge.X) (p2 : QuantumBridge.Z)
    (r : HwReg QuantumBridge.X QuantumBridge.Z M0) {G_cur : ℕ} (hG : dbGrade r.1 ≤ G_cur) :
    letI := Classical.decPred fun z' : QuantumBridge.Z ↦ r ∉ freshHSet π W_tree p1 (p2 + z')
    (Finset.univ.filter fun z' : QuantumBridge.Z ↦ r ∉ freshHSet π W_tree p1 (p2 + z')).card ≤
      2 * (hwGrade W_tree + G_cur) := by
  classical
  have h1 := card_bad_freshHSet_poly π W_tree.1 W_tree.2.1 W_tree.2.2 r.1.1 r.1.2.1 r.1.2.2 p1 p2
    (hwGrade W_tree) G_cur (by unfold hwGrade; omega) (by unfold hwGrade; omega)
    (by unfold dbGrade at hG; omega) (by unfold dbGrade at hG; omega)
  refine le_of_eq_of_le (congrArg Finset.card ?_) h1
  ext z'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, freshHSet, Set.mem_ofPred_eq,
    not_and_or, not_forall, not_not, unionDbs, option_orElse_eq_or, exists_prop, ne_eq, or_assoc]

/-- Sum over `ok' : Option Z` of complement mass of `freshHSet` after `readOptInst (.readK' p1)`
when `p1` is empty in `W_tree.2.2 ∪ D.k'`. -/
private theorem sum_diagMass_freshHSet_compl_le {A : QReg}
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z) (p1 : QuantumBridge.X) (p2 : QuantumBridge.Z)
    {G_cur : ℕ}
    {ρ : SubState (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))}
    (hsupp : SupportedW W_tree G_cur ρ)
    (hempty : ∀ p q, ρ.matrix p q ≠ 0 → W_tree.2.2 p1 = none ∧ p.2.1.2.2 p1 = none ∧
      q.2.1.2.2 p1 = none) :
    (∑ ok' : Option QuantumBridge.Z,
      diagMass (liftHwSet (A := A) (freshHSet π W_tree p1 (p2 + ok'.getD 0)))ᶜ
        ((readOptInst A (.readK' p1 fun m' _ ↦ m')).post ρ ok').matrix) ≤
    ((2 * (hwGrade W_tree + G_cur) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ * wt ρ := by
  classical
  have hempty' : ∀ p q, ρ.matrix p q ≠ 0 → p.2.2.1.2.2 p1 = none ∧ p.2.1.2.2 p1 = none ∧
      q.2.2.1.2.2 p1 = none ∧ q.2.1.2.2 p1 = none := fun p q h ↦ by
    obtain ⟨h1, h2⟩ := hsupp p q h
    obtain ⟨hW, hp, hq⟩ := hempty p q h
    exact ⟨h1.1 ▸ hW, hp, h2.1 ▸ hW, hq⟩
  have hpres (z_out : QuantumBridge.Z) (ok' : Option QuantumBridge.Z)
      (r' r : HwReg QuantumBridge.X QuantumBridge.Z M0)
      (m' : M0) (h : readKrausK' p1 (fun m' _ ↦ m') (ok', m') r' r ≠ 0) :
      r' ∈ (freshHSet π W_tree p1 z_out)ᶜ ↔ r ∈ (freshHSet π W_tree p1 z_out)ᶜ := by
    obtain ⟨hdh, hdk, _, hdk'_ne⟩ := readKrausK'_keeps_dh_dk_ne p1 (fun m' _ ↦ m') (ok', m') h
    refine not_congr ?_
    simp only [freshHSet, Set.mem_ofPred_eq, hdh]
    refine and_congr Iff.rfl (forall_congr' fun x' ↦ forall_congr' fun k_o ↦ forall_congr' fun k'_o ↦ ?_)
    have hun1 : (unionDbs W_tree r'.1).2.1 x' = (unionDbs W_tree r.1).2.1 x' := by
      simp only [unionDbs, hdk]
    rw [hun1]
    refine forall_congr' fun _ ↦ ?_
    by_cases hp1 : (π (x', k_o)).1 = p1
    · simp [hp1]
    · have hun2 : (unionDbs W_tree r'.1).2.2 (π (x', k_o)).1 = (unionDbs W_tree r.1).2.2 (π (x', k_o)).1 := by
        simp only [unionDbs, hdk'_ne _ hp1]
      rw [hun2]
  have hstep (ok' : Option QuantumBridge.Z) :
      diagMass (liftHwSet (A := A) (freshHSet π W_tree p1 (p2 + ok'.getD 0)))ᶜ
        ((readOptInst A (.readK' p1 fun m' _ ↦ m')).post ρ ok').matrix =
      (if ok'.isSome then ((2 : ℝ≥0∞) ^ 512)⁻¹ else 0) *
        diagMass (liftHwSet (A := A) (freshHSet π W_tree p1 (p2 + ok'.getD 0)))ᶜ ρ.matrix := by
    have h1 := diagMass_readOptInst_k'_empty p1 (fun m' _ ↦ m') ok'
      (freshHSet π W_tree p1 (p2 + ok'.getD 0))ᶜ (hpres _ ok') hempty'
    have hcompl : {p : A × HwReg QuantumBridge.X QuantumBridge.Z M0 |
        p.2 ∈ (freshHSet π W_tree p1 (p2 + ok'.getD 0))ᶜ} =
        (liftHwSet (A := A) (freshHSet π W_tree p1 (p2 + ok'.getD 0)))ᶜ := rfl
    rw [← hcompl, h1, card_Z_eq, Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [hstep]
  rw [Fintype.sum_option]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add,
    Option.isSome_some]
  rw [← Finset.mul_sum]
  have hgetD : (∑ z' : QuantumBridge.Z,
      diagMass (liftHwSet (A := A) (freshHSet π W_tree p1 (p2 + (some z').getD 0)))ᶜ ρ.matrix) =
      ∑ z' : QuantumBridge.Z,
        diagMass (liftHwSet (A := A) (freshHSet π W_tree p1 (p2 + z')))ᶜ ρ.matrix := rfl
  rw [hgetD]
  have hswap : (∑ z' : QuantumBridge.Z,
      diagMass (liftHwSet (A := A) (freshHSet π W_tree p1 (p2 + z')))ᶜ ρ.matrix) =
      ∑ p : A × HwReg QuantumBridge.X QuantumBridge.Z M0,
        ((Finset.univ.filter fun z' : QuantumBridge.Z ↦ p.2 ∉ freshHSet π W_tree p1 (p2 + z')).card : ℝ≥0∞) *
        ENNReal.ofReal (ρ.matrix p p).re := by
    have hpt (z' : QuantumBridge.Z) :
        diagMass (liftHwSet (A := A) (freshHSet π W_tree p1 (p2 + z')))ᶜ ρ.matrix =
        ∑ p : A × HwReg QuantumBridge.X QuantumBridge.Z M0,
          if p.2 ∉ freshHSet π W_tree p1 (p2 + z') then ENNReal.ofReal (ρ.matrix p p).re else 0 := by
      unfold diagMass
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.2 ∉ freshHSet π W_tree p1 (p2 + z')
      · rw [Set.indicator_of_mem (show p ∈ (liftHwSet (A := A) (freshHSet π W_tree p1 (p2 + z')))ᶜ from hp),
            ite_eq_left hp]
      · rw [Set.indicator_of_notMem (show p ∉ (liftHwSet (A := A) (freshHSet π W_tree p1 (p2 + z')))ᶜ from hp),
            ite_eq_right hp]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hwt : wt ρ = ∑ p : A × HwReg QuantumBridge.X QuantumBridge.Z M0, ENNReal.ofReal (ρ.matrix p p).re := by
    unfold wt; simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    exact ENNReal.ofReal_sum_of_nonneg fun p _ ↦ (Complex.nonneg_iff.mp ρ.posSemidef.diag_nonneg).1
  rw [hwt, mul_comm _ ((2 : ℝ≥0∞) ^ 512)⁻¹, mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases h0 : ρ.matrix p p = 0
  · rw [h0, Complex.zero_re, ENNReal.ofReal_zero, mul_zero]; exact zero_le
  · refine mul_le_mul_left ?_ _
    have hGp : dbGrade p.2.1 ≤ G_cur := (hsupp p p h0).1.2.2
    have hc := card_bad_freshHSet_le π W_tree p1 p2 p.2 hGp
    have hEq : (@Finset.filter _ (fun z' : QuantumBridge.Z ↦ p.2 ∉ freshHSet π W_tree p1 (p2 + z'))
        (Classical.decPred _) Finset.univ) =
        (Finset.univ.filter fun z' : QuantumBridge.Z ↦ p.2 ∉ freshHSet π W_tree p1 (p2 + z')) := by
      ext z'; simp
    rw [← hEq]
    exact_mod_cast hc

/-- Helper for Cut 3 inside `evalTries` (`cfgFreshK' → cfgFreshH`). -/
private theorem evalTries_freshK'_vs_freshH (b : Fin (H + 1)) {n m : ℕ} (L A_cap : ℕ) (isFresh : Bool)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (u : Fin n) (r : Req) (w : Word) (E : QReg)
    (G_max : ℕ) (A_wt : ℝ≥0∞)
    (K1 K2 : Option (Bytes × List ℕ) →
      SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞)
    (hK : ∀ res G_end ρ' σ' e', SupportedW W_tree G_end ρ' →
      G_end ≤ G_max → Twin ρ' σ' e' →
      K1 res ρ' ^ (2⁻¹ : ℝ) ≤ K2 res σ' ^ (2⁻¹ : ℝ) + (e' + A_wt * wt ρ') ^ (2⁻¹ : ℝ)) :
    ∀ (rem c G_cur : ℕ) (_hrcL : rem + c ≤ L) (_hLA : L ≤ A_cap)
      (_hGT : G_cur + 3 * (A_cap - c) ≤ G_max)
      (ρ σ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))))
      (_hsupp : SupportedW W_tree G_cur ρ) (ε : ℝ≥0∞) (_htw : Twin ρ σ ε),
      evalTries (m := m) b cfgFreshK' A_cap isFresh t₀ π P starts surr W_tree u r w E K1 rem c ρ ^ (2⁻¹ : ℝ) ≤
        evalTries (m := m) b cfgFreshH A_cap isFresh t₀ π P starts surr W_tree u r w E K2 rem c σ ^ (2⁻¹ : ℝ) +
        (ε + A_wt * wt ρ +
          (rem : ℝ≥0∞) * (((2 * (hwGrade W_tree + G_max) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) * wt ρ) ^ (2⁻¹ : ℝ)
  | 0, c, G_cur, _, _, hGT, ρ, σ, hsupp, ε, htw => by
      dsimp only [evalTries, cfgFreshK', cfgFreshH]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
      let d := (mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
        (frameComp E (mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π (P u)
          (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)) r.1.val r.2 (Spec.toNat w.toList) (A_cap - c) c))
      let d0 := leafInst d
      have hpost (τ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))))
          (res : Option (Bytes × List ℕ)) :
          d.post τ ⟨QReg.of (U × E), ⟨rfl, res⟩⟩ = d0.post τ res := (post_leafInst d τ res).symm
      obtain ⟨e, he, ht⟩ := htw.post d0
      have hterm (res : Option (Bytes × List ℕ)) :
          K1 res (d.post ρ ⟨QReg.of (U × E), ⟨rfl, res⟩⟩) ^ (2⁻¹ : ℝ) ≤
          K2 res (d.post σ ⟨QReg.of (U × E), ⟨rfl, res⟩⟩) ^ (2⁻¹ : ℝ) +
            (e res + A_wt * wt (d0.post ρ res)) ^ (2⁻¹ : ℝ) := by
        have hsp := supportedW_mixRandomizerAux (m := m) π (P u) (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u))
          r.1 r.2 w E (A_cap - c) c G_cur hsupp res
        rw [hpost ρ res, hpost σ res]
        exact hK res (G_cur + 3 * (A_cap - c)) _ _ _ (by rwa [← hpost ρ res]) hGT (ht res)
      refine (rpow_inv_two_tsum_le_of_le_add hterm).trans
        (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
      rw [tsum_add, ENNReal.tsum_mul_left]
      exact add_le_add he (mul_le_mul_right (tsum_wt_post_le d0 ρ) _)
  | rem + 1, c, G_cur, hrcL, hLA, hGT, ρ, σ, hsupp, ε, htw => by
      dsimp only [evalTries, cfgFreshK', cfgFreshH, optRetain]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      let roots := fun u' ↦ rootVal b (spongePerm t₀ π) (P u') (starts u') (surr u')
      let x_c := digitsBlock (P u) (roots u) r.1 r.2 (shiftWord w c)
      let cH : ℝ≥0∞ := ((2 * (hwGrade W_tree + G_max) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹
      refine (Twin.paired_sum_credit (readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')) htw
        (fun ok ↦ (A_wt + ((rem + 1 : ℕ) : ℝ≥0∞) * cH) *
          wt ((readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok))
        _ _ fun ok e1 ht1 ↦ ?_).trans (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
      · let p := π (x_c, ok.getD 0)
        let ρ1 := (readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok
        let ρ1' := Window.retain (liftHwSet (A := QReg.of (U × E)) (emptyK'Set π W_tree x_c p.1)) ρ1
        have hsupp1' : SupportedW W_tree (G_cur + 1) ρ1' :=
          supportedW_retain (supportedW_readOptInst _ rfl hsupp ok) _
        have hempty_p1 : ∀ a b, ρ1'.matrix a b ≠ 0 → W_tree.2.2 p.1 = none ∧
            a.2.1.2.2 p.1 = none ∧ b.2.1.2.2 p.1 = none := fun a b h ↦ by
          obtain ⟨ha, hb⟩ := querySupportedOn_retain_mem _ ρ1 a b h
          exact ⟨ha.1, ha.2.1, hb.2.1⟩
        have ht1' := ht1.both (liftHwSet (A := QReg.of (U × E)) (emptyK'Set π W_tree x_c p.1))
        refine (Twin.paired_sum_credit (readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')) ht1'
          (fun ok' ↦
            diagMass (liftHwSet (A := QReg.of (U × E)) (freshHSet π W_tree p.1 (p.2 + ok'.getD 0)))ᶜ
              ((readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')).post ρ1' ok').matrix +
            (A_wt + (rem : ℝ≥0∞) * cH) *
              wt ((readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')).post ρ1' ok'))
          _ _ fun ok' e2 ht2 ↦ ?_).trans (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
        · let z_out := p.2 + ok'.getD 0
          let ρ2 := (readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')).post ρ1' ok'
          have hsupp2 : SupportedW W_tree (G_cur + 1 + 1) ρ2 := supportedW_readOptInst _ rfl hsupp1' ok'
          have ht2' := ht2.retain (liftHwSet (A := QReg.of (U × E)) (freshHSet π W_tree p.1 z_out))
          refine (Twin.paired_sum_credit (readOptInst (QReg.of (U × E)) (.readH z_out fun m' _ ↦ m')) ht2'
            (fun oh ↦ (A_wt + (rem : ℝ≥0∞) * cH) *
              wt ((readOptInst (QReg.of (U × E)) (.readH z_out fun m' _ ↦ m')).post ρ2 oh))
            _ _ fun oh e3 ht3 ↦ ?_).trans (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
          · let ρ3 := (readOptInst (QReg.of (U × E)) (.readH z_out fun m' _ ↦ m')).post ρ2 oh
            have hsupp3 : SupportedW W_tree (G_cur + 1 + 1 + 1) ρ3 := supportedW_readOptInst _ rfl hsupp2 oh
            by_cases hsum : (digitsOfWord (wordOf160 (truncate160 (p.1 + oh.getD 0)))).sum = T
            · rw [ite_eq_left hsum, ite_eq_left hsum]
              refine (hK _ (G_cur + 1 + 1 + 1) ρ3 _ e3 hsupp3 (by omega) ht3).trans
                (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
              rw [add_mul]; exact add_le_add le_rfl le_self_add
            · rw [ite_eq_right hsum, ite_eq_right hsum]
              have hih := evalTries_freshK'_vs_freshH (m := m) b L A_cap isFresh t₀ π P starts surr W_tree u r w E
                G_max A_wt K1 K2 hK rem (c + 1) (G_cur + 1 + 1 + 1) (by omega) hLA (by omega)
                ρ3 _ hsupp3 e3 ht3
              refine hih.trans (add_le_add le_rfl (ENNReal.rpow_le_rpow (le_of_eq ?_) (by norm_num)))
              ring
          · rw [← Finset.mul_sum, add_assoc]
            refine add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_right ?_ _))
            exact (tsum_fintype _).symm.trans_le (tsum_wt_post_le (readOptInst (QReg.of (U × E)) (.readH z_out fun m' _ ↦ m')) ρ2)
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          have hdm := sum_diagMass_freshHSet_compl_le π W_tree p.1 p.2 hsupp1' hempty_p1
          have hG_le : ((2 * (hwGrade W_tree + (G_cur + 1)) : ℕ) : ℝ≥0∞) ≤
              ((2 * (hwGrade W_tree + G_max) : ℕ) : ℝ≥0∞) := by
            exact_mod_cast (show 2 * (hwGrade W_tree + (G_cur + 1)) ≤ 2 * (hwGrade W_tree + G_max) by omega)
          have hdm' : (∑ ok' : Option QuantumBridge.Z,
              diagMass (liftHwSet (A := QReg.of (U × E)) (freshHSet π W_tree p.1 (p.2 + ok'.getD 0)))ᶜ
                ((readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')).post ρ1' ok').matrix) ≤
              cH * wt ρ1' :=
            hdm.trans (mul_le_mul_left (mul_le_mul_left hG_le _) _)
          have hwt_k' : (∑ ok' : Option QuantumBridge.Z,
              wt ((readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')).post ρ1' ok')) ≤ wt ρ1' :=
            (tsum_fintype _).symm.trans_le (tsum_wt_post_le (readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')) ρ1')
          have hwt_r1 : wt ρ1' ≤ wt ρ1 := wt_retain_le _ ρ1
          calc e1 + ((∑ ok' : Option QuantumBridge.Z,
                  diagMass (liftHwSet (A := QReg.of (U × E)) (freshHSet π W_tree p.1 (p.2 + ok'.getD 0)))ᶜ
                    ((readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')).post ρ1' ok').matrix) +
                (A_wt + (rem : ℝ≥0∞) * cH) *
                  ∑ ok' : Option QuantumBridge.Z,
                    wt ((readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')).post ρ1' ok'))
              ≤ e1 + (cH * wt ρ1' + (A_wt + (rem : ℝ≥0∞) * cH) * wt ρ1') :=
                  add_le_add le_rfl (add_le_add hdm' (mul_le_mul_right hwt_k' _))
            _ = e1 + (A_wt + ((rem + 1 : ℕ) : ℝ≥0∞) * cH) * wt ρ1' := by
                  rw [Nat.cast_add, Nat.cast_one]; ring
            _ ≤ e1 + (A_wt + ((rem + 1 : ℕ) : ℝ≥0∞) * cH) * wt ρ1 :=
                  add_le_add le_rfl (mul_le_mul_right hwt_r1 _)
      · rw [← Finset.mul_sum]
        have hwt_k : (∑ ok : Option QuantumBridge.Z,
            wt ((readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok)) ≤ wt ρ :=
          (tsum_fintype _).symm.trans_le (tsum_wt_post_le (readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')) ρ)
        calc ε + (A_wt + ((rem + 1 : ℕ) : ℝ≥0∞) * cH) *
              ∑ ok : Option QuantumBridge.Z,
                wt ((readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok)
            ≤ ε + (A_wt + ((rem + 1 : ℕ) : ℝ≥0∞) * cH) * wt ρ :=
                add_le_add le_rfl (mul_le_mul_right hwt_k _)
          _ = ε + A_wt * wt ρ + ((rem + 1 : ℕ) : ℝ≥0∞) * cH * wt ρ := by ring

/-- **Cut 3 (`cfgFreshK' → cfgFreshH`)**: projecting every try onto `freshHSet` adds at most
`s * L * (2 * T_tot / 2^512) * wt ρ` to the squared Twin error. -/
theorem evalRun_cut3_freshH (b : Fin (H + 1)) {n m : ℕ} {α : Type} (L A_cap : ℕ) (hLA : L ≤ A_cap)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (F : Option α → SlotMemo n →
      SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞)
    (hF : ∀ a sm, TwinCompat (F a sm)) (T_tot : ℕ) :
    ∀ {B : QReg}
      (x : QuantumComp LocalSig.instruments.{0} (spec (Rpm m) n) (QuantumComp₂.Leaf U (Option α)) B)
      (sm : SlotMemo n) (q s G : ℕ)
      (_ : IFreeM.IsChargeBound x (charge directPort) q)
      (_ : IFreeM.IsChargeBound x (charge signPort) s)
      (_ : hwGrade W_tree + G + 6 * m * q + 3 * s * A_cap ≤ T_tot)
      (ρ σ : SubState (QReg.of (B × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))))
      (_ : SupportedW W_tree G ρ) (ε : ℝ≥0∞) (_ : Twin ρ σ ε),
      evalRun (m := m) b cfgFreshK' L A_cap t₀ π P starts surr W_tree F x sm ρ ^ (2⁻¹ : ℝ) ≤
        evalRun (m := m) b cfgFreshH L A_cap t₀ π P starts surr W_tree F x sm σ ^ (2⁻¹ : ℝ) +
        (ε + (s * L : ℝ≥0∞) * (((2 * T_tot : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) * wt ρ) ^ (2⁻¹ : ℝ)
  | B, x, sm, q, s, G, hq, hs, hT, ρ, σ, hsupp, ε, htw => by
      let cH : ℝ≥0∞ := ((2 * T_tot : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹
      induction x using QuantumComp.inductionOn generalizing sm q s G ε with
      | pure A v =>
          rcases v with ⟨hEq, a⟩; subst hEq
          exact (hF a sm ρ σ ε htw).trans
            (add_le_add le_rfl (ENNReal.rpow_le_rpow le_self_add (by norm_num)))
      | primBind A o next ih =>
          rcases o with ⟨Ω, nextO, ins⟩
          have hq' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hq
          have hs' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hs
          let dF : DSubInstrument (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) Ω
              (fun ω ↦ (QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))).carrier) :=
            ins.frame (QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))
          change (∑' ω : Ω, evalRun (m := m) b cfgFreshK' L A_cap t₀ π P starts surr W_tree F (next ω) sm (dF.post ρ ω)) ^ (2⁻¹ : ℝ) ≤ _
          refine (Twin.paired_credit dF htw
            (fun ω ↦ (s * L : ℝ≥0∞) * cH *
              wt (A := QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) (dF.post ρ ω))
            _ _ fun ω e ht ↦
              ih ω sm q s G
                (by simpa [charge, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hq'.2 ⟨ω⟩)
                (by simpa [charge, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hs'.2 ⟨ω⟩) hT
                _ _ (supportedW_frame ins hsupp ω) e ht).trans
            (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
          rw [ENNReal.tsum_mul_left]
          exact add_le_add le_rfl (mul_le_mul_right
            (tsum_wt_post_le (A := QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
              (Y := fun ω ↦ QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) dF ρ) _)
      | queryBind A i E ℓ next ih =>
          cases i with
          | direct d =>
              have hq' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hq
              have hs' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hs
              have hq1 : 1 ≤ q := by simpa [charge, directPort] using hq'.1
              let d_run : DSubInstrument (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
                  (Σ u, QuantumComp₂.Leaf (QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E)) Unit u)
                  (fun p ↦ p.1 × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)) :=
                (mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
                  (layerBlock Unit Unit (m := m) π d E ℓ)
              let dl := leafInst d_run
              have htw' : Twin (dl.post ρ ()) (dl.post σ ()) ε := Twin.post_unique dl htw ()
              dsimp only [dl] at htw'
              rw [post_leafInst, post_leafInst] at htw'
              have hsupp' := supportedW_layerBlock π d E ℓ hsupp
              have hT' : hwGrade W_tree + (G + 6 * m) + 6 * m * (q - 1) + 3 * s * A_cap ≤ T_tot := by
                have h := Nat.sub_add_cancel hq1; nlinarith
              refine (ih () sm (q - 1) s (G + 6 * m)
                (by simpa [charge, directPort, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hq'.2 ⟨()⟩)
                (by simpa [charge, signPort, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hs'.2 ⟨()⟩) hT' _ _ hsupp' ε htw').trans
                (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
              exact add_le_add le_rfl (mul_le_mul_right (wt_layerBlock_le π d E ℓ ρ) _)
          | sign u r =>
              have hq' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hq
              have hs' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hs
              have hs1 : 1 ≤ s := by simpa [charge, signPort] using hs'.1
              let roots := fun u' ↦ rootVal b (spongePerm t₀ π) (P u') (starts u') (surr u')
              let dRel : DSubInstrument (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) PUnit
                  (fun _ ↦ (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))).carrier) :=
                (SubInstrument.relabel (B := QReg.of (U × E)) ℓ).frame (QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))
              let ρ0 := dRel.post ρ ()
              let σ0 := dRel.post σ ()
              have htw0 : Twin ρ0 σ0 ε := Twin.post_unique dRel htw ()
              have hsupp0 : SupportedW W_tree G ρ0 := supportedW_relabel (B := QReg.of (U × E)) ℓ hsupp
              rw [evalRun_queryBind_sign, evalRun_queryBind_sign]
              simp only [cfgFreshK', cfgFreshH, optRetain, ↓reduceIte]
              have hper_w (w : Word) :
                  evalTries (m := m) b cfgFreshK' A_cap (decide (sm (u, r.1) = .fresh)) t₀ π P starts surr W_tree u r w E
                    (fun res ρ_end ↦ evalRun (m := m) b cfgFreshK' L A_cap t₀ π P starts surr W_tree F
                      (next (res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2))
                      (updateSlotMemo sm u r.1 r.2 res) ρ_end) L 0
                    (Window.retain (liftHwSet (A := QReg.of (U × E)) (clearWindowSet P roots W_tree u r.1 r.2 L w)) ρ0) ^ (2⁻¹ : ℝ) ≤
                  evalTries (m := m) b cfgFreshH A_cap (decide (sm (u, r.1) = .fresh)) t₀ π P starts surr W_tree u r w E
                    (fun res ρ_end ↦ evalRun (m := m) b cfgFreshH L A_cap t₀ π P starts surr W_tree F
                      (next (res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2))
                      (updateSlotMemo sm u r.1 r.2 res) ρ_end) L 0
                    (Window.retain (liftHwSet (A := QReg.of (U × E)) (clearWindowSet P roots W_tree u r.1 r.2 L w)) σ0) ^ (2⁻¹ : ℝ) +
                  (ε + (((s - 1 : ℕ) : ℝ≥0∞) * (L : ℝ≥0∞) * cH) * wt ρ0 +
                    (L : ℝ≥0∞) * cH * wt ρ0) ^ (2⁻¹ : ℝ) := by
                let S_w := liftHwSet (A := QReg.of (U × E)) (clearWindowSet P roots W_tree u r.1 r.2 L w)
                have htr := evalTries_freshK'_vs_freshH (m := m) b L A_cap (decide (sm (u, r.1) = .fresh)) t₀ π
                  P starts surr W_tree u r w E (G + 3 * A_cap) (((s - 1 : ℕ) : ℝ≥0∞) * (L : ℝ≥0∞) * cH) _ _
                  (fun res G_end ρ' σ' e' hsupp' hG_end ht' ↦ by
                    have hT_end : hwGrade W_tree + G_end + 6 * m * q + 3 * (s - 1) * A_cap ≤ T_tot := by
                      have h := Nat.sub_add_cancel hs1; nlinarith
                    exact ih (res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2)
                      (updateSlotMemo sm u r.1 r.2 res) q (s - 1) G_end
                      (by simpa [charge, directPort, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hq'.2 ⟨_⟩)
                      (by simpa [charge, signPort, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hs'.2 ⟨_⟩) hT_end ρ' σ' hsupp' e' ht')
                  L 0 G (by omega) hLA (by omega) (Window.retain S_w ρ0) (Window.retain S_w σ0)
                  (supportedW_retain hsupp0 S_w) ε (htw0.both S_w)
                refine htr.trans (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
                have hwt_r := wt_retain_le (liftHwSet (A := QReg.of (U × E)) (clearWindowSet P roots W_tree u r.1 r.2 L w)) ρ0
                have hT_le : ((2 * (hwGrade W_tree + (G + 3 * A_cap)) : ℕ) : ℝ≥0∞) ≤ ((2 * T_tot : ℕ) : ℝ≥0∞) := by
                  have h := Nat.sub_add_cancel hs1
                  exact_mod_cast (show 2 * (hwGrade W_tree + (G + 3 * A_cap)) ≤ 2 * T_tot by nlinarith)
                have hc_le : ((2 * (hwGrade W_tree + (G + 3 * A_cap)) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤ cH :=
                  mul_le_mul_left hT_le _
                exact add_le_add (add_le_add le_rfl (mul_le_mul_right hwt_r _))
                  (mul_le_mul (mul_le_mul_right hc_le _) hwt_r zero_le zero_le)
              refine (rpow_inv_two_avg_le_of_le_add hper_w).trans
                (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
              have hwt0 : wt ρ0 = wt ρ :=
                wt_relabel_eq (B := QReg.of (U × E)) (D := QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)) ℓ ρ
              rw [avg_const, hwt0]
              have hs_cast : ((s - 1 : ℕ) : ℝ≥0∞) + 1 = (s : ℝ≥0∞) := by
                rw [← Nat.cast_one (R := ℝ≥0∞), ← Nat.cast_add, Nat.sub_add_cancel hs1]
              refine le_of_eq ?_
              calc ε + ((s - 1 : ℕ) : ℝ≥0∞) * (L : ℝ≥0∞) * cH * wt ρ + (L : ℝ≥0∞) * cH * wt ρ
                  = ε + (((s - 1 : ℕ) : ℝ≥0∞) + 1) * (L : ℝ≥0∞) * cH * wt ρ := by ring
                _ = ε + (s * L : ℝ≥0∞) * cH * wt ρ := by rw [hs_cast]

/-- Pre-sign collision mass after `readOptInst (.readH z_out)` on a state satisfying Cut 2 + Cut 3. -/
private theorem sum_diagMass_preSignGoodSet_compl_le {n : ℕ} {A : QReg}
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P roots : Fin n → Word) (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (u : Fin n) (e : Idx) (x_c p1 : QuantumBridge.X) (z_out : QuantumBridge.Z)
    {ρ : SubState (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))}
    (hsuppW : QuerySupportedOn (fun p : A × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2.2.1) {W_tree} ρ.matrix)
    (hcut2 : QuerySupportedOn (fun p : A × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2)
      {r | ∀ x' k_o, x' ≠ x_c → (unionDbs W_tree r.1).2.1 x' = some k_o → (π (x', k_o)).1 ≠ p1} ρ.matrix)
    (hcut3 : QuerySupportedOn (fun p : A × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2)
      (freshHSet π W_tree p1 z_out) ρ.matrix) :
    (∑ oh : Option QuantumBridge.X,
      let h := wordOf160 (truncate160 (p1 + oh.getD 0))
      if (digitsOfWord h).sum = T then
        diagMass (liftHwSet (A := A) (preSignGoodSet π P roots W_tree u e x_c h))ᶜ
          ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ oh).matrix
      else 0) ≤
    ((2 : ℝ≥0∞) ^ 160)⁻¹ *
      ((countK (fun x' ↦ isDigitsUE P roots u e x' ∧ x' ≠ x_c) W_tree.2.1 : ℝ≥0∞) * wt ρ +
       countPot (fun x' ↦ isDigitsUE P roots u e x' ∧ x' ≠ x_c) ρ.matrix) := by
  classical
  let Pinv : Set (HwReg QuantumBridge.X QuantumBridge.Z M0) :=
    {r | (∀ x' k_o, x' ≠ x_c → (unionDbs W_tree r.1).2.1 x' = some k_o → (π (x', k_o)).1 ≠ p1) ∧
         (∀ x' k_o k'_o, (unionDbs W_tree r.1).2.1 x' = some k_o →
           (unionDbs W_tree r.1).2.2 (π (x', k_o)).1 = some k'_o →
           (π (x', k_o)).1 ≠ p1 → (π (x', k_o)).2 + k'_o ≠ z_out)}
  have hPinv : QuerySupportedOn (fun p : A × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2) Pinv ρ.matrix :=
    fun p q h ↦
      let ⟨h2p, h2q⟩ := hcut2 p q h
      let ⟨h3p, h3q⟩ := hcut3 p q h
      ⟨⟨h2p, h3p.2⟩, ⟨h2q, h3q.2⟩⟩
  have hempty : ∀ p q, ρ.matrix p q ≠ 0 → p.2.2.1.1 z_out = none ∧ p.2.1.1 z_out = none ∧
      q.2.2.1.1 z_out = none ∧ q.2.1.1 z_out = none := fun p q h ↦ by
    obtain ⟨hW1, hW2⟩ := hsuppW p q h
    obtain ⟨h3p, h3q⟩ := hcut3 p q h
    simp only [Set.mem_singleton_iff] at hW1 hW2
    exact ⟨hW1 ▸ h3p.1.1, h3p.1.2, hW2 ▸ h3q.1.1, h3q.1.2⟩
  have hP_pres (oh : Option QuantumBridge.X) (r' r : HwReg QuantumBridge.X QuantumBridge.Z M0)
      (m' : M0) (h : readKrausH z_out (fun m' _ ↦ m') (oh, m') r' r ≠ 0) :
      r' ∈ Pinv ↔ r ∈ Pinv := by
    have hdk := (readKrausH_keeps_dk_dk' z_out (fun m' _ ↦ m') (oh, m') h).1
    have h21 : r'.1.2.1 = r.1.2.1 := congrArg Prod.fst hdk
    have h22 : r'.1.2.2 = r.1.2.2 := congrArg Prod.snd hdk
    simp only [Pinv, Set.mem_ofPred_eq, unionDbs, h21, h22]
  have hS_pres (h_w : Word) (oh : Option QuantumBridge.X) (r' r : HwReg QuantumBridge.X QuantumBridge.Z M0)
      (m' : M0) (hrP : r ∈ Pinv) (h : readKrausH z_out (fun m' _ ↦ m') (oh, m') r' r ≠ 0) :
      r' ∈ (preSignGoodSet π P roots W_tree u e x_c h_w)ᶜ ↔
      r ∈ (preSignGoodSet π P roots W_tree u e x_c h_w)ᶜ := by
    have hdk := (readKrausH_keeps_dk_dk' z_out (fun m' _ ↦ m') (oh, m') h).1
    have h21 : r'.1.2.1 = r.1.2.1 := congrArg Prod.fst hdk
    have h22 : r'.1.2.2 = r.1.2.2 := congrArg Prod.snd hdk
    refine not_congr ?_
    simp only [preSignGoodSet, Set.mem_ofPred_eq]
    refine forall_congr' fun x' ↦ forall_congr' fun hx' ↦ forall_congr' fun _ ↦ ?_
    have hhash : hashOf1Block π (unionDbs W_tree r'.1) x' = hashOf1Block π (unionDbs W_tree r.1) x' := by
      unfold hashOf1Block
      have hu21 : (unionDbs W_tree r'.1).2.1 x' = (unionDbs W_tree r.1).2.1 x' := by
        simp only [unionDbs, h21]
      rw [hu21]
      cases hk : (unionDbs W_tree r.1).2.1 x' with
      | none => rfl
      | some k_o =>
          dsimp only
          have hu22 : (unionDbs W_tree r'.1).2.2 (π (x', k_o)).1 =
              (unionDbs W_tree r.1).2.2 (π (x', k_o)).1 := by simp only [unionDbs, h22]
          rw [hu22]
          cases hk' : (unionDbs W_tree r.1).2.2 (π (x', k_o)).1 with
          | none => rfl
          | some k'_o =>
              dsimp only
              have hp1_ne : (π (x', k_o)).1 ≠ p1 := hrP.1 x' k_o hx' hk
              have hz_ne : (π (x', k_o)).2 + k'_o ≠ z_out := hrP.2 x' k_o k'_o hk hk' hp1_ne
              have hdh : r'.1.1 ((π (x', k_o)).2 + k'_o) = r.1.1 ((π (x', k_o)).2 + k'_o) :=
                readKrausH_keeps_dh_ne z_out (fun m' _ ↦ m') (oh, m') h hz_ne
              simp only [unionDbs, hdh]
    rw [hhash]
  have hdrop : (∑ oh : Option QuantumBridge.X,
        let h := wordOf160 (truncate160 (p1 + oh.getD 0))
        if (digitsOfWord h).sum = T then
          diagMass (liftHwSet (A := A) (preSignGoodSet π P roots W_tree u e x_c h))ᶜ
            ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ oh).matrix
        else 0) ≤
      ∑ oh : Option QuantumBridge.X,
        diagMass (liftHwSet (A := A) (preSignGoodSet π P roots W_tree u e x_c (wordOf160 (truncate160 (p1 + oh.getD 0)))))ᶜ
          ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ oh).matrix :=
    Finset.sum_le_sum fun oh _ ↦ by dsimp only; split_ifs <;> [exact le_rfl; exact zero_le]
  refine hdrop.trans ?_
  have hstep (oh : Option QuantumBridge.X) :
      diagMass (liftHwSet (A := A) (preSignGoodSet π P roots W_tree u e x_c (wordOf160 (truncate160 (p1 + oh.getD 0)))))ᶜ
        ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ oh).matrix =
      (if oh.isSome then ((2 : ℝ≥0∞) ^ 1088)⁻¹ else 0) *
        diagMass (liftHwSet (A := A) (preSignGoodSet π P roots W_tree u e x_c (wordOf160 (truncate160 (p1 + oh.getD 0)))))ᶜ ρ.matrix := by
    have h1 := diagMass_readOptInst_h_empty_on_supp z_out (fun m' _ ↦ m') oh Pinv
      (preSignGoodSet π P roots W_tree u e x_c (wordOf160 (truncate160 (p1 + oh.getD 0))))ᶜ
      hP_pres (hS_pres _ oh) hPinv hempty
    have hcompl : {p : A × HwReg QuantumBridge.X QuantumBridge.Z M0 |
        p.2 ∈ (preSignGoodSet π P roots W_tree u e x_c (wordOf160 (truncate160 (p1 + oh.getD 0))))ᶜ} =
        (liftHwSet (A := A) (preSignGoodSet π P roots W_tree u e x_c (wordOf160 (truncate160 (p1 + oh.getD 0)))))ᶜ := rfl
    rw [← hcompl, h1, card_X_eq, Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [hstep]
  rw [Fintype.sum_option]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add,
    Option.isSome_some]
  rw [← Finset.mul_sum]
  have hfiber : (∑ y : QuantumBridge.X,
      diagMass (liftHwSet (A := A) (preSignGoodSet π P roots W_tree u e x_c (wordOf160 (truncate160 (p1 + (some y).getD 0)))))ᶜ ρ.matrix) =
      ((2 : ℝ≥0∞) ^ 928) *
        ∑ h : Word, diagMass (liftHwSet (A := A) (preSignGoodSet π P roots W_tree u e x_c h))ᶜ ρ.matrix := by
    have hpt (y : QuantumBridge.X) :
        diagMass (liftHwSet (A := A) (preSignGoodSet π P roots W_tree u e x_c (wordOf160 (truncate160 (p1 + (some y).getD 0)))))ᶜ ρ.matrix =
        ∑ h : Word, if wordOf160 (truncate160 (p1 + y)) = h then
          diagMass (liftHwSet (A := A) (preSignGoodSet π P roots W_tree u e x_c h))ᶜ ρ.matrix
        else 0 := by
      rw [Finset.sum_eq_single (wordOf160 (truncate160 (p1 + y))) (fun h _ hne ↦ by simp [Ne.symm hne]) (by simp)]
      simp
    simp_rw [hpt]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_preimage_h160 p1 h,
        Nat.cast_pow, Nat.cast_ofNat]
  rw [hfiber, ← mul_assoc]
  have hpow_cancel : ((2 : ℝ≥0∞) ^ 1088)⁻¹ * ((2 : ℝ≥0∞) ^ 928) = ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
    have hpow : (2 : ℝ≥0∞) ^ 1088 = (2 : ℝ≥0∞) ^ 160 * (2 : ℝ≥0∞) ^ 928 := by rw [← pow_add]
    have h928_0 : ((2 : ℝ≥0∞) ^ 928) ≠ 0 := by positivity
    have h928_t : ((2 : ℝ≥0∞) ^ 928) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    rw [hpow, ENNReal.mul_inv (Or.inr h928_t) (Or.inr h928_0), mul_assoc,
        ENNReal.inv_mul_cancel h928_0 h928_t, mul_one]
  rw [hpow_cancel]
  refine mul_le_mul_right ?_ _
  have hswap : (∑ h : Word,
      diagMass (liftHwSet (A := A) (preSignGoodSet π P roots W_tree u e x_c h))ᶜ ρ.matrix) =
      ∑ p : A × HwReg QuantumBridge.X QuantumBridge.Z M0,
        ((Finset.univ.filter fun h : Word ↦ p.2 ∉ preSignGoodSet π P roots W_tree u e x_c h).card : ℝ≥0∞) *
        ENNReal.ofReal (ρ.matrix p p).re := by
    have hpt (h : Word) :
        diagMass (liftHwSet (A := A) (preSignGoodSet π P roots W_tree u e x_c h))ᶜ ρ.matrix =
        ∑ p : A × HwReg QuantumBridge.X QuantumBridge.Z M0,
          if p.2 ∉ preSignGoodSet π P roots W_tree u e x_c h then ENNReal.ofReal (ρ.matrix p p).re else 0 := by
      unfold diagMass
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.2 ∉ preSignGoodSet π P roots W_tree u e x_c h
      · rw [Set.indicator_of_mem (show p ∈ (liftHwSet (A := A) (preSignGoodSet π P roots W_tree u e x_c h))ᶜ from hp),
            ite_eq_left hp]
      · rw [Set.indicator_of_notMem (show p ∉ (liftHwSet (A := A) (preSignGoodSet π P roots W_tree u e x_c h))ᶜ from hp),
            ite_eq_right hp]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  let sel' : QuantumBridge.X → Prop := fun x' ↦ isDigitsUE P roots u e x' ∧ x' ≠ x_c
  have hwt : wt ρ = ∑ p : A × HwReg QuantumBridge.X QuantumBridge.Z M0, ENNReal.ofReal (ρ.matrix p p).re := by
    unfold wt; simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    exact ENNReal.ofReal_sum_of_nonneg fun p _ ↦ (Complex.nonneg_iff.mp ρ.posSemidef.diag_nonneg).1
  have hcp : countPot sel' ρ.matrix =
      ∑ p : A × HwReg QuantumBridge.X QuantumBridge.Z M0,
        (countK sel' p.2.1.2.1 : ℝ≥0∞) * ENNReal.ofReal (ρ.matrix p p).re := by
    unfold countPot
    rw [trace_countDiag_eq_sum,
        ENNReal.ofReal_sum_of_nonneg fun p _ ↦
          mul_nonneg (Nat.cast_nonneg _) (Complex.nonneg_iff.mp ρ.posSemidef.diag_nonneg).1]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hwt, hcp, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [← add_mul]
  refine mul_le_mul_left ?_ _
  have hcard := card_bad_preSign_poly sel' (hashOf1Block π (unionDbs W_tree p.2.1))
    W_tree.2.1 p.2.1.2.1 (fun x' h hh ↦ by
      unfold hashOf1Block at hh
      cases h1 : (unionDbs W_tree p.2.1).2.1 x' with
      | none => simp [h1] at hh
      | some v =>
          cases hw : W_tree.2.1 x' with
          | some wv => exact Or.inl (by simp)
          | none =>
              simp only [unionDbs, option_orElse_eq_or, hw, Option.none_or] at h1
              exact Or.inr (by simp [h1]))
  have hEq : (Finset.univ.filter fun h : Word ↦ p.2 ∉ preSignGoodSet π P roots W_tree u e x_c h) =
      @Finset.filter _ (fun h : Word ↦ ∃ x', sel' x' ∧ hashOf1Block π (unionDbs W_tree p.2.1) x' = some h)
        (Classical.decPred _) Finset.univ := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, preSignGoodSet, Set.mem_ofPred_eq,
      not_forall, not_not, sel']
    exact ⟨fun ⟨x', h1, h2, h3⟩ ↦ ⟨x', ⟨h2, h1⟩, h3⟩, fun ⟨x', ⟨h2, h1⟩, h3⟩ ↦ ⟨x', h1, h2, h3⟩⟩
  rw [hEq]
  exact_mod_cast hcard

/-- Helper for Cut 4: sum of `wt` over non-codeword `oh` after empty `readH z_out` is `qFail * wt`. -/
private theorem sum_wt_nonCodeword_readH_empty {A : QReg}
    (p1 : QuantumBridge.X) (z_out : QuantumBridge.Z)
    {ρ : SubState (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))}
    (hempty : ∀ p q, ρ.matrix p q ≠ 0 → p.2.2.1.1 z_out = none ∧ p.2.1.1 z_out = none ∧
      q.2.2.1.1 z_out = none ∧ q.2.1.1 z_out = none) :
    (∑ oh : Option QuantumBridge.X,
      if (digitsOfWord (wordOf160 (truncate160 (p1 + oh.getD 0)))).sum = T then 0
      else wt ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ oh)) =
    qFail * wt ρ := by
  classical
  have hterm (oh : Option QuantumBridge.X) :
      (if (digitsOfWord (wordOf160 (truncate160 (p1 + oh.getD 0)))).sum = T then 0
       else wt ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ oh)) =
      (if (digitsOfWord (wordOf160 (truncate160 (p1 + oh.getD 0)))).sum = T then 0
       else (if oh.isSome then ((2 : ℝ≥0∞) ^ 1088)⁻¹ else 0) * wt ρ) := by
    by_cases hs : (digitsOfWord (wordOf160 (truncate160 (p1 + oh.getD 0)))).sum = T
    · rw [ite_eq_left hs, ite_eq_left hs]
    · rw [ite_eq_right hs, ite_eq_right hs, wt_readOptInst_h_empty z_out _ oh hempty, card_X_eq, Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [hterm]
  rw [Fintype.sum_option]
  have hnone : (if (digitsOfWord (wordOf160 (truncate160 (p1 + (none : Option QuantumBridge.X).getD 0)))).sum = T
      then 0 else (if (none : Option QuantumBridge.X).isSome then ((2 : ℝ≥0∞) ^ 1088)⁻¹ else 0) * wt ρ) = 0 := by
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, zero_mul, ite_self]
  rw [hnone, zero_add]
  have hsum : (∑ y : QuantumBridge.X,
      if (digitsOfWord (wordOf160 (truncate160 (p1 + (some y).getD 0)))).sum = T then 0
      else (if (some y).isSome then ((2 : ℝ≥0∞) ^ 1088)⁻¹ else 0) * wt ρ) =
      (((Finset.univ.filter fun y : QuantumBridge.X ↦
          (digitsOfWord (wordOf160 (truncate160 (p1 + y)))).sum ≠ T).card : ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ 1088)⁻¹) * wt ρ := by
    have hrw : (∑ y : QuantumBridge.X,
        if (digitsOfWord (wordOf160 (truncate160 (p1 + (some y).getD 0)))).sum = T then 0
        else (if (some y).isSome then ((2 : ℝ≥0∞) ^ 1088)⁻¹ else 0) * wt ρ) =
        ∑ y : QuantumBridge.X,
          if (digitsOfWord (wordOf160 (truncate160 (p1 + y)))).sum ≠ T then
            ((2 : ℝ≥0∞) ^ 1088)⁻¹ * wt ρ else 0 :=
      Finset.sum_congr rfl fun y _ ↦ by
        simp only [Option.getD_some, Option.isSome_some, ↓reduceIte]
        by_cases h : (digitsOfWord (wordOf160 (truncate160 (p1 + y)))).sum = T
        · simp [h]
        · simp [h]
    rw [hrw, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  rw [hsum, card_nonCodeword_X p1, qFail_mul_card_X]

/-- Helper for Cut 4: sum of `countPot sel` over non-codeword `oh` after empty `readH z_out`
is `qFail * countPot sel`. -/
private theorem sum_countPot_nonCodeword_readH_empty {A : QReg} (sel : QuantumBridge.X → Prop)
    (p1 : QuantumBridge.X) (z_out : QuantumBridge.Z)
    {ρ : SubState (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))}
    (hempty : ∀ p q, ρ.matrix p q ≠ 0 → p.2.2.1.1 z_out = none ∧ p.2.1.1 z_out = none ∧
      q.2.2.1.1 z_out = none ∧ q.2.1.1 z_out = none) :
    (∑ oh : Option QuantumBridge.X,
      if (digitsOfWord (wordOf160 (truncate160 (p1 + oh.getD 0)))).sum = T then 0
      else countPot sel ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ oh).matrix) =
    qFail * countPot sel ρ.matrix := by
  classical
  have hterm (oh : Option QuantumBridge.X) :
      (if (digitsOfWord (wordOf160 (truncate160 (p1 + oh.getD 0)))).sum = T then 0
       else countPot sel ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ oh).matrix) =
      (if (digitsOfWord (wordOf160 (truncate160 (p1 + oh.getD 0)))).sum = T then 0
       else (if oh.isSome then ((2 : ℝ≥0∞) ^ 1088)⁻¹ else 0) * countPot sel ρ.matrix) := by
    by_cases hs : (digitsOfWord (wordOf160 (truncate160 (p1 + oh.getD 0)))).sum = T
    · rw [ite_eq_left hs, ite_eq_left hs]
    · rw [ite_eq_right hs, ite_eq_right hs, countPot_readOptInst_h_empty sel z_out _ oh hempty, card_X_eq, Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [hterm]
  rw [Fintype.sum_option]
  have hnone : (if (digitsOfWord (wordOf160 (truncate160 (p1 + (none : Option QuantumBridge.X).getD 0)))).sum = T
      then 0 else (if (none : Option QuantumBridge.X).isSome then ((2 : ℝ≥0∞) ^ 1088)⁻¹ else 0) * countPot sel ρ.matrix) = 0 := by
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, zero_mul, ite_self]
  rw [hnone, zero_add]
  have hsum : (∑ y : QuantumBridge.X,
      if (digitsOfWord (wordOf160 (truncate160 (p1 + (some y).getD 0)))).sum = T then 0
      else (if (some y).isSome then ((2 : ℝ≥0∞) ^ 1088)⁻¹ else 0) * countPot sel ρ.matrix) =
      (((Finset.univ.filter fun y : QuantumBridge.X ↦
          (digitsOfWord (wordOf160 (truncate160 (p1 + y)))).sum ≠ T).card : ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ 1088)⁻¹) * countPot sel ρ.matrix := by
    have hrw : (∑ y : QuantumBridge.X,
        if (digitsOfWord (wordOf160 (truncate160 (p1 + (some y).getD 0)))).sum = T then 0
        else (if (some y).isSome then ((2 : ℝ≥0∞) ^ 1088)⁻¹ else 0) * countPot sel ρ.matrix) =
        ∑ y : QuantumBridge.X,
          if (digitsOfWord (wordOf160 (truncate160 (p1 + y)))).sum ≠ T then
            ((2 : ℝ≥0∞) ^ 1088)⁻¹ * countPot sel ρ.matrix else 0 :=
      Finset.sum_congr rfl fun y _ ↦ by
        simp only [Option.getD_some, Option.isSome_some, ↓reduceIte]
        by_cases h : (digitsOfWord (wordOf160 (truncate160 (p1 + y)))).sum = T
        · simp [h]
        · simp [h]
    rw [hrw, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  rw [hsum, card_nonCodeword_X p1, qFail_mul_card_X]

private theorem sum_cut4_split_poly {ι : Type} [Fintype ι] (isFresh : Bool)
    (P : ι → Prop) [DecidablePred P] (a b c d : ι → ℝ≥0∞) :
    (∑ i : ι, if P i then (if isFresh then c i else 0) + a i else a i + b i + (if isFresh then d i else 0)) =
      (∑ i : ι, a i) + (∑ i : ι, if P i then 0 else b i) +
      (if isFresh then (∑ i : ι, if P i then c i else 0) + (∑ i : ι, if P i then 0 else d i) else 0) := by
  cases isFresh <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by by_cases h : P i <;> simp [h]
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by by_cases h : P i <;> simp [h, add_comm]

private theorem sum_ite_mul_left_poly {ι : Type} [Fintype ι]
    (P : ι → Prop) [DecidablePred P] (c : ℝ≥0∞) (f : ι → ℝ≥0∞) :
    (∑ i : ι, if P i then 0 else c * f i) = c * ∑ i : ι, if P i then 0 else f i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : P i <;> simp [h]

private theorem sum_ite_lin3_poly {ι : Type} [Fintype ι]
    (P : ι → Prop) [DecidablePred P] (c k r : ℝ≥0∞) (f g : ι → ℝ≥0∞) :
    (∑ i : ι, if P i then 0 else c * (k * f i + g i + r * f i)) =
    c * (k * (∑ i : ι, if P i then 0 else f i) + (∑ i : ι, if P i then 0 else g i) +
      r * (∑ i : ι, if P i then 0 else f i)) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : P i <;> simp [h]

private theorem ennreal_alg_sumH_pull (s inv k w cp r q : ℝ≥0∞) :
    s * inv * (k * (q * w) + q * cp + r * (q * w)) =
    q * s * inv * (k * w + cp + r * w) := by ring

/-- Helper summing the Cut-4 credit over `oh : Option X` after `readOptInst (.readH z_out)`. -/
private theorem evalTries_freshH_vs_clean_sumH {n : ℕ} {A : QReg} (isFresh : Bool)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P roots : Fin n → Word) (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (u : Fin n) (e : Idx) (x_c p1 : QuantumBridge.X) (z_out : QuantumBridge.Z)
    (sel_rem : QuantumBridge.X → Prop) (A_wt B_cp : ℝ≥0∞) (rem : ℕ)
    (ρ2 : SubState (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))))
    (hsuppW2' : QuerySupportedOn (fun q : A × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ q.2.2.1) {W_tree}
      (Window.retain (liftHwSet (A := A) (freshHSet π W_tree p1 z_out)) ρ2).matrix)
    (hcut2_2' : QuerySupportedOn (fun q : A × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ q.2)
      {r | ∀ x' k_o, x' ≠ x_c → (unionDbs W_tree r.1).2.1 x' = some k_o → (π (x', k_o)).1 ≠ p1}
      (Window.retain (liftHwSet (A := A) (freshHSet π W_tree p1 z_out)) ρ2).matrix)
    (hcut3_2' : QuerySupportedOn (fun q : A × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ q.2)
      (freshHSet π W_tree p1 z_out)
      (Window.retain (liftHwSet (A := A) (freshHSet π W_tree p1 z_out)) ρ2).matrix) :
    let sel_cur := isDigitsUE P roots u e
    let S_rem : ℝ≥0∞ := ∑ i ∈ Finset.range rem, qFail ^ i
    let ρ2' := Window.retain (liftHwSet (A := A) (freshHSet π W_tree p1 z_out)) ρ2
    (∑ oh : Option QuantumBridge.X,
      let ρ3 := (readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ2' oh
      let h_w := wordOf160 (truncate160 (p1 + oh.getD 0))
      if (digitsOfWord h_w).sum = T then
        (if isFresh then diagMass (liftHwSet (A := A) (preSignGoodSet π P roots W_tree u e x_c h_w))ᶜ ρ3.matrix else 0) +
        (A_wt * wt ρ3 + B_cp * countPot sel_rem ρ3.matrix)
      else
        A_wt * wt ρ3 + B_cp * countPot sel_rem ρ3.matrix + qFail ^ rem * wt ρ3 +
        (if isFresh then
          S_rem * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
            ((countK sel_cur W_tree.2.1 : ℝ≥0∞) * wt ρ3 + countPot sel_cur ρ3.matrix + (rem : ℝ≥0∞) * wt ρ3)
        else 0)) ≤
    A_wt * wt ρ2 + B_cp * countPot sel_rem ρ2.matrix + qFail ^ (rem + 1) * wt ρ2 +
    if isFresh then
      ((2 : ℝ≥0∞) ^ 160)⁻¹ * ((countK (fun x' ↦ sel_cur x' ∧ x' ≠ x_c) W_tree.2.1 : ℝ≥0∞) * wt ρ2 +
        countPot (fun x' ↦ sel_cur x' ∧ x' ≠ x_c) ρ2.matrix) +
      (qFail * S_rem) * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
        ((countK sel_cur W_tree.2.1 : ℝ≥0∞) * wt ρ2 + countPot sel_cur ρ2.matrix + (rem : ℝ≥0∞) * wt ρ2)
    else 0 := by
  intro sel_cur S_rem ρ2'
  have hempty_z : ∀ a b, ρ2'.matrix a b ≠ 0 → a.2.2.1.1 z_out = none ∧ a.2.1.1 z_out = none ∧
      b.2.2.1.1 z_out = none ∧ b.2.1.1 z_out = none := fun a b h ↦ by
    obtain ⟨hW1, hW2⟩ := hsuppW2' a b h
    obtain ⟨h3a, h3b⟩ := hcut3_2' a b h
    simp only [Set.mem_singleton_iff] at hW1 hW2
    exact ⟨hW1 ▸ h3a.1.1, h3a.1.2, hW2 ▸ h3b.1.1, h3b.1.2⟩
  let C_h (oh : Option QuantumBridge.X) : ℝ≥0∞ :=
    let ρ3 := (readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ2' oh
    let h_w := wordOf160 (truncate160 (p1 + oh.getD 0))
    if (digitsOfWord h_w).sum = T then
      (if isFresh then diagMass (liftHwSet (A := A) (preSignGoodSet π P roots W_tree u e x_c h_w))ᶜ ρ3.matrix else 0) +
      (A_wt * wt ρ3 + B_cp * countPot sel_rem ρ3.matrix)
    else
      A_wt * wt ρ3 + B_cp * countPot sel_rem ρ3.matrix + qFail ^ rem * wt ρ3 +
      (if isFresh then
        S_rem * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
          ((countK sel_cur W_tree.2.1 : ℝ≥0∞) * wt ρ3 + countPot sel_cur ρ3.matrix + (rem : ℝ≥0∞) * wt ρ3)
      else 0)
  have hsplit_Ch : (∑ oh : Option QuantumBridge.X, C_h oh) =
      (∑ oh : Option QuantumBridge.X,
        (A_wt * wt ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ2' oh) +
         B_cp * countPot sel_rem ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ2' oh).matrix)) +
      (∑ oh : Option QuantumBridge.X,
        if (digitsOfWord (wordOf160 (truncate160 (p1 + oh.getD 0)))).sum = T then 0
        else qFail ^ rem * wt ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ2' oh)) +
      (if isFresh then
        (∑ oh : Option QuantumBridge.X,
          if (digitsOfWord (wordOf160 (truncate160 (p1 + oh.getD 0)))).sum = T then
            diagMass (liftHwSet (A := A) (preSignGoodSet π P roots W_tree u e x_c (wordOf160 (truncate160 (p1 + oh.getD 0)))))ᶜ
              ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ2' oh).matrix
          else 0) +
        (∑ oh : Option QuantumBridge.X,
          if (digitsOfWord (wordOf160 (truncate160 (p1 + oh.getD 0)))).sum = T then 0
          else S_rem * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
            ((countK sel_cur W_tree.2.1 : ℝ≥0∞) * wt ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ2' oh) +
             countPot sel_cur ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ2' oh).matrix +
             (rem : ℝ≥0∞) * wt ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ2' oh)))
      else 0) :=
    sum_cut4_split_poly isFresh (fun oh ↦ (digitsOfWord (wordOf160 (truncate160 (p1 + oh.getD 0)))).sum = T)
      (fun oh ↦ A_wt * wt ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ2' oh) +
        B_cp * countPot sel_rem ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ2' oh).matrix)
      (fun oh ↦ qFail ^ rem * wt ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ2' oh))
      (fun oh ↦ diagMass (liftHwSet (A := A) (preSignGoodSet π P roots W_tree u e x_c (wordOf160 (truncate160 (p1 + oh.getD 0)))))ᶜ
        ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ2' oh).matrix)
      (fun oh ↦ S_rem * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
        ((countK sel_cur W_tree.2.1 : ℝ≥0∞) * wt ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ2' oh) +
         countPot sel_cur ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ2' oh).matrix +
         (rem : ℝ≥0∞) * wt ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ2' oh)))
  change (∑ oh : Option QuantumBridge.X, C_h oh) ≤ _
  rw [hsplit_Ch]
  have h1_le : (∑ oh : Option QuantumBridge.X,
      (A_wt * wt ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ2' oh) +
       B_cp * countPot sel_rem ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ2' oh).matrix)) ≤
      A_wt * wt ρ2' + B_cp * countPot sel_rem ρ2'.matrix := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_countPot_readOptInst_h_eq]
    exact add_le_add (mul_le_mul_right ((tsum_fintype _).symm.trans_le (tsum_wt_post_le _ ρ2')) _) le_rfl
  have h2_eq : (∑ oh : Option QuantumBridge.X,
      if (digitsOfWord (wordOf160 (truncate160 (p1 + oh.getD 0)))).sum = T then 0
      else qFail ^ rem * wt ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ2' oh)) =
      qFail ^ (rem + 1) * wt ρ2' := by
    rw [sum_ite_mul_left_poly, sum_wt_nonCodeword_readH_empty p1 z_out hempty_z, ← mul_assoc, ← pow_succ]
  have h3_le : (if isFresh then
        (∑ oh : Option QuantumBridge.X,
          if (digitsOfWord (wordOf160 (truncate160 (p1 + oh.getD 0)))).sum = T then
            diagMass (liftHwSet (A := A) (preSignGoodSet π P roots W_tree u e x_c (wordOf160 (truncate160 (p1 + oh.getD 0)))))ᶜ
              ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ2' oh).matrix
          else 0) +
        (∑ oh : Option QuantumBridge.X,
          if (digitsOfWord (wordOf160 (truncate160 (p1 + oh.getD 0)))).sum = T then 0
          else S_rem * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
            ((countK sel_cur W_tree.2.1 : ℝ≥0∞) * wt ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ2' oh) +
             countPot sel_cur ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ2' oh).matrix +
             (rem : ℝ≥0∞) * wt ((readOptInst A (.readH z_out fun m' _ ↦ m')).post ρ2' oh)))
      else 0) ≤
      if isFresh then
        ((2 : ℝ≥0∞) ^ 160)⁻¹ * ((countK (fun x' ↦ sel_cur x' ∧ x' ≠ x_c) W_tree.2.1 : ℝ≥0∞) * wt ρ2' +
          countPot (fun x' ↦ sel_cur x' ∧ x' ≠ x_c) ρ2'.matrix) +
        (qFail * S_rem) * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
          ((countK sel_cur W_tree.2.1 : ℝ≥0∞) * wt ρ2' + countPot sel_cur ρ2'.matrix + (rem : ℝ≥0∞) * wt ρ2')
      else 0 := by
    cases isFresh
    · simp
    · simp only [↓reduceIte]
      refine add_le_add (sum_diagMass_preSignGoodSet_compl_le π P roots W_tree u e x_c p1 z_out hsuppW2' hcut2_2' hcut3_2') ?_
      rw [sum_ite_lin3_poly, sum_wt_nonCodeword_readH_empty p1 z_out hempty_z,
          sum_countPot_nonCodeword_readH_empty sel_cur p1 z_out hempty_z]
      exact le_of_eq (ennreal_alg_sumH_pull _ _ _ _ _ _ _)
  have hwt2' : wt ρ2' ≤ wt ρ2 := wt_retain_le _ ρ2
  have hcp_rem2' : countPot sel_rem ρ2'.matrix ≤ countPot sel_rem ρ2.matrix := countPot_retain_le _ _ ρ2
  have hcp_cur2' : countPot sel_cur ρ2'.matrix ≤ countPot sel_cur ρ2.matrix := countPot_retain_le _ _ ρ2
  have hcp_curNe2' : countPot (fun x' ↦ sel_cur x' ∧ x' ≠ x_c) ρ2'.matrix ≤
      countPot (fun x' ↦ sel_cur x' ∧ x' ≠ x_c) ρ2.matrix := countPot_retain_le _ _ ρ2
  calc _ ≤ A_wt * wt ρ2' + B_cp * countPot sel_rem ρ2'.matrix + qFail ^ (rem + 1) * wt ρ2' +
          (if isFresh then
            ((2 : ℝ≥0∞) ^ 160)⁻¹ * ((countK (fun x' ↦ sel_cur x' ∧ x' ≠ x_c) W_tree.2.1 : ℝ≥0∞) * wt ρ2' +
              countPot (fun x' ↦ sel_cur x' ∧ x' ≠ x_c) ρ2'.matrix) +
            (qFail * S_rem) * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
              ((countK sel_cur W_tree.2.1 : ℝ≥0∞) * wt ρ2' + countPot sel_cur ρ2'.matrix + (rem : ℝ≥0∞) * wt ρ2')
          else 0) :=
          add_le_add (add_le_add h1_le (le_of_eq h2_eq)) h3_le
    _ ≤ _ := by
          refine add_le_add (add_le_add (add_le_add (mul_le_mul_right hwt2' _) (mul_le_mul_right hcp_rem2' _))
            (mul_le_mul_right hwt2' _)) ?_
          cases isFresh <;> simp only [Bool.false_eq_true, ↓reduceIte, le_rfl]
          gcongr

/-- Helper for Cut 4 inside `evalTries` (`cfgFreshH → cfgClean`). -/
private theorem evalTries_freshH_vs_clean (b : Fin (H + 1)) {n m : ℕ} (A_cap : ℕ) (isFresh : Bool)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (u : Fin n) (r : Req) (w : Word) (E : QReg)
    (sel_rem : QuantumBridge.X → Prop)
    (hdisj_rem : ∀ R : Word, ¬sel_rem (digitsBlock (P u) (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)) r.1 r.2 R))
    (A_wt B_cp : ℝ≥0∞)
    (K1 K2 : Option (Bytes × List ℕ) →
      SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞)
    (hK1_le : ∀ res σ, K1 res σ ≤ wt σ)
    (hK : ∀ res ρ' σ' e',
      QuerySupportedOn (fun p : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2.2.1) {W_tree} ρ'.matrix →
      Twin ρ' σ' e' →
      K1 res ρ' ^ (2⁻¹ : ℝ) ≤ K2 res σ' ^ (2⁻¹ : ℝ) +
        (e' + (A_wt * wt ρ' + B_cp * countPot sel_rem ρ'.matrix)) ^ (2⁻¹ : ℝ)) :
    let roots := fun u' ↦ rootVal b (spongePerm t₀ π) (P u') (starts u') (surr u')
    let sel_cur := isDigitsUE P roots u r.1
    ∀ (rem c : ℕ)
      (ρ σ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))))
      (_hsuppW : QuerySupportedOn (fun p : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2.2.1) {W_tree} ρ.matrix)
      (ε : ℝ≥0∞) (_htw : Twin ρ σ ε),
      evalTries (m := m) b cfgFreshH A_cap isFresh t₀ π P starts surr W_tree u r w E K1 rem c ρ ^ (2⁻¹ : ℝ) ≤
        evalTries (m := m) b cfgClean A_cap isFresh t₀ π P starts surr W_tree u r w E K2 rem c σ ^ (2⁻¹ : ℝ) +
        (ε + (A_wt * wt ρ + B_cp * countPot sel_rem ρ.matrix + qFail ^ rem * wt ρ +
          if isFresh then
            (∑ i ∈ Finset.range rem, qFail ^ i) * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
              ((countK sel_cur W_tree.2.1 : ℝ≥0∞) * wt ρ + countPot sel_cur ρ.matrix + (rem : ℝ≥0∞) * wt ρ)
          else 0)) ^ (2⁻¹ : ℝ)
  | 0, c, ρ, σ, _, ε, _ => by
      dsimp only [evalTries, cfgFreshH, cfgClean]
      simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, one_mul, Finset.range_zero,
        Finset.sum_empty, zero_mul, ite_self, add_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
        zero_add]
      have hle := evalTries_le_wt (m := m) b cfgFreshH A_cap isFresh t₀ π P starts surr W_tree u r w E K1 hK1_le 0 c ρ
      dsimp only [evalTries, cfgFreshH] at hle
      simp only [Bool.false_eq_true, ↓reduceIte] at hle
      refine ENNReal.rpow_le_rpow (hle.trans ?_) (by norm_num)
      calc wt ρ ≤ A_wt * wt ρ + B_cp * countPot sel_rem ρ.matrix + wt ρ := le_add_self
        _ ≤ ε + (A_wt * wt ρ + B_cp * countPot sel_rem ρ.matrix + wt ρ) := le_add_self
  | rem + 1, c, ρ, σ, hsuppW, ε, htw => by
      let roots := fun u' ↦ rootVal b (spongePerm t₀ π) (P u') (starts u') (surr u')
      let sel_cur := isDigitsUE P roots u r.1
      let x_c := digitsBlock (P u) (roots u) r.1 r.2 (shiftWord w c)
      let S_rem : ℝ≥0∞ := ∑ i ∈ Finset.range rem, qFail ^ i
      let S_succ : ℝ≥0∞ := ∑ i ∈ Finset.range (rem + 1), qFail ^ i
      have hS_succ : S_succ = 1 + qFail * S_rem := by
        dsimp only [S_succ, S_rem]
        rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ pow_succ' qFail i
      dsimp only [evalTries, cfgFreshH, cfgClean, optRetain]
      simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      let C_k (ok : Option QuantumBridge.Z) : ℝ≥0∞ :=
        let ρ1 := (readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok
        A_wt * wt ρ1 + B_cp * countPot sel_rem ρ1.matrix + qFail ^ (rem + 1) * wt ρ1 +
        if isFresh then
          ((2 : ℝ≥0∞) ^ 160)⁻¹ * ((countK (fun x' ↦ sel_cur x' ∧ x' ≠ x_c) W_tree.2.1 : ℝ≥0∞) * wt ρ1 +
            countPot (fun x' ↦ sel_cur x' ∧ x' ≠ x_c) ρ1.matrix) +
          (qFail * S_rem) * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
            ((countK sel_cur W_tree.2.1 : ℝ≥0∞) * wt ρ1 + countPot sel_cur ρ1.matrix + (rem : ℝ≥0∞) * wt ρ1)
        else 0
      refine (Twin.paired_sum_credit (readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')) htw
        C_k _ _ fun ok e1 ht1 ↦ ?_).trans (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
      · let p := π (x_c, ok.getD 0)
        let ρ1 := (readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok
        let ρ1' := Window.retain (liftHwSet (A := QReg.of (U × E)) (emptyK'Set π W_tree x_c p.1)) ρ1
        have hsuppW1' : QuerySupportedOn (fun q : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ q.2.2.1)
            {W_tree} ρ1'.matrix := by
          have h1 : QuerySupportedOn (fun q : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ q.2)
              {r | r.2.1 = W_tree} ρ1.matrix :=
            querySupportedOn_readOptInst (A := QReg.of (U × E))
              (P := {r : HwReg QuantumBridge.X QuantumBridge.Z M0 | r.2.1 = W_tree})
              (Q := {r : HwReg QuantumBridge.X QuantumBridge.Z M0 | r.2.1 = W_tree})
              (.readK x_c fun m' _ ↦ m')
              (fun o' m' s' s h hs ↦ by
                have hw := (readKrausK_keeps_dh_dk'_ne x_c _ (o', m') (by simpa [hwReadMat, hwReadPair] using h)).2.2.1
                exact hw.trans hs)
              (fun a b hab ↦ hsuppW a b hab) ok
          exact querySupportedOn_retain (A := QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
            (fun a b hab ↦ h1 a b hab)
        have hcut2_1' : QuerySupportedOn (fun q : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ q.2)
            {r | ∀ x' k_o, x' ≠ x_c → (unionDbs W_tree r.1).2.1 x' = some k_o → (π (x', k_o)).1 ≠ p.1} ρ1'.matrix :=
          fun a b h ↦
            let ⟨ha, hb⟩ := querySupportedOn_retain_mem _ ρ1 a b h
            ⟨ha.2.2, hb.2.2⟩
        have ht1' := ht1.both (liftHwSet (A := QReg.of (U × E)) (emptyK'Set π W_tree x_c p.1))
        let C_k' (ok' : Option QuantumBridge.Z) : ℝ≥0∞ :=
          let ρ2 := (readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')).post ρ1' ok'
          A_wt * wt ρ2 + B_cp * countPot sel_rem ρ2.matrix + qFail ^ (rem + 1) * wt ρ2 +
          if isFresh then
            ((2 : ℝ≥0∞) ^ 160)⁻¹ * ((countK (fun x' ↦ sel_cur x' ∧ x' ≠ x_c) W_tree.2.1 : ℝ≥0∞) * wt ρ2 +
              countPot (fun x' ↦ sel_cur x' ∧ x' ≠ x_c) ρ2.matrix) +
            (qFail * S_rem) * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
              ((countK sel_cur W_tree.2.1 : ℝ≥0∞) * wt ρ2 + countPot sel_cur ρ2.matrix + (rem : ℝ≥0∞) * wt ρ2)
          else 0
        refine (Twin.paired_sum_credit (readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')) ht1'
          C_k' _ _ fun ok' e2 ht2 ↦ ?_).trans (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
        · let z_out := p.2 + ok'.getD 0
          let ρ2 := (readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')).post ρ1' ok'
          let ρ2' := Window.retain (liftHwSet (A := QReg.of (U × E)) (freshHSet π W_tree p.1 z_out)) ρ2
          have hsuppW2' : QuerySupportedOn (fun q : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ q.2.2.1)
              {W_tree} ρ2'.matrix := by
            have h1 : QuerySupportedOn (fun q : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ q.2)
                {r | r.2.1 = W_tree} ρ2.matrix :=
              querySupportedOn_readOptInst (A := QReg.of (U × E))
                (P := {r : HwReg QuantumBridge.X QuantumBridge.Z M0 | r.2.1 = W_tree})
                (Q := {r : HwReg QuantumBridge.X QuantumBridge.Z M0 | r.2.1 = W_tree})
                (.readK' p.1 fun m' _ ↦ m')
                (fun o' m' s' s h hs ↦ by
                  have hw := (readKrausK'_keeps_dh_dk_ne p.1 _ (o', m') (by simpa [hwReadMat, hwReadPair] using h)).2.2.1
                  exact hw.trans hs)
                (fun a b hab ↦ hsuppW1' a b hab) ok'
            exact querySupportedOn_retain (A := QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
              (fun a b hab ↦ h1 a b hab)
          have hcut2_2' : QuerySupportedOn (fun q : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ q.2)
              {r | ∀ x' k_o, x' ≠ x_c → (unionDbs W_tree r.1).2.1 x' = some k_o → (π (x', k_o)).1 ≠ p.1} ρ2'.matrix :=
            querySupportedOn_retain (A := QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
              (querySupportedOn_readOptInst (A := QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')
                (fun o' m' s' s h hs x' k_o hx' hk ↦ by
                  have hdk := (readKrausK'_keeps_dh_dk_ne p.1 _ (o', m') (by simpa [hwReadMat, hwReadPair] using h)).2.1
                  have hk' : (unionDbs W_tree s.1).2.1 x' = some k_o := by simpa [unionDbs, hdk] using hk
                  exact hs x' k_o hx' hk') hcut2_1' ok')
          have hcut3_2' : QuerySupportedOn (fun q : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ q.2)
              (freshHSet π W_tree p.1 z_out) ρ2'.matrix :=
            fun a b h ↦ querySupportedOn_retain_mem _ ρ2 a b h
          have ht2' := ht2.both (liftHwSet (A := QReg.of (U × E)) (freshHSet π W_tree p.1 z_out))
          let C_h (oh : Option QuantumBridge.X) : ℝ≥0∞ :=
            let ρ3 := (readOptInst (QReg.of (U × E)) (.readH z_out fun m' _ ↦ m')).post ρ2' oh
            let h_w := wordOf160 (truncate160 (p.1 + oh.getD 0))
            if (digitsOfWord h_w).sum = T then
              (if isFresh then diagMass (liftHwSet (A := QReg.of (U × E)) (preSignGoodSet π P roots W_tree u r.1 x_c h_w))ᶜ ρ3.matrix else 0) +
              (A_wt * wt ρ3 + B_cp * countPot sel_rem ρ3.matrix)
            else
              A_wt * wt ρ3 + B_cp * countPot sel_rem ρ3.matrix + qFail ^ rem * wt ρ3 +
              (if isFresh then
                S_rem * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
                  ((countK sel_cur W_tree.2.1 : ℝ≥0∞) * wt ρ3 + countPot sel_cur ρ3.matrix + (rem : ℝ≥0∞) * wt ρ3)
              else 0)
          refine (Twin.paired_sum_credit (readOptInst (QReg.of (U × E)) (.readH z_out fun m' _ ↦ m')) ht2'
            C_h _ _ fun oh e3 ht3 ↦ ?_).trans (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
          · let ρ3 := (readOptInst (QReg.of (U × E)) (.readH z_out fun m' _ ↦ m')).post ρ2' oh
            let h_w := wordOf160 (truncate160 (p.1 + oh.getD 0))
            have hsuppW3 : QuerySupportedOn (fun q : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ q.2.2.1)
                {W_tree} ρ3.matrix :=
              fun a b hab ↦
                querySupportedOn_readOptInst (A := QReg.of (U × E))
                  (P := {r : HwReg QuantumBridge.X QuantumBridge.Z M0 | r.2.1 = W_tree})
                  (Q := {r : HwReg QuantumBridge.X QuantumBridge.Z M0 | r.2.1 = W_tree})
                  (.readH z_out fun m' _ ↦ m')
                  (fun o' m' s' s h hs ↦ by
                    have hw := (readKrausH_keeps_dk_dk' z_out _ (o', m') (by simpa [hwReadMat, hwReadPair] using h)).2
                    exact hw.trans hs)
                  (fun a' b' hab' ↦ hsuppW2' a' b' hab') oh a b hab
            by_cases hsum : (digitsOfWord h_w).sum = T
            · dsimp only [C_h]; rw [ite_eq_left hsum, ite_eq_left hsum, ite_eq_left hsum]
              cases isFresh with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
                  exact hK _ ρ3 _ e3 hsuppW3 ht3
              | true =>
                  simp only [↓reduceIte]
                  have ht3' := ht3.retain (liftHwSet (A := QReg.of (U × E)) (preSignGoodSet π P roots W_tree u r.1 x_c h_w))
                  refine (hK _ ρ3 _ _ hsuppW3 ht3').trans (add_le_add le_rfl (ENNReal.rpow_le_rpow (le_of_eq ?_) (by norm_num)))
                  ring
            · dsimp only [C_h]; rw [ite_eq_right hsum, ite_eq_right hsum, ite_eq_right hsum]
              exact evalTries_freshH_vs_clean b A_cap isFresh t₀ π P starts surr W_tree u r w E
                sel_rem hdisj_rem A_wt B_cp K1 K2 hK1_le hK rem (c + 1) ρ3 _ hsuppW3 e3 ht3
          · exact add_le_add le_rfl (evalTries_freshH_vs_clean_sumH isFresh π P roots W_tree u r.1
              x_c p.1 z_out sel_rem A_wt B_cp rem ρ2 hsuppW2' hcut2_2' hcut3_2')
        · -- Sum `C_k' ok'` over `ok' : Option Z`!
          have hwt_k' : (∑ ok' : Option QuantumBridge.Z,
              wt ((readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')).post ρ1' ok')) ≤ wt ρ1 :=
            ((tsum_fintype _).symm.trans_le (tsum_wt_post_le _ ρ1')).trans (wt_retain_le _ ρ1)
          have hcp_k' (sel : QuantumBridge.X → Prop) : (∑ ok' : Option QuantumBridge.Z,
              countPot sel ((readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')).post ρ1' ok').matrix) ≤
              countPot sel ρ1.matrix :=
            (sum_countPot_readOptInst_k'_eq (QReg.of (U × E)) sel p.1 _ ρ1').le.trans (countPot_retain_le _ _ ρ1)
          refine add_le_add le_rfl ?_
          dsimp only [C_k', C_k]
          cases isFresh <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
            exact add_le_add (add_le_add (mul_le_mul_right hwt_k' _) (mul_le_mul_right (hcp_k' sel_rem) _))
              (mul_le_mul_right hwt_k' _)
          · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
            refine add_le_add (add_le_add (add_le_add (mul_le_mul_right hwt_k' _) (mul_le_mul_right (hcp_k' sel_rem) _))
              (mul_le_mul_right hwt_k' _)) (add_le_add ?_ ?_)
            · refine mul_le_mul_right ?_ _
              exact add_le_add (mul_le_mul_right hwt_k' _) (hcp_k' _)
            · refine mul_le_mul_right ?_ _
              exact add_le_add (add_le_add (mul_le_mul_right hwt_k' _) (hcp_k' sel_cur)) (mul_le_mul_right hwt_k' _)
      · -- Sum `C_k ok` over `ok : Option Z` and combine via `1 + qFail * S_rem = S_succ`!
        have hwt_k : (∑ ok : Option QuantumBridge.Z,
            wt ((readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok)) ≤ wt ρ := by
          have h := tsum_wt_post_le (readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')) ρ
          rwa [tsum_fintype] at h
        have hcp_rem_k : (∑ ok : Option QuantumBridge.Z,
            countPot sel_rem ((readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok).matrix) =
            countPot sel_rem ρ.matrix :=
          sum_countPot_readOptInst_k_eq (QReg.of (U × E)) sel_rem x_c (hdisj_rem (shiftWord w c)) _ ρ
        have hcp_curNe_k : (∑ ok : Option QuantumBridge.Z,
            countPot (fun x' ↦ sel_cur x' ∧ x' ≠ x_c) ((readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok).matrix) ≤
            countPot sel_cur ρ.matrix := by
          rw [sum_countPot_readOptInst_k_eq (QReg.of (U × E)) (fun x' ↦ sel_cur x' ∧ x' ≠ x_c) x_c (fun h ↦ h.2 rfl) _ ρ]
          exact countPot_mono (fun _ h ↦ h.1) ρ.posSemidef
        have hcp_cur_k : (∑ ok : Option QuantumBridge.Z,
            countPot sel_cur ((readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok).matrix) ≤
            countPot sel_cur ρ.matrix + wt ρ :=
          sum_countPot_readOptInst_k_le (QReg.of (U × E)) sel_cur x_c _ ρ
        have hK_mono : countK (fun x' ↦ sel_cur x' ∧ x' ≠ x_c) W_tree.2.1 ≤ countK sel_cur W_tree.2.1 :=
          countK_mono_poly _ _ (fun _ h ↦ h.1) W_tree.2.1
        refine add_le_add le_rfl ?_
        dsimp only [C_k]
        cases isFresh <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcp_rem_k]
          exact add_le_add (add_le_add (mul_le_mul_right hwt_k _) le_rfl) (mul_le_mul_right hwt_k _)
        · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcp_rem_k]
          refine add_le_add (add_le_add (add_le_add (mul_le_mul_right hwt_k _) le_rfl)
            (mul_le_mul_right hwt_k _)) ?_
          have hpart1 : ((2 : ℝ≥0∞) ^ 160)⁻¹ *
              ((countK (fun x' ↦ sel_cur x' ∧ x' ≠ x_c) W_tree.2.1 : ℝ≥0∞) *
                (∑ ok : Option QuantumBridge.Z, wt ((readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok)) +
               ∑ ok : Option QuantumBridge.Z,
                 countPot (fun x' ↦ sel_cur x' ∧ x' ≠ x_c) ((readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok).matrix) ≤
              1 * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
                ((countK sel_cur W_tree.2.1 : ℝ≥0∞) * wt ρ + countPot sel_cur ρ.matrix + ((rem + 1 : ℕ) : ℝ≥0∞) * wt ρ) := by
            rw [one_mul]
            refine mul_le_mul_right ?_ _
            exact (add_le_add (mul_le_mul (Nat.cast_le.mpr hK_mono) hwt_k zero_le zero_le) hcp_curNe_k).trans le_self_add
          have hpart2 : (qFail * S_rem) * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
              ((countK sel_cur W_tree.2.1 : ℝ≥0∞) *
                (∑ ok : Option QuantumBridge.Z, wt ((readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok)) +
               (∑ ok : Option QuantumBridge.Z,
                 countPot sel_cur ((readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok).matrix) +
               (rem : ℝ≥0∞) *
                (∑ ok : Option QuantumBridge.Z, wt ((readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok))) ≤
              (qFail * S_rem) * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
                ((countK sel_cur W_tree.2.1 : ℝ≥0∞) * wt ρ + countPot sel_cur ρ.matrix + ((rem + 1 : ℕ) : ℝ≥0∞) * wt ρ) := by
            refine mul_le_mul_right ?_ _
            calc _ ≤ (countK sel_cur W_tree.2.1 : ℝ≥0∞) * wt ρ + (countPot sel_cur ρ.matrix + wt ρ) + (rem : ℝ≥0∞) * wt ρ :=
                    add_le_add (add_le_add (mul_le_mul_right hwt_k _) hcp_cur_k) (mul_le_mul_right hwt_k _)
              _ = (countK sel_cur W_tree.2.1 : ℝ≥0∞) * wt ρ + countPot sel_cur ρ.matrix + ((rem + 1 : ℕ) : ℝ≥0∞) * wt ρ := by
                    rw [Nat.cast_add, Nat.cast_one]; ring
          calc _ ≤ 1 * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
                  ((countK sel_cur W_tree.2.1 : ℝ≥0∞) * wt ρ + countPot sel_cur ρ.matrix + ((rem + 1 : ℕ) : ℝ≥0∞) * wt ρ) +
                (qFail * S_rem) * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
                  ((countK sel_cur W_tree.2.1 : ℝ≥0∞) * wt ρ + countPot sel_cur ρ.matrix + ((rem + 1 : ℕ) : ℝ≥0∞) * wt ρ) :=
                  add_le_add hpart1 hpart2
            _ = (1 + qFail * S_rem) * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
                  ((countK sel_cur W_tree.2.1 : ℝ≥0∞) * wt ρ + countPot sel_cur ρ.matrix + ((rem + 1 : ℕ) : ℝ≥0∞) * wt ρ) := by ring
            _ = S_succ * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
                  ((countK sel_cur W_tree.2.1 : ℝ≥0∞) * wt ρ + countPot sel_cur ρ.matrix + ((rem + 1 : ℕ) : ℝ≥0∞) * wt ρ) := by
                  rw [hS_succ]

private theorem ennreal_alg_cut4_fresh (kr kc mq L s1 qf cw w pr pc : ℝ≥0∞) :
    ((kr + mq) * cw + s1 * qf) * w + cw * pr + qf * w + cw * (kc * w + pc + L * w) =
    ((kc + kr) * w + (pc + pr) + (mq + L) * w) * cw + (s1 + 1) * qf * w := by ring

private theorem ennreal_alg_cut4_nonfresh (kr mq s1 qf cw w pr : ℝ≥0∞) :
    ((kr + mq) * cw + s1 * qf) * w + cw * pr + qf * w =
    (kr * w + pr + mq * w) * cw + (s1 + 1) * qf * w := by ring

/-- **Cut 4 (`cfgFreshH → cfgClean`)**: projecting fresh slots onto `preSignGoodSet` and dropping
the `rem = 0` tail adds at most
`((countK (unsignedUE sm) W_tree.2.1 * wt + countPot (unsignedUE sm) + (6 m q + s L) * wt) / codeWords + s * qFail^L * wt)`
to the squared Twin error. -/
theorem evalRun_cut4_clean (b : Fin (H + 1)) {n m : ℕ} {α : Type} (L A_cap : ℕ)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (hP : GoodP P) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (F : Option α → SlotMemo n →
      SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞)
    (hF : ∀ a sm, TwinCompat (F a sm)) (hF_le : ∀ a sm σ, F a sm σ ≤ wt σ) :
    ∀ {B : QReg}
      (x : QuantumComp LocalSig.instruments.{0} (spec (Rpm m) n) (QuantumComp₂.Leaf U (Option α)) B)
      (sm : SlotMemo n) (q s : ℕ)
      (_ : IFreeM.IsChargeBound x (charge directPort) q)
      (_ : IFreeM.IsChargeBound x (charge signPort) s)
      (ρ σ : SubState (QReg.of (B × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))))
      (_ : QuerySupportedOn (fun p : B × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2.2.1) {W_tree} ρ.matrix)
      (ε : ℝ≥0∞) (_ : Twin ρ σ ε),
      let roots := fun u' ↦ rootVal b (spongePerm t₀ π) (P u') (starts u') (surr u')
      evalRun (m := m) b cfgFreshH L A_cap t₀ π P starts surr W_tree F x sm ρ ^ (2⁻¹ : ℝ) ≤
        evalRun (m := m) b cfgClean L A_cap t₀ π P starts surr W_tree F x sm σ ^ (2⁻¹ : ℝ) +
        (ε + (((countK (unsignedUE P roots sm) W_tree.2.1 : ℝ≥0∞) * wt ρ +
              countPot (unsignedUE P roots sm) ρ.matrix +
              ((6 * m * q + s * L : ℕ) : ℝ≥0∞) * wt ρ) * (Spec.Gen.codeWords : ℝ≥0∞)⁻¹ +
              (s : ℝ≥0∞) * qFail ^ L * wt ρ)) ^ (2⁻¹ : ℝ)
  | B, x, sm, q, s, hq, hs, ρ, σ, hsuppW, ε, htw => by
      let roots := fun u' ↦ rootVal b (spongePerm t₀ π) (P u') (starts u') (surr u')
      let cwInv : ℝ≥0∞ := (Spec.Gen.codeWords : ℝ≥0∞)⁻¹
      induction x using QuantumComp.inductionOn generalizing sm q s ε with
      | pure A v =>
          rcases v with ⟨hEq, a⟩; subst hEq
          exact (hF a sm ρ σ ε htw).trans
            (add_le_add le_rfl (ENNReal.rpow_le_rpow le_self_add (by norm_num)))
      | primBind A o next ih =>
          rcases o with ⟨Ω, nextO, ins⟩
          have hq' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hq
          have hs' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hs
          let dF : DSubInstrument (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) Ω
              (fun ω ↦ (QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))).carrier) :=
            ins.frame (QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))
          change (∑' ω : Ω, evalRun (m := m) b cfgFreshH L A_cap t₀ π P starts surr W_tree F (next ω) sm (dF.post ρ ω)) ^ (2⁻¹ : ℝ) ≤ _
          have hsuppW_frame (ω : Ω) :
              QuerySupportedOn (fun p : nextO ω × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2.2.1)
                {W_tree} (dF.post ρ ω).matrix := by
            intro q₁ q₂ hq
            change (dF.branch ω ρ.matrix) q₁ q₂ ≠ 0 at hq
            dsimp only [dF] at hq
            rw [DSubInstrument.branch_frame_apply, MatrixMap.amplify_apply] at hq
            by_cases hzero : ρ.matrix.submatrix (fun a ↦ (a, q₁.2)) (fun a ↦ (a, q₂.2)) = 0
            · rw [hzero, map_zero] at hq; exact absurd rfl hq
            · obtain ⟨a₁, a₂, ha⟩ : ∃ a₁ a₂, ρ.matrix (a₁, q₁.2) (a₂, q₂.2) ≠ 0 := by
                by_contra hall; push Not at hall; apply hzero; ext a₁ a₂; exact hall a₁ a₂
              exact hsuppW (a₁, q₁.2) (a₂, q₂.2) ha
          refine (Twin.paired_credit dF htw
            (fun ω ↦ (((countK (unsignedUE P roots sm) W_tree.2.1 : ℝ≥0∞) *
                  wt (A := QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) (dF.post ρ ω) +
                countPot (unsignedUE P roots sm) (dF.post ρ ω).matrix +
                ((6 * m * q + s * L : ℕ) : ℝ≥0∞) *
                  wt (A := QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) (dF.post ρ ω)) * cwInv +
                (s : ℝ≥0∞) * qFail ^ L *
                  wt (A := QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) (dF.post ρ ω)))
            _ _ fun ω e ht ↦
              ih ω sm q s
                (by simpa [charge, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hq'.2 ⟨ω⟩)
                (by simpa [charge, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hs'.2 ⟨ω⟩)
                _ _ (hsuppW_frame ω) e ht).trans
            (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
          refine add_le_add le_rfl ?_
          rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
              tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
          have hwt := tsum_wt_post_le (A := QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
            (Y := fun ω ↦ QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) dF ρ
          have hcp := tsum_countPot_frame_le (unsignedUE P roots sm) ins ρ
          exact add_le_add
            (mul_le_mul_left (add_le_add (add_le_add (mul_le_mul_right hwt _) hcp) (mul_le_mul_right hwt _)) _)
            (mul_le_mul_right hwt _)
      | queryBind A i E ℓ next ih =>
          cases i with
          | direct d =>
              have hq' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hq
              have hs' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hs
              have hq1 : 1 ≤ q := by simpa [charge, directPort] using hq'.1
              let d_run : DSubInstrument (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
                  (Σ u, QuantumComp₂.Leaf (QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E)) Unit u)
                  (fun p ↦ p.1 × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)) :=
                (mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
                  (layerBlock Unit Unit (m := m) π d E ℓ)
              let dl := leafInst d_run
              have htw' : Twin (dl.post ρ ()) (dl.post σ ()) ε := Twin.post_unique dl htw ()
              dsimp only [dl] at htw'
              rw [post_leafInst, post_leafInst] at htw'
              have hsuppW' : QuerySupportedOn (fun p : (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E) ×
                  HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2.2.1) {W_tree}
                  (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
                    (layerBlock Unit Unit (m := m) π d E ℓ)).post ρ
                      ⟨QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E), ⟨rfl, ()⟩⟩).matrix := by
                have hports : OnlyPorts (NoProgPort (X := QuantumBridge.X) (Z := QuantumBridge.Z) (m := m))
                    (layerBlock Unit Unit (m := m) π d E ℓ) :=
                  onlyPorts_mono (fun i hi ↦ by rcases i with (((_ | _) | _) | _) | _ <;> first | exact trivial | exact hi.elim)
                    (onlyPorts_isLayerPort_layerBlock (S := Unit) (M' := Unit) π d E ℓ)
                exact (mix1R_eq_mixR_of_hwLab W_tree (layerBlock Unit Unit (m := m) π d E ℓ) hports ρ.matrix hsuppW
                  ⟨QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E), ⟨rfl, ()⟩⟩).2
              refine (ih () sm (q - 1) s
                (by simpa [charge, directPort, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hq'.2 ⟨()⟩)
                (by simpa [charge, signPort, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hs'.2 ⟨()⟩) _ _ hsuppW' ε htw').trans
                (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
              refine add_le_add le_rfl ?_
              have hwt := wt_layerBlock_le π d E ℓ ρ
              have hcp := countPot_layerBlock_le π d E ℓ (unsignedUE P roots sm) ρ
              have hmq : ((6 * m : ℕ) : ℝ≥0∞) + ((6 * m * (q - 1) + s * L : ℕ) : ℝ≥0∞) =
                  ((6 * m * q + s * L : ℕ) : ℝ≥0∞) := by
                rw [← Nat.cast_add]; congr 1
                have h := Nat.sub_add_cancel hq1; nlinarith
              refine add_le_add (mul_le_mul_left ?_ _) (mul_le_mul_right hwt _)
              calc (countK (unsignedUE P roots sm) W_tree.2.1 : ℝ≥0∞) * wt _ +
                    countPot (unsignedUE P roots sm) _ + ((6 * m * (q - 1) + s * L : ℕ) : ℝ≥0∞) * wt _
                  ≤ (countK (unsignedUE P roots sm) W_tree.2.1 : ℝ≥0∞) * wt ρ +
                    (countPot (unsignedUE P roots sm) ρ.matrix + ((6 * m : ℕ) : ℝ≥0∞) * wt ρ) +
                    ((6 * m * (q - 1) + s * L : ℕ) : ℝ≥0∞) * wt ρ :=
                      add_le_add (add_le_add (mul_le_mul_right hwt _) hcp) (mul_le_mul_right hwt _)
                _ = (countK (unsignedUE P roots sm) W_tree.2.1 : ℝ≥0∞) * wt ρ +
                    countPot (unsignedUE P roots sm) ρ.matrix +
                    (((6 * m : ℕ) : ℝ≥0∞) + ((6 * m * (q - 1) + s * L : ℕ) : ℝ≥0∞)) * wt ρ := by ring
                _ = (countK (unsignedUE P roots sm) W_tree.2.1 : ℝ≥0∞) * wt ρ +
                    countPot (unsignedUE P roots sm) ρ.matrix + ((6 * m * q + s * L : ℕ) : ℝ≥0∞) * wt ρ := by
                      rw [hmq]
          | sign u r =>
              have hq' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hq
              have hs' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hs
              have hs1 : 1 ≤ s := by simpa [charge, signPort] using hs'.1
              let dRel : DSubInstrument (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) PUnit
                  (fun _ ↦ (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))).carrier) :=
                (SubInstrument.relabel (B := QReg.of (U × E)) ℓ).frame (QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))
              let ρ0 := dRel.post ρ ()
              let σ0 := dRel.post σ ()
              have htw0 : Twin ρ0 σ0 ε := Twin.post_unique dRel htw ()
              have hsuppW0 : QuerySupportedOn (fun p : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2.2.1)
                  {W_tree} ρ0.matrix := by
                intro q₁ q₂ hq
                change ((SubInstrument.relabel (B := QReg.of (U × E)) ℓ).frame
                  (QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))).branch () ρ.matrix q₁ q₂ ≠ 0 at hq
                rw [DSubInstrument.branch_frame_apply, MatrixMap.amplify_apply] at hq
                by_cases hzero : ρ.matrix.submatrix (fun a ↦ (a, q₁.2)) (fun a ↦ (a, q₂.2)) = 0
                · rw [hzero, map_zero] at hq; exact absurd rfl hq
                · obtain ⟨a₁, a₂, ha⟩ : ∃ a₁ a₂, ρ.matrix (a₁, q₁.2) (a₂, q₂.2) ≠ 0 := by
                    by_contra hall; push Not at hall; apply hzero; ext a₁ a₂; exact hall a₁ a₂
                  exact hsuppW (a₁, q₁.2) (a₂, q₂.2) ha
              let smAfter (res : Option (Bytes × List ℕ)) := updateSlotMemo sm u r.1 r.2 res
              let sel_rem := unsignedUE P roots (Function.update sm (u, r.1) .aborted)
              have hsel_rem_eq (res : Option (Bytes × List ℕ)) :
                  unsignedUE P roots (smAfter res) = sel_rem := by
                funext x; apply propext
                constructor
                · rintro ⟨u', e', hfr, hd⟩
                  refine ⟨u', e', ?_, hd⟩
                  by_cases heq : (u', e') = (u, r.1)
                  · rcases Prod.mk.inj heq with ⟨rfl, hre⟩; rw [hre] at hfr ⊢
                    simp only [smAfter, updateSlotMemo, Function.update_self] at hfr
                    rcases res with _ | ⟨R, digs⟩ <;> cases hsm : sm (u', r.1)
                    · simp only [hsm] at hfr; exact nomatch hfr
                    · simp only [hsm] at hfr; exact nomatch hfr
                    · simp only [hsm] at hfr; exact nomatch hfr
                    · simp only [hsm] at hfr
                      by_cases hlen : R.length = N <;> simp [hlen] at hfr
                    · simp only [hsm] at hfr; exact nomatch hfr
                    · simp only [hsm] at hfr; exact nomatch hfr
                  · simpa [smAfter, updateSlotMemo, Function.update_of_ne heq] using hfr
                · rintro ⟨u', e', hfr, hd⟩
                  refine ⟨u', e', ?_, hd⟩
                  by_cases heq : (u', e') = (u, r.1)
                  · rcases Prod.mk.inj heq with ⟨rfl, hre⟩; rw [hre] at hfr; simp at hfr
                  · simpa [smAfter, updateSlotMemo, Function.update_of_ne heq] using hfr
              have hdisj_rem : ∀ R : Word, ¬sel_rem (digitsBlock (P u) (roots u) r.1 r.2 R) := by
                rintro R ⟨u', e', hfr, m', R', hdb⟩
                have heq : (u', e') = (u, r.1) := by
                  obtain ⟨hPu, _, he, _, _⟩ := digitsBlock_inj hdb
                  exact Prod.ext (hP.1 hPu).symm he.symm
                rw [heq, Function.update_self] at hfr
                exact nomatch hfr
              rw [evalRun_queryBind_sign, evalRun_queryBind_sign]
              simp only [cfgFreshH, cfgClean, optRetain, ↓reduceIte]
              let A_wt : ℝ≥0∞ := ((countK sel_rem W_tree.2.1 : ℝ≥0∞) + ((6 * m * q + (s - 1) * L : ℕ) : ℝ≥0∞)) * cwInv +
                ((s - 1 : ℕ) : ℝ≥0∞) * qFail ^ L
              have hper_w (w : Word) :
                  evalTries (m := m) b cfgFreshH A_cap (decide (sm (u, r.1) = .fresh)) t₀ π P starts surr W_tree u r w E
                    (fun res ρ_end ↦ evalRun (m := m) b cfgFreshH L A_cap t₀ π P starts surr W_tree F
                      (next (res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2))
                      (smAfter res) ρ_end) L 0
                    (Window.retain (liftHwSet (A := QReg.of (U × E)) (clearWindowSet P roots W_tree u r.1 r.2 L w)) ρ0) ^ (2⁻¹ : ℝ) ≤
                  evalTries (m := m) b cfgClean A_cap (decide (sm (u, r.1) = .fresh)) t₀ π P starts surr W_tree u r w E
                    (fun res ρ_end ↦ evalRun (m := m) b cfgClean L A_cap t₀ π P starts surr W_tree F
                      (next (res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2))
                      (smAfter res) ρ_end) L 0
                    (Window.retain (liftHwSet (A := QReg.of (U × E)) (clearWindowSet P roots W_tree u r.1 r.2 L w)) σ0) ^ (2⁻¹ : ℝ) +
                  (ε + (((countK (unsignedUE P roots sm) W_tree.2.1 : ℝ≥0∞) * wt ρ0 +
                        countPot (unsignedUE P roots sm) ρ0.matrix +
                        ((6 * m * q + s * L : ℕ) : ℝ≥0∞) * wt ρ0) * cwInv +
                        (s : ℝ≥0∞) * qFail ^ L * wt ρ0)) ^ (2⁻¹ : ℝ) := by
                let ρ0' := Window.retain (liftHwSet (A := QReg.of (U × E)) (clearWindowSet P roots W_tree u r.1 r.2 L w)) ρ0
                have hsuppW0' : QuerySupportedOn (fun p : (U × E) × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2.2.1)
                    {W_tree} ρ0'.matrix :=
                  querySupportedOn_retain (A := QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) hsuppW0
                have htr := evalTries_freshH_vs_clean (m := m) b A_cap (decide (sm (u, r.1) = .fresh)) t₀ π P starts surr W_tree
                  u r w E sel_rem hdisj_rem A_wt cwInv _ _
                  (fun res τ ↦ evalRun_le_wt b cfgFreshH L A_cap t₀ π P starts surr W_tree F hF_le (next _) _ τ)
                  (fun res ρ' σ' e' hsuppW' ht' ↦ by
                    have hih := ih (res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2)
                      (smAfter res) q (s - 1)
                      (by simpa [charge, directPort, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hq'.2 ⟨_⟩)
                      (by simpa [charge, signPort, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hs'.2 ⟨_⟩) ρ' σ' hsuppW' e' ht'
                    dsimp only at hih
                    rw [hsel_rem_eq res] at hih
                    refine hih.trans (add_le_add le_rfl (ENNReal.rpow_le_rpow (le_of_eq ?_) (by norm_num)))
                    dsimp only [A_wt]; ring)
                  L 0 ρ0' _ hsuppW0' ε (htw0.both _)
                refine htr.trans (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
                have hwt_r : wt ρ0' ≤ wt ρ0 := wt_retain_le _ ρ0
                have hcp_rem_r : countPot sel_rem ρ0'.matrix ≤ countPot sel_rem ρ0.matrix := countPot_retain_le _ _ ρ0
                have hcp_cur_r : countPot (isDigitsUE P roots u r.1) ρ0'.matrix ≤
                    countPot (isDigitsUE P roots u r.1) ρ0.matrix := countPot_retain_le _ _ ρ0
                have hs_cast : ((s - 1 : ℕ) : ℝ≥0∞) + 1 = (s : ℝ≥0∞) := by
                  rw [← Nat.cast_one (R := ℝ≥0∞), ← Nat.cast_add, Nat.sub_add_cancel hs1]
                have hsL_cast : ((6 * m * q + (s - 1) * L : ℕ) : ℝ≥0∞) + (L : ℝ≥0∞) =
                    ((6 * m * q + s * L : ℕ) : ℝ≥0∞) := by
                  rw [← Nat.cast_add]; congr 1
                  have h := Nat.sub_add_cancel hs1; nlinarith
                have hgeom := geom_qFail_mul_inv_le L
                by_cases hfr : sm (u, r.1) = .fresh
                · simp only [decide_eq_true hfr, ↓reduceIte]
                  let sel_cur := isDigitsUE P roots u r.1
                  have hdisj_sr : ∀ x, ¬(sel_cur x ∧ sel_rem x) := by
                    rintro x ⟨h1, ⟨u', e', hfr', h2⟩⟩
                    have hne : (u, r.1) ≠ (u', e') := fun heq ↦ by
                      rw [← heq, Function.update_self] at hfr'; exact nomatch hfr'
                    exact isDigitsUE_disjoint hP hne x ⟨h1, h2⟩
                  have hsub_u : ∀ x, (sel_cur x ∨ sel_rem x) → unsignedUE P roots sm x := by
                    rintro x (h1 | ⟨u', e', hfr', h2⟩)
                    · exact ⟨u, r.1, hfr, h1⟩
                    · by_cases heq : (u', e') = (u, r.1)
                      · rw [heq, Function.update_self] at hfr'; exact nomatch hfr'
                      · rw [Function.update_of_ne heq] at hfr'; exact ⟨u', e', hfr', h2⟩
                  have hK_split : countK sel_cur W_tree.2.1 + countK sel_rem W_tree.2.1 ≤
                      countK (unsignedUE P roots sm) W_tree.2.1 :=
                    countK_add_le_of_disjoint_sub sel_cur sel_rem (unsignedUE P roots sm) hdisj_sr hsub_u W_tree.2.1
                  have hcp_split : countPot sel_cur ρ0.matrix + countPot sel_rem ρ0.matrix ≤
                      countPot (unsignedUE P roots sm) ρ0.matrix := by
                    rw [← countPot_disjoint_union sel_cur sel_rem hdisj_sr ρ0.posSemidef]
                    exact countPot_mono hsub_u ρ0.posSemidef
                  refine add_le_add le_rfl ?_
                  calc A_wt * wt ρ0' + cwInv * countPot sel_rem ρ0'.matrix + qFail ^ L * wt ρ0' +
                        (∑ i ∈ Finset.range L, qFail ^ i) * ((2 : ℝ≥0∞) ^ 160)⁻¹ *
                          ((countK sel_cur W_tree.2.1 : ℝ≥0∞) * wt ρ0' + countPot sel_cur ρ0'.matrix + (L : ℝ≥0∞) * wt ρ0')
                      ≤ A_wt * wt ρ0 + cwInv * countPot sel_rem ρ0.matrix + qFail ^ L * wt ρ0 +
                        cwInv * ((countK sel_cur W_tree.2.1 : ℝ≥0∞) * wt ρ0 + countPot sel_cur ρ0.matrix + (L : ℝ≥0∞) * wt ρ0) := by
                          gcongr
                    _ = (((countK sel_cur W_tree.2.1 + countK sel_rem W_tree.2.1 : ℕ) : ℝ≥0∞) * wt ρ0 +
                          (countPot sel_cur ρ0.matrix + countPot sel_rem ρ0.matrix) +
                          (((6 * m * q + (s - 1) * L : ℕ) : ℝ≥0∞) + (L : ℝ≥0∞)) * wt ρ0) * cwInv +
                          (((s - 1 : ℕ) : ℝ≥0∞) + 1) * qFail ^ L * wt ρ0 := by
                          dsimp only [A_wt]; rw [Nat.cast_add (countK sel_cur W_tree.2.1)]
                          exact ennreal_alg_cut4_fresh _ _ _ _ _ _ _ _ _ _
                    _ ≤ ((countK (unsignedUE P roots sm) W_tree.2.1 : ℝ≥0∞) * wt ρ0 +
                          countPot (unsignedUE P roots sm) ρ0.matrix +
                          ((6 * m * q + s * L : ℕ) : ℝ≥0∞) * wt ρ0) * cwInv +
                          (s : ℝ≥0∞) * qFail ^ L * wt ρ0 := by
                          rw [hs_cast, hsL_cast]
                          have hK' : ((countK sel_cur W_tree.2.1 + countK sel_rem W_tree.2.1 : ℕ) : ℝ≥0∞) ≤
                              (countK (unsignedUE P roots sm) W_tree.2.1 : ℝ≥0∞) := Nat.cast_le.mpr hK_split
                          exact add_le_add
                            (mul_le_mul_left (add_le_add (add_le_add (mul_le_mul_left hK' _) hcp_split) le_rfl) _)
                            le_rfl
                · simp only [decide_eq_false hfr, Bool.false_eq_true, ↓reduceIte, add_zero]
                  have hsel_eq : sel_rem = unsignedUE P roots sm := by
                    funext x; apply propext
                    constructor
                    · rintro ⟨u', e', hfr', hd⟩
                      by_cases heq : (u', e') = (u, r.1)
                      · rw [heq, Function.update_self] at hfr'; exact nomatch hfr'
                      · rw [Function.update_of_ne heq] at hfr'; exact ⟨u', e', hfr', hd⟩
                    · rintro ⟨u', e', hfr', hd⟩
                      have hne : (u', e') ≠ (u, r.1) := fun heq ↦ hfr (heq ▸ hfr')
                      exact ⟨u', e', by rw [Function.update_of_ne hne]; exact hfr', hd⟩
                  refine add_le_add le_rfl ?_
                  calc A_wt * wt ρ0' + cwInv * countPot sel_rem ρ0'.matrix + qFail ^ L * wt ρ0'
                      ≤ A_wt * wt ρ0 + cwInv * countPot sel_rem ρ0.matrix + qFail ^ L * wt ρ0 := by gcongr
                    _ = ((countK sel_rem W_tree.2.1 : ℝ≥0∞) * wt ρ0 + countPot sel_rem ρ0.matrix +
                          ((6 * m * q + (s - 1) * L : ℕ) : ℝ≥0∞) * wt ρ0) * cwInv +
                          (((s - 1 : ℕ) : ℝ≥0∞) + 1) * qFail ^ L * wt ρ0 := by
                          dsimp only [A_wt]
                          exact ennreal_alg_cut4_nonfresh _ _ _ _ _ _ _
                    _ ≤ ((countK (unsignedUE P roots sm) W_tree.2.1 : ℝ≥0∞) * wt ρ0 +
                          countPot (unsignedUE P roots sm) ρ0.matrix +
                          ((6 * m * q + s * L : ℕ) : ℝ≥0∞) * wt ρ0) * cwInv +
                          (s : ℝ≥0∞) * qFail ^ L * wt ρ0 := by
                          rw [hs_cast, hsel_eq]
                          gcongr
                          exact Nat.sub_le s 1
              refine (rpow_inv_two_avg_le_of_le_add hper_w).trans
                (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
              have hwt0 : wt ρ0 = wt ρ :=
                wt_relabel_eq (B := QReg.of (U × E)) (D := QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)) ℓ ρ
              have hcp0 : countPot (unsignedUE P roots sm) ρ0.matrix =
                  countPot (unsignedUE P roots sm) ρ.matrix :=
                countPot_relabel_eq (B := QReg.of (U × E)) _ ℓ ρ
              rw [avg_const, hwt0, hcp0]

end Cuts3And4

/-! ## Section 5: Run-2 master clean-window bridge -/

section WindowCleanMaster

/-- On `cfgClean` (`dropTail := true`), `evalTries` never invokes `K none`. -/
private theorem evalTries_dropTail_eq_congr (b : Fin (H + 1)) {n m : ℕ} (cfg : RunCfg) (hdrop : cfg.dropTail = true)
    (A : ℕ) (isFresh : Bool)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (u : Fin n) (r : Req) (w : Word) (E : QReg)
    (K₁ K₂ : Option (Bytes × List ℕ) →
      SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞)
    (hK : ∀ p σ, K₁ (some p) σ = K₂ (some p) σ) :
    ∀ (rem c : ℕ)
      (ρ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
      evalTries (m := m) b cfg A isFresh t₀ π P starts surr W_tree u r w E K₁ rem c ρ =
      evalTries (m := m) b cfg A isFresh t₀ π P starts surr W_tree u r w E K₂ rem c ρ
  | 0, c, ρ => by simp [evalTries, hdrop]
  | rem + 1, c, ρ => by
      dsimp only [evalTries]
      refine Finset.sum_congr rfl fun ok _ ↦ Finset.sum_congr rfl fun ok' _ ↦
        Finset.sum_congr rfl fun oh _ ↦ ?_
      split_ifs
      · exact hK _ _
      · exact evalTries_dropTail_eq_congr b cfg hdrop A isFresh t₀ π P starts surr W_tree u r w E K₁ K₂ hK rem (c + 1) _

/-- On `cfgClean` (`dropTail := true`), `memoAbort x memo` never emits `none`, so `evalRun cfgClean`
is invariant under changing `F none`. -/
private theorem memoAbort_sign_eq {n m : ℕ} {α : Type} {A E : QReg} (u : Fin n) (r : Req)
    (ℓ : A.carrier ≃ U.carrier × E.carrier)
    (next : QuantumGame.Resp →
      QuantumComp LocalSig.instruments.{0} (spec (Rpm m) n)
        (QuantumComp₂.Leaf U α) (QReg.of (U × E)))
    (memo : SigMemo n) :
    memoAbort (QuantumComp.queryBind (Port.sign u r) E ℓ next) memo =
      match memo (u, r.1, r.2) with
      | some sig =>
          QuantumComp.primBind (L := LocalSig.instruments.{0}) (spec := spec (Rpm m) n)
            ⟨Unit, fun _ ↦ QReg.of (U × E), SubInstrument.relabel ℓ⟩
            fun _ ↦ memoAbort (next (some sig)) memo
      | none =>
          QuantumComp.queryBind (Port.sign u r) E ℓ fun ans ↦
            match ans with
            | none =>
                QuantumComp.primBind (L := LocalSig.instruments.{0}) (spec := spec (Rpm m) n)
                  ⟨QReg.of (U × E), fun _ ↦ U, measToU (QReg.of (U × E))⟩
                  fun _ ↦ QuantumComp.pure ⟨rfl, none⟩
            | some sig =>
                memoAbort (next (some sig)) (Function.update memo (u, r.1, r.2) (some sig)) := by
  rw [memoAbort.eq_def]
  change (match memo (u, r.1, r.2) with
      | some sig =>
          QuantumComp.primBind (L := LocalSig.instruments) (spec := spec (Rpm m) n)
            (X := QuantumComp₂.Leaf U (Option α))
            ⟨Unit, fun _ ↦ QReg.of (U × E), SubInstrument.relabel ℓ⟩
            fun _ ↦ memoAbort (next (some sig)) memo
      | none =>
          QuantumComp.queryBind (L := LocalSig.instruments) (spec := spec (Rpm m) n)
            (X := QuantumComp₂.Leaf U (Option α)) (Port.sign u r) E ℓ fun ans ↦
            match ans with
            | none =>
                QuantumComp.primBind (L := LocalSig.instruments) (spec := spec (Rpm m) n)
                  (X := QuantumComp₂.Leaf U (Option α))
                  ⟨QReg.of (U × E), fun _ ↦ U, measToU (QReg.of (U × E))⟩
                  fun _ ↦ QuantumComp.pure ⟨rfl, none⟩
            | some sig =>
                memoAbort (next (some sig)) (Function.update memo (u, r.1, r.2) (some sig))) = _
  rfl

theorem evalRun_clean_memoAbort_congr_some (b : Fin (H + 1)) {n m : ℕ} {α : Type} (L A_cap : ℕ)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (F₁ F₂ : Option α → SlotMemo n →
      SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞)
    (hF : ∀ a sm σ, F₁ (some a) sm σ = F₂ (some a) sm σ) :
    ∀ {B : QReg}
      (x : QuantumComp LocalSig.instruments.{0} (spec (Rpm m) n) (QuantumComp₂.Leaf U α) B)
      (memo : SigMemo n) (sm : SlotMemo n)
      (ρ : SubState (QReg.of (B × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
      evalRun (m := m) b cfgClean L A_cap t₀ π P starts surr W_tree F₁ (memoAbort x memo) sm ρ =
      evalRun (m := m) b cfgClean L A_cap t₀ π P starts surr W_tree F₂ (memoAbort x memo) sm ρ := by
  intro B x
  induction x using QuantumComp.inductionOn with
  | pure A v =>
      rcases v with ⟨hEq, a⟩; subst hEq
      intro memo sm ρ
      dsimp only [memoAbort, QuantumComp.pure, evalRun]
      exact hF a sm ρ
  | primBind A o next ih =>
      rcases o with ⟨Ω, nextO, ins⟩
      intro memo sm ρ
      dsimp only [memoAbort, QuantumComp.primBind, evalRun]
      exact tsum_congr fun ω ↦ ih ω memo sm _
  | queryBind A i E ℓ next ih =>
      intro memo sm ρ
      cases i with
      | direct d =>
          dsimp only [memoAbort, QuantumComp.queryBind, evalRun]
          exact ih () memo sm _
      | sign u r =>
          rw [memoAbort_sign_eq]
          cases hm : memo (u, r.1, r.2) with
          | some sig =>
              rw [evalRun_primBind, evalRun_primBind]
              exact tsum_congr fun _ ↦ ih (some sig) memo sm _
          | none =>
              rw [evalRun_queryBind_sign, evalRun_queryBind_sign]
              refine avg_congr fun w ↦ evalTries_dropTail_eq_congr b cfgClean rfl A_cap _ t₀ π P starts surr
                W_tree u r w E _ _ (fun p σ ↦ ?_) L 0 _
              exact ih (some (assembleSig b t₀ π P starts surr u r.1 p.1 p.2))
                (Function.update memo (u, r.1, r.2) (some (assembleSig b t₀ π P starts surr u r.1 p.1 p.2)))
                (updateSlotMemo sm u r.1 r.2 (some p)) σ

private theorem wt_run_zero_poly {sp : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime sp)
    {A B : QReg} {α : Type} (c : QComp sp A B α) (a : α)
    (σ : SubState (QReg.of (A × R.D))) (h0 : σ.matrix = 0) :
    wt (A := QReg.of (B × R.D)) ((R.run .instruments c).post σ ⟨B, ⟨rfl, a⟩⟩) = 0 := by
  unfold wt
  rw [DSubInstrument.matrix_post, h0, map_zero, Matrix.trace_zero, Complex.zero_re, ENNReal.ofReal_zero]

private theorem wt_run_sum_poly {sp : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime sp)
    {A B : QReg} {α : Type} (c : QComp sp A B α) (a : α)
    (σ : SubState (QReg.of (A × R.D))) {ι : Type} [Fintype ι]
    (τ : ι → SubState (QReg.of (A × R.D))) (hsum : σ.matrix = ∑ i, (τ i).matrix) :
    wt (A := QReg.of (B × R.D)) ((R.run .instruments c).post σ ⟨B, ⟨rfl, a⟩⟩) =
      ∑ i, wt (A := QReg.of (B × R.D)) ((R.run .instruments c).post (τ i) ⟨B, ⟨rfl, a⟩⟩) := by
  unfold wt
  rw [DSubInstrument.matrix_post, hsum, map_sum, Matrix.trace_sum, Complex.re_sum]
  exact ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    ((R.run .instruments c).post (τ i) ⟨B, ⟨rfl, a⟩⟩).posSemidef.trace_re_nonneg

private theorem wt_run_tsum_poly {sp : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime sp)
    {A B : QReg} {α : Type} (c : QComp sp A B α) (a : α)
    (σ : SubState (QReg.of (A × R.D))) {ι : Type}
    (τ : ι → SubState (QReg.of (A × R.D)))
    (hsumm : Summable fun i ↦ (τ i).matrix)
    (hsum : ∀ p q, σ.matrix p q = ∑' i, (τ i).matrix p q) :
    wt (A := QReg.of (B × R.D)) ((R.run .instruments c).post σ ⟨B, ⟨rfl, a⟩⟩) =
      ∑' i, wt (A := QReg.of (B × R.D)) ((R.run .instruments c).post (τ i) ⟨B, ⟨rfl, a⟩⟩) := by
  have hmat : σ.matrix = ∑' i, (τ i).matrix := by
    ext p q
    let ev : Matrix (A × R.D) (A × R.D) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M ↦ M p q, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [hsum p q]
    exact (ev.toContinuousLinearMap.map_tsum hsumm).symm
  let d := R.run .instruments c
  let Lclm := LinearMap.toContinuousLinearMap (d.branch ⟨B, ⟨rfl, a⟩⟩)
  have hbr : d.branch ⟨B, ⟨rfl, a⟩⟩ σ.matrix = ∑' i, d.branch ⟨B, ⟨rfl, a⟩⟩ (τ i).matrix := by
    rw [hmat]; exact Lclm.map_tsum hsumm
  unfold wt
  rw [DSubInstrument.matrix_post, hbr]
  exact Matrix.ofReal_trace_re_tsum (Lclm.summable hsumm) fun i ↦
    (d.post (τ i) ⟨B, ⟨rfl, a⟩⟩).posSemidef

/-- Initial substate weight of `(SubState.basis ()).prod (initAt W_tree)` is `1`. -/
theorem wt_initAt_prod {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (W : Hw X Z) :
    wt (A := QReg.of (U × QReg.of (HwReg X Z M0))) ((SubState.basis ()).prod (initAt W)) = 1 := by
  unfold wt
  rw [SubState.matrix_prod, Matrix.trace_kronecker, initAt, SubState.matrix_basis, SubState.matrix_basis,
      Matrix.trace_single_eq_same, Matrix.trace_single_eq_same, mul_one, Complex.one_re, ENNReal.ofReal_one]

/-- Initial `countPot` of `(SubState.basis ()).prod (initAt W_tree)` is `0`. -/
theorem countPot_initAt_prod {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (sel : X → Prop) (W : Hw X Z) :
    countPot sel ((SubState.basis ()).prod (initAt W)).matrix = 0 := by
  classical
  unfold countPot
  rw [trace_countDiag_eq_sum]
  have hzero : (∑ p : U × HwReg X Z M0,
      (countK sel p.2.1.2.1 : ℝ) * (((SubState.basis ()).prod (initAt W)).matrix p p).re) = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    simp only [SubState.matrix_prod, initAt, SubState.matrix_basis, kroneckerMap_apply, Matrix.single_apply]
    split_ifs with h1 h2
    · rw [← h2.1]; simp [countK_empty]
    all_goals simp
  rw [hzero, ENNReal.ofReal_zero]

private theorem countK_le_hwGrade {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (sel : X → Prop) (W : Hw X Z) :
    countK sel W.2.1 ≤ hwGrade W := by
  classical
  unfold countK hwGrade domCard
  have h1 : (Finset.univ.filter fun x : X ↦ sel x ∧ W.2.1 x ≠ none).card ≤
      (Finset.univ.filter fun x : X ↦ (W.2.1 x).isSome).card :=
    Finset.card_le_card fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_ne_none] at hx ⊢
      exact hx.2
  have hEq : (@Finset.filter _ (fun x : X ↦ sel x ∧ W.2.1 x ≠ none) (Classical.decPred _) Finset.univ) =
      (Finset.univ.filter fun x : X ↦ sel x ∧ W.2.1 x ≠ none) := by ext x; simp
  rw [hEq]; omega

/-- **Combined 4-cut bound (`cfgUncut → cfgClean`)** for symbolic `(L, A_cap)` starting from
`ρ₀ := (SubState.basis ()).prod (initAt W_tree)`. -/
theorem evalRun_uncut_to_clean_bound (b : Fin (H + 1)) {n m : ℕ} {α : Type} (L A_cap : ℕ)
    (hL160 : L ≤ 2 ^ 160) (hLA : L ≤ A_cap)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (hπ : PermGood π 18)
    (P : Fin n → Word) (hP : GoodP P) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (F : Option α → SlotMemo n →
      SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞)
    (hF : ∀ a sm, TwinCompat (F a sm)) (hF_le : ∀ a sm σ, F a sm σ ≤ wt σ)
    (x : QComp (spec (Rpm m) n) U U α) (q s : ℕ)
    (hq : IFreeM.IsChargeBound x (charge directPort) q)
    (hs : IFreeM.IsChargeBound x (charge signPort) s) :
    let ρ₀ : SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) :=
      (SubState.basis ()).prod (initAt W_tree)
    let x' := memoAbort x (fun _ ↦ none)
    let T_tot := hwGrade W_tree + 6 * m * q + 3 * s * A_cap
    evalRun (m := m) b cfgUncut L A_cap t₀ π P starts surr W_tree F x' (initSlotMemo n) ρ₀ ^ (2⁻¹ : ℝ) ≤
      evalRun (m := m) b cfgClean L A_cap t₀ π P starts surr W_tree F x' (initSlotMemo n) ρ₀ ^ (2⁻¹ : ℝ) +
      (((L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ * ((hwGrade W_tree : ℝ≥0∞) + ((6 * m * q : ℕ) : ℝ≥0∞))) ^ (2⁻¹ : ℝ) +
       ((s * L : ℝ≥0∞) * (((36 * T_tot : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ^ (2⁻¹ : ℝ) +
       ((s * L : ℝ≥0∞) * (((2 * T_tot : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ^ (2⁻¹ : ℝ) +
       ((((hwGrade W_tree : ℝ≥0∞) + ((6 * m * q + s * L : ℕ) : ℝ≥0∞)) * (Spec.Gen.codeWords : ℝ≥0∞)⁻¹ +
         (s : ℝ≥0∞) * qFail ^ L)) ^ (2⁻¹ : ℝ)) := by
  intro ρ₀ x' T_tot
  have hfresh : FreshSigns x' ∅ := by
    have h := freshSigns_memoAbort x (fun _ ↦ none)
    have hEq : {k : Fin n × Idx × Msg | (none : Resp) ≠ none} = ∅ := by ext k; simp
    exact hEq ▸ h
  have hq' := isChargeBound_memoAbort_direct x (fun _ ↦ none) q hq
  have hs' := isChargeBound_memoAbort_sign x (fun _ ↦ none) s hs
  have hsupp0 : SupportedW W_tree 0 ρ₀ := supportedW_initAt W_tree
  have hsuppW0 : QuerySupportedOn (fun p : U × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2.2.1) {W_tree} ρ₀.matrix :=
    fun p q h ↦ let ⟨h1, h2⟩ := hsupp0 p q h; ⟨h1.1, h2.1⟩
  have hwt0 : wt ρ₀ = 1 := wt_initAt_prod W_tree
  have htw0 : Twin ρ₀ ρ₀ 0 := Twin.refl ρ₀
  have h1 := evalRun_cut1_win b L A_cap t₀ π P hP starts surr W_tree F hF x' ∅ hfresh (initSlotMemo n) q hq' ρ₀ ρ₀ 0 htw0
  have h2 := evalRun_cut2_freshK' b L A_cap hL160 hLA t₀ π hπ P starts surr W_tree F hF T_tot x' (initSlotMemo n) q s 0 hq' hs'
    (by dsimp only [T_tot]; omega) ρ₀ ρ₀ hsupp0 0 htw0
  have h3 := evalRun_cut3_freshH b L A_cap hLA t₀ π P starts surr W_tree F hF T_tot x' (initSlotMemo n) q s 0 hq' hs'
    (by dsimp only [T_tot]; omega) ρ₀ ρ₀ hsupp0 0 htw0
  have h4 := evalRun_cut4_clean b L A_cap t₀ π P hP starts surr W_tree F hF hF_le x' (initSlotMemo n) q s hq' hs'
    ρ₀ ρ₀ hsuppW0 0 htw0
  have hcp0 (sel : QuantumBridge.X → Prop) : countPot sel ρ₀.matrix = 0 := countPot_initAt_prod sel W_tree
  dsimp only at h1 h4
  rw [hwt0, hcp0, zero_add, add_zero, mul_one, mul_one] at h1
  rw [hwt0, zero_add, mul_one] at h2 h3
  rw [hwt0, hcp0, zero_add, add_zero, mul_one, mul_one, mul_one] at h4
  have h1' : evalRun (m := m) b cfgUncut L A_cap t₀ π P starts surr W_tree F x' (initSlotMemo n) ρ₀ ^ (2⁻¹ : ℝ) ≤
      evalRun (m := m) b cfgWin L A_cap t₀ π P starts surr W_tree F x' (initSlotMemo n) ρ₀ ^ (2⁻¹ : ℝ) +
      ((L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ * ((hwGrade W_tree : ℝ≥0∞) + ((6 * m * q : ℕ) : ℝ≥0∞))) ^ (2⁻¹ : ℝ) := by
    refine h1.trans (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
    gcongr; exact_mod_cast countK_le_hwGrade _ W_tree
  have h4' : evalRun (m := m) b cfgFreshH L A_cap t₀ π P starts surr W_tree F x' (initSlotMemo n) ρ₀ ^ (2⁻¹ : ℝ) ≤
      evalRun (m := m) b cfgClean L A_cap t₀ π P starts surr W_tree F x' (initSlotMemo n) ρ₀ ^ (2⁻¹ : ℝ) +
      (((hwGrade W_tree : ℝ≥0∞) + ((6 * m * q + s * L : ℕ) : ℝ≥0∞)) * (Spec.Gen.codeWords : ℝ≥0∞)⁻¹ +
        (s : ℝ≥0∞) * qFail ^ L) ^ (2⁻¹ : ℝ) := by
    refine h4.trans (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
    gcongr; exact_mod_cast countK_le_hwGrade _ W_tree
  calc evalRun (m := m) b cfgUncut L A_cap t₀ π P starts surr W_tree F x' (initSlotMemo n) ρ₀ ^ (2⁻¹ : ℝ)
      ≤ evalRun (m := m) b cfgWin L A_cap t₀ π P starts surr W_tree F x' (initSlotMemo n) ρ₀ ^ (2⁻¹ : ℝ) + _ := h1'
    _ ≤ (evalRun (m := m) b cfgFreshK' L A_cap t₀ π P starts surr W_tree F x' (initSlotMemo n) ρ₀ ^ (2⁻¹ : ℝ) + _) + _ :=
        add_le_add h2 le_rfl
    _ ≤ ((evalRun (m := m) b cfgFreshH L A_cap t₀ π P starts surr W_tree F x' (initSlotMemo n) ρ₀ ^ (2⁻¹ : ℝ) + _) + _) + _ :=
        add_le_add (add_le_add h3 le_rfl) le_rfl
    _ ≤ (((evalRun (m := m) b cfgClean L A_cap t₀ π P starts surr W_tree F x' (initSlotMemo n) ρ₀ ^ (2⁻¹ : ℝ) + _) + _) + _) + _ :=
        add_le_add (add_le_add (add_le_add h4' le_rfl) le_rfl) le_rfl
    _ = _ := by ring

/-- First half of `window_clean_bound`: average over `(R0, t)` is bounded by `evalRun cfgUncut`. -/
theorem window_clean_bound_hle_uncut (b : Fin (H + 1)) {n m : ℕ} {α : Type}
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (x : QComp (spec (Rpm m) n) U U α) (hvalid : OnlyValidSign b x)
    (post : α → QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U Bool)
    (g : Triple QuantumBridge.X QuantumBridge.Z → α → Bool)
    (hpost_ports : ∀ a, OnlyPorts (NoProgPort (X := QuantumBridge.X) (Z := QuantumBridge.Z) (m := m)) (post a))
    (hpost_det : ∀ t : ConsistentT QuantumBridge.X QuantumBridge.Z (treeHw b π P starts surr t₀),
      ∀ a, DetOn (m := m) t.val m0 (post a) (g t.val a)) :
    let _ : MeasurableSpace α := ⊤
    let W_tree := treeHw b π P starts surr t₀
    let ρ₀ : SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) :=
      (SubState.basis ()).prod (initAt W_tree)
    let x' := memoAbort x (fun _ ↦ none)
    let postOpt : Option α → QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U Bool :=
      fun oa ↦ match oa with | none => IFreeM.pure ⟨rfl, true⟩ | some a => post a
    let F_uncut : Option α → SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞ :=
      fun oa σ ↦ wt (A := QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
        (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments (postOpt oa)).post σ ⟨U, ⟨rfl, true⟩⟩)
    (avg fun R0 : Fin n → Idx → Msg → Word ↦
      avg fun t : ConsistentT QuantumBridge.X QuantumBridge.Z W_tree ↦
        (runtimeOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t.val π))))
          (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t.val π))).sign).evalDist₂
          .instruments x (SubState.basis ()) {a | g t.val a = true}) ≤
      evalRun (m := m) b cfgUncut Spec.Gen.triesBound ATTEMPTS t₀ π P starts surr W_tree
        (fun oa _ σ ↦ F_uncut oa σ) x' (initSlotMemo n) ρ₀ := by
  dsimp only
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace (Option α) := ⊤
  let _ : MeasurableSpace Bool := ⊤
  let _ : MeasurableSpace (Σ u, QuantumComp₂.Leaf U α u) := ⊤
  let _ : MeasurableSpace (Σ u, QuantumComp₂.Leaf U (Option α) u) := ⊤
  let _ : MeasurableSpace (Σ u, QuantumComp₂.Leaf U Bool u) := ⊤
  let W_tree := treeHw b π P starts surr t₀
  let ρ₀ : SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) :=
    (SubState.basis ()).prod (initAt W_tree)
  let x' := memoAbort x (fun _ ↦ none)
  let L := Spec.Gen.triesBound
  let postOpt : Option α → QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U Bool
    | none => IFreeM.pure ⟨rfl, true⟩
    | some a => post a
  let gOpt (t : Triple QuantumBridge.X QuantumBridge.Z) : Option α → Bool
    | none => true
    | some a => g t a
  let F_uncut : Option α → SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞ :=
    fun oa σ ↦ wt (A := QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
      (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments (postOpt oa)).post σ ⟨U, ⟨rfl, true⟩⟩)
  -- Step 1: `run_runtimeOf_congr_validSign` + `memoAbort_coupling` + `detachedSign_eq_assembleSig`.
  let eR0 : (Fin n → Idx → Msg → Word) ≃ (Fin n × Idx × Msg → Word) :=
    { toFun := fun R0 p ↦ R0 p.1 p.2.1 p.2.2
      invFun := fun R0 u e msg ↦ R0 (u, e, msg)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hstep1 (R0 : Fin n × Idx × Msg → Word)
      (t : ConsistentT QuantumBridge.X QuantumBridge.Z W_tree) :
      (runtimeOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t.val π))))
        (detachedHonest b n (P, starts, surr, eR0.symm R0) (spongeViewInv (spongePerm t.val π))).sign).evalDist₂
        .instruments x (SubState.basis ()) {a | g t.val a = true} ≤
      (fnMixR (m := m) t.val m0).evalDistMap .instruments
        ((mixProgList (S := Unit) (M' := Unit) (entriesOfHw W_tree)).bind fun _ ↦
          (compileMix (S := Unit) (M' := Unit) π
            (fun u r ↦ signBlockOf (m := m) b t₀ π P starts surr ATTEMPTS u r (R0 (u, r.1, r.2))) x').bind postOpt)
        (SubState.basis ()) (fun p ↦ p.2.2) {true} := by
    let φ := spongePerm t.val π
    let O := unitaryOracle (rpmPAct m (spongeViewInv φ))
    let realSign := (detachedHonest b n (P, starts, surr, eR0.symm R0) (spongeViewInv φ)).sign
    let unprunedSign (u : Fin n) (r : Req) : QuantumGame.Resp :=
      (Spec.runFixed (spongeViewInv φ)
        (Spec.randomizer (P u).toList (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)).toList
          r.1.val r.2.toList (Spec.toNat (R0 (u, r.1, r.2)).toList) ATTEMPTS 0)).map
        fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2
    have hsign_eq (u : Fin n) (r : Req) (he : r.1.val < 2 ^ b.val) :
        realSign u r = unprunedSign u r :=
      detachedSign_eq_assembleSig t.consistent u r he
    let x0 : QuantumComp LocalSig.instruments (spec (Rpm m) n) (QuantumComp₂.Leaf U α) U := x
    have hrun_eq : (runtimeOf O realSign).run .instruments x0 =
        (runtimeOf O unprunedSign).run .instruments x0 :=
      run_runtimeOf_congr_validSign O realSign unprunedSign hsign_eq x0 hvalid
    -- Couple `x` against `unprunedSign` with `x' = memoAbort x (fun _ ↦ none)` against `unprunedSign`!
    have hmc := memoAbort_coupling O unprunedSign unprunedSign (fun _ _ _ h ↦ h) (fun a ↦ g t.val a = true)
      x0 (fun _ ↦ none) (fun _ _ _ h ↦ nomatch h) ((SubState.basis ()).prod O.init)
    have hleft : (runtimeOf O realSign).evalDist₂ .instruments x (SubState.basis ()) {a | g t.val a = true} =
        ((runtimeOf O unprunedSign).run .instruments x0).outcomeMeasure
          ((SubState.basis ()).prod O.init) {p | g t.val p.2.2 = true} := by
      have hleft_real : (runtimeOf O realSign).evalDist₂ .instruments x (SubState.basis ()) {a | g t.val a = true} =
          ((runtimeOf O realSign).run .instruments x0).outcomeMeasure
            ((SubState.basis ()).prod O.init) {p | g t.val p.2.2 = true} := by
        rw [QuantumRuntime.evalDist₂_eq_evalDistMap]
        change (runtimeOf O realSign).evalDistMap .instruments x0 (SubState.basis ())
          (QuantumComp₂.leafEquiv U α).symm {a | g t.val a = true} = _
        rw [QuantumRuntime.evalDistMap_apply _ _ _ _ _ MeasurableSpace.measurableSet_top,
            DSubInstrument.outcomeMeasure_apply _ _ MeasurableSpace.measurableSet_top]
        refine tsum_congr fun p ↦ ?_
        have heq : (QuantumComp₂.leafEquiv U α).symm p = p.2.2 := by
          rcases p with ⟨u, ⟨hEq, a⟩⟩; subst hEq; rfl
        rw [heq]; rfl
      exact hleft_real.trans (congrArg
        (fun d : DSubInstrument (U × O.D) (Σ u, QuantumComp₂.Leaf U α u) (fun p ↦ p.1 × O.D) ↦
          d.outcomeMeasure ((SubState.basis ()).prod O.init) {p | g t.val p.2.2 = true}) hrun_eq)
    have hright : ((runtimeOf O unprunedSign).run .instruments x').outcomeMeasure
          ((SubState.basis ()).prod O.init)
          {p | p.2.2 = none ∨ ∃ a, p.2.2 = some a ∧ g t.val a = true} =
        (runtimeOf O unprunedSign).evalDistMap .instruments x' (SubState.basis ())
          (fun p ↦ gOpt t.val p.2.2) {true} := by
      rw [QuantumRuntime.evalDistMap_apply _ _ _ _ _ MeasurableSpace.measurableSet_top,
          DSubInstrument.outcomeMeasure_apply _ _ MeasurableSpace.measurableSet_top]
      refine tsum_congr fun p ↦ ?_
      have hiff : (p.2.2 = none ∨ ∃ a, p.2.2 = some a ∧ g t.val a = true) ↔ gOpt t.val p.2.2 = true := by
        cases hp : p.2.2 <;> simp [gOpt]
      by_cases h : gOpt t.val p.2.2 = true
      · simp only [Set.indicator_of_mem (show p ∈ {q | q.2.2 = none ∨ ∃ a, q.2.2 = some a ∧ g t.val a = true} from hiff.mpr h),
          Set.indicator_of_mem (show gOpt t.val p.2.2 ∈ ({true} : Set Bool) from h), Pi.one_apply, mul_one]; rfl
      · simp only [Set.indicator_of_notMem (show p ∉ {q | q.2.2 = none ∨ ∃ a, q.2.2 = some a ∧ g t.val a = true} from fun hm ↦ h (hiff.mp hm)),
          Set.indicator_of_notMem (show gOpt t.val p.2.2 ∉ ({true} : Set Bool) from fun hm ↦ h (Set.mem_singleton_iff.mp hm)), mul_zero]
    have hdet_pre : DetOn (m := m) t.val m0 (mixProgList (S := Unit) (M' := Unit) (entriesOfHw W_tree)) () :=
      (detOnLabel_mixProgList t.val m0 (entriesOfHw W_tree) fun e he ↦
        mem_entriesOfHw_matches W_tree t.consistent e he).toDetOn
    have hdet_sign (u : Fin n) (r : Req) :
        DetOn (m := m) t.val m0
          (signBlockOf (m := m) b t₀ π P starts surr ATTEMPTS u r (R0 (u, r.1, r.2))) (unprunedSign u r) := by
      unfold signBlockOf unprunedSign
      refine detOn_bind ?_ (detOn_pure _ _ _)
      exact (detOnLabel_mixRandomizerAux (S := Unit) (M' := Unit) (m := m) t.val m0 π (P u)
        (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)) r.1.val r.2
        (Spec.toNat (R0 (u, r.1, r.2)).toList) ATTEMPTS 0).toDetOn
    have hdet_post (oa : Option α) : DetOn (m := m) t.val m0 (postOpt oa) (gOpt t.val oa) := by
      cases oa with
      | none => exact detOn_pure t.val m0 true
      | some a => exact hpost_det t a
    have hcomp := congrArg (fun μ ↦ μ {true})
      (evalDistMap_pre_compileMix_post_fnMixR t.val m0 π unprunedSign
        (fun u r ↦ signBlockOf (m := m) b t₀ π P starts surr ATTEMPTS u r (R0 (u, r.1, r.2))) hdet_sign
        (mixProgList (S := Unit) (M' := Unit) (entriesOfHw W_tree)) hdet_pre x' postOpt (gOpt t.val)
        hdet_post (SubState.basis ()) id)
    rw [hleft]
    exact hmc.trans (hright.trans (by simpa using hcomp.symm)).le
  -- Step 2: Average over `t : ConsistentT W_tree` (`avg_consistent_fnMixR_eq_mixR_initAt`) and `R0`
  -- (`avg_R0_mixR_eq_evalRun_uncut`), then apply `evalRun_uncut_to_clean_bound` and `evalRun_clean_memoAbort_congr_some`!
  have havg_t (R0 : Fin n × Idx × Msg → Word) :
      avg (fun t : ConsistentT QuantumBridge.X QuantumBridge.Z W_tree ↦
        (fnMixR (m := m) t.val m0).evalDistMap .instruments
          ((mixProgList (S := Unit) (M' := Unit) (entriesOfHw W_tree)).bind fun _ ↦
            (compileMix (S := Unit) (M' := Unit) π
              (fun u r ↦ signBlockOf (m := m) b t₀ π P starts surr ATTEMPTS u r (R0 (u, r.1, r.2))) x').bind postOpt)
          (SubState.basis ()) (fun p ↦ p.2.2) {true}) =
      ∑' oa : Option α,
        F_uncut oa (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
          (compileMixAux (S := Unit) (M' := Unit) π
            (fun u r ↦ signBlockOf (m := m) b t₀ π P starts surr ATTEMPTS u r (R0 (u, r.1, r.2))) x')).post
          ρ₀ ⟨U, ⟨rfl, oa⟩⟩) := by
    let y := (compileMix (S := Unit) (M' := Unit) π
      (fun u r ↦ signBlockOf (m := m) b t₀ π P starts surr ATTEMPTS u r (R0 (u, r.1, r.2))) x').bind postOpt
    have hy : OnlyPorts (NoProgPort (X := QuantumBridge.X) (Z := QuantumBridge.Z) (m := m)) y :=
      onlyPorts_qcomp_bind
        (onlyPorts_noProg_compileMixAux π _ (fun u r ↦ onlyPorts_noProg_signBlockOf b t₀ π P starts surr ATTEMPTS u r _) x')
        fun oa ↦ by cases oa with | none => trivial | some a => exact hpost_ports a
    have hbr := avg_consistent_fnMixR_eq_mixR_initAt W_tree y hy ({true} : Set Bool)
    refine hbr.trans ?_
    rw [DSubInstrument.outcomeMeasure_apply _ _ MeasurableSpace.measurableSet_top]
    let eBool : Bool ≃ Σ u, QuantumComp₂.Leaf U Bool u :=
      { toFun := fun b ↦ ⟨U, ⟨rfl, b⟩⟩
        invFun := fun p ↦ p.2.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, ⟨hEq, _⟩⟩ ↦ by subst hEq; rfl }
    rw [← eBool.tsum_eq, tsum_eq_single true (fun b hb ↦ by simp [eBool, hb])]
    simp only [eBool, Equiv.coe_fn_mk, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.indicator_of_mem,
      Pi.one_apply, mul_one]
    -- Expand `run (compileMixAux ... x' >>= postOpt)` into `∑' oa, F_uncut oa (...)`!
    let R := mixR QuantumBridge.X QuantumBridge.Z m m0
    let Pmid := R.run .instruments (compileMixAux (S := Unit) (M' := Unit) π
      (fun u r ↦ signBlockOf (m := m) b t₀ π P starts surr ATTEMPTS u r (R0 (u, r.1, r.2))) x')
    let Kpost : (p : Σ u, QuantumComp₂.Leaf U (Option α) u) →
        DSubInstrument (p.1 × R.D) (Σ u, QuantumComp₂.Leaf U Bool u) (fun q ↦ q.1 × R.D) :=
      fun p ↦ match p with | ⟨_, ⟨hEq, oa⟩⟩ => by subst hEq; exact R.run .instruments (postOpt oa)
    have hbind_eq : R.run .instruments y = Pmid.bind Kpost :=
      (run_qcomp_bind R _ postOpt).trans (congrArg _ (funext fun ⟨_, ⟨hEq, _⟩⟩ ↦ by subst hEq; rfl))
    have hsumMat : Summable fun p : Σ u, QuantumComp₂.Leaf U (Option α) u ↦
        (Kpost p).branch ⟨U, ⟨rfl, true⟩⟩ (Pmid.branch p ρ₀.matrix) :=
      (Pmid.isCPTNIFamily.comp_eval (fun p ↦ (Kpost p).isCPTNIFamily) ⟨U, ⟨rfl, true⟩⟩).summable_apply ρ₀.matrix
    change ENNReal.ofReal ((R.run .instruments y).branch ⟨U, ⟨rfl, true⟩⟩ ρ₀.matrix).trace.re = _
    rw [hbind_eq, DSubInstrument.branch_bind_apply Pmid Kpost ⟨U, ⟨rfl, true⟩⟩ ρ₀.matrix,
        Matrix.ofReal_trace_re_tsum hsumMat (fun p ↦
          (Kpost p).posSemidef_branch_apply _ (Pmid.posSemidef_branch_apply _ ρ₀.posSemidef))]
    let eOpt : Option α ≃ Σ u, QuantumComp₂.Leaf U (Option α) u :=
      { toFun := fun oa ↦ ⟨U, ⟨rfl, oa⟩⟩
        invFun := fun p ↦ p.2.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, ⟨hEq, _⟩⟩ ↦ by subst hEq; rfl }
    rw [← eOpt.tsum_eq]
    rfl
  have hF0 : ∀ oa (σ : SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
      σ.matrix = 0 → F_uncut oa σ = 0 := fun oa σ h0 ↦
    wt_run_zero_poly (mixR QuantumBridge.X QuantumBridge.Z m m0) (postOpt oa) true σ h0
  have hFadd : ∀ oa (σ : SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))))
      {ι : Type} [Fintype ι] (τ : ι → SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
      σ.matrix = ∑ i, (τ i).matrix → F_uncut oa σ = ∑ i, F_uncut oa (τ i) := fun oa σ _ _ τ hsum ↦
    wt_run_sum_poly (mixR QuantumBridge.X QuantumBridge.Z m m0) (postOpt oa) true σ τ hsum
  have hFtsum : ∀ oa (σ : SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))))
      {ι : Type} (τ : ι → SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
      Summable (fun i ↦ (τ i).matrix) →
      (∀ p q, σ.matrix p q = ∑' i, (τ i).matrix p q) → F_uncut oa σ = ∑' i, F_uncut oa (τ i) :=
    fun oa σ _ τ hsumm hsum ↦
      wt_run_tsum_poly (mixR QuantumBridge.X QuantumBridge.Z m m0) (postOpt oa) true σ τ hsumm hsum
  have hfresh : FreshSigns x' ∅ := by
    have h := freshSigns_memoAbort x (fun _ ↦ none)
    have hEq : {k : Fin n × Idx × Msg | (none : Resp) ≠ none} = ∅ := by ext k; simp
    exact hEq ▸ h
  have hLA : L ≤ ATTEMPTS := by norm_num [L, Spec.Gen.triesBound, ATTEMPTS]
  have huncut_eq : (avg fun R0 : Fin n × Idx × Msg → Word ↦
      ∑' oa : Option α, F_uncut oa (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
        (compileMixAux (S := Unit) (M' := Unit) π
          (fun u r ↦ signBlockOf (m := m) b t₀ π P starts surr ATTEMPTS u r (R0 (u, r.1, r.2))) x')).post
        ρ₀ ⟨U, ⟨rfl, oa⟩⟩)) =
      evalRun (m := m) b cfgUncut L ATTEMPTS t₀ π P starts surr W_tree (fun oa _ σ ↦ F_uncut oa σ)
        x' (initSlotMemo n) ρ₀ :=
    avg_R0_mixR_eq_evalRun_uncut b L ATTEMPTS hLA t₀ π P starts surr W_tree F_uncut hF0 hFadd hFtsum
      x' ∅ hfresh (initSlotMemo n) ρ₀
  rw [← huncut_eq, ← avg_equiv eR0.symm]
  refine avg_mono fun R0 ↦ ?_
  rw [← havg_t R0]
  exact avg_mono fun t ↦ hstep1 R0 t

/-- **Run-2 Master Clean-Window Bridge**:
For fixed `b`, `π` (`PermGood π 18`), `P` (`GoodP P`), `starts`, `surr`, `t₀`,
`W_tree := treeHw b π P starts surr t₀`, an `OnlyValidSign b` program `x`,
and any deterministic non-programming classical post-processor `post : α → QComp (mixSpec ...) U U Bool`
computing `g t a : Bool` on every `t` consistent with `W_tree`, the square-root probability over
uniform `(R0, t : ConsistentT W_tree)` that `x` produces `a` with `g t a = true` is bounded by
`evalRun b cfgClean triesBound ATTEMPTS` with leaf functional `F_clean` (zero on `none`, `post a = true`
weight on `some a`) plus the four explicit square-root cut errors! -/
theorem window_clean_bound (b : Fin (H + 1)) {n m : ℕ} {α : Type}
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (hπ : PermGood π 18)
    (P : Fin n → Word) (hP : GoodP P) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (x : QComp (spec (Rpm m) n) U U α) (hvalid : OnlyValidSign b x) (q s : ℕ)
    (hq : IFreeM.IsChargeBound x (charge directPort) q)
    (hs : IFreeM.IsChargeBound x (charge signPort) s)
    (post : α → QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U Bool)
    (g : Triple QuantumBridge.X QuantumBridge.Z → α → Bool)
    (hpost_ports : ∀ a, OnlyPorts (NoProgPort (X := QuantumBridge.X) (Z := QuantumBridge.Z) (m := m)) (post a))
    (hpost_det : ∀ t : ConsistentT QuantumBridge.X QuantumBridge.Z (treeHw b π P starts surr t₀),
      ∀ a, DetOn (m := m) t.val m0 (post a) (g t.val a)) :
    let _ : MeasurableSpace α := ⊤
    let W_tree := treeHw b π P starts surr t₀
    let ρ₀ : SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) :=
      (SubState.basis ()).prod (initAt W_tree)
    let x' := memoAbort x (fun _ ↦ none)
    let L := Spec.Gen.triesBound
    let T_tot := hwGrade W_tree + 6 * m * q + 3 * s * ATTEMPTS
    let F_clean : Option α → SlotMemo n →
        SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞ :=
      fun oa _ σ ↦ match oa with
        | none => 0
        | some a =>
            wt (A := QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
              (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments (post a)).post σ ⟨U, ⟨rfl, true⟩⟩)
    (avg fun R0 : Fin n → Idx → Msg → Word ↦
      avg fun t : ConsistentT QuantumBridge.X QuantumBridge.Z W_tree ↦
        (runtimeOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t.val π))))
          (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t.val π))).sign).evalDist₂
          .instruments x (SubState.basis ()) {a | g t.val a = true}) ^ (2⁻¹ : ℝ) ≤
      evalRun (m := m) b cfgClean L ATTEMPTS t₀ π P starts surr W_tree F_clean x' (initSlotMemo n) ρ₀ ^ (2⁻¹ : ℝ) +
      (((L : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ * ((hwGrade W_tree : ℝ≥0∞) + ((6 * m * q : ℕ) : ℝ≥0∞))) ^ (2⁻¹ : ℝ) +
       ((s * L : ℝ≥0∞) * (((36 * T_tot : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ^ (2⁻¹ : ℝ) +
       ((s * L : ℝ≥0∞) * (((2 * T_tot : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ^ (2⁻¹ : ℝ) +
       ((((hwGrade W_tree : ℝ≥0∞) + ((6 * m * q + s * L : ℕ) : ℝ≥0∞)) * (Spec.Gen.codeWords : ℝ≥0∞)⁻¹ +
         (s : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ)) := by
  dsimp only
  let W_tree := treeHw b π P starts surr t₀
  let ρ₀ : SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) :=
    (SubState.basis ()).prod (initAt W_tree)
  let x' := memoAbort x (fun _ ↦ none)
  let L := Spec.Gen.triesBound
  let postOpt : Option α → QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U Bool
    | none => IFreeM.pure ⟨rfl, true⟩
    | some a => post a
  let F_uncut : Option α → SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞ :=
    fun oa σ ↦ wt (A := QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
      (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments (postOpt oa)).post σ ⟨U, ⟨rfl, true⟩⟩)
  let F_clean : Option α → SlotMemo n →
      SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞ :=
    fun oa _ σ ↦ match oa with
      | none => 0
      | some a =>
          wt (A := QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
            (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments (post a)).post σ ⟨U, ⟨rfl, true⟩⟩)
  have hF_tw : ∀ oa (_sm : SlotMemo n), TwinCompat (F_uncut oa) := fun oa _ ↦ by
    let d_run : DSubInstrument (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
        (Σ u, QuantumComp₂.Leaf U Bool u) (fun q ↦ q.1 × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)) :=
      (mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments (postOpt oa)
    let d0 := leafInst d_run
    have heq : F_uncut oa = fun σ ↦ wt (d0.post σ true) := funext fun σ ↦ by
      dsimp only [F_uncut, d0]; rw [post_leafInst]; rfl
    rw [heq]
    exact twinCompat_branch_wt d0 true
  have hF_le : ∀ oa (_sm : SlotMemo n) σ, F_uncut oa σ ≤ wt σ := fun oa _ σ ↦ by
    let d_run : DSubInstrument (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
        (Σ u, QuantumComp₂.Leaf U Bool u) (fun q ↦ q.1 × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)) :=
      (mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments (postOpt oa)
    let d0 := leafInst d_run
    have heq : F_uncut oa σ = wt (d0.post σ true) := by dsimp only [F_uncut, d0]; rw [post_leafInst]; rfl
    rw [heq]
    exact (le_tsum (fun b ↦ wt (d0.post σ b)) true).trans (tsum_wt_post_le d0 σ)
  have hL160 : L ≤ 2 ^ 160 := by norm_num [L, Spec.Gen.triesBound]
  have hLA : L ≤ ATTEMPTS := by norm_num [L, Spec.Gen.triesBound, ATTEMPTS]
  have hle_uncut := window_clean_bound_hle_uncut b t₀ π P starts surr x hvalid post g hpost_ports hpost_det
  have h4cut := evalRun_uncut_to_clean_bound b L ATTEMPTS hL160 hLA t₀ π hπ P hP starts surr W_tree
    (fun oa _ σ ↦ F_uncut oa σ) hF_tw hF_le x q s hq hs
  have hclean_eq : evalRun (m := m) b cfgClean L ATTEMPTS t₀ π P starts surr W_tree (fun oa _ σ ↦ F_uncut oa σ)
      x' (initSlotMemo n) ρ₀ =
      evalRun (m := m) b cfgClean L ATTEMPTS t₀ π P starts surr W_tree F_clean x' (initSlotMemo n) ρ₀ :=
    evalRun_clean_memoAbort_congr_some b L ATTEMPTS t₀ π P starts surr W_tree
      (fun oa _ σ ↦ F_uncut oa σ) F_clean (fun _ _ _ ↦ rfl) x (fun _ ↦ none) (initSlotMemo n) ρ₀
  refine (ENNReal.rpow_le_rpow hle_uncut (by norm_num)).trans (h4cut.trans ?_)
  rw [hclean_eq]
  refine add_le_add le_rfl (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
  exact add_le_add le_rfl (mul_le_mul_right qFail_pow_triesBound_le _)

end WindowCleanMaster

end leanXMSS.QuantumGame.Xmss.WindowCuts
