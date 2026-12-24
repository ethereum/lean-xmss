module

public import Proof.Quantum.Xmss.CompileBridge
public import Proof.Quantum.Hybrid.ViewBy
public import Proof.Qrpm.Parallel.Difference

@[expose] public section

/-!
# Polymorphic lazy sampling and view bounds on `mixR`

Establishes adaptive coordinate-disclosure (`Lazy`, `ViewByOn`) and averaged hidden-mass / leaf-hit
bounds for programs running on `mixR X Z m₀`, completely polymorphically in `{X Z S M' D}` so
that elaboration never inspects concrete Keccak types:

1. **Lazy preservation on `mixR`** (`labHw_subset_of_mixKraus2_ne_zero`, `lazy_queryStep_mixR`,
   `lazy_and_viewOn_bind`, `lazy_and_viewOn_bind_progOnly`, `lazy_and_viewOn_compileMixAux`):
   every non-program port of `mixR` preserves `Lazy` and monotonicity of the recorded-coordinate
   label `labHw r = r.2.2.1`, while a two-phase signing block
   (`phase1 ;; mixRec T₀ ;; mixProgList (entries v) ;; pure (ans v)`) preserves `Lazy` and
   `ViewByOn` on all non-program ports whenever `entries v` and `ans v` depend on `v` only on `T₀`.
2. **Averaged lane and read mass bounds** (`uavg_mixLaneMassOn_le`, `uavg_mixReadMass_le`): applies
   `Hybrid.Graded.sum_queryWeight_view_le_on` for each active lane of a class of ports and on read
   ports, discharging
   the `μ` and `ν` hypotheses of `Difference.uavg_win_mix1R_le_total`.
3. **Leaf guessing bound** (`uavg_leaf_hit_le`): on any `Lazy` leaf family, guessing an unrecorded
   coordinate of `v` succeeds with averaged probability at most `δ`.
-/

open IPFunctor Matrix MeasureTheory
open scoped ENNReal Kronecker Classical ComplexOrder

namespace leanXMSS.QuantumGame.Xmss.LazyMix

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
open _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly _root_.Quantum.Parallel
open leanXMSS.QuantumGame.Parallel
open leanXMSS.QuantumGame.Parallel.Qrpm.Round
open leanXMSS.QuantumGame.Xmss.Schedule
open leanXMSS.QuantumGame.Xmss.MixBridge
open leanXMSS.QuantumGame.Xmss.CompileBridge

section PolyLazy

variable {X Z S M' : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M']
  {D : S → Type} [∀ s, Fintype (D s)] [∀ s, DecidableEq (D s)]


/-- The recorded coordinate set carried in `HwReg X Z (Finset S × M')`. -/
def labHw (r : HwReg X Z (Finset S × M')) : Finset S := r.2.2.1

/-- Product label reading `labHw` from the second factor of `A × (mixR X Z m₀).D`. -/
abbrev labMix (m₀ : Finset S × M') (A : Type*) (p : A × (mixR X Z m₀).D) : Finset S := labHw p.2

/-- A `mixSpec` port is a parallel quantum sublayer port. -/
def isLayerPort : (mixSpec X Z S M').Port → Prop
  | .inr _ => True
  | .inl _ => False

/-- A `mixSpec` port is a classical sponge read port (`readH`, `readK`, `readK'`). -/
def isReadPort : (mixSpec X Z S M').Port → Prop
  | .inl (.inl (.inl (.inr _))) => True
  | _ => False

/-- A `mixSpec` port is not a `program` port (i.e. it is a layer, sponge, read, or rec port). -/
def isNonProgPort : (mixSpec X Z S M').Port → Prop
  | .inl (.inl (.inr _)) => False
  | _ => True

/-- Every read port's memory update is monotone in the `Finset S` coordinate set. -/
def ReadUpdMono : (mixSpec X Z S M').Port → Prop
  | .inl (.inl (.inl (.inr c))) => ReadMono (fun p : Hw X Z × (Finset S × M') ↦ p.2.1) c
  | _ => True

instance : DecidablePred (isLayerPort (X := X) (Z := Z) (S := S) (M' := M')) := fun i ↦ by
  cases i <;> unfold isLayerPort <;> infer_instance

instance : DecidablePred (isReadPort (X := X) (Z := Z) (S := S) (M' := M')) := fun i ↦ by
  rcases i with (((_ | _) | _) | _) | _ <;> unfold isReadPort <;> infer_instance

instance : DecidablePred (isNonProgPort (X := X) (Z := Z) (S := S) (M' := M')) := fun i ↦ by
  rcases i with ((_ | _) | _) | _ <;> unfold isNonProgPort <;> infer_instance

private theorem matrix_tsum_apply {ι A B : Type*} (f : ι → Matrix A B ℂ)
    (hf : Summable f) (a : A) (b : B) : (∑' i, f i) a b = ∑' i, f i a b :=
  ((Pi.hasSum.mp (Pi.hasSum.mp hf.hasSum a)) b).tsum_eq.symm

/-- Monotonicity of `totalWeight` under a `ForallQueries` inequality on `callInput`. -/
theorem totalWeight_le_of_forallQueries {sp : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime sp)
    {Y : QReg → Type} {A : QReg}
    {w₁ w₂ : ∀ i, Matrix (sp.In i × R.D) (sp.In i × R.D) ℂ → ℝ≥0∞}
    {x : QuantumComp LocalSig.instruments sp Y A} {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (h : R.ForallQueries .instruments (fun i E σ ↦ w₁ i (MatrixMap.traceRight _ E σ) ≤
      w₂ i (MatrixMap.traceRight _ E σ)) x ρ) :
    R.totalWeight .instruments w₁ x ρ ≤ R.totalWeight .instruments w₂ x ρ := by
  have hqw : ∀ (j : ℕ), R.queryWeight .instruments w₁ x ρ j ≤ R.queryWeight .instruments w₂ x ρ j := by
    intro j
    induction x using QuantumComp.inductionOn generalizing j with
    | pure _ _ => simp only [QuantumRuntime.queryWeight_pure]; exact le_rfl
    | primBind _ o next ih =>
        simp only [QuantumRuntime.queryWeight_primBind]
        exact tsum_le_tsum fun b ↦ ih b (h b) j
    | queryBind _ i E ℓ next ih =>
        cases j with
        | zero =>
            simp only [QuantumRuntime.queryWeight_queryBind_zero]
            exact h.1
        | succ j =>
            simp only [QuantumRuntime.queryWeight_queryBind_succ]
            exact tsum_le_tsum fun r ↦ ih r (h.2 r) j
  exact tsum_le_tsum hqw

/-- Combining two `ForallQueries` properties by conjunction. -/
theorem forallQueries_and {sp : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime sp)
    {P Q : ∀ i : sp.Port, (E : QReg) → Matrix ((sp.In i × R.D) × E) ((sp.In i × R.D) × E) ℂ → Prop}
    {Y : QReg → Type} {A : QReg} {x : QuantumComp LocalSig.instruments sp Y A}
    {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hP : R.ForallQueries .instruments P x ρ) (hQ : R.ForallQueries .instruments Q x ρ) :
    R.ForallQueries .instruments (fun i E σ ↦ P i E σ ∧ Q i E σ) x ρ := by
  induction x using QuantumComp.inductionOn with
  | pure _ _ => trivial
  | primBind _ o next ih => exact fun b ↦ ih b (hP b) (hQ b)
  | queryBind _ i E ℓ next ih => exact ⟨⟨hP.1, hQ.1⟩, fun r ↦ ih r (hP.2 r) (hQ.2 r)⟩

/-! ## Monotonicity of `labHw` under `mixKraus2` -/

/-- Every nonzero matrix entry of a `mixR` Kraus operator with `ReadUpdMono i` never shrinks
`labHw`. -/
theorem labHw_subset_of_mixKraus2_ne_zero (m₀ : Finset S × M') (i : (mixSpec X Z S M').Port)
    (hmono : ReadUpdMono i) (r : (mixSpec X Z S M').Result i)
    (o : (mixSpec X Z S M').Out i) (d' : HwReg X Z (Finset S × M'))
    (j : (mixSpec X Z S M').In i) (d : HwReg X Z (Finset S × M'))
    (h : mixKraus2 X Z S M' m₀ i r (o, d') (j, d) ≠ 0) :
    labHw d ⊆ labHw d' := by
  rcases i with (((i | c) | c) | T) | b
  · cases i with
    | h =>
        have heq := congrArg Prod.snd (hwPort_ne_zero_snd _ h)
        exact (congrArg Prod.fst heq).symm.subset
    | k =>
        have heq := congrArg Prod.snd (hwPort_ne_zero_snd _ h)
        exact (congrArg Prod.fst heq).symm.subset
    | k' =>
        have heq := congrArg Prod.snd (hwPort_ne_zero_snd _ h)
        exact (congrArg Prod.fst heq).symm.subset
  · exact hwReadKraus_ne_zero_label (lab := fun p : Hw X Z × (Finset S × M') ↦ p.2.1) c hmono r h
  · have heq := hwProgKraus_ne_zero_snd c r h
    exact (congrArg (fun p : Hw X Z × (Finset S × M') ↦ p.2.1) heq).symm.subset
  · have heq := recKraus_ne_zero (u := j) (u' := o) (s := d) (s' := d') h
    have h1 := congrArg (fun p : Hw X Z × (Finset S × M') ↦ p.2.1) heq
    dsimp only [labHw] at h1 ⊢
    rw [h1]
    exact Finset.subset_union_left
  · have heq := congrArg Prod.snd (hwPort_ne_zero_snd _ h)
    exact (congrArg Prod.fst heq).symm.subset

/-- A `rec T` Kraus entry outputs a state whose `labHw` contains `T`. -/
theorem subset_labHw_of_recKraus_ne_zero (m₀ : Finset S × M') (T : Finset S)
    (r : (mixSpec X Z S M').Result (.inl (.inr T)))
    (o : (mixSpec X Z S M').Out (.inl (.inr T))) (d' : HwReg X Z (Finset S × M'))
    (j : (mixSpec X Z S M').In (.inl (.inr T))) (d : HwReg X Z (Finset S × M'))
    (h : mixKraus2 X Z S M' m₀ (.inl (.inr T)) r (o, d') (j, d) ≠ 0) :
    T ⊆ labHw d' := by
  have heq := recKraus_ne_zero (u := j) (u' := o) (s := d) (s' := d') h
  have h1 := congrArg (fun p : Hw X Z × (Finset S × M') ↦ p.2.1) heq
  dsimp only [labHw] at h1 ⊢
  rw [h1]
  exact Finset.subset_union_right

theorem suppAt_conj_of_mono {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {labA : α → Finset S} {labB : β → Finset S} (K : Matrix β α ℂ)
    (hmono : ∀ b a, K b a ≠ 0 → labA a ⊆ labB b) {T : Finset S}
    {ρ : Matrix α α ℂ} (hρ : SuppAt labA T ρ) :
    SuppAt labB T (MatrixMap.conj K ρ) := by
  intro b₁ b₂ hne
  simp only [MatrixMap.conj_apply, Matrix.mul_apply, conjTranspose_apply] at hne
  obtain ⟨a₂, _, ha₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hk2 : K b₂ a₂ ≠ 0 := fun h ↦ ha₂ (by simp [h])
  have hsum : ∑ a₁, K b₁ a₁ * ρ a₁ a₂ ≠ 0 := fun h ↦ ha₂ (by simp [h])
  obtain ⟨a₁, _, ha₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  exact ⟨(hρ a₁ a₂ (right_ne_zero_of_mul ha₁)).1.trans (hmono b₁ a₁ (left_ne_zero_of_mul ha₁)),
    (hρ a₁ a₂ (right_ne_zero_of_mul ha₁)).2.trans (hmono b₂ a₂ hk2)⟩

theorem suppAt_frame_local (m₀ : Finset S × M') {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (Φ : MatrixMap A B) {T : Finset S}
    {ρ : Matrix (A × (mixR X Z m₀).D) (A × (mixR X Z m₀).D) ℂ}
    (hρ : SuppAt (labMix m₀ A) T ρ) :
    SuppAt (labMix m₀ B) T (Φ.amplify (mixR X Z m₀).D ρ) := by
  intro ⟨b₁, r₁⟩ ⟨b₂, r₂⟩ hne
  by_contra hnot
  have hzero : ρ.submatrix (·, r₁) (·, r₂) = 0 := by
    ext a₁ a₂
    by_contra h0
    exact hnot (hρ (a₁, r₁) (a₂, r₂) h0)
  apply hne
  rw [MatrixMap.amplify_apply, hzero, map_zero, Matrix.zero_apply]

theorem lazy_relabel_fst (m₀ : Finset S × M') {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (e : A ≃ B)
    {ρ : ((s : S) → D s) → Matrix (A × (mixR X Z m₀).D) (A × (mixR X Z m₀).D) ℂ}
    (hρ : Lazy (labMix m₀ A) ρ) :
    Lazy (labMix m₀ B) fun v ↦
      ((SubInstrument.relabel e).frame (mixR X Z m₀).D).branch () (ρ v) := by
  rw [show (fun v ↦ ((SubInstrument.relabel e).frame (mixR X Z m₀).D).branch () (ρ v)) =
      fun v ↦ ((SubInstrument.relabel e).branch ()).amplify (mixR X Z m₀).D (ρ v) from
    funext fun v ↦ by rw [DSubInstrument.branch_frame_apply]]
  exact lazy_amplify _ hρ

private theorem queryStep_mixR_eq (m₀ : Finset S × M') (i : (mixSpec X Z S M').Port)
    {A : QReg} (E : QReg)
    (ℓ : A.carrier ≃ ((mixSpec X Z S M').In i).carrier × E.carrier)
    (r : (mixSpec X Z S M').Result i)
    (ρ : Matrix (A × (mixR X Z m₀).D) (A × (mixR X Z m₀).D) ℂ) :
    ((mixR X Z m₀).queryStep i E ℓ).branch r ρ =
      (SubInstrument.relabel (queryEquivOut ((mixSpec X Z S M').Out i)
          (mixR X Z m₀).D E)).branch ()
        (((MatrixMap.conj (mixKraus2 X Z S M' m₀ i r)).amplify E.carrier)
          ((SubInstrument.relabel (queryEquivIn ℓ (mixR X Z m₀).D)).branch () ρ)) := by
  rw [QuantumRuntime.queryStep, SubInstrument.bind, DSubInstrument.branch_bind_unit,
    DSubInstrument.branch_bind_bind_unit_ret, LinearMap.comp_apply, LinearMap.comp_apply,
    DSubInstrument.branch_frame_apply, mixR_branch]
  rfl

/-- `mixR.queryStep` on any port with `ReadUpdMono i` preserves `Lazy`. -/
theorem lazy_queryStep_mixR (m₀ : Finset S × M') (i : (mixSpec X Z S M').Port)
    (hmono : ReadUpdMono i) {A : QReg} (E : QReg)
    (ℓ : A.carrier ≃ ((mixSpec X Z S M').In i).carrier × E.carrier)
    (r : (mixSpec X Z S M').Result i)
    {ρ : ((s : S) → D s) → Matrix (A × (mixR X Z m₀).D) (A × (mixR X Z m₀).D) ℂ}
    (hρ : Lazy (labMix m₀ A) ρ) :
    Lazy (labMix m₀ ((mixSpec X Z S M').Out i × E)) fun v ↦
      ((mixR X Z m₀).queryStep i E ℓ).branch r (ρ v) := by
  simp_rw [queryStep_mixR_eq m₀ i E ℓ r]
  refine lazy_relabel (queryEquivOut ((mixSpec X Z S M').Out i) (mixR X Z m₀).D E)
    (fun _ ↦ rfl) ?_
  have h1 : Lazy (fun p : ((mixSpec X Z S M').In i × (mixR X Z m₀).D) × E ↦ labHw p.1.2)
      (fun v ↦ (SubInstrument.relabel (queryEquivIn ℓ (mixR X Z m₀).D)).branch () (ρ v)) :=
    lazy_relabel (queryEquivIn ℓ (mixR X Z m₀).D) (fun _ ↦ rfl) hρ
  have hlm : LazyMap (labMix m₀ ((mixSpec X Z S M').In i))
      (labMix m₀ ((mixSpec X Z S M').Out i)) ∅
      (fun _ : (s : S) → D s ↦ MatrixMap.conj (mixKraus2 X Z S M' m₀ i r)) :=
    lazyMap_conj
      (labA := labMix m₀ ((mixSpec X Z S M').In i))
      (labB := labMix m₀ ((mixSpec X Z S M').Out i))
      (T := ∅)
      (fun _ ↦ mixKraus2 X Z S M' m₀ i r)
      (fun _ (b : ((mixSpec X Z S M').Out i).carrier × (mixR X Z m₀).D.carrier)
             (a : ((mixSpec X Z S M').In i).carrier × (mixR X Z m₀).D.carrier) h ↦
        labHw_subset_of_mixKraus2_ne_zero m₀ i hmono r b.1 b.2 a.1 a.2 h)
      (fun _ _ _ _ _ _ ↦ rfl)
  exact lazyMap_amplify hlm E.carrier _ h1 (fun _ ↦ suppAt_empty _ _)

theorem suppAt_queryStep_mixR (m₀ : Finset S × M') (i : (mixSpec X Z S M').Port)
    (hmono : ReadUpdMono i) {A : QReg} (E : QReg)
    (ℓ : A.carrier ≃ ((mixSpec X Z S M').In i).carrier × E.carrier)
    (r : (mixSpec X Z S M').Result i) {T : Finset S}
    {ρ : Matrix (A × (mixR X Z m₀).D) (A × (mixR X Z m₀).D) ℂ}
    (hρ : SuppAt (labMix m₀ A) T ρ) :
    SuppAt (labMix m₀ ((mixSpec X Z S M').Out i × E)) T
      (((mixR X Z m₀).queryStep i E ℓ).branch r ρ) := by
  rw [queryStep_mixR_eq m₀ i E ℓ r]
  intro ⟨⟨o₁, e₁⟩, d₁⟩ ⟨⟨o₂, e₂⟩, d₂⟩ hne
  have hne' : (MatrixMap.conj (mixKraus2 X Z S M' m₀ i r)
      (((SubInstrument.relabel (queryEquivIn ℓ (mixR X Z m₀).D)).branch () ρ).submatrix
        (·, e₁) (·, e₂))) (o₁, d₁) (o₂, d₂) ≠ 0 := by
    erw [SubInstrument.relabel_branch_apply, submatrix_apply, MatrixMap.amplify_apply] at hne
    exact hne
  have hsub : SuppAt (labMix m₀ ((mixSpec X Z S M').In i)) T
      (((SubInstrument.relabel (queryEquivIn ℓ (mixR X Z m₀).D)).branch () ρ).submatrix
        (·, e₁) (·, e₂)) := by
    intro ⟨a₁, r₁⟩ ⟨a₂, r₂⟩ h0
    simp only [submatrix_apply, SubInstrument.relabel_branch_apply] at h0
    exact hρ _ _ h0
  exact suppAt_conj_of_mono (labB := labMix m₀ ((mixSpec X Z S M').Out i))
    (mixKraus2 X Z S M' m₀ i r)
    (fun ⟨o, d'⟩ ⟨j, d⟩ h ↦ labHw_subset_of_mixKraus2_ne_zero m₀ i hmono r o d' j d h)
    hsub (o₁, d₁) (o₂, d₂) hne'

/-- Every branch of `queryStep (.inl (.inr T₀))` produces an operator supported above `T₀`. -/
theorem suppAt_queryStep_rec_mixR (m₀ : Finset S × M') (T₀ : Finset S)
    {A : QReg} (E : QReg)
    (ℓ : A.carrier ≃ ((mixSpec X Z S M').In (.inl (.inr T₀))).carrier × E.carrier)
    (r : (mixSpec X Z S M').Result (.inl (.inr T₀)))
    (ρ : Matrix (A × (mixR X Z m₀).D) (A × (mixR X Z m₀).D) ℂ) :
    SuppAt (labMix m₀ ((mixSpec X Z S M').Out (.inl (.inr T₀)) × E)) T₀
      (((mixR X Z m₀).queryStep (.inl (.inr T₀)) E ℓ).branch r ρ) := by
  rw [queryStep_mixR_eq m₀ (.inl (.inr T₀)) E ℓ r]
  intro ⟨⟨o₁, e₁⟩, d₁⟩ ⟨⟨o₂, e₂⟩, d₂⟩ hne
  have hne' : (MatrixMap.conj (mixKraus2 X Z S M' m₀ (.inl (.inr T₀)) r)
      (((SubInstrument.relabel (queryEquivIn ℓ (mixR X Z m₀).D)).branch () ρ).submatrix
        (·, e₁) (·, e₂))) (o₁, d₁) (o₂, d₂) ≠ 0 := by
    erw [SubInstrument.relabel_branch_apply, submatrix_apply, MatrixMap.amplify_apply] at hne
    exact hne
  simp only [MatrixMap.conj_apply, Matrix.mul_apply, conjTranspose_apply] at hne'
  obtain ⟨a₂, _, ha₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
  have hk2 : mixKraus2 X Z S M' m₀ (.inl (.inr T₀)) r (o₂, d₂) a₂ ≠ 0 :=
    star_ne_zero.mp (right_ne_zero_of_mul ha₂)
  have hsum : ∑ a₁, mixKraus2 X Z S M' m₀ (.inl (.inr T₀)) r (o₁, d₁) a₁ * _ ≠ 0 :=
    left_ne_zero_of_mul ha₂
  obtain ⟨a₁, _, ha₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  exact ⟨subset_labHw_of_recKraus_ne_zero m₀ T₀ r o₁ d₁ a₁.1 a₁.2 (left_ne_zero_of_mul ha₁),
    subset_labHw_of_recKraus_ne_zero m₀ T₀ r o₂ d₂ a₂.1 a₂.2 hk2⟩

private theorem lazy_callInput_mixR (m₀ : Finset S × M') {A I E : QReg}
    (ℓ : A.carrier ≃ I.carrier × E.carrier)
    {ρ : ((s : S) → D s) → Matrix (A × (mixR X Z m₀).D) (A × (mixR X Z m₀).D) ℂ}
    (hρ : Lazy (labMix m₀ A) ρ) :
    Lazy (labMix m₀ I) fun v ↦ callInput (D := (mixR X Z m₀).D.carrier) ℓ (ρ v) :=
  lazy_traceRight (lab := labMix m₀ I)
    (lazy_relabel (queryEquivIn ℓ (mixR X Z m₀).D) (fun _ ↦ rfl) hρ)

private theorem suppAt_callInput_mixR (m₀ : Finset S × M') {A I E : QReg}
    (ℓ : A.carrier ≃ I.carrier × E.carrier) {T : Finset S}
    {σ : Matrix (A × (mixR X Z m₀).D) (A × (mixR X Z m₀).D) ℂ}
    (hσ : SuppAt (labMix m₀ A) T σ) :
    SuppAt (labMix m₀ I) T (callInput (D := (mixR X Z m₀).D.carrier) ℓ σ) := by
  refine suppAt_traceRight (lab := labMix m₀ I) fun a b hab ↦ ?_
  simp only [SubInstrument.relabel_branch_apply, submatrix_apply] at hab
  exact hσ _ _ hab

/-! ## `Lazy` and `ViewByOn` on `mixR` for `const`, `bind`, `progOnly`, and `compileMixAux` -/

/-- A `v`-independent program whose ports satisfy `ReadUpdMono` preserves `Lazy` on every leaf and
matches `ViewBy` on every call `j`. -/
theorem lazy_and_view_of_const (m₀ : Finset S × M') {Y : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments (mixSpec X Z S M') Y A)
    (hmono : OnlyPorts ReadUpdMono x)
    {ρ : ((s : S) → D s) → Matrix (A × (mixR X Z m₀).D) (A × (mixR X Z m₀).D) ℂ}
    (hρ : Lazy (labMix m₀ A) ρ) :
    (∀ q : Σ u, Y u, Lazy (labMix m₀ q.1) fun v ↦
        ((mixR X Z m₀).run .instruments x).branch q (ρ v)) ∧
    (∀ j, ViewBy (mixR X Z m₀) .instruments labHw (fun _ ↦ x) ρ j) := by
  induction x using QuantumComp.inductionOn with
  | pure B y =>
      refine ⟨fun q ↦ ?_, fun j T v v' _ C _ ↦ ?_⟩
      · rw [QuantumRuntime.run_pure]
        by_cases hq : q = ⟨B, y⟩
        · subst hq
          intro a b v v' hagree
          simp only [DSubInstrument.branch_ret_self, LinearMap.id_apply]
          exact hρ a b v v' hagree
        · intro a b v v' _
          simp only [DSubInstrument.branch_ret_of_ne _ hq, LinearMap.zero_apply]
      · rw [QuantumRuntime.queryWeight_pure, QuantumRuntime.queryWeight_pure]
  | primBind B o next ih =>
      rcases o with ⟨Ω, nextO, ins⟩
      have hbr (ω : Ω) : Lazy (labMix m₀ (nextO ω)) fun v ↦
          (ins.frame (mixR X Z m₀).D).branch ω (ρ v) := by
        have h := lazy_amplify (ins.branch ω) hρ
        simpa only [DSubInstrument.branch_frame_apply] using h
      have hih (ω : Ω) := ih ω (hmono ⟨ω⟩) (hbr ω)
      refine ⟨fun q ↦ ?_, fun j T v v' hagree C hC ↦ ?_⟩
      · intro a b v v' hagree
        dsimp only
        rw [QuantumRuntime.run_primBind, DSubInstrument.branch_bind_apply,
          DSubInstrument.branch_bind_apply]
        have hsum (u : (s : S) → D s) :
            Summable fun ω ↦ (((mixR X Z m₀).run .instruments (next ω)).branch q)
              ((ins.frame (mixR X Z m₀).D).branch ω (ρ u)) :=
          ((ins.frame (mixR X Z m₀).D).isCPTNIFamily.comp_eval
            (fun ω ↦ ((mixR X Z m₀).run .instruments (next ω)).isCPTNIFamily) q).summable_apply (ρ u)
        dsimp only [LocalSig.Interp.instruments]
        rw [matrix_tsum_apply _ (hsum v), matrix_tsum_apply _ (hsum v')]
        exact tsum_congr fun ω ↦ (hih ω).1 q a b v v' hagree
      · simp only [QuantumRuntime.queryWeight_primBind, LocalSig.Interp.instruments]
        exact tsum_congr fun ω ↦ (hih ω).2 j T v v' hagree C hC
  | queryBind B i E ℓ next ih =>
      have hbr (r : (mixSpec X Z S M').Result i) :
          Lazy (labMix m₀ ((mixSpec X Z S M').Out i × E)) fun v ↦
            ((mixR X Z m₀).queryStep i E ℓ).branch r (ρ v) :=
        lazy_queryStep_mixR m₀ i hmono.1 E ℓ r hρ
      have hih (r : (mixSpec X Z S M').Result i) := ih r (hmono.2 ⟨r⟩) (hbr r)
      refine ⟨fun q ↦ ?_, fun j T v v' hagree C hC ↦ ?_⟩
      · intro a b v v' hagree
        dsimp only
        rw [QuantumRuntime.run_queryBind, DSubInstrument.branch_bind_apply,
          DSubInstrument.branch_bind_apply]
        have hsum (u : (s : S) → D s) :
            Summable fun r ↦ (((mixR X Z m₀).run .instruments (next r)).branch q)
              (((mixR X Z m₀).queryStep i E ℓ).branch r (ρ u)) :=
          (((mixR X Z m₀).queryStep i E ℓ).isCPTNIFamily.comp_eval
            (fun r ↦ ((mixR X Z m₀).run .instruments (next r)).isCPTNIFamily) q).summable_apply (ρ u)
        dsimp only [LocalSig.Interp.instruments]
        rw [matrix_tsum_apply _ (hsum v), matrix_tsum_apply _ (hsum v')]
        exact tsum_congr fun r ↦ (hih r).1 q a b v v' hagree
      · cases j with
        | zero =>
            simp only [QuantumRuntime.queryWeight_queryBind_zero]
            exact diagMass_eq_of_label (labMix m₀ ((mixSpec X Z S M').In i)) T (C i) (hC i)
              fun p q hpq ↦ lazy_callInput_mixR m₀ ℓ hρ p q v v' (hagree.mono hpq)
        | succ j =>
            simp only [QuantumRuntime.queryWeight_queryBind_succ]
            exact tsum_congr fun r ↦ (hih r).2 j T v v' hagree C hC

/-- A `v`-independent program with `ReadUpdMono` preserves `SuppAt`. -/
theorem suppAt_of_const (m₀ : Finset S × M') {Y : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments (mixSpec X Z S M') Y A)
    (hmono : OnlyPorts ReadUpdMono x) {T : Finset S}
    {ρ : Matrix (A × (mixR X Z m₀).D) (A × (mixR X Z m₀).D) ℂ}
    (hρ : SuppAt (labMix m₀ A) T ρ) (q : Σ u, Y u) :
    SuppAt (labMix m₀ q.1) T (((mixR X Z m₀).run .instruments x).branch q ρ) := by
  induction x using QuantumComp.inductionOn with
  | pure B y =>
      rw [QuantumRuntime.run_pure]
      by_cases hq : q = ⟨B, y⟩
      · subst hq
        intro a b hab
        rw [DSubInstrument.branch_ret_self, LinearMap.id_apply] at hab
        exact hρ a b hab
      · intro a b hab
        rw [DSubInstrument.branch_ret_of_ne _ hq, LinearMap.zero_apply] at hab
        exact absurd rfl hab
  | primBind B o next ih =>
      rcases o with ⟨Ω, nextO, ins⟩
      rw [QuantumRuntime.run_primBind, DSubInstrument.branch_bind_apply]
      have hsum : Summable fun ω ↦ (((mixR X Z m₀).run .instruments (next ω)).branch q)
          ((ins.frame (mixR X Z m₀).D).branch ω ρ) :=
        ((ins.frame (mixR X Z m₀).D).isCPTNIFamily.comp_eval
          (fun ω ↦ ((mixR X Z m₀).run .instruments (next ω)).isCPTNIFamily) q).summable_apply ρ
      intro a b hne
      dsimp only [LocalSig.Interp.instruments] at hne
      rw [matrix_tsum_apply _ hsum] at hne
      obtain ⟨ω, hω⟩ : ∃ ω, (((mixR X Z m₀).run .instruments (next ω)).branch q)
          ((ins.frame (mixR X Z m₀).D).branch ω ρ) a b ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (by simp_rw [hall]; exact tsum_zero)
      have hbr : SuppAt (labMix m₀ (nextO ω)) T ((ins.frame (mixR X Z m₀).D).branch ω ρ) := by
        simpa only [DSubInstrument.branch_frame_apply] using suppAt_frame_local m₀ (ins.branch ω) hρ
      exact ih ω (hmono ⟨ω⟩) hbr a b hω
  | queryBind B i E ℓ next ih =>
      rw [QuantumRuntime.run_queryBind, DSubInstrument.branch_bind_apply]
      have hsum : Summable fun r ↦ (((mixR X Z m₀).run .instruments (next r)).branch q)
          (((mixR X Z m₀).queryStep i E ℓ).branch r ρ) :=
        (((mixR X Z m₀).queryStep i E ℓ).isCPTNIFamily.comp_eval
          (fun r ↦ ((mixR X Z m₀).run .instruments (next r)).isCPTNIFamily) q).summable_apply ρ
      intro a b hne
      dsimp only [LocalSig.Interp.instruments] at hne
      rw [matrix_tsum_apply _ hsum] at hne
      obtain ⟨r, hr⟩ : ∃ r, (((mixR X Z m₀).run .instruments (next r)).branch q)
          (((mixR X Z m₀).queryStep i E ℓ).branch r ρ) a b ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (by simp [hall])
      exact ih r (hmono.2 ⟨r⟩) (suppAt_queryStep_mixR m₀ i hmono.1 E ℓ r hρ) a b hr

/-- Helper: `queryWeight` of any `ReadUpdMono` program on a `SuppAt T₀` state vanishes at any
label `T` not containing `T₀`. -/
theorem queryWeight_zero_of_suppAt_not_sub (m₀ : Finset S × M') (T₀ : Finset S)
    {W' : QReg → Type} {B : QReg}
    (c : QuantumComp LocalSig.instruments (mixSpec X Z S M') W' B)
    (hmc : OnlyPorts ReadUpdMono c)
    (σ : Matrix (B × (mixR X Z m₀).D) (B × (mixR X Z m₀).D) ℂ)
    (hsσ : SuppAt (labMix m₀ B) T₀ σ) (j : ℕ) (T : Finset S) (hT : ¬T₀ ⊆ T)
    (C : ∀ i, Set ((mixSpec X Z S M').In i × (mixR X Z m₀).D))
    (hC : ∀ i p, p ∈ C i → labHw p.2 = T) :
    (mixR X Z m₀).queryWeight .instruments (fun i ↦ diagMass (C i)) c σ j = 0 := by
  induction c using QuantumComp.inductionOn generalizing j with
  | pure _ _ => exact QuantumRuntime.queryWeight_pure _ _ _ _ _
  | primBind _ o next ih =>
      rcases o with ⟨Ω, nextO, ins⟩
      rw [QuantumRuntime.queryWeight_primBind]
      refine tsum_eq_zero_iff.mpr fun ω ↦ ih ω (hmc ⟨ω⟩) _ ?_ j
      change SuppAt (labMix m₀ (nextO ω)) T₀ ((ins.frame (mixR X Z m₀).D).branch ω σ)
      simpa only [DSubInstrument.branch_frame_apply] using suppAt_frame_local m₀ (ins.branch ω) hsσ
  | queryBind _ i E ℓ next ih =>
      cases j with
      | zero =>
          rw [QuantumRuntime.queryWeight_queryBind_zero]
          exact diagMass_eq_zero_of_suppAt (labMix m₀ ((mixSpec X Z S M').In i)) T T₀ (C i) (hC i) hT
            (suppAt_callInput_mixR m₀ ℓ hsσ)
      | succ j =>
          rw [QuantumRuntime.queryWeight_queryBind_succ]
          exact tsum_eq_zero_iff.mpr fun r ↦ ih r (hmc.2 ⟨r⟩) _
            (suppAt_queryStep_mixR m₀ i hmc.1 E ℓ r hsσ) j

/-- **Bind composition for `Lazy` and `ViewByOn` on `mixR`**. -/
theorem lazy_and_viewOn_bind (m₀ : Finset S × M') {Y Z' : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments (mixSpec X Z S M') Y A)
    (hmono : OnlyPorts ReadUpdMono x)
    (k : ((s : S) → D s) → ∀ u, Y u → QuantumComp LocalSig.instruments (mixSpec X Z S M') Z' u)
    (hk : ∀ (u : QReg) (y : Y u)
        (σ : ((s : S) → D s) → Matrix (u × (mixR X Z m₀).D) (u × (mixR X Z m₀).D) ℂ),
        Lazy (labMix m₀ u) σ →
        (∀ q : Σ w, Z' w,
          Lazy (labMix m₀ q.1) fun v ↦ ((mixR X Z m₀).run .instruments (k v u y)).branch q (σ v)) ∧
        (∀ j, ViewByOn (mixR X Z m₀) .instruments isNonProgPort labHw (fun v ↦ k v u y) σ j))
    {ρ : ((s : S) → D s) → Matrix (A × (mixR X Z m₀).D) (A × (mixR X Z m₀).D) ℂ}
    (hρ : Lazy (labMix m₀ A) ρ) :
    (∀ q : Σ w, Z' w,
      Lazy (labMix m₀ q.1) fun v ↦
        ((mixR X Z m₀).run .instruments (QuantumComp.bind x (k v))).branch q (ρ v)) ∧
    (∀ j, ViewByOn (mixR X Z m₀) .instruments isNonProgPort labHw
        (fun v ↦ QuantumComp.bind x (k v)) ρ j) := by
  induction x using QuantumComp.inductionOn with
  | pure B y =>
      exact hk B y ρ hρ
  | primBind B o next ih =>
      rcases o with ⟨Ω, nextO, ins⟩
      have hbr (ω : Ω) : Lazy (labMix m₀ (nextO ω)) fun v ↦
          (ins.frame (mixR X Z m₀).D).branch ω (ρ v) := by
        have h := lazy_amplify (ins.branch ω) hρ
        simpa only [DSubInstrument.branch_frame_apply] using h
      have hih (ω : Ω) := ih ω (hmono ⟨ω⟩) (hbr ω)
      refine ⟨fun q ↦ ?_, fun j T v v' hagree C hC hP ↦ ?_⟩
      · intro a b v v' hagree
        dsimp only
        have hrun (u : (s : S) → D s) :
            (mixR X Z m₀).run .instruments (QuantumComp.bind (QuantumComp.primBind ⟨Ω, nextO, ins⟩ next) (k u)) =
              (ins.frame (mixR X Z m₀).D).bind fun ω ↦
                (mixR X Z m₀).run .instruments (QuantumComp.bind (next ω) (k u)) := by
          change (mixR X Z m₀).run .instruments
            (QuantumComp.primBind (o := ⟨Ω, nextO, ins⟩) fun ω ↦ (next ω).bind (k u)) = _
          exact QuantumRuntime.run_primBind (mixR X Z m₀) .instruments ⟨Ω, nextO, ins⟩ _
        rw [hrun v, hrun v', DSubInstrument.branch_bind_apply, DSubInstrument.branch_bind_apply]
        have hsum (u : (s : S) → D s) :
            Summable fun ω ↦ (((mixR X Z m₀).run .instruments (QuantumComp.bind (next ω) (k u))).branch q)
              ((ins.frame (mixR X Z m₀).D).branch ω (ρ u)) :=
          ((ins.frame (mixR X Z m₀).D).isCPTNIFamily.comp_eval
            (fun ω ↦ ((mixR X Z m₀).run .instruments (QuantumComp.bind (next ω) (k u))).isCPTNIFamily) q).summable_apply (ρ u)
        rw [matrix_tsum_apply _ (hsum v), matrix_tsum_apply _ (hsum v')]
        exact tsum_congr fun ω ↦ (hih ω).1 q a b v v' hagree
      · have hqw (u : (s : S) → D s) :
            (mixR X Z m₀).queryWeight .instruments (fun i ↦ diagMass (C i))
              (QuantumComp.bind (QuantumComp.primBind ⟨Ω, nextO, ins⟩ next) (k u)) (ρ u) j =
            ∑' ω : Ω, (mixR X Z m₀).queryWeight .instruments (fun i ↦ diagMass (C i))
              (QuantumComp.bind (next ω) (k u))
              ((ins.frame (mixR X Z m₀).D).branch ω (ρ u)) j := by
          change (mixR X Z m₀).queryWeight .instruments (fun i ↦ diagMass (C i))
            (QuantumComp.primBind (o := ⟨Ω, nextO, ins⟩) fun ω ↦ (next ω).bind (k u)) (ρ u) j = _
          rw [QuantumRuntime.queryWeight_primBind]
          rfl
        rw [hqw v, hqw v']
        exact tsum_congr fun ω ↦ (hih ω).2 j T v v' hagree C hC hP
  | queryBind B i E ℓ next ih =>
      have hbr (r : (mixSpec X Z S M').Result i) :
          Lazy (labMix m₀ ((mixSpec X Z S M').Out i × E)) fun v ↦
            ((mixR X Z m₀).queryStep i E ℓ).branch r (ρ v) :=
        lazy_queryStep_mixR m₀ i hmono.1 E ℓ r hρ
      have hih (r : (mixSpec X Z S M').Result i) := ih r (hmono.2 ⟨r⟩) (hbr r)
      refine ⟨fun q ↦ ?_, fun j T v v' hagree C hC hP ↦ ?_⟩
      · intro a b v v' hagree
        dsimp only
        have hrun (u : (s : S) → D s) :
            (mixR X Z m₀).run .instruments (QuantumComp.bind (QuantumComp.queryBind i E ℓ next) (k u)) =
              DSubInstrument.bind ((mixR X Z m₀).queryStep i E ℓ) fun r ↦
                (mixR X Z m₀).run .instruments (QuantumComp.bind (next r) (k u)) := by
          change (mixR X Z m₀).run .instruments
            (QuantumComp.queryBind i E ℓ fun r ↦ (next r).bind (k u)) = _
          exact QuantumRuntime.run_queryBind (mixR X Z m₀) .instruments i E ℓ _
        rw [hrun v, hrun v', DSubInstrument.branch_bind_apply, DSubInstrument.branch_bind_apply]
        have hsum (u : (s : S) → D s) :
            Summable fun r ↦ (((mixR X Z m₀).run .instruments (QuantumComp.bind (next r) (k u))).branch q)
              (((mixR X Z m₀).queryStep i E ℓ).branch r (ρ u)) :=
          (((mixR X Z m₀).queryStep i E ℓ).isCPTNIFamily.comp_eval
            (fun r ↦ ((mixR X Z m₀).run .instruments (QuantumComp.bind (next r) (k u))).isCPTNIFamily) q).summable_apply (ρ u)
        rw [matrix_tsum_apply _ (hsum v), matrix_tsum_apply _ (hsum v')]
        exact tsum_congr fun r ↦ (hih r).1 q a b v v' hagree
      · cases j with
        | zero =>
            have hqw (u : (s : S) → D s) :
                (mixR X Z m₀).queryWeight .instruments (fun i ↦ diagMass (C i))
                  (QuantumComp.bind (QuantumComp.queryBind i E ℓ next) (k u)) (ρ u) 0 =
                diagMass (C i) (callInput ℓ (mixR X Z m₀).D (ρ u)) := by
              change (mixR X Z m₀).queryWeight .instruments (fun i ↦ diagMass (C i))
                (QuantumComp.queryBind i E ℓ fun r ↦ (next r).bind (k u)) (ρ u) 0 = _
              rw [QuantumRuntime.queryWeight_queryBind_zero]
            rw [hqw v, hqw v']
            exact diagMass_eq_of_label (labMix m₀ ((mixSpec X Z S M').In i)) T (C i) (hC i)
              fun p q hpq ↦ lazy_callInput_mixR m₀ ℓ hρ p q v v' (hagree.mono hpq)
        | succ j =>
            have hqw (u : (s : S) → D s) :
                (mixR X Z m₀).queryWeight .instruments (fun i ↦ diagMass (C i))
                  (QuantumComp.bind (QuantumComp.queryBind i E ℓ next) (k u)) (ρ u) (j + 1) =
                ∑' r, (mixR X Z m₀).queryWeight .instruments (fun i ↦ diagMass (C i))
                  (QuantumComp.bind (next r) (k u))
                  (((mixR X Z m₀).queryStep i E ℓ).branch r (ρ u)) j := by
              change (mixR X Z m₀).queryWeight .instruments (fun i ↦ diagMass (C i))
                (QuantumComp.queryBind i E ℓ fun r ↦ (next r).bind (k u)) (ρ u) (j + 1) = _
              rw [QuantumRuntime.queryWeight_queryBind_succ]
            rw [hqw v, hqw v']
            exact tsum_congr fun r ↦ (hih r).2 j T v v' hagree C hC hP

/-- **Bind composition for a `v`-dependent `progOnly` prefix**. -/
theorem lazy_and_viewOn_bind_progOnly (m₀ : Finset S × M') (T₀ : Finset S) {Y Z' : QReg → Type}
    {A : QReg} (x : ((s : S) → D s) → QuantumComp LocalSig.instruments (mixSpec X Z S M') Y A)
    (hx_agree : ∀ v v', Agree T₀ v v' → x v = x v')
    (hx_prog : ∀ v, OnlyPorts (fun i ↦ ¬isNonProgPort i) (x v))
    (k : ((s : S) → D s) → ∀ u, Y u → QuantumComp LocalSig.instruments (mixSpec X Z S M') Z' u)
    (hmono_k : ∀ v u y, OnlyPorts ReadUpdMono (k v u y))
    (hk : ∀ (u : QReg) (y : Y u)
        (σ : ((s : S) → D s) → Matrix (u × (mixR X Z m₀).D) (u × (mixR X Z m₀).D) ℂ),
        Lazy (labMix m₀ u) σ → (∀ v, SuppAt (labMix m₀ u) T₀ (σ v)) →
        (∀ q : Σ w, Z' w,
          Lazy (labMix m₀ q.1) fun v ↦ ((mixR X Z m₀).run .instruments (k v u y)).branch q (σ v)) ∧
        (∀ j, ViewByOn (mixR X Z m₀) .instruments isNonProgPort labHw (fun v ↦ k v u y) σ j))
    {ρ : ((s : S) → D s) → Matrix (A × (mixR X Z m₀).D) (A × (mixR X Z m₀).D) ℂ}
    (hρ : Lazy (labMix m₀ A) ρ) (hsupp : ∀ v, SuppAt (labMix m₀ A) T₀ (ρ v)) :
    (∀ q : Σ w, Z' w,
      Lazy (labMix m₀ q.1) fun v ↦
        ((mixR X Z m₀).run .instruments (QuantumComp.bind (x v) (k v))).branch q (ρ v)) ∧
    (∀ j, ViewByOn (mixR X Z m₀) .instruments isNonProgPort labHw
        (fun v ↦ QuantumComp.bind (x v) (k v)) ρ j) := by
  have hmono_x (v : (s : S) → D s) : OnlyPorts ReadUpdMono (x v) := by
    have go : ∀ {B : QReg} (c : QuantumComp LocalSig.instruments (mixSpec X Z S M') Y B),
        OnlyPorts (fun i ↦ ¬isNonProgPort i) c → OnlyPorts ReadUpdMono c := fun c ↦ by
      induction c using QuantumComp.inductionOn with
      | pure _ _ => intro _; trivial
      | primBind _ _ _ ih => intro h b; exact ih b.1 (h b)
      | queryBind _ i _ _ _ ih =>
          intro h
          refine ⟨?_, fun r ↦ ih r.1 (h.2 r)⟩
          rcases i with ((_ | _) | _) | _
          · exact absurd trivial h.1
          · trivial
          · exact absurd trivial h.1
          · exact absurd trivial h.1
    exact go (x v) (hx_prog v)
  have hfixed : ∀ {B : QReg} (c : QuantumComp LocalSig.instruments (mixSpec X Z S M') Y B),
      OnlyPorts (fun i ↦ ¬isNonProgPort i) c →
      ∀ (σ : ((s : S) → D s) → Matrix (B × (mixR X Z m₀).D) (B × (mixR X Z m₀).D) ℂ),
        Lazy (labMix m₀ B) σ → (∀ v, SuppAt (labMix m₀ B) T₀ (σ v)) →
        (∀ q : Σ w, Z' w,
          Lazy (labMix m₀ q.1) fun v ↦
            ((mixR X Z m₀).run .instruments (QuantumComp.bind c (k v))).branch q (σ v)) ∧
        (∀ j, ViewByOn (mixR X Z m₀) .instruments isNonProgPort labHw
            (fun v ↦ QuantumComp.bind c (k v)) σ j) := by
    intro B c hc
    induction c using QuantumComp.inductionOn with
    | pure B y =>
        intro σ hσ hs
        exact hk B y σ hσ hs
    | primBind B o next ih =>
        intro σ hσ hs
        rcases o with ⟨Ω, nextO, ins⟩
        have hbr (ω : Ω) : Lazy (labMix m₀ (nextO ω)) fun v ↦
            (ins.frame (mixR X Z m₀).D).branch ω (σ v) := by
          have h := lazy_amplify (ins.branch ω) hσ
          simpa only [DSubInstrument.branch_frame_apply] using h
        have hsbr (ω : Ω) (v : (s : S) → D s) :
            SuppAt (labMix m₀ (nextO ω)) T₀ ((ins.frame (mixR X Z m₀).D).branch ω (σ v)) := by
          simpa only [DSubInstrument.branch_frame_apply] using suppAt_frame_local m₀ (ins.branch ω) (hs v)
        have hih (ω : Ω) := ih ω (hc ⟨ω⟩) _ (hbr ω) (hsbr ω)
        refine ⟨fun q ↦ ?_, fun j T v v' hagree C hC hP ↦ ?_⟩
        · intro a b v v' hagree
          dsimp only
          have hrun (u : (s : S) → D s) :
              (mixR X Z m₀).run .instruments (QuantumComp.bind (QuantumComp.primBind ⟨Ω, nextO, ins⟩ next) (k u)) =
                (ins.frame (mixR X Z m₀).D).bind fun ω ↦
                  (mixR X Z m₀).run .instruments (QuantumComp.bind (next ω) (k u)) := by
            change (mixR X Z m₀).run .instruments
              (QuantumComp.primBind (o := ⟨Ω, nextO, ins⟩) fun ω ↦ (next ω).bind (k u)) = _
            exact QuantumRuntime.run_primBind (mixR X Z m₀) .instruments ⟨Ω, nextO, ins⟩ _
          rw [hrun v, hrun v', DSubInstrument.branch_bind_apply, DSubInstrument.branch_bind_apply]
          have hsum (u : (s : S) → D s) :
              Summable fun ω ↦ (((mixR X Z m₀).run .instruments (QuantumComp.bind (next ω) (k u))).branch q)
                ((ins.frame (mixR X Z m₀).D).branch ω (σ u)) :=
            ((ins.frame (mixR X Z m₀).D).isCPTNIFamily.comp_eval
              (fun ω ↦ ((mixR X Z m₀).run .instruments (QuantumComp.bind (next ω) (k u))).isCPTNIFamily) q).summable_apply (σ u)
          rw [matrix_tsum_apply _ (hsum v), matrix_tsum_apply _ (hsum v')]
          exact tsum_congr fun ω ↦ (hih ω).1 q a b v v' hagree
        · have hqw (u : (s : S) → D s) :
              (mixR X Z m₀).queryWeight .instruments (fun i ↦ diagMass (C i))
                (QuantumComp.bind (QuantumComp.primBind ⟨Ω, nextO, ins⟩ next) (k u)) (σ u) j =
              ∑' ω : Ω, (mixR X Z m₀).queryWeight .instruments (fun i ↦ diagMass (C i))
                (QuantumComp.bind (next ω) (k u))
                ((ins.frame (mixR X Z m₀).D).branch ω (σ u)) j := by
            change (mixR X Z m₀).queryWeight .instruments (fun i ↦ diagMass (C i))
              (QuantumComp.primBind (o := ⟨Ω, nextO, ins⟩) fun ω ↦ (next ω).bind (k u)) (σ u) j = _
            rw [QuantumRuntime.queryWeight_primBind]
            rfl
          rw [hqw v, hqw v']
          exact tsum_congr fun ω ↦ (hih ω).2 j T v v' hagree C hC hP
    | queryBind B i E ℓ next ih =>
        intro σ hσ hs
        have hmi : ReadUpdMono i := by
          rcases i with ((_ | _) | _) | _
          · exact absurd trivial hc.1
          · trivial
          · exact absurd trivial hc.1
          · exact absurd trivial hc.1
        have hbr (r : (mixSpec X Z S M').Result i) :
            Lazy (labMix m₀ ((mixSpec X Z S M').Out i × E)) fun v ↦
              ((mixR X Z m₀).queryStep i E ℓ).branch r (σ v) :=
          lazy_queryStep_mixR m₀ i hmi E ℓ r hσ
        have hsbr (r : (mixSpec X Z S M').Result i) (v : (s : S) → D s) :
            SuppAt (labMix m₀ ((mixSpec X Z S M').Out i × E)) T₀
              (((mixR X Z m₀).queryStep i E ℓ).branch r (σ v)) :=
          suppAt_queryStep_mixR m₀ i hmi E ℓ r (hs v)
        have hih (r : (mixSpec X Z S M').Result i) := ih r (hc.2 ⟨r⟩) _ (hbr r) (hsbr r)
        refine ⟨fun q ↦ ?_, fun j T v v' hagree C hC hP ↦ ?_⟩
        · intro a b v v' hagree
          dsimp only
          have hrun (u : (s : S) → D s) :
              (mixR X Z m₀).run .instruments (QuantumComp.bind (QuantumComp.queryBind i E ℓ next) (k u)) =
                DSubInstrument.bind ((mixR X Z m₀).queryStep i E ℓ) fun r ↦
                  (mixR X Z m₀).run .instruments (QuantumComp.bind (next r) (k u)) := by
            change (mixR X Z m₀).run .instruments
              (QuantumComp.queryBind i E ℓ fun r ↦ (next r).bind (k u)) = _
            exact QuantumRuntime.run_queryBind (mixR X Z m₀) .instruments i E ℓ _
          rw [hrun v, hrun v', DSubInstrument.branch_bind_apply, DSubInstrument.branch_bind_apply]
          have hsum (u : (s : S) → D s) :
              Summable fun r ↦ (((mixR X Z m₀).run .instruments (QuantumComp.bind (next r) (k u))).branch q)
                (((mixR X Z m₀).queryStep i E ℓ).branch r (σ u)) :=
            (((mixR X Z m₀).queryStep i E ℓ).isCPTNIFamily.comp_eval
              (fun r ↦ ((mixR X Z m₀).run .instruments (QuantumComp.bind (next r) (k u))).isCPTNIFamily) q).summable_apply (σ u)
          rw [matrix_tsum_apply _ (hsum v), matrix_tsum_apply _ (hsum v')]
          exact tsum_congr fun r ↦ (hih r).1 q a b v v' hagree
        · cases j with
          | zero =>
              have hqw (u : (s : S) → D s) :
                  (mixR X Z m₀).queryWeight .instruments (fun i ↦ diagMass (C i))
                    (QuantumComp.bind (QuantumComp.queryBind i E ℓ next) (k u)) (σ u) 0 =
                  diagMass (C i) (callInput ℓ (mixR X Z m₀).D (σ u)) := by
                change (mixR X Z m₀).queryWeight .instruments (fun i ↦ diagMass (C i))
                  (QuantumComp.queryBind i E ℓ fun r ↦ (next r).bind (k u)) (σ u) 0 = _
                rw [QuantumRuntime.queryWeight_queryBind_zero]
              rw [hqw v, hqw v', hP i hc.1, diagMass_empty, diagMass_empty]
          | succ j =>
              have hqw (u : (s : S) → D s) :
                  (mixR X Z m₀).queryWeight .instruments (fun i ↦ diagMass (C i))
                    (QuantumComp.bind (QuantumComp.queryBind i E ℓ next) (k u)) (σ u) (j + 1) =
                  ∑' r, (mixR X Z m₀).queryWeight .instruments (fun i ↦ diagMass (C i))
                    (QuantumComp.bind (next r) (k u))
                    (((mixR X Z m₀).queryStep i E ℓ).branch r (σ u)) j := by
                change (mixR X Z m₀).queryWeight .instruments (fun i ↦ diagMass (C i))
                  (QuantumComp.queryBind i E ℓ fun r ↦ (next r).bind (k u)) (σ u) (j + 1) = _
                rw [QuantumRuntime.queryWeight_queryBind_succ]
              rw [hqw v, hqw v']
              exact tsum_congr fun r ↦ (hih r).2 j T v v' hagree C hC hP
  have hmono_bind (v : (s : S) → D s) : OnlyPorts ReadUpdMono (QuantumComp.bind (x v) (k v)) :=
    onlyPorts_bind (hmono_x v) (hmono_k v)
  refine ⟨fun q a b v v' hagree ↦ ?_, fun j T v v' hagree C hC hP ↦ ?_⟩
  · dsimp only
    by_cases hT : T₀ ⊆ labMix m₀ q.1 a ∪ labMix m₀ q.1 b
    · rw [hx_agree v v' (hagree.mono hT)]
      exact (hfixed (x v') (hx_prog v') ρ hρ hsupp).1 q a b v v' hagree
    · have hz (u : (s : S) → D s) :
          (((mixR X Z m₀).run .instruments (QuantumComp.bind (x u) (k u))).branch q (ρ u)) a b = 0 := by
        by_contra hne
        have hs := suppAt_of_const m₀ (QuantumComp.bind (x u) (k u)) (hmono_bind u) (hsupp u) q a b hne
        exact hT (hs.1.trans Finset.subset_union_left)
      rw [hz v, hz v']
  · by_cases hT : T₀ ⊆ T
    · dsimp only
      rw [hx_agree v v' (hagree.mono hT)]
      exact (hfixed (x v') (hx_prog v') ρ hρ hsupp).2 j T v v' hagree C hC hP
    · dsimp only
      rw [queryWeight_zero_of_suppAt_not_sub m₀ T₀ _ (hmono_bind v) (ρ v) (hsupp v) j T hT C hC,
        queryWeight_zero_of_suppAt_not_sub m₀ T₀ _ (hmono_bind v') (ρ v') (hsupp v') j T hT C hC]

/-- Helper: `frameComp` distributes over `QuantumComp₂.bind`. -/
theorem frameComp_qcomp_bind {sp : QuantumOracleSpec.{0, 0}} (E : QReg) {B C : QReg} {α β : Type} :
    ∀ {A : QReg} (x : QComp sp A B α) (k : α → QComp sp B C β),
      frameComp E (QuantumComp₂.bind x k) = QuantumComp₂.bind (frameComp E x) fun a ↦ frameComp E (k a)
  | _, .pure _, _ => rfl
  | _, .liftBind (.prim ⟨_, _, _⟩) next, k =>
      congrArg _ (funext fun b ↦ frameComp_qcomp_bind E (next b) k)
  | _, .liftBind (.query i E' ℓ) next, k => by
      change IFreeM.liftBind (P := QuantumComp.toIPFunctor LocalSig.instruments sp) (s := QReg.of (_ × E))
          (.query i (QReg.of (E' × E)) ((ℓ.prodCongr (Equiv.refl E)).trans (Equiv.prodAssoc _ _ _)))
          (fun r ↦ QuantumComp.bind
            (QComp.act (B := QReg.of ((sp.Out i × E') × E))
              (SubInstrument.relabel (Equiv.prodAssoc (sp.Out i) E' E).symm))
            fun _ l ↦ by obtain ⟨hEq, _⟩ := l; subst hEq; exact frameComp E (QuantumComp₂.bind (next r) k)) =
        IFreeM.liftBind (P := QuantumComp.toIPFunctor LocalSig.instruments sp) (s := QReg.of (_ × E))
          (.query i (QReg.of (E' × E)) ((ℓ.prodCongr (Equiv.refl E)).trans (Equiv.prodAssoc _ _ _)))
          (fun r ↦ QuantumComp.bind
            (QuantumComp.bind
              (QComp.act (B := QReg.of ((sp.Out i × E') × E))
                (SubInstrument.relabel (Equiv.prodAssoc (sp.Out i) E' E).symm))
              fun _ l ↦ by obtain ⟨hEq, _⟩ := l; subst hEq; exact frameComp E (next r)) _)
      refine congrArg _ (funext fun r ↦ ?_)
      refine Eq.trans ?_ (IFreeM.bind_assoc _ _ _).symm
      refine congrArg _ (funext fun _ ↦ funext fun ⟨hEq, _⟩ ↦ ?_)
      subst hEq
      exact frameComp_qcomp_bind E (next r) k

/-- `OnlyPorts P` for `layerCore` whenever `P` holds on all `.inr _` ports. -/
theorem onlyPorts_layerCore_of_inr {m : ℕ} {P : (mixSpec X Z S M').Port → Prop}
    (hP : ∀ b, P (.inr ⟨m, b⟩)) (π : Equiv.Perm (X × Z)) (d : Fin m → Bool) :
    OnlyPorts P (layerCore S M' π d) := by
  have hb {A B C : QReg} {α β : Type} {x : QComp (mixSpec X Z S M') A B α}
      {k : α → QComp (mixSpec X Z S M') B C β}
      (hx : OnlyPorts P x) (hk : ∀ a, OnlyPorts P (k a)) : OnlyPorts P (x.bind k) :=
    onlyPorts_bind hx fun _ ⟨hEq, a⟩ ↦ by subst hEq; exact hk a
  have hg (g : Fin 8) : OnlyPorts P (gateStage S M' π d g) := onlyPorts_act _
  have ha : OnlyPorts P (addStage S M' d) := onlyPorts_act _
  have hv (c : Fin m → SpongePort) : OnlyPorts P (vecCall S M' d c) :=
    hb ⟨hP c, fun _ ↦ trivial⟩ fun _ ↦ onlyPorts_act _
  unfold layerCore layerBody
  refine hb ?_ fun _ ↦ onlyPorts_act _
  refine hb (onlyPorts_act _) fun _ ↦ ?_
  refine hb (hg 0) fun _ ↦ hb (hv _) fun _ ↦ ?_
  refine hb (hg 1) fun _ ↦ hb (hv _) fun _ ↦ ?_
  refine hb (hg 2) fun _ ↦ hb (hv _) fun _ ↦ ?_
  refine hb (hg 3) fun _ ↦ hb ha fun _ ↦ ?_
  refine hb (hg 4) fun _ ↦ hb (hv _) fun _ ↦ ?_
  refine hb (hg 5) fun _ ↦ hb (hv _) fun _ ↦ ?_
  exact hb (hg 6) fun _ ↦ hb (hv _) fun _ ↦ hg 7

/-- `OnlyPorts ReadUpdMono` for `layerBlock`. -/
theorem onlyPorts_readUpdMono_layerBlock {m : ℕ} (π : Equiv.Perm (X × Z)) (d : Fin m → Bool)
    {C : QReg} (E : QReg) (ℓ : C.carrier ≃ (reg m (rpmReg (X × Z)) d).carrier × E.carrier) :
    OnlyPorts (ReadUpdMono (X := X) (Z := Z) (S := S) (M' := M'))
      (layerBlock S M' π d E ℓ) :=
  onlyPorts_frameBlock (onlyPorts_layerCore_of_inr (fun _ ↦ trivial) π d) E ℓ

/-- Helper: `OnlyPorts (fun i ↦ ¬isNonProgPort i)` for `mixProgList`. -/
theorem onlyPorts_progOnly_mixProgList (entries : List (HwEntry X Z)) :
    OnlyPorts (fun i ↦ ¬isNonProgPort (X := X) (Z := Z) (S := S) (M' := M') i)
      (mixProgList (S := S) (M' := M') entries) := by
  induction entries with
  | nil => trivial
  | cons e rest ih =>
      refine onlyPorts_bind ?_ (fun _ ⟨hEq, _⟩ ↦ by subst hEq; exact ih)
      cases e with
      | h z a => exact ⟨by simp [isNonProgPort], fun _ ↦ onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by subst hEq; trivial⟩
      | k x a => exact ⟨by simp [isNonProgPort], fun _ ↦ onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by subst hEq; trivial⟩
      | k' x a => exact ⟨by simp [isNonProgPort], fun _ ↦ onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by subst hEq; trivial⟩

/-- Two-phase signing block: `phase1` (`v`-independent, `ReadUpdMono`), then `mixRec (T₀ y)`, then
`mixProgList (entries v y)`, then `pure (ans v y)`. -/
noncomputable def twoPhaseBlock {β α : Type}
    (phase1 : QComp (mixSpec X Z S M') U U β)
    (T₀ : β → Finset S)
    (entries : ((s : S) → D s) → β → List (HwEntry X Z))
    (ans : ((s : S) → D s) → β → α)
    (v : (s : S) → D s) : QComp (mixSpec X Z S M') U U α :=
  phase1.bind fun y ↦
    (mixRec (M' := M') (T₀ y)).bind fun _ ↦
      (mixProgList (S := S) (M' := M') (entries v y)).bind fun _ ↦
        QuantumComp₂.pure (spec := mixSpec X Z S M') (ans v y)

theorem onlyPorts_readUpdMono_twoPhaseBlock {β α : Type}
    (phase1 : QComp (mixSpec X Z S M') U U β) (hmono1 : OnlyPorts ReadUpdMono phase1)
    (T₀ : β → Finset S)
    (entries : ((s : S) → D s) → β → List (HwEntry X Z))
    (ans : ((s : S) → D s) → β → α) (v : (s : S) → D s) :
    OnlyPorts ReadUpdMono (twoPhaseBlock phase1 T₀ entries ans v) := by
  refine onlyPorts_bind hmono1 fun _ l ↦ ?_
  rcases l with ⟨hEq, y⟩; subst hEq
  refine onlyPorts_bind
    ⟨trivial, fun _ ↦ onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq', _⟩ ↦ by subst hEq'; trivial⟩
    fun _ l₂ ↦ ?_
  rcases l₂ with ⟨hEq₂, _⟩; subst hEq₂
  refine onlyPorts_bind ?_ (fun _ ⟨hEq₃, _⟩ ↦ by subst hEq₃; trivial)
  have go : ∀ l : List (HwEntry X Z),
      OnlyPorts (ReadUpdMono (X := X) (Z := Z) (S := S) (M' := M'))
        (mixProgList (S := S) (M' := M') l) := fun l ↦ by
    induction l with
    | nil => trivial
    | cons e rest ih =>
        refine onlyPorts_bind ?_ (fun _ ⟨hEq', _⟩ ↦ by subst hEq'; exact ih)
        cases e <;> exact ⟨trivial, fun _ ↦ onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq'', _⟩ ↦ by subst hEq''; trivial⟩
  exact go (entries v y)

/-- Binding `frameComp E (mixRec T₀)` hands `SuppAt T₀` to the continuation while preserving
`Lazy` and `ViewByOn`. -/
theorem lazy_and_viewOn_bind_frameRec (m₀ : Finset S × M') (T₀ : Finset S) (E : QReg)
    {Z' : QReg → Type}
    (k : ((s : S) → D s) → QuantumComp LocalSig.instruments (mixSpec X Z S M') Z' (QReg.of (U × E)))
    (hk : ∀ (σ : ((s : S) → D s) → Matrix (QReg.of (U × E) × (mixR X Z m₀).D)
        (QReg.of (U × E) × (mixR X Z m₀).D) ℂ),
      Lazy (labMix m₀ (QReg.of (U × E))) σ → (∀ v, SuppAt (labMix m₀ (QReg.of (U × E))) T₀ (σ v)) →
      (∀ q : Σ w, Z' w,
        Lazy (labMix m₀ q.1) fun v ↦ ((mixR X Z m₀).run .instruments (k v)).branch q (σ v)) ∧
      (∀ j, ViewByOn (mixR X Z m₀) .instruments isNonProgPort labHw k σ j))
    {ρ : ((s : S) → D s) → Matrix (QReg.of (U × E) × (mixR X Z m₀).D)
      (QReg.of (U × E) × (mixR X Z m₀).D) ℂ}
    (hρ : Lazy (labMix m₀ (QReg.of (U × E))) ρ) :
    let prog (v : (s : S) → D s) :=
      QuantumComp.bind (frameComp E (mixRec (M' := M') T₀))
        fun u l ↦ match u, l with | _, ⟨hEq, _⟩ => by subst hEq; exact k v
    (∀ q : Σ w, Z' w,
      Lazy (labMix m₀ q.1) fun v ↦ ((mixR X Z m₀).run .instruments (prog v)).branch q (ρ v)) ∧
    (∀ j, ViewByOn (mixR X Z m₀) .instruments isNonProgPort labHw prog ρ j) := by
  intro prog
  let ℓ₁ : (QReg.of (U × E)).carrier ≃
      ((mixSpec X Z S M').In (.inl (.inr T₀))).carrier × (QReg.of (U × E)).carrier :=
    ((Equiv.prodPUnit Unit).symm.prodCongr (Equiv.refl E.carrier)).trans
      (Equiv.prodAssoc ((mixSpec X Z S M').In (.inl (.inr T₀))).carrier U.carrier E.carrier)
  let ℓ₃ : (((mixSpec X Z S M').Out (.inl (.inr T₀))).carrier × (QReg.of (U × E)).carrier) ≃
      (((mixSpec X Z S M').Out (.inl (.inr T₀))).carrier × U.carrier) × E.carrier :=
    (Equiv.prodAssoc ((mixSpec X Z S M').Out (.inl (.inr T₀))).carrier U.carrier E.carrier).symm
  let ins₂ : SubInstrument (QReg.of ((((mixSpec X Z S M').Out (.inl (.inr T₀))).carrier × U.carrier) × E.carrier))
      (QReg.of (U × E)) Unit :=
    (SubInstrument.relabel (Equiv.prodPUnit Unit)).frame E.carrier
  let tail (v : (s : S) → D s) :
      QuantumComp LocalSig.instruments (mixSpec X Z S M') Z'
        (QReg.of (((mixSpec X Z S M').Out (.inl (.inr T₀))).carrier × (QReg.of (U × E)).carrier)) :=
    QuantumComp.primBind
      (o := (⟨Unit, fun _ ↦ QReg.of ((((mixSpec X Z S M').Out (.inl (.inr T₀))).carrier × U.carrier) × E.carrier),
        SubInstrument.relabel ℓ₃⟩ : LocalSig.instruments.Op _))
      fun _ ↦ QuantumComp.primBind
        (o := (⟨Unit, fun _ ↦ QReg.of (U × E), ins₂⟩ : LocalSig.instruments.Op _))
        fun _ ↦ k v
  have hprog_eq (v : (s : S) → D s) :
      prog v = QuantumComp.queryBind (L := LocalSig.instruments) (spec := mixSpec X Z S M')
        (.inl (.inr T₀)) (QReg.of (U × E)) ℓ₁ (fun _ ↦ tail v) := by
    change IFreeM.liftBind (P := QuantumComp.toIPFunctor LocalSig.instruments (mixSpec X Z S M'))
        (s := QReg.of (U × E))
        (.query (.inl (.inr T₀)) (QReg.of (U × E)) ℓ₁)
        (fun _ ↦ QuantumComp.bind
          (QuantumComp.bind
            (QComp.act (A := QReg.of (((mixSpec X Z S M').Out (.inl (.inr T₀))).carrier × (QReg.of (U × E)).carrier))
              (B := QReg.of ((((mixSpec X Z S M').Out (.inl (.inr T₀))).carrier × U.carrier) × E.carrier))
              (SubInstrument.relabel ℓ₃))
            fun _ l ↦ by
              obtain ⟨hEq, _⟩ := l; subst hEq
              exact frameComp E (QuantumComp.bind
                (QComp.act (A := QReg.of (((mixSpec X Z S M').Out (.inl (.inr T₀))).carrier × U.carrier))
                  (B := U) (SubInstrument.relabel (Equiv.prodPUnit Unit)))
                fun _ l' ↦ by obtain ⟨hEq', _⟩ := l'; subst hEq'; exact IFreeM.pure ⟨rfl, ()⟩))
          fun u (l : QuantumComp₂.Leaf (QReg.of (U × E)) Unit u) ↦ by
            obtain ⟨hEq, _⟩ := l; subst hEq; exact k v) =
      IFreeM.liftBind (P := QuantumComp.toIPFunctor LocalSig.instruments (mixSpec X Z S M'))
        (s := QReg.of (U × E))
        (.query (.inl (.inr T₀)) (QReg.of (U × E)) ℓ₁)
        (fun _ ↦ tail v)
    refine congrArg _ (funext fun _ ↦ ?_)
    refine (IFreeM.bind_assoc _ _ _).trans ?_
    change IFreeM.liftBind (P := QuantumComp.toIPFunctor LocalSig.instruments (mixSpec X Z S M'))
        (s := QReg.of (((mixSpec X Z S M').Out (.inl (.inr T₀))).carrier × (QReg.of (U × E)).carrier))
        (.prim ⟨Unit, fun _ ↦ QReg.of ((((mixSpec X Z S M').Out (.inl (.inr T₀))).carrier × U.carrier) × E.carrier),
          SubInstrument.relabel ℓ₃⟩) _ =
      IFreeM.liftBind (P := QuantumComp.toIPFunctor LocalSig.instruments (mixSpec X Z S M'))
        (s := QReg.of (((mixSpec X Z S M').Out (.inl (.inr T₀))).carrier × (QReg.of (U × E)).carrier))
        (.prim ⟨Unit, fun _ ↦ QReg.of ((((mixSpec X Z S M').Out (.inl (.inr T₀))).carrier × U.carrier) × E.carrier),
          SubInstrument.relabel ℓ₃⟩) _
    refine congrArg _ (funext fun r ↦ ?_)
    rcases r with ⟨⟨⟩⟩
    change IFreeM.liftBind (P := QuantumComp.toIPFunctor LocalSig.instruments (mixSpec X Z S M'))
        (s := QReg.of ((((mixSpec X Z S M').Out (.inl (.inr T₀))).carrier × U.carrier) × E.carrier))
        (.prim ⟨Unit, fun _ ↦ QReg.of (U × E), ins₂⟩) _ =
      IFreeM.liftBind (P := QuantumComp.toIPFunctor LocalSig.instruments (mixSpec X Z S M'))
        (s := QReg.of ((((mixSpec X Z S M').Out (.inl (.inr T₀))).carrier × U.carrier) × E.carrier))
        (.prim ⟨Unit, fun _ ↦ QReg.of (U × E), ins₂⟩) _
    refine congrArg _ (funext fun r' ↦ ?_)
    rcases r' with ⟨⟨⟩⟩
    rfl
  let midStep (r : (mixSpec X Z S M').Result (.inl (.inr T₀))) :
      MatrixMap (QReg.of (U × E) × (mixR X Z m₀).D) (QReg.of (U × E) × (mixR X Z m₀).D) :=
    (ins₂.frame (mixR X Z m₀).D).branch () ∘ₗ
    ((SubInstrument.relabel ℓ₃).frame (mixR X Z m₀).D).branch () ∘ₗ
    ((mixR X Z m₀).queryStep (.inl (.inr T₀)) (QReg.of (U × E)) ℓ₁).branch r
  have hρ₂_lazy (r : (mixSpec X Z S M').Result (.inl (.inr T₀))) :
      Lazy (labMix m₀ (QReg.of (U × E))) (fun v ↦ midStep r (ρ v)) := by
    have h1 := lazy_relabel_fst m₀ ℓ₃ (lazy_queryStep_mixR m₀ (.inl (.inr T₀)) trivial
      (QReg.of (U × E)) ℓ₁ r hρ)
    have h2 := lazy_amplify (ins₂.branch ()) h1
    simpa only [midStep, LinearMap.comp_apply, DSubInstrument.branch_frame_apply] using h2
  have hρ₂_supp (r : (mixSpec X Z S M').Result (.inl (.inr T₀))) (v : (s : S) → D s) :
      SuppAt (labMix m₀ (QReg.of (U × E))) T₀ (midStep r (ρ v)) := by
    dsimp only [midStep, LinearMap.comp_apply]
    rw [DSubInstrument.branch_frame_apply, DSubInstrument.branch_frame_apply]
    exact suppAt_frame_local m₀ _ (suppAt_frame_local m₀ _
      (suppAt_queryStep_rec_mixR m₀ T₀ (QReg.of (U × E)) ℓ₁ r (ρ v)))
  have hcont (r : (mixSpec X Z S M').Result (.inl (.inr T₀))) :=
    hk (fun v ↦ midStep r (ρ v)) (hρ₂_lazy r) (hρ₂_supp r)
  refine ⟨fun q ↦ ?_, fun j T v v' hagree C hC hP ↦ ?_⟩
  · intro a b v v' hagree
    dsimp only
    have hrun (u : (s : S) → D s) :
        (mixR X Z m₀).run .instruments (prog u) =
          DSubInstrument.bind ((mixR X Z m₀).queryStep (.inl (.inr T₀)) (QReg.of (U × E)) ℓ₁)
            fun _ ↦ (mixR X Z m₀).run .instruments (tail u) := by
      rw [hprog_eq u]
      exact QuantumRuntime.run_queryBind (mixR X Z m₀) .instruments (.inl (.inr T₀))
        (QReg.of (U × E)) ℓ₁ _
    rw [hrun v, hrun v', DSubInstrument.branch_bind_apply, DSubInstrument.branch_bind_apply]
    have hsum (u : (s : S) → D s) :
        Summable fun r ↦ (((mixR X Z m₀).run .instruments (tail u)).branch q)
          (((mixR X Z m₀).queryStep (.inl (.inr T₀)) (QReg.of (U × E)) ℓ₁).branch r (ρ u)) :=
      (((mixR X Z m₀).queryStep (.inl (.inr T₀)) (QReg.of (U × E)) ℓ₁).isCPTNIFamily.comp_eval
        (fun _ ↦ ((mixR X Z m₀).run .instruments (tail u)).isCPTNIFamily) q).summable_apply (ρ u)
    rw [matrix_tsum_apply _ (hsum v), matrix_tsum_apply _ (hsum v')]
    refine tsum_congr fun r ↦ ?_
    have hbr (u : (s : S) → D s) :
        (((mixR X Z m₀).run .instruments (tail u)).branch q)
          (((mixR X Z m₀).queryStep (.inl (.inr T₀)) (QReg.of (U × E)) ℓ₁).branch r (ρ u)) =
        (((mixR X Z m₀).run .instruments (k u)).branch q) (midStep r (ρ u)) := by
      dsimp only [tail]
      rw [QuantumRuntime.run_primBind, DSubInstrument.branch_bind_unit, LinearMap.comp_apply,
        QuantumRuntime.run_primBind, DSubInstrument.branch_bind_unit, LinearMap.comp_apply]
      rfl
    rw [hbr v, hbr v']
    exact (hcont r).1 q a b v v' hagree
  · cases j with
    | zero =>
        have hqw (u : (s : S) → D s) :
            (mixR X Z m₀).queryWeight .instruments (fun i ↦ diagMass (C i)) (prog u) (ρ u) 0 =
              diagMass (C (.inl (.inr T₀))) (callInput ℓ₁ (mixR X Z m₀).D (ρ u)) := by
          rw [hprog_eq u, QuantumRuntime.queryWeight_queryBind_zero]
        rw [hqw v, hqw v']
        exact diagMass_eq_of_label (labMix m₀ ((mixSpec X Z S M').In (.inl (.inr T₀)))) T
          (C (.inl (.inr T₀))) (hC (.inl (.inr T₀)))
          fun p q hpq ↦ lazy_callInput_mixR m₀ ℓ₁ hρ p q v v' (hagree.mono hpq)
    | succ j =>
        have hqw (u : (s : S) → D s) :
            (mixR X Z m₀).queryWeight .instruments (fun i ↦ diagMass (C i)) (prog u) (ρ u) (j + 1) =
              ∑' r, (mixR X Z m₀).queryWeight .instruments (fun i ↦ diagMass (C i)) (k u)
                (midStep r (ρ u)) j := by
          rw [hprog_eq u, QuantumRuntime.queryWeight_queryBind_succ]
          refine tsum_congr fun r ↦ ?_
          dsimp only [tail]
          rw [QuantumRuntime.queryWeight_primBind, tsum_fintype, Fintype.sum_unique]
          rw [QuantumRuntime.queryWeight_primBind, tsum_fintype, Fintype.sum_unique]
          rfl
        rw [hqw v, hqw v']
        exact tsum_congr fun r ↦ (hcont r).2 j T v v' hagree C hC hP

end PolyLazy

section CompileLazy

open QuantumBridge

variable {S M' : Type} [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M']
  {D : S → Type} [∀ s, Fintype (D s)] [∀ s, DecidableEq (D s)]


/-- Helper: `OnlyPorts ReadUpdMono` for `compileMixAux` with any two-phase signing block. -/
private theorem onlyPorts_readUpdMono_compileMixAux {n : ℕ} (π : Equiv.Perm (X × Z))
    {β : Fin n → Req → Type}
    (phase1 : ∀ u r, QComp (mixSpec X Z S M') U U (β u r))
    (hmono1 : ∀ u r, OnlyPorts ReadUpdMono (phase1 u r))
    (T₀ : ∀ u r, β u r → Finset S)
    (entries : ((s : S) → D s) → ∀ u r, β u r → List (HwEntry X Z))
    (ans : ((s : S) → D s) → ∀ u r, β u r → QuantumGame.Resp)
    (v : (s : S) → D s) {Y : QReg → Type} :
    ∀ {A : QReg} (c : QuantumComp LocalSig.instruments (spec Rpm n) Y A),
      OnlyPorts ReadUpdMono (compileMixAux (S := S) (M' := M') π
        (fun u r ↦ twoPhaseBlock (phase1 u r) (T₀ u r) (fun w ↦ entries w u r) (fun w ↦ ans w u r) v) c)
  | _, .pure _ => trivial
  | _, .liftBind (.prim _) next =>
      fun b ↦ onlyPorts_readUpdMono_compileMixAux π phase1 hmono1 T₀ entries ans v (next b)
  | _, .liftBind (.query (.direct ⟨m, d⟩) E ℓ) next =>
      onlyPorts_bind (onlyPorts_readUpdMono_layerBlock π d E ℓ) fun _ l ↦ by
        rcases l with ⟨hEq, _⟩; subst hEq
        exact onlyPorts_readUpdMono_compileMixAux π phase1 hmono1 T₀ entries ans v (next ⟨()⟩)
  | _, .liftBind (.query (.sign u r) E ℓ) next =>
      onlyPorts_bind
        (onlyPorts_frameBlock (onlyPorts_readUpdMono_twoPhaseBlock (phase1 u r)
          (hmono1 u r) (T₀ u r) (fun w ↦ entries w u r) (fun w ↦ ans w u r) v) E ℓ)
        fun _ l ↦ by
          rcases l with ⟨hEq, a⟩; subst hEq
          exact onlyPorts_readUpdMono_compileMixAux π phase1 hmono1 T₀ entries ans v (next ⟨a⟩)

/-- For any two-phase signing block family `signBlock v u r`, `compileMixAux π (signBlock v) x`
preserves `Lazy` on every leaf and satisfies `ViewByOn` on `isNonProgPort` for every call `j`. -/
theorem lazy_and_viewOn_compileMixAux {n : ℕ} (m₀ : Finset S × M') (π : Equiv.Perm (X × Z))
    {β : Fin n → Req → Type}
    (phase1 : ∀ u r, QComp (mixSpec X Z S M') U U (β u r))
    (hmono1 : ∀ u r, OnlyPorts ReadUpdMono (phase1 u r))
    (T₀ : ∀ u r, β u r → Finset S)
    (entries : ((s : S) → D s) → ∀ u r, β u r → List (HwEntry X Z))
    (hent : ∀ u r y v v', Agree (T₀ u r y) v v' → entries v u r y = entries v' u r y)
    (ans : ((s : S) → D s) → ∀ u r, β u r → QuantumGame.Resp)
    (hans : ∀ u r y v v', Agree (T₀ u r y) v v' → ans v u r y = ans v' u r y)
    {Y : QReg → Type} {C : QReg}
    (x : QuantumComp LocalSig.instruments (spec Rpm n) Y C)
    {ρ : ((s : S) → D s) → Matrix (C × (mixR X Z m₀).D) (C × (mixR X Z m₀).D) ℂ}
    (hρ : Lazy (labMix m₀ C) ρ) :
    let sb : ((s : S) → D s) → Fin n → Req → QComp (mixSpec X Z S M') U U QuantumGame.Resp :=
      fun v u r ↦ twoPhaseBlock (phase1 u r) (T₀ u r) (fun w ↦ entries w u r) (fun w ↦ ans w u r) v
    (∀ q : Σ u, Y u,
      Lazy (labMix m₀ q.1) fun v ↦
        ((mixR X Z m₀).run .instruments (compileMixAux π (sb v) x)).branch q (ρ v)) ∧
    (∀ j, ViewByOn (mixR X Z m₀) .instruments isNonProgPort labHw
        (fun v ↦ compileMixAux π (sb v) x) ρ j) := by
  intro sb
  induction x using QuantumComp.inductionOn with
  | pure B y =>
      have hc (v : (s : S) → D s) :
          compileMixAux π (sb v) (QuantumComp.pure (spec := spec Rpm n) y) =
            QuantumComp.pure (spec := mixSpec X Z S M') y := rfl
      simp_rw [hc]
      have hconst := lazy_and_view_of_const m₀
        (x := QuantumComp.pure (spec := mixSpec X Z S M') y) trivial hρ
      exact ⟨hconst.1, fun j ↦ (hconst.2 j).viewByOn isNonProgPort⟩
  | primBind B o next ih =>
      rcases o with ⟨Ω, nextO, ins⟩
      have hbr (ω : Ω) : Lazy (labMix m₀ (nextO ω)) fun v ↦
          (ins.frame (mixR X Z m₀).D).branch ω (ρ v) := by
        have h := lazy_amplify (ins.branch ω) hρ
        simpa only [DSubInstrument.branch_frame_apply] using h
      have hih (ω : Ω) := ih ω (hbr ω)
      refine ⟨fun q ↦ ?_, fun j T v v' hagree C hC hP ↦ ?_⟩
      · intro a b v v' hagree
        dsimp only
        have hrun (u : (s : S) → D s) :
            (mixR X Z m₀).run .instruments
                (compileMixAux π (sb u) (QuantumComp.primBind ⟨Ω, nextO, ins⟩ next)) =
              (ins.frame (mixR X Z m₀).D).bind fun ω ↦
                (mixR X Z m₀).run .instruments (compileMixAux π (sb u) (next ω)) := by
          change (mixR X Z m₀).run .instruments
            (QuantumComp.primBind (o := ⟨Ω, nextO, ins⟩) fun ω ↦ compileMixAux π (sb u) (next ω)) = _
          exact QuantumRuntime.run_primBind (mixR X Z m₀) .instruments ⟨Ω, nextO, ins⟩
            (fun ω ↦ compileMixAux π (sb u) (next ω))
        rw [hrun v, hrun v', DSubInstrument.branch_bind_apply, DSubInstrument.branch_bind_apply]
        have hsum (u : (s : S) → D s) :
            Summable fun ω ↦ (((mixR X Z m₀).run .instruments (compileMixAux π (sb u) (next ω))).branch q)
              ((ins.frame (mixR X Z m₀).D).branch ω (ρ u)) :=
          ((ins.frame (mixR X Z m₀).D).isCPTNIFamily.comp_eval
            (fun ω ↦ ((mixR X Z m₀).run .instruments (compileMixAux π (sb u) (next ω))).isCPTNIFamily) q).summable_apply (ρ u)
        rw [matrix_tsum_apply _ (hsum v), matrix_tsum_apply _ (hsum v')]
        exact tsum_congr fun ω ↦ (hih ω).1 q a b v v' hagree
      · have hqw (u : (s : S) → D s) :
            (mixR X Z m₀).queryWeight .instruments (fun i ↦ diagMass (C i))
              (compileMixAux π (sb u) (QuantumComp.primBind ⟨Ω, nextO, ins⟩ next)) (ρ u) j =
            ∑' ω : Ω, (mixR X Z m₀).queryWeight .instruments (fun i ↦ diagMass (C i))
              (compileMixAux π (sb u) (next ω))
              ((ins.frame (mixR X Z m₀).D).branch ω (ρ u)) j := by
          change (mixR X Z m₀).queryWeight .instruments (fun i ↦ diagMass (C i))
            (QuantumComp.primBind (o := ⟨Ω, nextO, ins⟩) fun ω ↦ compileMixAux π (sb u) (next ω)) (ρ u) j = _
          exact QuantumRuntime.queryWeight_primBind (R := mixR X Z m₀) (I := .instruments)
            (w := fun i ↦ diagMass (C i)) ⟨Ω, nextO, ins⟩
            (fun ω ↦ compileMixAux π (sb u) (next ω)) (ρ u) j
        rw [hqw v, hqw v']
        exact tsum_congr fun ω ↦ (hih ω).2 j T v v' hagree C hC hP
  | queryBind B port E ℓ next ih =>
      cases port with
      | direct batch =>
          obtain ⟨m, d⟩ := batch
          have hrew (v : (s : S) → D s) :
              compileMixAux π (sb v) (QuantumComp.queryBind (Port.direct ⟨m, d⟩) E ℓ next) =
                QuantumComp.bind (layerBlock S M' π d E ℓ)
                  (fun _ l ↦ by obtain ⟨hEq, _⟩ := l; subst hEq; exact compileMixAux π (sb v) (next ())) := by
            change QuantumComp.bind (layerBlock S M' π d E ℓ) _ = QuantumComp.bind (layerBlock S M' π d E ℓ) _
            congr 1
          simp_rw [hrew]
          refine lazy_and_viewOn_bind m₀ _
            (onlyPorts_readUpdMono_layerBlock π d E ℓ) _
            (fun _ (l : QuantumComp₂.Leaf (QReg.of (reg m (rpmReg (X × Z)) d × E)) Unit _) σ hσ ↦ ?_) hρ
          rcases l with ⟨hEq, _⟩; subst hEq; exact ih () hσ
      | sign u r =>
          have hrew (v : (s : S) → D s) :
              compileMixAux π (sb v) (QuantumComp.queryBind (Port.sign u r) E ℓ next) =
                QuantumComp.bind
                  (QuantumComp.bind (QComp.act (A := B) (B := QReg.of (U × E)) (SubInstrument.relabel ℓ))
                    fun u₀ (l : QuantumComp₂.Leaf (QReg.of (U × E)) Unit u₀) ↦ match l with
                      | ⟨hEq, _⟩ => by subst hEq; exact frameComp E (phase1 u r))
                  (fun u₁ (l₁ : QuantumComp₂.Leaf (QReg.of (U × E)) (β u r) u₁) ↦ match l₁ with
                    | ⟨hEq₁, y⟩ => by
                        subst hEq₁
                        exact QuantumComp.bind (frameComp E (mixRec (M' := M') (T₀ u r y)))
                          fun u₂ (l₂ : QuantumComp₂.Leaf (QReg.of (U × E)) Unit u₂) ↦ match l₂ with
                            | ⟨hEq₂, _⟩ => by
                                subst hEq₂
                                exact QuantumComp.bind
                                  (frameComp E (mixProgList (S := S) (M' := M') (entries v u r y)))
                                  fun u₃ (l₃ : QuantumComp₂.Leaf (QReg.of (U × E)) Unit u₃) ↦ match l₃ with
                                    | ⟨hEq₃, _⟩ => by
                                        subst hEq₃
                                        exact compileMixAux π (sb v) (next (ans v u r y))) := by
            change QuantumComp.bind (frameBlock (twoPhaseBlock (phase1 u r) (T₀ u r)
                (fun w ↦ entries w u r) (fun w ↦ ans w u r) v) E ℓ) _ = _
            unfold frameBlock twoPhaseBlock
            simp only [frameComp_qcomp_bind]
            dsimp only [FreeM₂.bind, QuantumComp₂.bind, QuantumComp.bind]
            refine (IFreeM.bind_assoc _ _ _).trans (Eq.trans ?_ (IFreeM.bind_assoc _ _ _).symm)
            congr 1; funext _ ⟨hEq, _⟩; subst hEq
            refine (IFreeM.bind_assoc _ _ _).trans ?_
            congr 1; funext _ ⟨hEq₁, y⟩; subst hEq₁
            refine (IFreeM.bind_assoc _ _ _).trans ?_
            congr 1; funext _ ⟨hEq₂, _⟩; subst hEq₂
            refine (IFreeM.bind_assoc _ _ _).trans ?_
            congr 1; funext _ ⟨hEq₃, _⟩; subst hEq₃
            rfl
          simp_rw [hrew]
          refine lazy_and_viewOn_bind m₀ _
            (onlyPorts_bind (onlyPorts_act _) fun _ l ↦ by
              rcases l with ⟨hEq, _⟩; subst hEq; exact onlyPorts_frameComp E _ (hmono1 u r))
            _ (fun _ l₁ σ₁ hσ₁ ↦ ?_) hρ
          rcases l₁ with ⟨hEq₁, y⟩; subst hEq₁
          refine lazy_and_viewOn_bind_frameRec m₀ (T₀ u r y) E _ (fun σ₂ hσ₂ hs₂ ↦ ?_) hσ₁
          refine lazy_and_viewOn_bind_progOnly m₀ (T₀ u r y)
            (fun v ↦ frameComp E (mixProgList (S := S) (M' := M') (entries v u r y)))
            (fun v v' ha ↦ by rw [hent u r y v v' ha])
            (fun v ↦ onlyPorts_frameComp E _ (onlyPorts_progOnly_mixProgList (entries v u r y)))
            (fun v _ l₃ ↦ match l₃ with | ⟨hEq₃, _⟩ => by subst hEq₃; exact compileMixAux π (sb v) (next (ans v u r y)))
            (fun v _ l₃ ↦ by
              rcases l₃ with ⟨hEq₃, _⟩; subst hEq₃
              exact onlyPorts_readUpdMono_compileMixAux π phase1 hmono1 T₀ entries ans v (next (ans v u r y)))
            (fun _ l₃ σ₃ hσ₃ hs₃ ↦ ?_) hσ₂ hs₂
          rcases l₃ with ⟨hEq₃, _⟩; subst hEq₃
          refine ⟨fun q a b v v' hagree ↦ ?_, fun j T v v' hagree C hC hP ↦ ?_⟩
          · dsimp only
            by_cases hT : T₀ u r y ⊆ labMix m₀ q.1 a ∪ labMix m₀ q.1 b
            · rw [hans u r y v v' (hagree.mono hT)]
              exact (ih (ans v' u r y) hσ₃).1 q a b v v' hagree
            · have hz (w : (s : S) → D s) :
                  (((mixR X Z m₀).run .instruments (compileMixAux π (sb w) (next (ans w u r y)))).branch q (σ₃ w)) a b = 0 := by
                by_contra hne
                have hs := suppAt_of_const m₀ _
                  (onlyPorts_readUpdMono_compileMixAux π phase1 hmono1 T₀ entries ans w (next (ans w u r y)))
                  (hs₃ w) q a b hne
                exact hT (hs.1.trans Finset.subset_union_left)
              rw [hz v, hz v']
          · by_cases hT : T₀ u r y ⊆ T
            · dsimp only
              rw [hans u r y v v' (hagree.mono hT)]
              exact (ih (ans v' u r y) hσ₃).2 j T v v' hagree C hC hP
            · dsimp only
              rw [queryWeight_zero_of_suppAt_not_sub m₀ (T₀ u r y) _
                  (onlyPorts_readUpdMono_compileMixAux π phase1 hmono1 T₀ entries ans v (next (ans v u r y)))
                  (σ₃ v) (hs₃ v) j T hT C hC,
                queryWeight_zero_of_suppAt_not_sub m₀ (T₀ u r y) _
                  (onlyPorts_readUpdMono_compileMixAux π phase1 hmono1 T₀ entries ans v' (next (ans v' u r y)))
                  (σ₃ v') (hs₃ v') j T hT C hC]

end CompileLazy

section PolyAvg

variable {X Z S M' : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M']
  {D : S → Type} [∀ s, Fintype (D s)] [∀ s, DecidableEq (D s)]


/-! ## Averaged lane mass, read mass, and leaf guessing bounds on `mixR` -/

private theorem diagMass_le_of_diag {α : Type} [Fintype α] {s t : Set α} {M : Matrix α α ℂ}
    (h : ∀ p ∈ s, M p p ≠ 0 → p ∈ t) : diagMass s M ≤ diagMass t M := by
  unfold diagMass
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases hps : p ∈ s
  · by_cases hM : M p p = 0
    · rw [Set.indicator_of_mem hps, hM]; simp
    · rw [Set.indicator_of_mem hps, Set.indicator_of_mem (h p hps hM)]
  · rw [Set.indicator_of_notMem hps]; exact zero_le

private theorem totalWeight_tsum_lanes {sp : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime sp)
    {L : LocalSig} (I : L.Interp) {Y : QReg → Type} {A : QReg}
    (w : ℕ → ∀ i, Matrix (sp.In i × R.D) (sp.In i × R.D) ℂ → ℝ≥0∞)
    (x : QuantumComp L sp Y A) (ρ : Matrix (A × R.D) (A × R.D) ℂ) :
    R.totalWeight I (fun i σ ↦ ∑' l, w l i σ) x ρ = ∑' l, R.totalWeight I (w l) x ρ := by
  unfold totalWeight
  rw [tsum_comm (f := fun l j ↦ R.queryWeight I (w l) x ρ j)]
  exact tsum_congr fun j ↦ (R.tsum_queryWeight I w x ρ j).symm

/-- **Averaged lane mass of a class of ports on `mixR`.** Only the lanes whose port is in the
class `g` are charged, each at most `κ`, so the bound is `κ` times their number (`mixSlotsOn`).
Splitting the lanes by port lets each port pay its own rate. -/
theorem uavg_mixLaneMassOn_le [∀ s, Nonempty (D s)] (g : SpongePort → Bool) (m₀ : Finset S × M')
    {Y : QReg → Type} {A : QReg}
    (prog : ((s : S) → D s) → QuantumComp LocalSig.instruments (mixSpec X Z S M') Y A)
    (ρ₀ : SubState A)
    (hview : ∀ j, ViewByOn (mixR X Z m₀) .instruments isNonProgPort labHw prog
      (fun _ ↦ ρ₀.matrix ⊗ₖ (mixR X Z m₀).init.matrix) j)
    (Hh : ((s : S) → D s) → Set Z) (Hk Hk' : ((s : S) → D s) → Set X)
    (inv : ((s : S) → D s) → HwReg X Z (Finset S × M') → Prop)
    (hinv : ∀ v, (mixR X Z m₀).ForallQueries .instruments
      (fun i E σ ↦ ∀ p, MatrixMap.traceRight _ E σ p p ≠ 0 → isLayerPort i → inv v p.2)
      (prog v) (ρ₀.matrix ⊗ₖ (mixR X Z m₀).init.matrix))
    (sh : Z → HwReg X Z (Finset S × M') → Finset S)
    (sk sk' : X → HwReg X Z (Finset S × M') → Finset S)
    (Fh : Z → HwReg X Z (Finset S × M') → (s : S) → ((s : S) → D s) → Finset (D s))
    (Fk Fk' : X → HwReg X Z (Finset S × M') → (s : S) → ((s : S) → D s) → Finset (D s))
    (hFh : ∀ z r s v d, Fh z r s (Function.update v s d) = Fh z r s v)
    (hFk : ∀ y r s v d, Fk y r s (Function.update v s d) = Fk y r s v)
    (hFk' : ∀ y r s v d, Fk' y r s (Function.update v s d) = Fk' y r s v)
    (hh : ∀ v z r, inv v r → z ∈ Hh v → r.2.1.1 z = none → ∃ s ∈ sh z r, s ∉ labHw r ∧ v s ∈ Fh z r s v)
    (hk : ∀ v y r, inv v r → y ∈ Hk v → r.2.1.2.1 y = none → ∃ s ∈ sk y r, s ∉ labHw r ∧ v s ∈ Fk y r s v)
    (hk' : ∀ v y r, inv v r → y ∈ Hk' v → r.2.1.2.2 y = none → ∃ s ∈ sk' y r, s ∉ labHw r ∧ v s ∈ Fk' y r s v)
    (κ : ℝ≥0∞)
    (hκh : g .h = true → ∀ z r v,
      ∑ s ∈ sh z r, ((Fh z r s v).card : ℝ≥0∞) * (Fintype.card (D s) : ℝ≥0∞)⁻¹ ≤ κ)
    (hκk : g .k = true → ∀ y r v,
      ∑ s ∈ sk y r, ((Fk y r s v).card : ℝ≥0∞) * (Fintype.card (D s) : ℝ≥0∞)⁻¹ ≤ κ)
    (hκk' : g .k' = true → ∀ y r v,
      ∑ s ∈ sk' y r, ((Fk' y r s v).card : ℝ≥0∞) * (Fintype.card (D s) : ℝ≥0∞)⁻¹ ≤ κ)
    {qL : ℕ}
    (hq : ∀ v, IFreeM.IsChargeBound (prog v) (portCharge (mixSlotsOn X Z S M' g)) qL)
    (hnoScalar : ∀ v, OnlyPorts (fun i : (mixSpec X Z S M').Port ↦
      match i with | .inl (.inl (.inl (.inl _))) => False | _ => True) (prog v)) :
    uavg (fun v ↦ (mixR X Z m₀).totalWeight .instruments
        (mixLaneMassOn S M' g (Hh v) (Hk v) (Hk' v)) (prog v)
        (ρ₀.matrix ⊗ₖ (mixR X Z m₀).init.matrix)) ≤
      (qL : ℝ≥0∞) * κ := by
  let σ₀ := ρ₀.matrix ⊗ₖ (mixR X Z m₀).init.matrix
  have hσ₀ : σ₀.PosSemidef := (ρ₀.prod (mixR X Z m₀).init).posSemidef
  have htr : ENNReal.ofReal σ₀.trace.re ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (ρ₀.prod (mixR X Z m₀).init).trace_re_le_one
  -- A lane contributes exactly on calls wider than its zero-based index, if its port is in `g`.
  let active (l : ℕ) (i : (mixSpec X Z S M').Port) : Prop :=
    match i with
    | .inl _ => False
    | .inr b => ∃ hl : l < b.1, g (b.2 ⟨l, hl⟩) = true
  let traceAt (l : ℕ) (i : (mixSpec X Z S M').Port)
      (σ : Matrix ((mixSpec X Z S M').In i × (mixR X Z m₀).D) ((mixSpec X Z S M').In i × (mixR X Z m₀).D) ℂ) :=
    if active l i then ENNReal.ofReal σ.trace.re else 0
  let Cl (l : ℕ) (v : (s : S) → D s) (i : (mixSpec X Z S M').Port) :
      Set ((mixSpec X Z S M').In i × (mixR X Z m₀).D) :=
    match i with
    | .inl _ => ∅
    | .inr b => if hl : l < b.1 then
        if g (b.2 ⟨l, hl⟩) then laneSet (Hh v) (Hk v) (Hk' v) b.2 ⟨l, hl⟩ ∩ {p | inv v p.2} else ∅
      else ∅
  have hsum_lanes (v : (s : S) → D s) :
      (mixR X Z m₀).totalWeight .instruments (mixLaneMassOn S M' g (Hh v) (Hk v) (Hk' v)) (prog v) σ₀ ≤
        ∑' l : ℕ, (mixR X Z m₀).totalWeight .instruments
          (fun i ↦ diagMass (Cl l v i)) (prog v) σ₀ := by
    rw [← totalWeight_tsum_lanes (mixR X Z m₀) .instruments
      (fun l i ↦ diagMass (Cl l v i)) (prog v) σ₀]
    refine totalWeight_le_of_forallQueries (mixR X Z m₀)
      (ForallQueries.mono .instruments (fun i E σ ⟨hi_inv, hi_ns⟩ ↦ ?_)
        (forallQueries_and (mixR X Z m₀) (hinv v)
          (forallQueries_of_onlyPorts _ (mixR X Z m₀) (prog v) (hnoScalar v) σ₀)))
    rcases i with (((_ | _) | _) | _) | b
    · exact hi_ns.elim
    · exact zero_le
    · exact zero_le
    · exact zero_le
    · simp only [mixLaneMassOn, sumWeight]
      refine le_trans ?_ (tsum_comp_le_tsum_of_injective (Fin.val_injective (n := b.1)) _)
      rw [tsum_fintype]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      simp only [Cl, l.isLt, ↓reduceDIte, Fin.eta]
      split_ifs
      · exact diagMass_le_of_diag (M := MatrixMap.traceRight _ E σ) fun p hp hne ↦
          ⟨hp, hi_inv p hne trivial⟩
      · exact zero_le
  have hper_lane (l : ℕ) :
      ∑ v : (s : S) → D s, (mixR X Z m₀).totalWeight .instruments
          (fun i ↦ diagMass (Cl l v i)) (prog v) σ₀ ≤
        κ * ∑ v, (mixR X Z m₀).totalWeight .instruments (traceAt l) (prog v) σ₀ := by
    let srcsAt : (pt : SpongePort) → Addr X Z pt → HwReg X Z (Finset S × M') → Finset S
      | .h => sh
      | .k => sk
      | .k' => sk'
    let fAt : (pt : SpongePort) → Addr X Z pt → HwReg X Z (Finset S × M') →
        (s : S) → ((s : S) → D s) → Finset (D s)
      | .h => Fh
      | .k => Fk
      | .k' => Fk'
    let srcs (i : (mixSpec X Z S M').Port)
        (p : (mixSpec X Z S M').In i × (mixR X Z m₀).D) : Finset S :=
      match i with
      | .inl _ => ∅
      | .inr b => if hl : l < b.1 then
          if g (b.2 ⟨l, hl⟩) then srcsAt (b.2 ⟨l, hl⟩) (p.1.1 ⟨l, hl⟩) p.2 else ∅
        else ∅
    let F (i : (mixSpec X Z S M').Port)
        (p : (mixSpec X Z S M').In i × (mixR X Z m₀).D)
        (s : S) (v : (s : S) → D s) : Finset (D s) :=
      match i with
      | .inl _ => ∅
      | .inr b => if hl : l < b.1 then fAt (b.2 ⟨l, hl⟩) (p.1.1 ⟨l, hl⟩) p.2 s v else ∅
    refine sum_totalWeight_le_of_forall (mixR X Z m₀) .instruments _ (traceAt l) prog (fun _ ↦ σ₀) κ
      fun j ↦ sum_queryWeight_view_le_on (mixR X Z m₀) .instruments labHw prog (fun _ ↦ σ₀)
        (fun _ ↦ hσ₀) j isNonProgPort (hview j) (active l) (Cl l)
        (fun v i hi ↦ by cases i <;> [rfl; exact absurd trivial hi])
        (fun v i hi ↦ by
          cases i with
          | inl => rfl
          | inr b =>
              simp only [active, not_exists] at hi
              simp only [Cl]
              split_ifs with hl hg
              · exact absurd hg (hi hl)
              · rfl
              · rfl)
        srcs F
        (fun i p s v d ↦ by
          cases i with
          | inl _ => rfl
          | inr b =>
              by_cases hl : l < b.1
              case neg => simp [F, hl]
              simp only [F, hl, ↓reduceDIte]
              have hdep : ∀ (pt : SpongePort) (a : Addr X Z pt),
                  fAt pt a p.2 s (Function.update v s d) = fAt pt a p.2 s v := fun pt ↦ by
                cases pt with
                | h => exact fun a ↦ hFh a p.2 s v d
                | k => exact fun a ↦ hFk a p.2 s v d
                | k' => exact fun a ↦ hFk' a p.2 s v d
              exact hdep (b.2 ⟨l, hl⟩) (p.1.1 ⟨l, hl⟩))
        (fun v i p hp ↦ by
          cases i with
          | inl _ => exact hp.elim
          | inr b =>
              by_cases hl : l < b.1
              case neg => simp [Cl, hl] at hp; exact hp.elim
              by_cases hg : g (b.2 ⟨l, hl⟩) = true
              case neg => simp [Cl, hl, hg] at hp; exact hp.elim
              simp only [Cl, hl, hg, ↓reduceDIte, ↓reduceIte] at hp
              rcases hp with ⟨hlan, hinvp⟩
              simp only [srcs, F, hl, hg, ↓reduceDIte, ↓reduceIte]
              dsimp only [laneSet, Set.mem_ofPred_eq] at hlan
              have hdep : ∀ (pt : SpongePort) (a : Addr X Z pt),
                  hidAt (Hh v) (Hk v) (Hk' v) pt a p.2.2.1 →
                  ∃ s ∈ srcsAt pt a p.2, s ∉ labHw p.2 ∧ v s ∈ fAt pt a p.2 s v := fun pt ↦ by
                cases pt with
                | h => exact fun a ha ↦ hh v a p.2 hinvp ha.1 ha.2
                | k => exact fun a ha ↦ hk v a p.2 hinvp ha.1 ha.2
                | k' => exact fun a ha ↦ hk' v a p.2 hinvp ha.1 ha.2
              exact hdep (b.2 ⟨l, hl⟩) (p.1.1 ⟨l, hl⟩) hlan)
        κ
        (fun i p v ↦ by
          cases i with
          | inl _ => simp [srcs]
          | inr b =>
              by_cases hl : l < b.1
              case neg => simp [srcs, hl]
              by_cases hg : g (b.2 ⟨l, hl⟩) = true
              case neg => simp [srcs, hl, hg]
              simp only [srcs, F, hl, hg, ↓reduceDIte, ↓reduceIte]
              have hdep : ∀ (pt : SpongePort), g pt = true → ∀ (a : Addr X Z pt),
                  ∑ s ∈ srcsAt pt a p.2, ((fAt pt a p.2 s v).card : ℝ≥0∞) *
                    (Fintype.card (D s) : ℝ≥0∞)⁻¹ ≤ κ := fun pt hpt ↦ by
                cases pt with
                | h => exact fun a ↦ hκh hpt a p.2 v
                | k => exact fun a ↦ hκk hpt a p.2 v
                | k' => exact fun a ↦ hκk' hpt a p.2 v
              exact hdep (b.2 ⟨l, hl⟩) hg (p.1.1 ⟨l, hl⟩))
  have htrace (v : (s : S) → D s) :
      ∑' l, (mixR X Z m₀).totalWeight .instruments (traceAt l) (prog v) σ₀ ≤
        qL * ENNReal.ofReal σ₀.trace.re := by
    rw [← totalWeight_tsum_lanes (mixR X Z m₀) .instruments traceAt (prog v) σ₀]
    refine le_trans (totalWeight_le_totalWeight _ _ ?_ _ hσ₀)
      (totalWeight_chargeTrace_le (mixR X Z m₀) .instruments (mixSlotsOn X Z S M' g) (prog v) (hq v) hσ₀)
    intro i σ _
    rcases i with i | b
    · simp [traceAt, active]
    · rw [tsum_eq_sum (s := Finset.range b.1) fun l hl ↦ by
        simp [traceAt, active, show ¬ l < b.1 from mt Finset.mem_range.mpr hl]]
      rw [← Fin.sum_univ_eq_sum_range (fun l ↦ traceAt l (.inr b) σ)]
      simp only [traceAt, active, Fin.is_lt, exists_true_left, Fin.eta, mixSlotsOn]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  unfold uavg
  have hsum_tr : ∑ _v : (s : S) → D s, ENNReal.ofReal σ₀.trace.re ≤
      (Fintype.card ((s : S) → D s) : ℝ≥0∞) := by
    calc ∑ _v : (s : S) → D s, ENNReal.ofReal σ₀.trace.re
        ≤ ∑ _v : (s : S) → D s, (1 : ℝ≥0∞) := Finset.sum_le_sum fun _ _ ↦ htr
      _ = (Fintype.card ((s : S) → D s) : ℝ≥0∞) := by simp
  have hcard0 : (Fintype.card ((s : S) → D s) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardt : (Fintype.card ((s : S) → D s) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc (Fintype.card ((s : S) → D s) : ℝ≥0∞)⁻¹ *
        ∑ v, (mixR X Z m₀).totalWeight .instruments
          (mixLaneMassOn S M' g (Hh v) (Hk v) (Hk' v)) (prog v) σ₀
      ≤ (Fintype.card ((s : S) → D s) : ℝ≥0∞)⁻¹ *
          ∑ v, ∑' l : ℕ, (mixR X Z m₀).totalWeight .instruments
            (fun i ↦ diagMass (Cl l v i)) (prog v) σ₀ := by
        gcongr with v _; exact hsum_lanes v
    _ ≤ (Fintype.card ((s : S) → D s) : ℝ≥0∞)⁻¹ *
          (κ * ∑ v, ∑' l, (mixR X Z m₀).totalWeight .instruments (traceAt l) (prog v) σ₀) := by
        rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable,
          ← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable, ← ENNReal.tsum_mul_left (a := κ)]
        exact mul_le_mul_of_nonneg_left (tsum_le_tsum hper_lane) zero_le
    _ ≤ (Fintype.card ((s : S) → D s) : ℝ≥0∞)⁻¹ *
          (κ * (qL * (Fintype.card ((s : S) → D s) : ℝ≥0∞))) := by
        gcongr
        refine (Finset.sum_le_sum (fun v _ ↦ htrace v)).trans ?_
        rw [← Finset.mul_sum]
        gcongr
    _ = ((Fintype.card ((s : S) → D s) : ℝ≥0∞)⁻¹ * (Fintype.card ((s : S) → D s) : ℝ≥0∞)) *
          ((qL : ℝ≥0∞) * κ) := by ring
    _ = (qL : ℝ≥0∞) * κ := by rw [ENNReal.inv_mul_cancel hcard0 hcardt, one_mul]

/-- **Averaged `mixReadMass` bound on `mixR`**. -/
theorem uavg_mixReadMass_le [∀ s, Nonempty (D s)] (m₀ : Finset S × M') {Y : QReg → Type} {A : QReg}
    (prog : ((s : S) → D s) → QuantumComp LocalSig.instruments (mixSpec X Z S M') Y A)
    (ρ₀ : SubState A)
    (hview : ∀ j, ViewByOn (mixR X Z m₀) .instruments isNonProgPort labHw prog
      (fun _ ↦ ρ₀.matrix ⊗ₖ (mixR X Z m₀).init.matrix) j)
    (Hh : ((s : S) → D s) → Set Z) (Hk Hk' : ((s : S) → D s) → Set X)
    (inv : ((s : S) → D s) → HwReg X Z (Finset S × M') → Prop)
    (hinv : ∀ v, (mixR X Z m₀).ForallQueries .instruments
      (fun i E σ ↦ ∀ p, MatrixMap.traceRight _ E σ p p ≠ 0 → isReadPort i → inv v p.2)
      (prog v) (ρ₀.matrix ⊗ₖ (mixR X Z m₀).init.matrix))
    (sh : Z → HwReg X Z (Finset S × M') → Finset S)
    (sk sk' : X → HwReg X Z (Finset S × M') → Finset S)
    (Fh : Z → HwReg X Z (Finset S × M') → (s : S) → ((s : S) → D s) → Finset (D s))
    (Fk Fk' : X → HwReg X Z (Finset S × M') → (s : S) → ((s : S) → D s) → Finset (D s))
    (hFh : ∀ z r s v d, Fh z r s (Function.update v s d) = Fh z r s v)
    (hFk : ∀ y r s v d, Fk y r s (Function.update v s d) = Fk y r s v)
    (hFk' : ∀ y r s v d, Fk' y r s (Function.update v s d) = Fk' y r s v)
    (hh : ∀ v z r, inv v r → z ∈ Hh v → r.2.1.1 z = none → ∃ s ∈ sh z r, s ∉ labHw r ∧ v s ∈ Fh z r s v)
    (hk : ∀ v y r, inv v r → y ∈ Hk v → r.2.1.2.1 y = none → ∃ s ∈ sk y r, s ∉ labHw r ∧ v s ∈ Fk y r s v)
    (hk' : ∀ v y r, inv v r → y ∈ Hk' v → r.2.1.2.2 y = none → ∃ s ∈ sk' y r, s ∉ labHw r ∧ v s ∈ Fk' y r s v)
    (κ : ℝ≥0∞)
    (hκh : ∀ z r v, ∑ s ∈ sh z r, ((Fh z r s v).card : ℝ≥0∞) * (Fintype.card (D s) : ℝ≥0∞)⁻¹ ≤ κ)
    (hκk : ∀ y r v, ∑ s ∈ sk y r, ((Fk y r s v).card : ℝ≥0∞) * (Fintype.card (D s) : ℝ≥0∞)⁻¹ ≤ κ)
    (hκk' : ∀ y r v, ∑ s ∈ sk' y r, ((Fk' y r s v).card : ℝ≥0∞) * (Fintype.card (D s) : ℝ≥0∞)⁻¹ ≤ κ)
    {qR : ℕ}
    (hq : ∀ v, IFreeM.IsChargeBound (prog v) (portCharge fun i ↦ if isReadPort i then 1 else 0) qR) :
    uavg (fun v ↦ (mixR X Z m₀).totalWeight .instruments
        (mixReadMass (Hh v) (Hk v) (Hk' v)) (prog v)
        (ρ₀.matrix ⊗ₖ (mixR X Z m₀).init.matrix)) ≤
      (qR : ℝ≥0∞) * κ := by
  let σ₀ := ρ₀.matrix ⊗ₖ (mixR X Z m₀).init.matrix
  have hσ₀ : σ₀.PosSemidef := (ρ₀.prod (mixR X Z m₀).init).posSemidef
  have htr : ENNReal.ofReal σ₀.trace.re ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (ρ₀.prod (mixR X Z m₀).init).trace_re_le_one
  let Cr (v : (s : S) → D s) (i : (mixSpec X Z S M').Port) :
      Set ((mixSpec X Z S M').In i × (mixR X Z m₀).D) :=
    match i with
    | .inl (.inl (.inl (.inr (.readH z _)))) => {p | z ∈ Hh v ∧ p.2.2.1.1 z = none ∧ inv v p.2}
    | .inl (.inl (.inl (.inr (.readK y _)))) => {p | y ∈ Hk v ∧ p.2.2.1.2.1 y = none ∧ inv v p.2}
    | .inl (.inl (.inl (.inr (.readK' y _)))) => {p | y ∈ Hk' v ∧ p.2.2.1.2.2 y = none ∧ inv v p.2}
    | _ => ∅
  have hle_cr (v : (s : S) → D s) :
      (mixR X Z m₀).totalWeight .instruments (mixReadMass (Hh v) (Hk v) (Hk' v)) (prog v) σ₀ ≤
        (mixR X Z m₀).totalWeight .instruments (fun i ↦ diagMass (Cr v i)) (prog v) σ₀ := by
    refine totalWeight_le_of_forallQueries (mixR X Z m₀)
      (ForallQueries.mono .instruments (fun i E σ hi_inv ↦ ?_) (hinv v))
    rcases i with (((_ | (⟨z, _⟩ | ⟨y, _⟩ | ⟨y, _⟩)) | _) | _) | _
    · exact zero_le
    · exact diagMass_le_of_diag (M := MatrixMap.traceRight _ E σ)
        fun p hp hne ↦ ⟨hp.1, hp.2, hi_inv p hne trivial⟩
    · exact diagMass_le_of_diag (M := MatrixMap.traceRight _ E σ)
        fun p hp hne ↦ ⟨hp.1, hp.2, hi_inv p hne trivial⟩
    · exact diagMass_le_of_diag (M := MatrixMap.traceRight _ E σ)
        fun p hp hne ↦ ⟨hp.1, hp.2, hi_inv p hne trivial⟩
    · exact zero_le
    · exact zero_le
    · exact zero_le
  let srcs (i : (mixSpec X Z S M').Port)
      (p : (mixSpec X Z S M').In i × (mixR X Z m₀).D) : Finset S :=
    match i with
    | .inl (.inl (.inl (.inr (.readH z _)))) => sh z p.2
    | .inl (.inl (.inl (.inr (.readK y _)))) => sk y p.2
    | .inl (.inl (.inl (.inr (.readK' y _)))) => sk' y p.2
    | _ => ∅
  let F (i : (mixSpec X Z S M').Port)
      (p : (mixSpec X Z S M').In i × (mixR X Z m₀).D)
      (s : S) (v : (s : S) → D s) : Finset (D s) :=
    match i with
    | .inl (.inl (.inl (.inr (.readH z _)))) => Fh z p.2 s v
    | .inl (.inl (.inl (.inr (.readK y _)))) => Fk y p.2 s v
    | .inl (.inl (.inl (.inr (.readK' y _)))) => Fk' y p.2 s v
    | _ => ∅
  have hsum_cr :
      ∑ v : (s : S) → D s, (mixR X Z m₀).totalWeight .instruments
          (fun i ↦ diagMass (Cr v i)) (prog v) σ₀ ≤
        κ * (qR * ∑ _v : (s : S) → D s, ENNReal.ofReal σ₀.trace.re) := by
    refine (sum_totalWeight_le_of_forall (mixR X Z m₀) .instruments _ _ prog (fun _ ↦ σ₀) κ
      fun j ↦ sum_queryWeight_view_le_on (mixR X Z m₀) .instruments labHw prog (fun _ ↦ σ₀)
        (fun _ ↦ hσ₀) j isNonProgPort (hview j) isReadPort Cr
        (fun v i hi ↦ by rcases i with (((_ | _) | _) | _) | _ <;> first | rfl | exact absurd trivial hi)
        (fun v i hi ↦ by rcases i with (((_ | _) | _) | _) | _ <;> first | rfl | exact absurd trivial hi)
        srcs F
        (fun i p s v d ↦ by
          rcases i with (((_ | (⟨z, _⟩ | ⟨y, _⟩ | ⟨y, _⟩)) | _) | _) | _
          · rfl
          · exact hFh z p.2 s v d
          · exact hFk y p.2 s v d
          · exact hFk' y p.2 s v d
          · rfl
          · rfl
          · rfl)
        (fun v i p hp ↦ by
          rcases i with (((_ | (⟨z, _⟩ | ⟨y, _⟩ | ⟨y, _⟩)) | _) | _) | _
          · exact hp.elim
          · exact hh v z p.2 hp.2.2 hp.1 hp.2.1
          · exact hk v y p.2 hp.2.2 hp.1 hp.2.1
          · exact hk' v y p.2 hp.2.2 hp.1 hp.2.1
          · exact hp.elim
          · exact hp.elim
          · exact hp.elim)
        κ
        (fun i p v ↦ by
          rcases i with (((_ | (⟨z, _⟩ | ⟨y, _⟩ | ⟨y, _⟩)) | _) | _) | _
          · simp [srcs]
          · exact hκh z p.2 v
          · exact hκk y p.2 v
          · exact hκk' y p.2 v
          · simp [srcs]
          · simp [srcs]
          · simp [srcs])).trans
      (mul_le_mul_of_nonneg_left ?_ zero_le)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ ↦
      totalWeight_trace_le_of_isChargeBound' (mixR X Z m₀) .instruments isReadPort
        (prog v) (hq v) hσ₀
  unfold uavg
  have hsum_tr : ∑ _v : (s : S) → D s, ENNReal.ofReal σ₀.trace.re ≤
      (Fintype.card ((s : S) → D s) : ℝ≥0∞) := by
    calc ∑ _v : (s : S) → D s, ENNReal.ofReal σ₀.trace.re
        ≤ ∑ _v : (s : S) → D s, (1 : ℝ≥0∞) := Finset.sum_le_sum fun _ _ ↦ htr
      _ = (Fintype.card ((s : S) → D s) : ℝ≥0∞) := by simp
  have hcard0 : (Fintype.card ((s : S) → D s) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardt : (Fintype.card ((s : S) → D s) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc (Fintype.card ((s : S) → D s) : ℝ≥0∞)⁻¹ *
        ∑ v, (mixR X Z m₀).totalWeight .instruments (mixReadMass (Hh v) (Hk v) (Hk' v)) (prog v) σ₀
      ≤ (Fintype.card ((s : S) → D s) : ℝ≥0∞)⁻¹ *
          ∑ v, (mixR X Z m₀).totalWeight .instruments (fun i ↦ diagMass (Cr v i)) (prog v) σ₀ := by
        gcongr with v _; exact hle_cr v
    _ ≤ (Fintype.card ((s : S) → D s) : ℝ≥0∞)⁻¹ *
          (κ * (qR * (Fintype.card ((s : S) → D s) : ℝ≥0∞))) := by
        gcongr; exact hsum_cr.trans (by gcongr)
    _ = ((Fintype.card ((s : S) → D s) : ℝ≥0∞)⁻¹ * (Fintype.card ((s : S) → D s) : ℝ≥0∞)) *
          ((qR : ℝ≥0∞) * κ) := by ring
    _ = (qR : ℝ≥0∞) * κ := by
        rw [ENNReal.inv_mul_cancel hcard0 hcardt, one_mul]

/-- **Leaf guessing bound on `mixR`**. -/
theorem uavg_leaf_hit_le [∀ s, Nonempty (D s)] (m₀ : Finset S × M') {α : Type}
    (prog : ((s : S) → D s) → QComp (mixSpec X Z S M') U U α)
    (ρ₀ : SubState U)
    (hlazy : ∀ a : α, Lazy (labMix m₀ U) fun v ↦
      ((mixR X Z m₀).run .instruments (prog v)).branch ⟨U, ⟨rfl, a⟩⟩
        (ρ₀.matrix ⊗ₖ (mixR X Z m₀).init.matrix))
    (Win : ((s : S) → D s) → α → Prop)
    (srcs : α → Finset S)
    (Bad : α → (s : S) → Finset (D s))
    (hwin : ∀ v a (r : (mixR X Z m₀).D),
      (((mixR X Z m₀).run .instruments (prog v)).branch ⟨U, ⟨rfl, a⟩⟩
        (ρ₀.matrix ⊗ₖ (mixR X Z m₀).init.matrix)) ((), r) ((), r) ≠ 0 →
      Win v a → ∃ s ∈ srcs a, s ∉ labHw r ∧ v s ∈ Bad a s)
    (δ : ℝ≥0∞)
    (hδ : ∀ a, ∑ s ∈ srcs a, ((Bad a s).card : ℝ≥0∞) * (Fintype.card (D s) : ℝ≥0∞)⁻¹ ≤ δ) :
    letI : MeasurableSpace (α × ((s : S) → D s)) := ⊤
    uavg (fun v ↦ (mixR X Z m₀).evalDistMap .instruments (prog v) ρ₀
        (fun p ↦ (p.2.2, v)) {q | Win q.2 q.1}) ≤ δ := by
  let _ : MeasurableSpace (α × ((s : S) → D s)) := ⊤
  let σ₀ := ρ₀.matrix ⊗ₖ (mixR X Z m₀).init.matrix
  have hσ₀ : σ₀.PosSemidef := (ρ₀.prod (mixR X Z m₀).init).posSemidef
  let eα : α ≃ Σ u, QuantumComp₂.Leaf U α u :=
    { toFun := fun a ↦ ⟨U, ⟨rfl, a⟩⟩
      invFun := fun ⟨_, ⟨_, a⟩⟩ ↦ a
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ⟨hEq, _⟩⟩ ↦ by subst hEq; rfl }
  let M (v : (s : S) → D s) (a : α) : Matrix (U × (mixR X Z m₀).D) (U × (mixR X Z m₀).D) ℂ :=
    ((mixR X Z m₀).run .instruments (prog v)).branch ⟨U, ⟨rfl, a⟩⟩ σ₀
  have hMpos (v : (s : S) → D s) (a : α) : (M v a).PosSemidef :=
    ((mixR X Z m₀).run .instruments (prog v)).posSemidef_branch_apply _ hσ₀
  have heval (v : (s : S) → D s) :
      (mixR X Z m₀).evalDistMap .instruments (prog v) ρ₀ (fun p ↦ (p.2.2, v)) {q | Win q.2 q.1} =
        ∑' a : α, if Win v a then ENNReal.ofReal (M v a).trace.re else 0 := by
    erw [QuantumRuntime.evalDistMap_apply (mixR X Z m₀) .instruments (prog v) ρ₀ _
      MeasurableSpace.measurableSet_top]
    rw [← eα.tsum_eq]
    refine tsum_congr fun a ↦ ?_
    dsimp only [eα, Equiv.coe_fn_mk, M]
    by_cases h : Win v a
    · simp only [h, ↓reduceIte, Set.indicator_of_mem (show (a, v) ∈ {q | Win q.2 q.1} from h),
        Pi.one_apply, mul_one]
      rfl
    · simp [h]
  have hper_a (a : α) :
      ∑ v : (s : S) → D s, (if Win v a then ENNReal.ofReal (M v a).trace.re else 0) ≤
        δ * ∑ v : (s : S) → D s, ENNReal.ofReal (M v a).trace.re := by
    have htr_eq (v : (s : S) → D s) :
        ENNReal.ofReal (M v a).trace.re =
          ∑ r : (mixR X Z m₀).D, ENNReal.ofReal ((M v a) ((), r) ((), r)).re := by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      rw [Fintype.sum_prod_type (f := fun p : U × (mixR X Z m₀).D ↦ ((M v a) p p).re),
        Fintype.sum_unique]
      exact ENNReal.ofReal_sum_of_nonneg fun r _ ↦
        (Complex.nonneg_iff.mp ((hMpos v a).diag_nonneg (i := ((), r)))).1
    simp_rw [htr_eq]
    have hsplit (v : (s : S) → D s) :
        (if Win v a then ∑ r : (mixR X Z m₀).D, ENNReal.ofReal ((M v a) ((), r) ((), r)).re else 0) ≤
          ∑ r : (mixR X Z m₀).D,
            (if ∃ s ∈ srcs a, s ∉ labHw r ∧ v s ∈ Bad a s then
              ENNReal.ofReal ((M v a) ((), r) ((), r)).re else 0) := by
      by_cases hw : Win v a
      · simp only [hw, ↓reduceIte]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        by_cases h0 : (M v a) ((), r) ((), r) = 0
        · simp [h0]
        · simp [hwin v a r h0 hw]
      · simp [hw]
    have hper_r (r : (mixR X Z m₀).D) :
        ∑ v : (s : S) → D s,
            (if ∃ s ∈ srcs a, s ∉ labHw r ∧ v s ∈ Bad a s then
              ENNReal.ofReal ((M v a) ((), r) ((), r)).re else 0) ≤
          δ * ∑ v : (s : S) → D s, ENNReal.ofReal ((M v a) ((), r) ((), r)).re := by
      calc ∑ v : (s : S) → D s,
              (if ∃ s ∈ srcs a, s ∉ labHw r ∧ v s ∈ Bad a s then
                ENNReal.ofReal ((M v a) ((), r) ((), r)).re else 0)
          ≤ ∑ v : (s : S) → D s, ∑ s ∈ srcs a,
              (if s ∉ labHw r ∧ v s ∈ Bad a s then
                ENNReal.ofReal ((M v a) ((), r) ((), r)).re else 0) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            by_cases hex : ∃ s ∈ srcs a, s ∉ labHw r ∧ v s ∈ Bad a s
            · obtain ⟨s, hs, hcond⟩ := hex
              simp only [show ∃ s ∈ srcs a, s ∉ labHw r ∧ v s ∈ Bad a s from ⟨s, hs, hcond⟩, ↓reduceIte]
              have hle := Finset.single_le_sum
                (f := fun s ↦ if s ∉ labHw r ∧ v s ∈ Bad a s then ENNReal.ofReal ((M v a) ((), r) ((), r)).re else 0)
                (fun _ _ ↦ zero_le) hs
              simpa [hcond] using hle
            · simp [hex]
        _ = ∑ s ∈ srcs a, ∑ v : (s : S) → D s,
              (if s ∉ labHw r ∧ v s ∈ Bad a s then
                ENNReal.ofReal ((M v a) ((), r) ((), r)).re else 0) := Finset.sum_comm
        _ ≤ ∑ s ∈ srcs a, (((Bad a s).card : ℝ≥0∞) * (Fintype.card (D s) : ℝ≥0∞)⁻¹) *
              ∑ v : (s : S) → D s, ENNReal.ofReal ((M v a) ((), r) ((), r)).re := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            by_cases hmem : s ∈ labHw r
            · simp [hmem]
            · let split : ((s' : S) → D s') ≃ D s × ((t : {s' : S // s' ≠ s}) → D t.1) :=
                { toFun := fun v ↦ (v s, fun t ↦ v t.1)
                  invFun := fun p t ↦ if h : t = s then h ▸ p.1 else p.2 ⟨t, h⟩
                  left_inv := fun v ↦ funext fun t ↦ by
                    dsimp only; split_ifs with h
                    · subst h; rfl
                    · rfl
                  right_inv := fun ⟨d, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨t, ht⟩ ↦ by simp [ht]) }
              have hindep (d₁ d₂ : D s) (g : (t : {s' : S // s' ≠ s}) → D t.1) :
                  M (split.symm (d₁, g)) a ((), r) ((), r) = M (split.symm (d₂, g)) a ((), r) ((), r) := by
                refine hlazy a ((), r) ((), r) _ _ fun t ht ↦ ?_
                have hts : t ≠ s := fun heq ↦ hmem (by simpa [labMix, heq] using ht)
                simp [split, hts]
              obtain ⟨d₀⟩ : Nonempty (D s) := inferInstance
              have hL : (∑ v : (s : S) → D s,
                  if s ∉ labHw r ∧ v s ∈ Bad a s then
                    ENNReal.ofReal ((M v a) ((), r) ((), r)).re else 0) =
                  ((Bad a s).card : ℝ≥0∞) * ∑ g : (t : {s' : S // s' ≠ s}) → D t.1,
                    ENNReal.ofReal ((M (split.symm (d₀, g)) a) ((), r) ((), r)).re := by
                rw [← split.symm.sum_comp, Fintype.sum_prod_type]
                have hstep (d : D s) :
                    (∑ g : (t : {s' : S // s' ≠ s}) → D t.1,
                      if s ∉ labHw r ∧ (split.symm (d, g)) s ∈ Bad a s then
                        ENNReal.ofReal ((M (split.symm (d, g)) a) ((), r) ((), r)).re else 0) =
                    (if d ∈ Bad a s then (1 : ℝ≥0∞) else 0) *
                      ∑ g : (t : {s' : S // s' ≠ s}) → D t.1,
                        ENNReal.ofReal ((M (split.symm (d₀, g)) a) ((), r) ((), r)).re := by
                  by_cases hd : d ∈ Bad a s
                  · simp only [hmem, not_false_eq_true, true_and, hd, ↓reduceIte, one_mul]
                    refine Finset.sum_congr rfl fun g _ ↦ ?_
                    have hv : (split.symm (d, g)) s = d := by simp [split]
                    simp only [hv, hd, ↓reduceIte, hindep d d₀ g]
                  · simp only [hd, ↓reduceIte, zero_mul]
                    refine Finset.sum_eq_zero fun g _ ↦ ?_
                    have hv : (split.symm (d, g)) s = d := by simp [split]
                    simp [hv, hd]
                simp_rw [hstep, ← Finset.sum_mul]
                congr 1
                simp
              have hR : (∑ v : (s : S) → D s, ENNReal.ofReal ((M v a) ((), r) ((), r)).re) =
                  (Fintype.card (D s) : ℝ≥0∞) * ∑ g : (t : {s' : S // s' ≠ s}) → D t.1,
                    ENNReal.ofReal ((M (split.symm (d₀, g)) a) ((), r) ((), r)).re := by
                rw [← split.symm.sum_comp, Fintype.sum_prod_type]
                simp_rw [hindep _ d₀ _, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              rw [hL, hR, ← mul_assoc, mul_assoc ((Bad a s).card : ℝ≥0∞),
                ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
                  (ENNReal.natCast_ne_top _), mul_one]
        _ = (∑ s ∈ srcs a, ((Bad a s).card : ℝ≥0∞) * (Fintype.card (D s) : ℝ≥0∞)⁻¹) *
              ∑ v : (s : S) → D s, ENNReal.ofReal ((M v a) ((), r) ((), r)).re :=
            (Finset.sum_mul ..).symm
        _ ≤ δ * ∑ v : (s : S) → D s, ENNReal.ofReal ((M v a) ((), r) ((), r)).re :=
            mul_le_mul_left (hδ a) _
    calc ∑ v : (s : S) → D s, (if Win v a then ∑ r : (mixR X Z m₀).D,
            ENNReal.ofReal ((M v a) ((), r) ((), r)).re else 0)
        ≤ ∑ v : (s : S) → D s, ∑ r : (mixR X Z m₀).D,
            (if ∃ s ∈ srcs a, s ∉ labHw r ∧ v s ∈ Bad a s then
              ENNReal.ofReal ((M v a) ((), r) ((), r)).re else 0) :=
          Finset.sum_le_sum fun v _ ↦ hsplit v
      _ = ∑ r : (mixR X Z m₀).D, ∑ v : (s : S) → D s,
            (if ∃ s ∈ srcs a, s ∉ labHw r ∧ v s ∈ Bad a s then
              ENNReal.ofReal ((M v a) ((), r) ((), r)).re else 0) := Finset.sum_comm
      _ ≤ ∑ r : (mixR X Z m₀).D,
            δ * ∑ v : (s : S) → D s, ENNReal.ofReal ((M v a) ((), r) ((), r)).re :=
          Finset.sum_le_sum fun r _ ↦ hper_r r
      _ = δ * ∑ v : (s : S) → D s, ∑ r : (mixR X Z m₀).D,
            ENNReal.ofReal ((M v a) ((), r) ((), r)).re := by
          rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum_tr_le (v : (s : S) → D s) :
      ∑' a : α, ENNReal.ofReal (M v a).trace.re ≤ 1 := by
    have h1 := ((mixR X Z m₀).run .instruments (prog v)).isCPTNIFamily.tsum_ofReal_trace_re_le hσ₀
    rw [← eα.tsum_eq] at h1
    exact h1.trans (ENNReal.ofReal_le_one.mpr (ρ₀.prod (mixR X Z m₀).init).trace_re_le_one)
  have hcard0 : (Fintype.card ((s : S) → D s) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardt : (Fintype.card ((s : S) → D s) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  unfold uavg
  simp_rw [heval]
  calc (Fintype.card ((s : S) → D s) : ℝ≥0∞)⁻¹ *
        ∑ v : (s : S) → D s, ∑' a : α, (if Win v a then ENNReal.ofReal (M v a).trace.re else 0)
      = (Fintype.card ((s : S) → D s) : ℝ≥0∞)⁻¹ *
          ∑' a : α, ∑ v : (s : S) → D s, (if Win v a then ENNReal.ofReal (M v a).trace.re else 0) := by
        congr 1
        exact (Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)).symm
    _ ≤ (Fintype.card ((s : S) → D s) : ℝ≥0∞)⁻¹ *
          ∑' a : α, δ * ∑ v : (s : S) → D s, ENNReal.ofReal (M v a).trace.re := by
        gcongr with a; exact hper_a a
    _ = (Fintype.card ((s : S) → D s) : ℝ≥0∞)⁻¹ *
          (δ * ∑ v : (s : S) → D s, ∑' a : α, ENNReal.ofReal (M v a).trace.re) := by
        rw [ENNReal.tsum_mul_left]
        congr 2
        exact Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)
    _ ≤ (Fintype.card ((s : S) → D s) : ℝ≥0∞)⁻¹ * (δ * (Fintype.card ((s : S) → D s) : ℝ≥0∞)) := by
        gcongr
        calc ∑ v : (s : S) → D s, ∑' a : α, ENNReal.ofReal (M v a).trace.re
            ≤ ∑ _v : (s : S) → D s, (1 : ℝ≥0∞) := Finset.sum_le_sum fun v _ ↦ hsum_tr_le v
          _ = (Fintype.card ((s : S) → D s) : ℝ≥0∞) := by simp
    _ = ((Fintype.card ((s : S) → D s) : ℝ≥0∞)⁻¹ * (Fintype.card ((s : S) → D s) : ℝ≥0∞)) * δ := by
        ring
    _ = δ := by
        rw [ENNReal.inv_mul_cancel hcard0 hcardt, one_mul]

end PolyAvg

end leanXMSS.QuantumGame.Xmss.LazyMix
