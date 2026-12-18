module

public import Proof.Quantum.Xmss.StaticTree

@[expose] public section

/-!
# Run 1: Adaptive hidden-chain bound (`UnopenedChainHit`)

Completes Run 1 on the detached `GoodP` world by combining:
1. **Polymorphic invariant & `mixReadRec` support (`PolyInv`)**: establishes that on `mixR`,
   `pre ;; compileMix π (twoPhaseBlock ...) x ;; readRecPost` preserves the hardwiring invariant
   `HwDomSub W r.2.1 ∧ ∀ s ∈ labHw r, ∀ e ∈ chainEntries s, e.InDom r.2.1` at every layer and
   read query, satisfies `Lazy` and `ViewByOn` on all non-program ports, and guarantees
   `opened = labHw r` at every nonzero leaf diagonal entry.
2. **Symbolic classical randomizer (`MixRandomizer`)**: implements `Spec.randomizer` via
   `mixSpongeHash` (`mixReadK`/`mixReadK'`/`mixReadH`) by recursion on `attempts : ℕ` (never
   unfolding `ATTEMPTS = 2^32`), preserving `HwReg.2`, matching `Spec.runFixed` under `DetOnLabel`,
   using `0` quantum sublayers and `≤ 3 * attempts` classical reads, with every `readK` carrying
   `byteOfRate y 124 _ = padFirst` (disjoint from all `CHAIN` entering blocks).
3. **Hidden-chain bound (`UnopenedMain`)**: wires `StaticTree.avg_starts_t_le_chain_pub`,
   `MixBridge.evalDistMap_mix1R_eq_avg_consistent`,
   `CompileBridge.evalDistMap_pre_compileMix_logged_readRec_fnMixR`,
   `Difference.uavg_win_mix1R_le_total`, and `LazyMix.{uavg_mixLaneMass_le, uavg_mixReadMass_le,
   uavg_leaf_hit_le}` to prove `unopenedChainHit_bound`.
-/

open IPFunctor Matrix MeasureTheory
open scoped ENNReal Kronecker ComplexOrder

namespace leanXMSS.QuantumGame.Xmss.UnopenedBound

open Model Spec Keccak
open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Sponge.Short _root_.Quantum.QuantumRuntime
open _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly _root_.Quantum.Parallel
open leanXMSS.QuantumGame leanXMSS.QuantumGame.Parallel
open leanXMSS.QuantumGame.Parallel.Qrpm.Round
open leanXMSS.QuantumGame.Xmss
open leanXMSS.QuantumGame.Xmss.Schedule
open leanXMSS.QuantumGame.Xmss.MixBridge
open leanXMSS.QuantumGame.Xmss.CompileBridge
open leanXMSS.QuantumGame.Xmss.LazyMix
open leanXMSS.QuantumGame.Xmss.StaticTree

/-! ## Section 1: Polymorphic `mixR` invariants, `Lazy`/`ViewByOn`, and `readRecPost` support -/

section PolyHwDom

variable {X Z : Type}

/-- Domain inclusion of hardwired tables `H₁ ⊆ H₂`. -/
def HwDomSub (H₁ H₂ : Hw X Z) : Prop :=
  (∀ z, H₁.1 z ≠ none → H₂.1 z ≠ none) ∧
  (∀ x, H₁.2.1 x ≠ none → H₂.2.1 x ≠ none) ∧
  (∀ x, H₁.2.2 x ≠ none → H₂.2.2 x ≠ none)

theorem HwDomSub.refl (H : Hw X Z) : HwDomSub H H :=
  ⟨fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h⟩

theorem HwDomSub.trans {H₁ H₂ H₃ : Hw X Z} (h₁ : HwDomSub H₁ H₂) (h₂ : HwDomSub H₂ H₃) :
    HwDomSub H₁ H₃ :=
  ⟨fun z hz ↦ h₂.1 z (h₁.1 z hz), fun x hx ↦ h₂.2.1 x (h₁.2.1 x hx),
   fun x hx ↦ h₂.2.2 x (h₁.2.2 x hx)⟩

theorem hwDomSub_progUpdate [DecidableEq X] [DecidableEq Z] (c : HwProg X Z) (H : Hw X Z) :
    HwDomSub H (progUpdate c H) := by
  cases c with
  | programH z v =>
      refine ⟨fun z' hz' ↦ ?_, fun _ h ↦ h, fun _ h ↦ h⟩
      dsimp only [progUpdate]
      by_cases h : z' = z
      · subst h; simp
      · simpa [Function.update_of_ne h] using hz'
  | programK x v =>
      refine ⟨fun _ h ↦ h, fun x' hx' ↦ ?_, fun _ h ↦ h⟩
      dsimp only [progUpdate]
      by_cases h : x' = x
      · subst h; simp
      · simpa [Function.update_of_ne h] using hx'
  | programK' x v =>
      refine ⟨fun _ h ↦ h, fun _ h ↦ h, fun x' hx' ↦ ?_⟩
      dsimp only [progUpdate]
      by_cases h : x' = x
      · subst h; simp
      · simpa [Function.update_of_ne h] using hx'

theorem inDom_of_hwDomSub {e : HwEntry X Z} {H₁ H₂ : Hw X Z} (he : e.InDom H₁)
    (h : HwDomSub H₁ H₂) : e.InDom H₂ := by
  cases e with
  | h z _ => exact h.1 z he
  | k x _ => exact h.2.1 x he
  | k' x _ => exact h.2.2 x he

/-- `progOfEntry e` is the `HwProg` programmed by `mixProgEntry e`. -/
def progOfEntry : HwEntry X Z → HwProg X Z
  | .h z v => .programH z v
  | .k x v => .programK x v
  | .k' x v => .programK' x v

theorem inDom_progUpdate_progOfEntry [DecidableEq X] [DecidableEq Z] (e : HwEntry X Z) (H : Hw X Z) :
    e.InDom (progUpdate (progOfEntry e) H) := by
  cases e <;> simp [HwEntry.InDom, progOfEntry, progUpdate]

theorem onlyPorts_mono {sp : QuantumOracleSpec.{0, 0}} {P Q : sp.Port → Prop}
    (hpq : ∀ i, P i → Q i) {Y : QReg → Type} :
    ∀ {A : QReg} {x : QuantumComp LocalSig.instruments sp Y A},
      OnlyPorts P x → OnlyPorts Q x
  | _, .pure _, _ => trivial
  | _, .liftBind (.prim _) _, h => fun b ↦ onlyPorts_mono hpq (h b)
  | _, .liftBind (.query i _ _) _, h => ⟨hpq i h.1, fun r ↦ onlyPorts_mono hpq (h.2 r)⟩

theorem onlyPorts_qcomp_bind {sp : QuantumOracleSpec.{0, 0}} {P : sp.Port → Prop}
    {A B C : QReg} {α β : Type} {x : QComp sp A B α} {k : α → QComp sp B C β}
    (hx : OnlyPorts P x) (hk : ∀ a, OnlyPorts P (k a)) :
    OnlyPorts P (x.bind k) :=
  onlyPorts_bind hx fun _ ⟨hEq, a⟩ ↦ by subst hEq; exact hk a

end PolyHwDom

section PolyInv

variable {X Z S M' : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M']
  {m : ℕ}

/-- Every nonzero entry of `σ` has both `mixR` register indices satisfying `P`. -/
def RegSupp (m₀ : Finset S × M') {A : Type} (P : HwReg X Z (Finset S × M') → Prop)
    (σ : Matrix (A × (mixR X Z m m₀).D) (A × (mixR X Z m m₀).D) ℂ) : Prop :=
  ∀ a₁ a₂ r₁ r₂, σ (a₁, r₁) (a₂, r₂) ≠ 0 → P r₁ ∧ P r₂

theorem RegSupp.mono {m₀ : Finset S × M'} {A : Type} {P Q : HwReg X Z (Finset S × M') → Prop}
    {σ : Matrix (A × (mixR X Z m m₀).D) (A × (mixR X Z m m₀).D) ℂ}
    (h : RegSupp m₀ P σ) (hpq : ∀ r, P r → Q r) : RegSupp m₀ Q σ :=
  fun a₁ a₂ r₁ r₂ hne ↦ ⟨hpq r₁ (h a₁ a₂ r₁ r₂ hne).1, hpq r₂ (h a₁ a₂ r₁ r₂ hne).2⟩

theorem regSupp_init (m₀ : Finset S × M') {A : QReg} (ρ₀ : SubState A)
    {P : HwReg X Z (Finset S × M') → Prop} (hP : ∀ x, P (x, (hwEmpty X Z, m₀))) :
    RegSupp (m := m) m₀ P (ρ₀.matrix ⊗ₖ (mixR X Z m m₀).init.matrix) := by
  intro a₁ a₂ r₁ r₂ hne
  simp only [kroneckerMap_apply] at hne
  have h0 : (initHw X Z m₀).matrix r₁ r₂ ≠ 0 := right_ne_zero_of_mul hne
  have h1 : r₁ = ((Database.empty, Database.empty, Database.empty), hwEmpty X Z, m₀) ∧
      r₂ = ((Database.empty, Database.empty, Database.empty), hwEmpty X Z, m₀) := by
    let r₁' : HwReg X Z (Finset S × M') := r₁
    let r₂' : HwReg X Z (Finset S × M') := r₂
    change r₁' = _ ∧ r₂' = _
    by_contra hne'
    apply h0
    change (Matrix.single ((Database.empty, Database.empty, Database.empty), hwEmpty X Z, m₀)
      ((Database.empty, Database.empty, Database.empty), hwEmpty X Z, m₀) (1 : ℂ)) r₁' r₂' = 0
    rw [Matrix.single_apply]
    split_ifs with heq
    · exact absurd ⟨heq.1.symm, heq.2.symm⟩ hne'
    · rfl
  rw [h1.1, h1.2]
  exact ⟨hP _, hP _⟩

theorem regSupp_frame_local (m₀ : Finset S × M') {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (Φ : MatrixMap A B) {P : HwReg X Z (Finset S × M') → Prop}
    {σ : Matrix (A × (mixR X Z m m₀).D) (A × (mixR X Z m m₀).D) ℂ}
    (hσ : RegSupp (m := m) m₀ P σ) :
    RegSupp (m := m) m₀ P (Φ.amplify (mixR X Z m m₀).D σ) := by
  intro b₁ b₂ r₁ r₂ hne
  by_contra hnot
  have hzero : σ.submatrix (·, r₁) (·, r₂) = 0 := by
    ext a₁ a₂
    by_contra h0
    exact hnot (hσ a₁ a₂ r₁ r₂ h0)
  apply hne
  rw [MatrixMap.amplify_apply, hzero, map_zero, Matrix.zero_apply]

theorem regSupp_callInput (m₀ : Finset S × M') {A I E : QReg} (ℓ : A.carrier ≃ I.carrier × E.carrier)
    {P : HwReg X Z (Finset S × M') → Prop}
    {σ : Matrix (A × (mixR X Z m m₀).D) (A × (mixR X Z m m₀).D) ℂ}
    (hσ : RegSupp (m := m) m₀ P σ) :
    RegSupp (m := m) m₀ P (callInput (D := (mixR X Z m m₀).D.carrier) ℓ σ) := by
  intro i₁ i₂ r₁ r₂ hne
  simp only [callInput] at hne
  obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  simp only [SubInstrument.relabel_branch_apply, submatrix_apply] at he
  exact hσ _ _ r₁ r₂ he

theorem regSupp_queryStep (m₀ : Finset S × M') (i : (mixSpec X Z S M' m).Port)
    {A : QReg} (E : QReg) (ℓ : A.carrier ≃ ((mixSpec X Z S M' m).In i).carrier × E.carrier)
    (r : (mixSpec X Z S M' m).Result i) {P Q : HwReg X Z (Finset S × M') → Prop}
    (hstep : ∀ o d' j d, mixKraus2 X Z S M' m m₀ i r (o, d') (j, d) ≠ 0 → P d → Q d')
    {σ : Matrix (A × (mixR X Z m m₀).D) (A × (mixR X Z m m₀).D) ℂ}
    (hσ : RegSupp (m := m) m₀ P σ) :
    RegSupp (m := m) m₀ Q (((mixR X Z m m₀).queryStep i E ℓ).branch r σ) := by
  intro ⟨o₁, e₁⟩ ⟨o₂, e₂⟩ d₁ d₂ hne
  have hne' : (MatrixMap.conj (mixKraus2 X Z S M' m m₀ i r)
      (((SubInstrument.relabel (queryEquivIn ℓ (mixR X Z m m₀).D)).branch () σ).submatrix
        (·, e₁) (·, e₂))) (o₁, d₁) (o₂, d₂) ≠ 0 := by
    rw [QuantumRuntime.queryStep, SubInstrument.bind, DSubInstrument.branch_bind_unit,
      DSubInstrument.branch_bind_bind_unit_ret, LinearMap.comp_apply, LinearMap.comp_apply,
      DSubInstrument.branch_frame_apply, mixR_branch] at hne
    erw [SubInstrument.relabel_branch_apply, submatrix_apply, MatrixMap.amplify_apply] at hne
    exact hne
  simp only [MatrixMap.conj_apply, Matrix.mul_apply, conjTranspose_apply] at hne'
  obtain ⟨⟨j₂, s₂⟩, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
  have hk2 : mixKraus2 X Z S M' m m₀ i r (o₂, d₂) (j₂, s₂) ≠ 0 :=
    star_ne_zero.mp (right_ne_zero_of_mul h2)
  obtain ⟨⟨j₁, s₁⟩, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul h2)
  have hk1 : mixKraus2 X Z S M' m m₀ i r (o₁, d₁) (j₁, s₁) ≠ 0 := left_ne_zero_of_mul h1
  have hmid : (((SubInstrument.relabel (queryEquivIn ℓ (mixR X Z m m₀).D)).branch () σ).submatrix
      (·, e₁) (·, e₂)) (j₁, s₁) (j₂, s₂) ≠ 0 := right_ne_zero_of_mul h1
  simp only [submatrix_apply, SubInstrument.relabel_branch_apply] at hmid
  obtain ⟨hp1, hp2⟩ := hσ _ _ s₁ s₂ hmid
  exact ⟨hstep o₁ d₁ j₁ s₁ hk1 hp1, hstep o₂ d₂ j₂ s₂ hk2 hp2⟩

/-- A `mixSpec` port preserves both `r.2.1` (hardwired table) and `labHw r` (`r.2.2.1`). -/
def PreservesHwLab : (mixSpec X Z S M' m).Port → Prop
  | .inr _ => True
  | .inl (.inl (.inl (.inr (.readH _ upd)))) => ∀ m' o, (upd m' o).1 = m'.1
  | .inl (.inl (.inl (.inr (.readK _ upd)))) => ∀ m' o, (upd m' o).1 = m'.1
  | .inl (.inl (.inl (.inr (.readK' _ upd)))) => ∀ m' o, (upd m' o).1 = m'.1
  | _ => False

omit [Nonempty X] [Nonempty Z] in
theorem preservesHwLab_eq (m₀ : Finset S × M') (i : (mixSpec X Z S M' m).Port)
    (hi : PreservesHwLab i) (r : (mixSpec X Z S M' m).Result i)
    (o : (mixSpec X Z S M' m).Out i) (d' : HwReg X Z (Finset S × M'))
    (j : (mixSpec X Z S M' m).In i) (d : HwReg X Z (Finset S × M'))
    (h : mixKraus2 X Z S M' m m₀ i r (o, d') (j, d) ≠ 0) :
    d'.2.1 = d.2.1 ∧ labHw d' = labHw d := by
  rcases i with (((_ | (⟨z, upd⟩ | ⟨x, upd⟩ | ⟨x, upd⟩)) | _) | _) | b
  · exact hi.elim
  · change hwReadKraus (HwRead.readH z upd) r (o, d') (j, d) ≠ 0 at h
    simp only [hwReadKraus, readKrausH] at h
    obtain ⟨hp, hφ⟩ := clsKraus_ne_zero_cls (one_kronecker_ne_zero h).2
    have h1 := congrArg Prod.fst hφ
    have h2 := congrArg (fun p : Hw X Z × (Finset S × M') ↦ p.2.1) hφ
    exact ⟨h1, by dsimp only [labHw]; rw [h2, hi, ← hp]⟩
  · change hwReadKraus (HwRead.readK x upd) r (o, d') (j, d) ≠ 0 at h
    simp only [hwReadKraus, readKrausK] at h
    obtain ⟨hp, hφ⟩ := clsKraus_ne_zero_cls (one_kronecker_ne_zero h).2
    have h1 := congrArg Prod.fst hφ
    have h2 := congrArg (fun p : Hw X Z × (Finset S × M') ↦ p.2.1) hφ
    exact ⟨h1, by dsimp only [labHw]; rw [h2, hi, ← hp]⟩
  · change hwReadKraus (HwRead.readK' x upd) r (o, d') (j, d) ≠ 0 at h
    simp only [hwReadKraus, readKrausK'] at h
    obtain ⟨hp, hφ⟩ := clsKraus_ne_zero_cls (one_kronecker_ne_zero h).2
    have h1 := congrArg Prod.fst hφ
    have h2 := congrArg (fun p : Hw X Z × (Finset S × M') ↦ p.2.1) hφ
    exact ⟨h1, by dsimp only [labHw]; rw [h2, hi, ← hp]⟩
  · exact hi.elim
  · exact hi.elim
  · have heq := hwPort_ne_zero_snd _ h
    exact ⟨congrArg Prod.fst heq, congrArg (fun p : Hw X Z × (Finset S × M') ↦ p.2.1) heq⟩

private theorem matrix_tsum_apply' {ι A B : Type*} (f : ι → Matrix A B ℂ)
    (hf : Summable f) (a : A) (b : B) : (∑' i, f i) a b = ∑' i, f i a b :=
  ((Pi.hasSum.mp (Pi.hasSum.mp hf.hasSum a)) b).tsum_eq.symm

/-- Predicate on `mixR` queries asserting `inv p.2` at every layer or read query. -/
abbrev QueryInvPred (m₀ : Finset S × M') (inv : HwReg X Z (Finset S × M') → Prop) :
    ∀ i : (mixSpec X Z S M' m).Port, (E : QReg) →
      Matrix (((mixSpec X Z S M' m).In i × (mixR X Z m m₀).D) × E)
        (((mixSpec X Z S M' m).In i × (mixR X Z m m₀).D) × E) ℂ → Prop :=
  fun i E τ ↦ ∀ p, MatrixMap.traceRight _ E τ p p ≠ 0 → (isLayerPort i ∨ isReadPort i) → inv p.2

/-- Bind of a `PreservesHwLab` prefix preserves `RegSupp inv` and `QueryInvPred inv`. -/
theorem regSupp_and_fq_bind_preservesHwLab (m₀ : Finset S × M')
    {inv R : HwReg X Z (Finset S × M') → Prop}
    (hinv : ∀ r₁ r₂, r₁.2.1 = r₂.2.1 → labHw r₁ = labHw r₂ → inv r₁ → inv r₂)
    {Y Z' : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments (mixSpec X Z S M' m) Y A)
    (hx : OnlyPorts PreservesHwLab x)
    (k : ∀ u, Y u → QuantumComp LocalSig.instruments (mixSpec X Z S M' m) Z' u)
    (hk : ∀ (u : QReg) (y : Y u) (τ : Matrix (u × (mixR X Z m m₀).D) (u × (mixR X Z m m₀).D) ℂ),
      RegSupp (m := m) m₀ inv τ →
      (∀ q : Σ w, Z' w, RegSupp (m := m) m₀ R (((mixR X Z m m₀).run .instruments (k u y)).branch q τ)) ∧
      (mixR X Z m m₀).ForallQueries .instruments (QueryInvPred m₀ inv) (k u y) τ)
    {σ : Matrix (A × (mixR X Z m m₀).D) (A × (mixR X Z m m₀).D) ℂ}
    (hσ : RegSupp (m := m) m₀ inv σ) :
    (∀ q : Σ w, Z' w, RegSupp (m := m) m₀ R
        (((mixR X Z m m₀).run .instruments (QuantumComp.bind x k)).branch q σ)) ∧
    (mixR X Z m m₀).ForallQueries .instruments (QueryInvPred m₀ inv) (QuantumComp.bind x k) σ := by
  induction x using QuantumComp.inductionOn with
  | pure B y => exact hk B y σ hσ
  | primBind B o next ih =>
      rcases o with ⟨Ω, nextO, ins⟩
      have hbr (ω : Ω) : RegSupp (m := m) m₀ inv ((ins.frame (mixR X Z m m₀).D).branch ω σ) := by
        simpa only [DSubInstrument.branch_frame_apply] using regSupp_frame_local m₀ (ins.branch ω) hσ
      have hih (ω : Ω) := ih ω (hx ⟨ω⟩) (hbr ω)
      refine ⟨fun q a₁ a₂ r₁ r₂ hne ↦ ?_, fun ω ↦ (hih ω).2⟩
      have hrun : (mixR X Z m m₀).run .instruments
            (QuantumComp.bind (QuantumComp.primBind ⟨Ω, nextO, ins⟩ next) k) =
          (ins.frame (mixR X Z m m₀).D).bind fun ω ↦
            (mixR X Z m m₀).run .instruments (QuantumComp.bind (next ω) k) := by
        change (mixR X Z m m₀).run .instruments
          (QuantumComp.primBind (o := ⟨Ω, nextO, ins⟩) fun ω ↦ (next ω).bind k) = _
        exact QuantumRuntime.run_primBind (mixR X Z m m₀) .instruments ⟨Ω, nextO, ins⟩ _
      rw [hrun, DSubInstrument.branch_bind_apply] at hne
      have hsum : Summable fun ω ↦ (((mixR X Z m m₀).run .instruments
            (QuantumComp.bind (next ω) k)).branch q)
          ((ins.frame (mixR X Z m m₀).D).branch ω σ) :=
        ((ins.frame (mixR X Z m m₀).D).isCPTNIFamily.comp_eval
          (fun ω ↦ ((mixR X Z m m₀).run .instruments
            (QuantumComp.bind (next ω) k)).isCPTNIFamily) q).summable_apply σ
      rw [matrix_tsum_apply' _ hsum] at hne
      obtain ⟨ω, hω⟩ : ∃ ω, (((mixR X Z m m₀).run .instruments
            (QuantumComp.bind (next ω) k)).branch q)
          ((ins.frame (mixR X Z m m₀).D).branch ω σ) (a₁, r₁) (a₂, r₂) ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (by simp_rw [hall]; exact tsum_zero)
      exact (hih ω).1 q a₁ a₂ r₁ r₂ hω
  | queryBind B i E ℓ next ih =>
      have hbr (r : (mixSpec X Z S M' m).Result i) :
          RegSupp (m := m) m₀ inv (((mixR X Z m m₀).queryStep i E ℓ).branch r σ) :=
        regSupp_queryStep m₀ i E ℓ r
          (fun o d' j d h hp ↦ by
            obtain ⟨h1, h2⟩ := preservesHwLab_eq m₀ i hx.1 r o d' j d h
            exact hinv d d' h1.symm h2.symm hp) hσ
      have hih (r : (mixSpec X Z S M' m).Result i) := ih r (hx.2 ⟨r⟩) (hbr r)
      refine ⟨fun q a₁ a₂ r₁ r₂ hne ↦ ?_, ⟨?_, fun r ↦ (hih r).2⟩⟩
      · have hrun : (mixR X Z m m₀).run .instruments
            (QuantumComp.bind (QuantumComp.queryBind i E ℓ next) k) =
          DSubInstrument.bind ((mixR X Z m m₀).queryStep i E ℓ) fun r ↦
            (mixR X Z m m₀).run .instruments (QuantumComp.bind (next r) k) := by
          change (mixR X Z m m₀).run .instruments
            (QuantumComp.queryBind i E ℓ fun r ↦ (next r).bind k) = _
          exact QuantumRuntime.run_queryBind (mixR X Z m m₀) .instruments i E ℓ _
        rw [hrun, DSubInstrument.branch_bind_apply] at hne
        have hsum : Summable fun r ↦ (((mixR X Z m m₀).run .instruments
              (QuantumComp.bind (next r) k)).branch q)
            (((mixR X Z m m₀).queryStep i E ℓ).branch r σ) :=
          (((mixR X Z m m₀).queryStep i E ℓ).isCPTNIFamily.comp_eval
            (fun r ↦ ((mixR X Z m m₀).run .instruments
              (QuantumComp.bind (next r) k)).isCPTNIFamily) q).summable_apply σ
        rw [matrix_tsum_apply' _ hsum] at hne
        obtain ⟨r, hr⟩ : ∃ r, (((mixR X Z m m₀).run .instruments
              (QuantumComp.bind (next r) k)).branch q)
            (((mixR X Z m m₀).queryStep i E ℓ).branch r σ) (a₁, r₁) (a₂, r₂) ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (by simp [hall])
        exact (hih r).1 q a₁ a₂ r₁ r₂ hr
      · intro p hp _
        exact (regSupp_callInput m₀ ℓ hσ p.1 p.1 p.2 p.2 hp).1

/-- Bind of `frameComp E (mixRec T₀)` transitions `RegSupp P` to `RegSupp Q` without making any
layer or read queries. -/
theorem regSupp_and_fq_bind_frameRec (m₀ : Finset S × M') (T₀ : Finset S) (E : QReg)
    {inv P Q R : HwReg X Z (Finset S × M') → Prop}
    (hstep : ∀ d d', d'.2.1 = d.2.1 → labHw d' = labHw d ∪ T₀ → P d → Q d')
    {Z' : QReg → Type}
    (k : ∀ u, QuantumComp₂.Leaf (QReg.of (U × E)) Unit u →
      QuantumComp LocalSig.instruments (mixSpec X Z S M' m) Z' u)
    (hk : ∀ (τ : Matrix (QReg.of (U × E) × (mixR X Z m m₀).D)
        (QReg.of (U × E) × (mixR X Z m m₀).D) ℂ),
      RegSupp (m := m) m₀ Q τ →
      (∀ q : Σ w, Z' w,
        RegSupp (m := m) m₀ R (((mixR X Z m m₀).run .instruments (k (QReg.of (U × E)) ⟨rfl, ()⟩)).branch q τ)) ∧
      (mixR X Z m m₀).ForallQueries .instruments (QueryInvPred m₀ inv)
        (k (QReg.of (U × E)) ⟨rfl, ()⟩) τ)
    {σ : Matrix (QReg.of (U × E) × (mixR X Z m m₀).D) (QReg.of (U × E) × (mixR X Z m m₀).D) ℂ}
    (hσ : RegSupp (m := m) m₀ P σ) :
    (∀ q : Σ w, Z' w, RegSupp (m := m) m₀ R
        (((mixR X Z m m₀).run .instruments
          (QuantumComp.bind (frameComp E (mixRec (M' := M') T₀)) k)).branch q σ)) ∧
    (mixR X Z m m₀).ForallQueries .instruments (QueryInvPred m₀ inv)
      (QuantumComp.bind (frameComp E (mixRec (M' := M') T₀)) k) σ := by
  let i : (mixSpec X Z S M' m).Port := .inl (.inr T₀)
  let ℓ : (QReg.of (U × E)).carrier ≃
      ((mixSpec X Z S M' m).In i).carrier × (QReg.of (U × E)).carrier :=
    ((Equiv.prodPUnit Unit).symm.prodCongr (Equiv.refl E.carrier)).trans
      (Equiv.prodAssoc ((mixSpec X Z S M' m).In i).carrier U.carrier E.carrier)
  let ℓ₃ : (((mixSpec X Z S M' m).Out i).carrier × (QReg.of (U × E)).carrier) ≃
      (((mixSpec X Z S M' m).Out i).carrier × U.carrier) × E.carrier :=
    (Equiv.prodAssoc ((mixSpec X Z S M' m).Out i).carrier U.carrier E.carrier).symm
  let ins₁ : SubInstrument (QReg.of (((mixSpec X Z S M' m).Out i).carrier × (QReg.of (U × E)).carrier))
      (QReg.of ((((mixSpec X Z S M' m).Out i).carrier × U.carrier) × E.carrier)) Unit :=
    SubInstrument.relabel ℓ₃
  let ins₂ : SubInstrument (QReg.of ((((mixSpec X Z S M' m).Out i).carrier × U.carrier) × E.carrier))
      (QReg.of (U × E)) Unit :=
    (SubInstrument.relabel (Equiv.prodPUnit Unit)).frame E.carrier
  let op1 : LocalSig.instruments.Op (QReg.of (((mixSpec X Z S M' m).Out i).carrier × (QReg.of (U × E)).carrier)) :=
    ⟨Unit, fun _ ↦ QReg.of ((((mixSpec X Z S M' m).Out i).carrier × U.carrier) × E.carrier), ins₁⟩
  let op2 : LocalSig.instruments.Op (QReg.of ((((mixSpec X Z S M' m).Out i).carrier × U.carrier) × E.carrier)) :=
    ⟨Unit, fun _ ↦ QReg.of (U × E), ins₂⟩
  have hrew : QuantumComp.bind (frameComp E (mixRec (M' := M') T₀)) k =
      QuantumComp.queryBind (L := LocalSig.instruments) (spec := mixSpec X Z S M' m)
        i (QReg.of (U × E)) ℓ fun _ ↦
        QuantumComp.primBind op1 fun _ ↦
        QuantumComp.primBind op2 fun _ ↦
        k (QReg.of (U × E)) ⟨rfl, ()⟩ := by
    change IFreeM.liftBind (P := QuantumComp.toIPFunctor LocalSig.instruments (mixSpec X Z S M' m))
        (.query i (QReg.of (U × E)) ℓ) _ =
      IFreeM.liftBind (P := QuantumComp.toIPFunctor LocalSig.instruments (mixSpec X Z S M' m))
        (.query i (QReg.of (U × E)) ℓ) _
    congr 1
  rw [hrew]
  have hbr (r : (mixSpec X Z S M' m).Result i) :
      RegSupp (m := m) m₀ Q (((mixR X Z m m₀).queryStep i (QReg.of (U × E)) ℓ).branch r σ) :=
    regSupp_queryStep m₀ i (QReg.of (U × E)) ℓ r
      (fun o d' j d h hp ↦ by
        have heq := recKraus_ne_zero (u := j) (u' := o) (s := d) (s' := d') h
        have h1 : d'.2.1 = d.2.1 := by rw [heq]
        have h2 : labHw d' = labHw d ∪ T₀ := by dsimp only [labHw]; rw [heq]
        exact hstep d d' h1 h2 hp) hσ
  have hcont (r : (mixSpec X Z S M' m).Result i) :
      RegSupp (m := m) m₀ Q
        ((ins₂.frame (mixR X Z m m₀).D).branch ()
          ((ins₁.frame (mixR X Z m m₀).D).branch ()
            (((mixR X Z m m₀).queryStep i (QReg.of (U × E)) ℓ).branch r σ))) := by
    have h1 := regSupp_frame_local m₀ (ins₁.branch ()) (hbr r)
    rw [← DSubInstrument.branch_frame_apply] at h1
    have h2 := regSupp_frame_local m₀ (ins₂.branch ()) h1
    simpa only [DSubInstrument.branch_frame_apply] using h2
  have hih (r : (mixSpec X Z S M' m).Result i) := hk _ (hcont r)
  refine ⟨fun q a₁ a₂ r₁ r₂ hne ↦ ?_, ⟨fun _ _ hbad ↦ by rcases hbad with h | h <;> exact h.elim, fun r _ _ ↦ (hih r).2⟩⟩
  rw [QuantumRuntime.run_queryBind, DSubInstrument.branch_bind_apply] at hne
  have hsum : Summable fun r : (mixSpec X Z S M' m).Result i ↦
      (((mixR X Z m m₀).run .instruments
        (QuantumComp.primBind op1 fun _ ↦ QuantumComp.primBind op2 fun _ ↦
          k (QReg.of (U × E)) ⟨rfl, ()⟩)).branch q)
      (((mixR X Z m m₀).queryStep i (QReg.of (U × E)) ℓ).branch r σ) :=
    (((mixR X Z m m₀).queryStep i (QReg.of (U × E)) ℓ).isCPTNIFamily.comp_eval
      (fun _ ↦ ((mixR X Z m m₀).run .instruments _).isCPTNIFamily) q).summable_apply σ
  rw [matrix_tsum_apply' _ hsum] at hne
  obtain ⟨r, hr⟩ : ∃ r : (mixSpec X Z S M' m).Result i,
      (((mixR X Z m m₀).run .instruments
        (QuantumComp.primBind op1 fun _ ↦ QuantumComp.primBind op2 fun _ ↦
          k (QReg.of (U × E)) ⟨rfl, ()⟩)).branch q)
      (((mixR X Z m m₀).queryStep i (QReg.of (U × E)) ℓ).branch r σ) (a₁, r₁) (a₂, r₂) ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (by simp_rw [hall]; exact tsum_zero)
  rw [QuantumRuntime.run_primBind, DSubInstrument.branch_bind_apply,
    tsum_eq_single () (fun u hu ↦ absurd (Subsingleton.elim u ()) hu),
    QuantumRuntime.run_primBind, DSubInstrument.branch_bind_apply,
    tsum_eq_single () (fun u hu ↦ absurd (Subsingleton.elim u ()) hu)] at hr
  exact (hih r).1 q a₁ a₂ r₁ r₂ hr

/-- Bind of `frameComp E (mixProgEntry e)` updates `Hw` by `progUpdate (progOfEntry e)` and keeps
`labHw`, without making any layer or read queries. -/
theorem regSupp_and_fq_bind_frameProgEntry (m₀ : Finset S × M') (e : HwEntry X Z) (E : QReg)
    {inv P Q R : HwReg X Z (Finset S × M') → Prop}
    (hstep : ∀ d d', d'.2.1 = progUpdate (progOfEntry e) d.2.1 → labHw d' = labHw d → P d → Q d')
    {Z' : QReg → Type}
    (k : ∀ u, QuantumComp₂.Leaf (QReg.of (U × E)) Unit u →
      QuantumComp LocalSig.instruments (mixSpec X Z S M' m) Z' u)
    (hk : ∀ (τ : Matrix (QReg.of (U × E) × (mixR X Z m m₀).D)
        (QReg.of (U × E) × (mixR X Z m m₀).D) ℂ),
      RegSupp (m := m) m₀ Q τ →
      (∀ q : Σ w, Z' w,
        RegSupp (m := m) m₀ R (((mixR X Z m m₀).run .instruments (k (QReg.of (U × E)) ⟨rfl, ()⟩)).branch q τ)) ∧
      (mixR X Z m m₀).ForallQueries .instruments (QueryInvPred m₀ inv)
        (k (QReg.of (U × E)) ⟨rfl, ()⟩) τ)
    {σ : Matrix (QReg.of (U × E) × (mixR X Z m m₀).D) (QReg.of (U × E) × (mixR X Z m m₀).D) ℂ}
    (hσ : RegSupp (m := m) m₀ P σ) :
    (∀ q : Σ w, Z' w, RegSupp (m := m) m₀ R
        (((mixR X Z m m₀).run .instruments
          (QuantumComp.bind (frameComp E (mixProgEntry (S := S) (M' := M') e)) k)).branch q σ)) ∧
    (mixR X Z m m₀).ForallQueries .instruments (QueryInvPred m₀ inv)
      (QuantumComp.bind (frameComp E (mixProgEntry (S := S) (M' := M') e)) k) σ := by
  let i : (mixSpec X Z S M' m).Port := .inl (.inl (.inr (progOfEntry e)))
  let ℓ : (QReg.of (U × E)).carrier ≃
      ((mixSpec X Z S M' m).In i).carrier × (QReg.of (U × E)).carrier :=
    ((Equiv.prodPUnit Unit).symm.prodCongr (Equiv.refl E.carrier)).trans
      (Equiv.prodAssoc ((mixSpec X Z S M' m).In i).carrier U.carrier E.carrier)
  let ℓ₃ : (((mixSpec X Z S M' m).Out i).carrier × (QReg.of (U × E)).carrier) ≃
      (((mixSpec X Z S M' m).Out i).carrier × U.carrier) × E.carrier :=
    (Equiv.prodAssoc ((mixSpec X Z S M' m).Out i).carrier U.carrier E.carrier).symm
  let ins₁ : SubInstrument (QReg.of (((mixSpec X Z S M' m).Out i).carrier × (QReg.of (U × E)).carrier))
      (QReg.of ((((mixSpec X Z S M' m).Out i).carrier × U.carrier) × E.carrier)) Unit :=
    SubInstrument.relabel ℓ₃
  let ins₂ : SubInstrument (QReg.of ((((mixSpec X Z S M' m).Out i).carrier × U.carrier) × E.carrier))
      (QReg.of (U × E)) Unit :=
    (SubInstrument.relabel (Equiv.prodPUnit Unit)).frame E.carrier
  let op1 : LocalSig.instruments.Op (QReg.of (((mixSpec X Z S M' m).Out i).carrier × (QReg.of (U × E)).carrier)) :=
    ⟨Unit, fun _ ↦ QReg.of ((((mixSpec X Z S M' m).Out i).carrier × U.carrier) × E.carrier), ins₁⟩
  let op2 : LocalSig.instruments.Op (QReg.of ((((mixSpec X Z S M' m).Out i).carrier × U.carrier) × E.carrier)) :=
    ⟨Unit, fun _ ↦ QReg.of (U × E), ins₂⟩
  have hfe : QuantumComp.bind (frameComp E (mixProgEntry (S := S) (M' := M') e)) k =
      QuantumComp.queryBind (L := LocalSig.instruments) (spec := mixSpec X Z S M' m)
        i (QReg.of (U × E)) ℓ fun _ ↦
        QuantumComp.primBind op1 fun _ ↦
        QuantumComp.primBind op2 fun _ ↦
        k (QReg.of (U × E)) ⟨rfl, ()⟩ := by
    cases e <;>
    · change IFreeM.liftBind (P := QuantumComp.toIPFunctor LocalSig.instruments (mixSpec X Z S M' m))
          (.query i (QReg.of (U × E)) ℓ) _ =
        IFreeM.liftBind (P := QuantumComp.toIPFunctor LocalSig.instruments (mixSpec X Z S M' m))
          (.query i (QReg.of (U × E)) ℓ) _
      congr 1
  rw [hfe]
  have hbr (r : (mixSpec X Z S M' m).Result i) :
      RegSupp (m := m) m₀ Q (((mixR X Z m m₀).queryStep i (QReg.of (U × E)) ℓ).branch r σ) :=
    regSupp_queryStep m₀ i (QReg.of (U × E)) ℓ r
      (fun o d' j d h hp ↦ by
        have heq := hwProgKraus_ne_zero_snd (progOfEntry e) r (u := j) (u' := o) (s := d) (s' := d') h
        have h1 : d'.2.1 = progUpdate (progOfEntry e) d.2.1 := by rw [heq]
        have h2 : labHw d' = labHw d := by dsimp only [labHw]; rw [heq]
        exact hstep d d' h1 h2 hp) hσ
  have hcont (r : (mixSpec X Z S M' m).Result i) :
      RegSupp (m := m) m₀ Q
        ((ins₂.frame (mixR X Z m m₀).D).branch ()
          ((ins₁.frame (mixR X Z m m₀).D).branch ()
            (((mixR X Z m m₀).queryStep i (QReg.of (U × E)) ℓ).branch r σ))) := by
    have h1 := regSupp_frame_local m₀ (ins₁.branch ()) (hbr r)
    rw [← DSubInstrument.branch_frame_apply] at h1
    have h2 := regSupp_frame_local m₀ (ins₂.branch ()) h1
    simpa only [DSubInstrument.branch_frame_apply] using h2
  have hih (r : (mixSpec X Z S M' m).Result i) := hk _ (hcont r)
  refine ⟨fun q a₁ a₂ r₁ r₂ hne ↦ ?_, ⟨fun _ _ hbad ↦ by rcases hbad with h | h <;> exact h.elim, fun r _ _ ↦ (hih r).2⟩⟩
  rw [QuantumRuntime.run_queryBind, DSubInstrument.branch_bind_apply] at hne
  have hsum : Summable fun r : (mixSpec X Z S M' m).Result i ↦
      (((mixR X Z m m₀).run .instruments
        (QuantumComp.primBind op1 fun _ ↦ QuantumComp.primBind op2 fun _ ↦
          k (QReg.of (U × E)) ⟨rfl, ()⟩)).branch q)
      (((mixR X Z m m₀).queryStep i (QReg.of (U × E)) ℓ).branch r σ) :=
    (((mixR X Z m m₀).queryStep i (QReg.of (U × E)) ℓ).isCPTNIFamily.comp_eval
      (fun _ ↦ ((mixR X Z m m₀).run .instruments _).isCPTNIFamily) q).summable_apply σ
  rw [matrix_tsum_apply' _ hsum] at hne
  obtain ⟨r, hr⟩ : ∃ r : (mixSpec X Z S M' m).Result i,
      (((mixR X Z m m₀).run .instruments
        (QuantumComp.primBind op1 fun _ ↦ QuantumComp.primBind op2 fun _ ↦
          k (QReg.of (U × E)) ⟨rfl, ()⟩)).branch q)
      (((mixR X Z m m₀).queryStep i (QReg.of (U × E)) ℓ).branch r σ) (a₁, r₁) (a₂, r₂) ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (by simp_rw [hall]; exact tsum_zero)
  rw [QuantumRuntime.run_primBind, DSubInstrument.branch_bind_apply,
    tsum_eq_single () (fun u hu ↦ absurd (Subsingleton.elim u ()) hu),
    QuantumRuntime.run_primBind, DSubInstrument.branch_bind_apply,
    tsum_eq_single () (fun u hu ↦ absurd (Subsingleton.elim u ()) hu)] at hr
  exact (hih r).1 q a₁ a₂ r₁ r₂ hr

/-- Bind of `frameComp E (mixProgList es)` adds every `e ∈ es` to `Hw` while preserving all
monotone properties of `(Hw, labHw)`, without making any layer or read queries. -/
theorem regSupp_and_fq_bind_frameProgList (m₀ : Finset S × M') (E : QReg)
    {inv P R : HwReg X Z (Finset S × M') → Prop}
    (hPmono : ∀ d d', HwDomSub d.2.1 d'.2.1 → labHw d' = labHw d → P d → P d')
    {Z' : QReg → Type}
    (k : ∀ u, QuantumComp₂.Leaf (QReg.of (U × E)) Unit u →
      QuantumComp LocalSig.instruments (mixSpec X Z S M' m) Z' u) :
    ∀ (es : List (HwEntry X Z)),
      (∀ (τ : Matrix (QReg.of (U × E) × (mixR X Z m m₀).D)
          (QReg.of (U × E) × (mixR X Z m m₀).D) ℂ),
        RegSupp (m := m) m₀ (fun d ↦ P d ∧ ∀ e ∈ es, e.InDom d.2.1) τ →
        (∀ q : Σ w, Z' w,
          RegSupp (m := m) m₀ R (((mixR X Z m m₀).run .instruments (k (QReg.of (U × E)) ⟨rfl, ()⟩)).branch q τ)) ∧
        (mixR X Z m m₀).ForallQueries .instruments (QueryInvPred m₀ inv)
          (k (QReg.of (U × E)) ⟨rfl, ()⟩) τ) →
      ∀ {σ : Matrix (QReg.of (U × E) × (mixR X Z m m₀).D) (QReg.of (U × E) × (mixR X Z m m₀).D) ℂ},
      RegSupp (m := m) m₀ P σ →
      (∀ q : Σ w, Z' w, RegSupp (m := m) m₀ R
          (((mixR X Z m m₀).run .instruments
            (QuantumComp.bind (frameComp E (mixProgList (S := S) (M' := M') es)) k)).branch q σ)) ∧
      (mixR X Z m m₀).ForallQueries .instruments (QueryInvPred m₀ inv)
        (QuantumComp.bind (frameComp E (mixProgList (S := S) (M' := M') es)) k) σ
  | [], hk, σ, hσ =>
      hk σ (hσ.mono fun d hd ↦ ⟨hd, fun _ h ↦ nomatch h⟩)
  | e :: es, hk, σ, hσ => by
      have hrew : QuantumComp.bind (frameComp E (mixProgList (S := S) (M' := M') (e :: es))) k =
          QuantumComp.bind (frameComp E (mixProgEntry (S := S) (M' := M') e))
            (fun u l ↦ match l with
              | ⟨hEq, _⟩ => by subst hEq; exact QuantumComp.bind (frameComp E (mixProgList es)) k) := by
        simp only [mixProgList, frameComp_qcomp_bind]
        dsimp only [FreeM₂.bind, QuantumComp₂.bind, QuantumComp.bind]
        refine (IFreeM.bind_assoc _ _ _).trans ?_
        congr 1; funext u ⟨hEq, _⟩; subst hEq; rfl
      rw [hrew]
      refine regSupp_and_fq_bind_frameProgEntry m₀ e E
        (Q := fun d ↦ P d ∧ e.InDom d.2.1)
        (fun d d' hhw hlab hp ↦ ⟨hPmono d d' (hhw ▸ hwDomSub_progUpdate _ _) hlab hp,
          hhw ▸ inDom_progUpdate_progOfEntry e d.2.1⟩)
        _ (fun τ hτ ↦ ?_) hσ
      refine regSupp_and_fq_bind_frameProgList m₀ E (P := fun d ↦ P d ∧ e.InDom d.2.1)
        (fun d d' hsub hlab ⟨hp, he⟩ ↦ ⟨hPmono d d' hsub hlab hp, inDom_of_hwDomSub he hsub⟩)
        k es (fun τ' hτ' ↦ hk τ' (hτ'.mono fun d ⟨⟨hp, he⟩, hes⟩ ↦
          ⟨hp, fun e' he' ↦ by
            rcases List.mem_cons.mp he' with rfl | hm
            · exact he
            · exact hes e' hm⟩)) hτ

/-- Same for an unframed `mixProgList es` prefix. -/
theorem regSupp_and_fq_bind_progList (m₀ : Finset S × M')
    {inv P R : HwReg X Z (Finset S × M') → Prop}
    (hPmono : ∀ d d', HwDomSub d.2.1 d'.2.1 → labHw d' = labHw d → P d → P d')
    {Z' : QReg → Type}
    (k : ∀ u, QuantumComp₂.Leaf U Unit u →
      QuantumComp LocalSig.instruments (mixSpec X Z S M' m) Z' u) :
    ∀ (es : List (HwEntry X Z)),
      (∀ (τ : Matrix (U × (mixR X Z m m₀).D) (U × (mixR X Z m m₀).D) ℂ),
        RegSupp (m := m) m₀ (fun d ↦ P d ∧ ∀ e ∈ es, e.InDom d.2.1) τ →
        (∀ q : Σ w, Z' w,
          RegSupp (m := m) m₀ R (((mixR X Z m m₀).run .instruments (k U ⟨rfl, ()⟩)).branch q τ)) ∧
        (mixR X Z m m₀).ForallQueries .instruments (QueryInvPred m₀ inv)
          (k U ⟨rfl, ()⟩) τ) →
      ∀ {σ : Matrix (U × (mixR X Z m m₀).D) (U × (mixR X Z m m₀).D) ℂ},
      RegSupp (m := m) m₀ P σ →
      (∀ q : Σ w, Z' w, RegSupp (m := m) m₀ R
          (((mixR X Z m m₀).run .instruments
            (QuantumComp.bind (mixProgList (S := S) (M' := M') es) k)).branch q σ)) ∧
      (mixR X Z m m₀).ForallQueries .instruments (QueryInvPred m₀ inv)
        (QuantumComp.bind (mixProgList (S := S) (M' := M') es) k) σ
  | [], hk, σ, hσ =>
      hk σ (hσ.mono fun d hd ↦ ⟨hd, fun _ h ↦ nomatch h⟩)
  | e :: es, hk, σ, hσ => by
      let i : (mixSpec X Z S M' m).Port := .inl (.inl (.inr (progOfEntry e)))
      let ℓ : U.carrier ≃ ((mixSpec X Z S M' m).In i).carrier × U.carrier :=
        (Equiv.prodPUnit Unit).symm
      let ins₁ : SubInstrument (QReg.of (((mixSpec X Z S M' m).Out i).carrier × U.carrier)) U Unit :=
        SubInstrument.relabel (Equiv.prodPUnit Unit)
      let op1 : LocalSig.instruments.Op (QReg.of (((mixSpec X Z S M' m).Out i).carrier × U.carrier)) :=
        ⟨Unit, fun _ ↦ U, ins₁⟩
      have hrew : QuantumComp.bind (mixProgList (S := S) (M' := M') (e :: es)) k =
          QuantumComp.queryBind (L := LocalSig.instruments) (spec := mixSpec X Z S M' m)
            i U ℓ fun _ ↦ QuantumComp.primBind op1 fun _ ↦ QuantumComp.bind (mixProgList es) k := by
        cases e <;>
        · change IFreeM.liftBind (P := QuantumComp.toIPFunctor LocalSig.instruments (mixSpec X Z S M' m))
              (.query i U ℓ) _ =
            IFreeM.liftBind (P := QuantumComp.toIPFunctor LocalSig.instruments (mixSpec X Z S M' m))
              (.query i U ℓ) _
          congr 1
      rw [hrew]
      have hbr (r : (mixSpec X Z S M' m).Result i) :
          RegSupp (m := m) m₀ (fun d ↦ P d ∧ e.InDom d.2.1)
            (((mixR X Z m m₀).queryStep i U ℓ).branch r σ) :=
        regSupp_queryStep m₀ i U ℓ r
          (fun o d' j d h hp ↦ by
            have heq := hwProgKraus_ne_zero_snd (progOfEntry e) r (u := j) (u' := o) (s := d) (s' := d') h
            have hhw : d'.2.1 = progUpdate (progOfEntry e) d.2.1 := by rw [heq]
            have hlab : labHw d' = labHw d := by dsimp only [labHw]; rw [heq]
            exact ⟨hPmono d d' (hhw ▸ hwDomSub_progUpdate _ _) hlab hp,
              hhw ▸ inDom_progUpdate_progOfEntry e d.2.1⟩) hσ
      have hcont (r : (mixSpec X Z S M' m).Result i) :
          RegSupp (m := m) m₀ (fun d ↦ P d ∧ e.InDom d.2.1)
            ((ins₁.frame (mixR X Z m m₀).D).branch ()
              (((mixR X Z m m₀).queryStep i U ℓ).branch r σ)) := by
        simpa only [DSubInstrument.branch_frame_apply] using
          regSupp_frame_local m₀ (ins₁.branch ()) (hbr r)
      have hih (r : (mixSpec X Z S M' m).Result i) :=
        regSupp_and_fq_bind_progList m₀ (P := fun d ↦ P d ∧ e.InDom d.2.1)
          (fun d d' hsub hlab ⟨hp, he⟩ ↦ ⟨hPmono d d' hsub hlab hp, inDom_of_hwDomSub he hsub⟩)
          k es (fun τ' hτ' ↦ hk τ' (hτ'.mono fun d ⟨⟨hp, he⟩, hes⟩ ↦
            ⟨hp, fun e' he' ↦ by
              rcases List.mem_cons.mp he' with rfl | hm
              · exact he
              · exact hes e' hm⟩)) (hcont r)
      refine ⟨fun q a₁ a₂ r₁ r₂ hne ↦ ?_, ⟨fun _ _ hbad ↦ by rcases hbad with h | h <;> exact h.elim, fun r _ ↦ (hih r).2⟩⟩
      rw [QuantumRuntime.run_queryBind, DSubInstrument.branch_bind_apply] at hne
      have hsum : Summable fun r : (mixSpec X Z S M' m).Result i ↦
          (((mixR X Z m m₀).run .instruments
            (QuantumComp.primBind op1 fun _ ↦ QuantumComp.bind (mixProgList es) k)).branch q)
          (((mixR X Z m m₀).queryStep i U ℓ).branch r σ) :=
        (((mixR X Z m m₀).queryStep i U ℓ).isCPTNIFamily.comp_eval
          (fun _ ↦ ((mixR X Z m m₀).run .instruments _).isCPTNIFamily) q).summable_apply σ
      rw [matrix_tsum_apply' _ hsum] at hne
      obtain ⟨r, hr⟩ : ∃ r : (mixSpec X Z S M' m).Result i,
          (((mixR X Z m m₀).run .instruments
            (QuantumComp.primBind op1 fun _ ↦ QuantumComp.bind (mixProgList es) k)).branch q)
          (((mixR X Z m m₀).queryStep i U ℓ).branch r σ) (a₁, r₁) (a₂, r₂) ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (by simp_rw [hall]; exact tsum_zero)
      rw [QuantumRuntime.run_primBind, DSubInstrument.branch_bind_apply,
        tsum_eq_single () (fun u hu ↦ absurd (Subsingleton.elim u ()) hu)] at hr
      exact (hih r).1 q a₁ a₂ r₁ r₂ hr

/-- `readRecPost o := mixReadRec.bind fun opened ↦ pure (o, opened)`. -/
noncomputable def readRecPost {α : Type} (o : α) :
    QComp (mixSpec X Z S M' m) U U (α × Finset S) :=
  mixReadRec.bind fun opened ↦ IFreeM.pure ⟨rfl, (o, opened)⟩

omit [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem onlyPorts_readRecPost_of {P : (mixSpec X Z S M' m).Port → Prop}
    (hP : P (.inl (.inr (∅ : Finset S)))) {α : Type} (o : α) :
    OnlyPorts P (readRecPost (X := X) (Z := Z) (S := S) (M' := M') (m := m) o) := by
  refine onlyPorts_qcomp_bind (x := mixReadRec) ?_ (fun _ ↦ trivial)
  exact ⟨hP, fun _ ↦ onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by subst hEq; exact trivial⟩

/-- Every nonzero entry at leaf `(o', opened)` of `readRecPost o` has `opened = labHw r` on both
sides, and `readRecPost` makes no layer or read queries. -/
theorem readRecPost_leaf_opened (m₀ : Finset S × M') {α : Type} (o : α)
    {inv : HwReg X Z (Finset S × M') → Prop}
    (σ : Matrix (U × (mixR X Z m m₀).D) (U × (mixR X Z m m₀).D) ℂ) :
    (∀ (o' : α) (opened : Finset S) (a₁ a₂ : U) (r₁ r₂ : (mixR X Z m m₀).D),
      (((mixR X Z m m₀).run .instruments (readRecPost (S := S) (M' := M') (m := m) o)).branch
        ⟨U, ⟨rfl, (o', opened)⟩⟩ σ) (a₁, r₁) (a₂, r₂) ≠ 0 →
      opened = labHw r₁ ∧ opened = labHw r₂) ∧
    (mixR X Z m m₀).ForallQueries .instruments (QueryInvPred m₀ inv)
      (readRecPost (S := S) (M' := M') (m := m) o) σ := by
  constructor
  swap
  · exact ForallQueries.mono .instruments
      (fun i E τ hi _ _ hbad ↦ hbad.elim (fun h ↦ absurd h hi.1) (fun h ↦ absurd h hi.2))
      (forallQueries_of_onlyPorts (fun i : (mixSpec X Z S M' m).Port ↦
        ¬isLayerPort i ∧ ¬isReadPort i) (mixR X Z m m₀) (readRecPost o)
        (onlyPorts_readRecPost_of ⟨fun h ↦ h, fun h ↦ h⟩ o) σ)
  intro o' opened a₁ a₂ r₁ r₂ hne
  let i : (mixSpec X Z S M' m).Port := .inl (.inr (∅ : Finset S))
  let ℓ : U.carrier ≃ ((mixSpec X Z S M' m).In i).carrier × U.carrier :=
    (Equiv.prodPUnit Unit).symm
  let ins₁ : SubInstrument (QReg.of (((mixSpec X Z S M' m).Out i).carrier × U.carrier)) U Unit :=
    SubInstrument.relabel (Equiv.prodPUnit Unit)
  let op1 : LocalSig.instruments.Op (QReg.of (((mixSpec X Z S M' m).Out i).carrier × U.carrier)) :=
    ⟨Unit, fun _ ↦ U, ins₁⟩
  have hrew : readRecPost (X := X) (Z := Z) (S := S) (M' := M') (m := m) o =
      QuantumComp.queryBind (L := LocalSig.instruments) (spec := mixSpec X Z S M' m)
        i U ℓ fun res ↦
        QuantumComp.primBind op1 fun _ ↦
          QuantumComp.pure (⟨rfl, (o, res.1)⟩ : QuantumComp₂.Leaf U (α × Finset S) U) := by
    dsimp only [readRecPost, mixReadRec, FreeM₂.bind, QuantumComp₂.bind, QuantumComp.bind,
      QComp.act, QuantumComp₂.primBind, QuantumComp₂.pure, QuantumComp.queryBind,
      QuantumComp.primBind, QuantumComp.pure, QuantumComp.onDown]
    refine (IFreeM.bind_liftBind
      (P := QuantumComp.toIPFunctor LocalSig.instruments (mixSpec X Z S M' m))
      (QuantumComp.Cmd.query i U ℓ) _ _).trans ?_
    refine congrArg (IFreeM.liftBind (P := QuantumComp.toIPFunctor LocalSig.instruments (mixSpec X Z S M' m))
      (QuantumComp.Cmd.query i U ℓ)) (funext fun r ↦ ?_)
    refine (IFreeM.bind_assoc
      (P := QuantumComp.toIPFunctor LocalSig.instruments (mixSpec X Z S M' m)) _ _ _).trans ?_
    refine (IFreeM.bind_liftBind
      (P := QuantumComp.toIPFunctor LocalSig.instruments (mixSpec X Z S M' m))
      (QuantumComp.Cmd.prim op1) _ _).trans ?_
    refine congrArg (IFreeM.liftBind (P := QuantumComp.toIPFunctor LocalSig.instruments (mixSpec X Z S M' m))
      (QuantumComp.Cmd.prim op1)) (funext fun a ↦ ?_)
    exact (IFreeM.pure_bind _ _).trans (IFreeM.pure_bind _ _)
  rw [hrew, QuantumRuntime.run_queryBind, DSubInstrument.branch_bind_apply] at hne
  have hsum : Summable fun res : Finset S × M' ↦
      (((mixR X Z m m₀).run .instruments
        (QuantumComp.primBind op1 fun _ ↦
          QuantumComp.pure (⟨rfl, (o, res.1)⟩ : QuantumComp₂.Leaf U (α × Finset S) U))).branch
        (⟨U, ⟨rfl, (o', opened)⟩⟩ : Σ u, QuantumComp₂.Leaf U (α × Finset S) u))
      (((mixR X Z m m₀).queryStep i U ℓ).branch res σ) :=
    Summable.of_finite
  change (∑' res : Finset S × M',
      (((mixR X Z m m₀).run .instruments
        (QuantumComp.primBind op1 fun _ ↦
          QuantumComp.pure (⟨rfl, (o, res.1)⟩ : QuantumComp₂.Leaf U (α × Finset S) U))).branch
        (⟨U, ⟨rfl, (o', opened)⟩⟩ : Σ u, QuantumComp₂.Leaf U (α × Finset S) u))
      (((mixR X Z m m₀).queryStep i U ℓ).branch res σ)) (a₁, r₁) (a₂, r₂) ≠ 0 at hne
  rw [matrix_tsum_apply' _ hsum] at hne
  obtain ⟨res, hres⟩ : ∃ res : Finset S × M',
      (((mixR X Z m m₀).run .instruments
        (QuantumComp.primBind op1 fun _ ↦
          QuantumComp.pure (X := QuantumComp₂.Leaf U (α × Finset S))
            (⟨rfl, (o, res.1)⟩ : QuantumComp₂.Leaf U (α × Finset S) U))).branch
        (⟨U, ⟨rfl, (o', opened)⟩⟩ : Σ u, QuantumComp₂.Leaf U (α × Finset S) u))
      (((mixR X Z m m₀).queryStep i U ℓ).branch res σ) (a₁, r₁) (a₂, r₂) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (by rw [show (fun res : Finset S × M' ↦ _) = fun _ ↦ (0 : ℂ) from funext hall, tsum_zero])
  rw [QuantumRuntime.run_primBind, DSubInstrument.branch_bind_apply,
    tsum_eq_single () (fun u hu ↦ absurd (Subsingleton.elim u ()) hu),
    QuantumRuntime.run_pure] at hres
  by_cases hq : (⟨U, ⟨rfl, (o', opened)⟩⟩ : Σ u, QuantumComp₂.Leaf U (α × Finset S) u) =
      ⟨U, ⟨rfl, (o, res.1)⟩⟩
  · have ho : o' = o := by cases hq; rfl
    have hop : opened = res.1 := by cases hq; rfl
    subst ho; subst hop
    change ((DSubInstrument.ret (fun p : Σ u, QuantumComp₂.Leaf U (α × Finset S) u ↦
          p.1.carrier × (mixR X Z m m₀).D.carrier) ⟨U, ⟨rfl, (o', res.1)⟩⟩).branch
        ⟨U, ⟨rfl, (o', res.1)⟩⟩)
      ((ins₁.frame (mixR X Z m m₀).D).branch () (((mixR X Z m m₀).queryStep i U ℓ).branch res σ))
      (a₁, r₁) (a₂, r₂) ≠ 0 at hres
    rw [DSubInstrument.branch_ret_self, LinearMap.id_apply] at hres
    have hsupp : RegSupp (m := m) m₀ (fun d ↦ res.1 = labHw d)
        (((mixR X Z m m₀).queryStep i U ℓ).branch res σ) :=
      regSupp_queryStep m₀ i U ℓ res
        (P := fun _ ↦ True)
        (fun o₁ d' j₁ d h _ ↦ by
          change recKraus (∅ : Finset S) res (o₁, d') (j₁, d) ≠ 0 at h
          unfold recKraus at h
          obtain ⟨hres_eq, hφ⟩ := clsKraus_ne_zero_cls (one_kronecker_ne_zero h).2
          have h1 : res.1 = d.2.2.1 := congrArg Prod.fst hres_eq.symm
          have h2 : d'.2.2.1 = d.2.2.1 ∪ ∅ := congrArg (fun p : Hw X Z × (Finset S × M') ↦ p.2.1) hφ
          simp only [Finset.union_empty] at h2
          exact h1.trans h2.symm)
        (fun _ _ _ _ _ ↦ ⟨trivial, trivial⟩)
    have hsupp2 := regSupp_frame_local m₀ ((SubInstrument.relabel (Equiv.prodPUnit Unit)).branch ()) hsupp
    rw [← DSubInstrument.branch_frame_apply] at hsupp2
    exact hsupp2 a₁ a₂ r₁ r₂ hres
  · change ((DSubInstrument.ret (fun p : Σ u, QuantumComp₂.Leaf U (α × Finset S) u ↦
          p.1.carrier × (mixR X Z m m₀).D.carrier) ⟨U, ⟨rfl, (o, res.1)⟩⟩).branch
        ⟨U, ⟨rfl, (o', opened)⟩⟩)
      ((ins₁.frame (mixR X Z m m₀).D).branch () (((mixR X Z m m₀).queryStep i U ℓ).branch res σ))
      (a₁, r₁) (a₂, r₂) ≠ 0 at hres
    rw [DSubInstrument.branch_ret_of_ne _ hq, LinearMap.zero_apply] at hres
    exact absurd rfl hres

/-- Any program ending with `.bind readRecPost` satisfies `opened = labHw r` on every nonzero
diagonal leaf entry. -/
theorem opened_eq_labHw_of_bind_readRecPost (m₀ : Finset S × M') {α : Type}
    (prog : QComp (mixSpec X Z S M' m) U U α)
    (σ : Matrix (U × (mixR X Z m m₀).D) (U × (mixR X Z m m₀).D) ℂ)
    (o : α) (opened : Finset S) (r : (mixR X Z m m₀).D)
    (hne : (((mixR X Z m m₀).run .instruments (prog.bind readRecPost)).branch
      ⟨U, ⟨rfl, (o, opened)⟩⟩ σ) ((), r) ((), r) ≠ 0) :
    opened = labHw r := by
  let Pmid := (mixR X Z m m₀).run .instruments prog
  let Kpost : ∀ p : Σ u, QuantumComp₂.Leaf U α u,
      DSubInstrument (p.1 × (mixR X Z m m₀).D)
        (Σ u, QuantumComp₂.Leaf U (α × Finset S) u)
        (fun q' ↦ q'.1 × (mixR X Z m m₀).D) :=
    fun p ↦ match p with
      | ⟨_, ⟨hEq, o'⟩⟩ => by subst hEq; exact (mixR X Z m m₀).run .instruments (readRecPost o')
  have hcongr : (((mixR X Z m m₀).run .instruments (prog.bind readRecPost)).branch
        ⟨U, ⟨rfl, (o, opened)⟩⟩ σ) =
      ∑' p : Σ u, QuantumComp₂.Leaf U α u,
        (Kpost p).branch ⟨U, ⟨rfl, (o, opened)⟩⟩ (Pmid.branch p σ) := by
    erw [run_qcomp_bind]
    rw [DSubInstrument.branch_bind_apply]
    exact tsum_congr fun ⟨_, ⟨hEq, _⟩⟩ ↦ by subst hEq; rfl
  have hne' : (∑' p : Σ u, QuantumComp₂.Leaf U α u,
      (Kpost p).branch ⟨U, ⟨rfl, (o, opened)⟩⟩ (Pmid.branch p σ)) ((), r) ((), r) ≠ 0 := by
    rwa [← hcongr]
  have hsum : Summable fun p ↦ (Kpost p).branch ⟨U, ⟨rfl, (o, opened)⟩⟩ (Pmid.branch p σ) :=
    (Pmid.isCPTNIFamily.comp_eval (fun p ↦ (Kpost p).isCPTNIFamily) _).summable_apply σ
  rw [matrix_tsum_apply' _ hsum] at hne'
  obtain ⟨⟨_, ⟨hEq, o'⟩⟩, ho'⟩ : ∃ p, (Kpost p).branch ⟨U, ⟨rfl, (o, opened)⟩⟩
      (Pmid.branch p σ) ((), r) ((), r) ≠ 0 := by
    by_contra hall; push Not at hall; exact hne' (by simp_rw [hall]; exact tsum_zero)
  subst hEq
  exact ((readRecPost_leaf_opened m₀ (inv := fun _ ↦ True) o' _).1 o opened () () r r ho').1

omit [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem onlyPorts_readUpdMono_readRecPost {α : Type} (o : α) :
    OnlyPorts (ReadUpdMono (X := X) (Z := Z) (S := S) (M' := M') (m := m)) (readRecPost o) :=
  ⟨trivial, fun _ _ ↦ trivial⟩

omit [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem onlyPorts_allowed_readRecPost (L : Hw X Z) {α : Type} (o : α) :
    OnlyPorts (AllowedPort (S := S) (M' := M') (m := m) L) (readRecPost o) :=
  ⟨trivial, fun _ _ ↦ trivial⟩

/-- Named non-scalar-sponge port predicate (avoids anonymous `match` unification mismatches). -/
def NoScalarPort : (mixSpec X Z S M' m).Port → Prop
  | .inl (.inl (.inl (.inl _))) => False
  | _ => True

omit [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem onlyPorts_noScalar_readRecPost {α : Type} (o : α) :
    OnlyPorts (NoScalarPort (X := X) (Z := Z) (S := S) (M' := M') (m := m)) (readRecPost o) :=
  onlyPorts_readRecPost_of trivial o

omit [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem isChargeBound_readRecPost (κ : (mixSpec X Z S M' m).Port → ℕ)
    (hκ : κ (.inl (.inr (∅ : Finset S))) = 0) {α : Type} (o : α) :
    IFreeM.IsChargeBound (readRecPost (X := X) (Z := Z) (S := S) (M' := M') (m := m) o)
      (portCharge κ) 0 := by
  have hrec : IFreeM.IsChargeBound (mixReadRec (X := X) (Z := Z) (S := S) (M' := M') (m := m))
      (portCharge κ) 0 := by
    refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨by simp [portCharge, hκ], fun _ ↦ ?_⟩
    refine (IFreeM.isChargeBound_bind (n₁ := 0) (n₂ := 0)
      ((isChargeBound_portCharge_primBind_iff κ _ _ 0).2 fun _ ↦ IFreeM.isChargeBound_pure _ 0)
      fun _ ⟨hEq, _⟩ ↦ by subst hEq; exact IFreeM.isChargeBound_pure _ 0).mono (by simp [portCharge, hκ])
  dsimp only [readRecPost]
  refine (FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0) hrec fun opened ↦ ?_).mono (n₂ := 0) (by omega)
  exact IFreeM.isChargeBound_pure _ 0

omit [Nonempty X] [Nonempty Z] [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem onlyPorts_isLayerPort_layerBlock (π : Equiv.Perm (X × Z)) (d : Fin m → Bool)
    (E : QReg) {A : QReg} (ℓ : A.carrier ≃ reg m (rpmReg (X × Z)) d × E) :
    OnlyPorts (isLayerPort (X := X) (Z := Z) (S := S) (M' := M') (m := m))
      (layerBlock S M' π d E ℓ) := by
  have hvc (c : Fin m → SpongePort) :
      OnlyPorts (isLayerPort (X := X) (Z := Z) (S := S) (M' := M') (m := m))
        (vecCall S M' d c) :=
    onlyPorts_bind ⟨trivial, fun _ ↦ trivial⟩ fun _ ⟨hEq, _⟩ ↦ by subst hEq; exact onlyPorts_act _
  have hcore : OnlyPorts (isLayerPort (X := X) (Z := Z) (S := S) (M' := M') (m := m))
      (layerCore S M' π d) :=
    onlyPorts_bind
      (onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by
        subst hEq
        exact onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by
          subst hEq
          exact onlyPorts_bind (hvc _) fun _ ⟨hEq, _⟩ ↦ by
            subst hEq
            exact onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by
              subst hEq
              exact onlyPorts_bind (hvc _) fun _ ⟨hEq, _⟩ ↦ by
                subst hEq
                exact onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by
                  subst hEq
                  exact onlyPorts_bind (hvc _) fun _ ⟨hEq, _⟩ ↦ by
                    subst hEq
                    exact onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by
                      subst hEq
                      exact onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by
                        subst hEq
                        exact onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by
                          subst hEq
                          exact onlyPorts_bind (hvc _) fun _ ⟨hEq, _⟩ ↦ by
                            subst hEq
                            exact onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by
                              subst hEq
                              exact onlyPorts_bind (hvc _) fun _ ⟨hEq, _⟩ ↦ by
                                subst hEq
                                exact onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by
                                  subst hEq
                                  exact onlyPorts_bind (hvc _) fun _ ⟨hEq, _⟩ ↦ by
                                    subst hEq; exact onlyPorts_act _)
      fun _ ⟨hEq, _⟩ ↦ by subst hEq; exact onlyPorts_act _
  exact onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by
    subst hEq; exact onlyPorts_frameComp E _ hcore

omit [Nonempty X] [Nonempty Z] [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem onlyPorts_preservesHwLab_layerBlock (π : Equiv.Perm (X × Z)) (d : Fin m → Bool)
    (E : QReg) {A : QReg} (ℓ : A.carrier ≃ reg m (rpmReg (X × Z)) d × E) :
    OnlyPorts (PreservesHwLab (X := X) (Z := Z) (S := S) (M' := M') (m := m))
      (layerBlock S M' π d E ℓ) :=
  onlyPorts_mono (fun i hi ↦ by cases i with | inl _ => exact hi.elim | inr _ => exact trivial)
    (onlyPorts_isLayerPort_layerBlock π d E ℓ)

omit [Nonempty X] [Nonempty Z] [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem onlyPorts_noScalar_layerBlock (π : Equiv.Perm (X × Z)) (d : Fin m → Bool)
    (E : QReg) {A : QReg} (ℓ : A.carrier ≃ reg m (rpmReg (X × Z)) d × E) :
    OnlyPorts (NoScalarPort (X := X) (Z := Z) (S := S) (M' := M') (m := m))
      (layerBlock S M' π d E ℓ) :=
  onlyPorts_mono (fun i hi ↦ by rcases i with (((_ | _) | _) | _) | _ <;> first | exact trivial | exact hi)
    (onlyPorts_preservesHwLab_layerBlock π d E ℓ)

omit [Nonempty X] [Nonempty Z] [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem onlyPorts_allowed_layerBlock (L : Hw X Z) (π : Equiv.Perm (X × Z)) (d : Fin m → Bool)
    (E : QReg) {A : QReg} (ℓ : A.carrier ≃ reg m (rpmReg (X × Z)) d × E) :
    OnlyPorts (AllowedPort (S := S) (M' := M') (m := m) L) (layerBlock S M' π d E ℓ) :=
  onlyPorts_mono (fun i hi ↦ by rcases i with (((_ | _) | _) | _) | _ <;> first | exact trivial | exact hi.elim)
    (onlyPorts_preservesHwLab_layerBlock π d E ℓ)

omit [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem onlyPorts_twoPhaseBlock {β : Type} (phase1 : QComp (mixSpec X Z S M' m) U U β)
    (T₀ : β → Finset S) (entries : β → List (HwEntry X Z)) (ans : β → QuantumGame.Resp)
    {P : (mixSpec X Z S M' m).Port → Prop}
    (h1 : OnlyPorts P phase1) (hrec : ∀ y, P (.inl (.inr (T₀ y))))
    (hent : ∀ y, OnlyPorts P (mixProgList (S := S) (M' := M') (entries y))) :
    OnlyPorts P (twoPhaseBlock phase1 T₀ (fun _ ↦ entries) (fun _ ↦ ans) (D := fun _ ↦ Unit) (fun _ ↦ ())) := by
  unfold twoPhaseBlock
  refine onlyPorts_qcomp_bind h1 fun y ↦
    onlyPorts_qcomp_bind ⟨hrec y, fun _ _ ↦ trivial⟩ fun _ ↦
      onlyPorts_qcomp_bind (hent y) fun _ ↦ trivial

omit [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z] in
theorem mixReadMass_le_of_k_iff {Hh : Set Z} {Hk₁ Hk₂ : Set X} {Hk' : Set X}
    {i : (mixSpec X Z S M' m).Port}
    (hk : ∀ y upd, i = .inl (.inl (.inl (.inr (.readK y upd)))) → (y ∈ Hk₁ ↔ y ∈ Hk₂))
    (σ : Matrix ((mixSpec X Z S M' m).In i × HwReg X Z (Finset S × M'))
      ((mixSpec X Z S M' m).In i × HwReg X Z (Finset S × M')) ℂ) :
    mixReadMass (X := X) (Z := Z) (S := S) (M' := M') m Hh Hk₁ Hk' i σ ≤
      mixReadMass (X := X) (Z := Z) (S := S) (M' := M') m Hh Hk₂ Hk' i σ := by
  rcases i with (((_ | (⟨z, upd⟩ | ⟨y, upd⟩ | ⟨y, upd⟩)) | _) | _) | _
  · exact le_rfl
  · exact le_rfl
  · have hiff := hk y upd rfl
    let σ' : Matrix (((hwSpec X Z (Finset S × M')).In (.inl (.inr (.readK y upd)))).carrier ×
        HwReg X Z (Finset S × M'))
        (((hwSpec X Z (Finset S × M')).In (.inl (.inr (.readK y upd)))).carrier ×
        HwReg X Z (Finset S × M')) ℂ := σ
    have heq : hiddenMass (X := X) (Z := Z) (M := Finset S × M') Hh Hk₁ Hk' (.inl (.inr (.readK y upd))) σ' =
        hiddenMass (X := X) (Z := Z) (M := Finset S × M') Hh Hk₂ Hk' (.inl (.inr (.readK y upd))) σ' := by
      simp only [hiddenMass, hiff]
    change (if extCls X Z (Finset S × M') (recSpec S M') (.inl (.inl (.inr (.readK y upd)))) = true then
        hiddenMass (X := X) (Z := Z) (M := Finset S × M') Hh Hk₁ Hk' (.inl (.inr (.readK y upd))) σ' else 0) ≤
      (if extCls X Z (Finset S × M') (recSpec S M') (.inl (.inl (.inr (.readK y upd)))) = true then
        hiddenMass (X := X) (Z := Z) (M := Finset S × M') Hh Hk₂ Hk' (.inl (.inr (.readK y upd))) σ' else 0)
    rw [heq]
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl

end PolyInv

section PolyCompileInv

variable {S M' : Type} [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M']
  {m n : ℕ}

omit [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem onlyPorts_compileMixAux {P : (mixSpec QuantumBridge.X QuantumBridge.Z S M' m).Port → Prop}
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (signBlock : Fin n → Req → QComp (mixSpec QuantumBridge.X QuantumBridge.Z S M' m) U U QuantumGame.Resp)
    (hlayer : ∀ d (E : QReg) {A : QReg}
      (ℓ : A.carrier ≃ reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E),
      OnlyPorts P (layerBlock S M' π d E ℓ))
    (hsign : ∀ u r, OnlyPorts P (signBlock u r))
    {Y : QReg → Type} :
    ∀ {C : QReg} (x : IFreeM (Cmds (spec (Rpm m) n)) Y C),
      OnlyPorts P (compileMixAux (S := S) (M' := M') π signBlock x)
  | _, .pure _ => trivial
  | _, .liftBind (.prim _) next => fun b ↦ onlyPorts_compileMixAux π signBlock hlayer hsign (next b)
  | _, .liftBind (.query (.direct d) E ℓ) next =>
      onlyPorts_bind (hlayer d E ℓ) fun _ ⟨hEq, _⟩ ↦ by
        subst hEq; exact onlyPorts_compileMixAux π signBlock hlayer hsign (next ⟨()⟩)
  | _, .liftBind (.query (.sign u r) E ℓ) next =>
      onlyPorts_bind (onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by
          subst hEq; exact onlyPorts_frameComp E _ (hsign u r))
        fun _ ⟨hEq, ans⟩ ↦ by
          subst hEq; exact onlyPorts_compileMixAux π signBlock hlayer hsign (next ⟨ans⟩)

/-- Invariant `inv W entriesOf r`: `W ⊆ r.2.1` and every recorded coordinate `s ∈ labHw r` has all
its entries in `entriesOf s` hardwired into `r.2.1`. -/
def ChainHwInv (W : Hw QuantumBridge.X QuantumBridge.Z)
    (entriesOf : S → List (HwEntry QuantumBridge.X QuantumBridge.Z))
    (r : HwReg QuantumBridge.X QuantumBridge.Z (Finset S × M')) : Prop :=
  HwDomSub W r.2.1 ∧ ∀ s ∈ labHw r, ∀ e ∈ entriesOf s, e.InDom r.2.1

/-- `compileMixAux` with `twoPhaseBlock` signing blocks composed with a continuation `k` satisfying
`QueryInvPred` establishes `QueryInvPred (ChainHwInv W entriesOf)` on every layer and read query. -/
theorem fq_compileMixAux_twoPhase_bind (m₀ : Finset S × M')
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (W : Hw QuantumBridge.X QuantumBridge.Z)
    (entriesOf : S → List (HwEntry QuantumBridge.X QuantumBridge.Z))
    {β : Fin n → Req → Type}
    (phase1 : ∀ u r, QComp (mixSpec QuantumBridge.X QuantumBridge.Z S M' m) U U (β u r))
    (hph1 : ∀ u r, OnlyPorts PreservesHwLab (phase1 u r))
    (T₀ : ∀ u r, β u r → Finset S)
    (entries : ∀ u r, β u r → List (HwEntry QuantumBridge.X QuantumBridge.Z))
    (hent : ∀ u r y s, s ∈ T₀ u r y → ∀ e ∈ entriesOf s, e ∈ entries u r y)
    (ans : ∀ u r, β u r → QuantumGame.Resp)
    {Y Z' : QReg → Type} {C : QReg}
    (x : IFreeM (Cmds (spec (Rpm m) n)) Y C)
    (k : ∀ u, Y u → QuantumComp LocalSig.instruments (mixSpec QuantumBridge.X QuantumBridge.Z S M' m) Z' u)
    (hk : ∀ u y τ, (mixR QuantumBridge.X QuantumBridge.Z m m₀).ForallQueries .instruments
      (QueryInvPred m₀ (ChainHwInv W entriesOf)) (k u y) τ)
    {σ : Matrix (C × (mixR QuantumBridge.X QuantumBridge.Z m m₀).D)
      (C × (mixR QuantumBridge.X QuantumBridge.Z m m₀).D) ℂ}
    (hσ : RegSupp (m := m) m₀ (ChainHwInv W entriesOf) σ) :
    let sb : Fin n → Req → QComp (mixSpec QuantumBridge.X QuantumBridge.Z S M' m) U U QuantumGame.Resp :=
      fun u r ↦ twoPhaseBlock (phase1 u r) (T₀ u r) (fun _ ↦ entries u r) (fun _ ↦ ans u r)
        (D := fun _ ↦ Unit) (fun _ ↦ ())
    (mixR QuantumBridge.X QuantumBridge.Z m m₀).ForallQueries .instruments
      (QueryInvPred m₀ (ChainHwInv W entriesOf))
      (QuantumComp.bind (compileMixAux π sb x) k) σ := by
  intro sb
  have hinv_congr : ∀ r₁ r₂ : HwReg QuantumBridge.X QuantumBridge.Z (Finset S × M'),
      r₁.2.1 = r₂.2.1 → labHw r₁ = labHw r₂ → ChainHwInv W entriesOf r₁ → ChainHwInv W entriesOf r₂ := by
    intro r₁ r₂ h1 h2 ⟨ha, hb⟩
    refine ⟨by simpa [h1] using ha, fun s hs e he ↦ ?_⟩
    rw [← h1]; exact hb s (h2 ▸ hs) e he
  induction x using QuantumComp.inductionOn with
  | pure B y => exact hk B y σ
  | primBind B o next ih =>
      rcases o with ⟨Ω, nextO, ins⟩
      intro ω
      have hbr : RegSupp (m := m) m₀ (ChainHwInv W entriesOf)
          ((ins.frame (mixR QuantumBridge.X QuantumBridge.Z m m₀).D).branch ω σ) := by
        simpa only [DSubInstrument.branch_frame_apply] using regSupp_frame_local m₀ (ins.branch ω) hσ
      exact ih ω hbr
  | queryBind B port E ℓ next ih =>
      cases port with
      | direct d =>
          have hrew : QuantumComp.bind (compileMixAux π sb (QuantumComp.queryBind (Port.direct d) E ℓ next)) k =
              QuantumComp.bind (layerBlock S M' π d E ℓ)
                (fun _ l ↦ by obtain ⟨hEq, _⟩ := l; subst hEq; exact QuantumComp.bind (compileMixAux π sb (next ())) k) := by
            change QuantumComp.bind (QuantumComp.bind (layerBlock S M' π d E ℓ) _) k = _
            dsimp only [QuantumComp.bind]
            refine (IFreeM.bind_assoc _ _ _).trans ?_
            congr 1; funext _ ⟨hEq, _⟩; subst hEq; rfl
          rw [hrew]
          exact (regSupp_and_fq_bind_preservesHwLab m₀ (R := fun _ ↦ True) hinv_congr
            (layerBlock S M' π d E ℓ) (onlyPorts_preservesHwLab_layerBlock π d E ℓ) _
            (fun _ l τ hτ ↦ by
              rcases l with ⟨hEq, _⟩; subst hEq
              exact ⟨fun _ _ _ _ _ _ ↦ ⟨trivial, trivial⟩, ih () hτ⟩) hσ).2
      | sign u r =>
          have hrew : QuantumComp.bind (compileMixAux π sb (QuantumComp.queryBind (Port.sign u r) E ℓ next)) k =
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
                                (frameComp E (mixProgList (S := S) (M' := M') (entries u r y)))
                                fun u₃ (l₃ : QuantumComp₂.Leaf (QReg.of (U × E)) Unit u₃) ↦ match l₃ with
                                  | ⟨hEq₃, _⟩ => by
                                      subst hEq₃
                                      exact QuantumComp.bind (compileMixAux π sb (next (ans u r y))) k) := by
            change QuantumComp.bind (QuantumComp.bind (frameBlock (sb u r) E ℓ) _) k = _
            unfold frameBlock sb twoPhaseBlock
            simp only [frameComp_qcomp_bind]
            dsimp only [FreeM₂.bind, QuantumComp₂.bind, QuantumComp.bind]
            refine (IFreeM.bind_assoc _ _ _).trans ?_
            refine (IFreeM.bind_assoc _ _ _).trans (Eq.trans ?_ (IFreeM.bind_assoc _ _ _).symm)
            congr 1; funext _ ⟨hEq, _⟩; subst hEq
            refine (IFreeM.bind_assoc _ _ _).trans ?_
            congr 1; funext _ ⟨hEq₁, y⟩; subst hEq₁
            refine (IFreeM.bind_assoc _ _ _).trans ?_
            congr 1; funext _ ⟨hEq₂, _⟩; subst hEq₂
            refine (IFreeM.bind_assoc _ _ _).trans ?_
            congr 1; funext _ ⟨hEq₃, _⟩; subst hEq₃
            rfl
          rw [hrew]
          refine (regSupp_and_fq_bind_preservesHwLab m₀ (R := fun _ ↦ True) hinv_congr _
            (onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by
              subst hEq; exact onlyPorts_frameComp E _ (hph1 u r))
            _ (fun _ l₁ τ₁ hτ₁ ↦ ?_) hσ).2
          rcases l₁ with ⟨hEq₁, y⟩; subst hEq₁
          let Pmid (d : HwReg QuantumBridge.X QuantumBridge.Z (Finset S × M')) : Prop :=
            HwDomSub W d.2.1 ∧ ∀ s ∈ labHw d, s ∈ T₀ u r y ∨ ∀ e ∈ entriesOf s, e.InDom d.2.1
          refine regSupp_and_fq_bind_frameRec m₀ (T₀ u r y) E (P := ChainHwInv W entriesOf) (Q := Pmid)
            (fun d d' hhw hlab ⟨hW, hrec⟩ ↦ ⟨hhw ▸ hW, fun s hs ↦ by
              rw [hlab, Finset.mem_union] at hs
              rcases hs with h1 | h2
              · exact Or.inr (fun e he ↦ hhw ▸ hrec s h1 e he)
              · exact Or.inl h2⟩)
            _ (fun τ₂ hτ₂ ↦ ?_) hτ₁
          refine regSupp_and_fq_bind_frameProgList m₀ E (P := Pmid)
            (fun d d' hsub hlab ⟨hW, hrec⟩ ↦ ⟨hW.trans hsub, fun s hs ↦ by
              rcases hrec s (hlab ▸ hs) with h1 | h2
              · exact Or.inl h1
              · exact Or.inr fun e he ↦ inDom_of_hwDomSub (h2 e he) hsub⟩)
            _ (entries u r y)
            (fun τ₃ hτ₃ ↦ ⟨fun _ _ _ _ _ _ ↦ ⟨trivial, trivial⟩,
              ih (ans u r y) (hτ₃.mono fun d ⟨⟨hW, hrec⟩, hentD⟩ ↦
                ⟨hW, fun s hs e he ↦ by
                  rcases hrec s hs with h1 | h2
                  · exact hentD e (hent u r y s h1 e he)
                  · exact h2 e he⟩)⟩) hτ₂

/-- `Lazy` and `ViewByOn` for `compileMixAux π (twoPhaseBlock ...) x` bound to a `v`-independent
`ReadUpdMono` continuation `k`. -/
theorem lazy_and_viewOn_compileMixAux_bind {D : S → Type} [∀ s, Fintype (D s)] [∀ s, DecidableEq (D s)]
    (m₀ : Finset S × M') (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    {β : Fin n → Req → Type}
    (phase1 : ∀ u r, QComp (mixSpec QuantumBridge.X QuantumBridge.Z S M' m) U U (β u r))
    (hmono1 : ∀ u r, OnlyPorts ReadUpdMono (phase1 u r))
    (T₀ : ∀ u r, β u r → Finset S)
    (entries : ((s : S) → D s) → ∀ u r, β u r → List (HwEntry QuantumBridge.X QuantumBridge.Z))
    (hent : ∀ u r y v v', Agree (T₀ u r y) v v' → entries v u r y = entries v' u r y)
    (ans : ((s : S) → D s) → ∀ u r, β u r → QuantumGame.Resp)
    (hans : ∀ u r y v v', Agree (T₀ u r y) v v' → ans v u r y = ans v' u r y)
    {Y Z' : QReg → Type} {C : QReg}
    (x : IFreeM (Cmds (spec (Rpm m) n)) Y C)
    (k : ∀ u, Y u → QuantumComp LocalSig.instruments (mixSpec QuantumBridge.X QuantumBridge.Z S M' m) Z' u)
    (hk : ∀ u y, OnlyPorts ReadUpdMono (k u y))
    {ρ : ((s : S) → D s) → Matrix (C × (mixR QuantumBridge.X QuantumBridge.Z m m₀).D)
      (C × (mixR QuantumBridge.X QuantumBridge.Z m m₀).D) ℂ}
    (hρ : Lazy (labMix m₀ C) ρ) :
    let sb : ((s : S) → D s) → Fin n → Req →
        QComp (mixSpec QuantumBridge.X QuantumBridge.Z S M' m) U U QuantumGame.Resp :=
      fun v u r ↦ twoPhaseBlock (phase1 u r) (T₀ u r) (fun w ↦ entries w u r) (fun w ↦ ans w u r) v
    (∀ q : Σ w, Z' w,
      Lazy (labMix m₀ q.1) fun v ↦
        ((mixR QuantumBridge.X QuantumBridge.Z m m₀).run .instruments
          (QuantumComp.bind (compileMixAux π (sb v) x) k)).branch q (ρ v)) ∧
    (∀ j, ViewByOn (mixR QuantumBridge.X QuantumBridge.Z m m₀) .instruments isNonProgPort labHw
      (fun v ↦ QuantumComp.bind (compileMixAux π (sb v) x) k) ρ j) := by
  intro sb
  induction x using QuantumComp.inductionOn with
  | pure B y =>
      have hconst := lazy_and_view_of_const m₀ (k B y) (hk B y) hρ
      exact ⟨hconst.1, fun j ↦ (hconst.2 j).viewByOn isNonProgPort⟩
  | primBind B o next ih =>
      rcases o with ⟨Ω, nextO, ins⟩
      have hbr (ω : Ω) : Lazy (labMix m₀ (nextO ω)) fun v ↦
          (ins.frame (mixR QuantumBridge.X QuantumBridge.Z m m₀).D).branch ω (ρ v) := by
        have h := lazy_amplify (ins.branch ω) hρ
        simpa only [DSubInstrument.branch_frame_apply] using h
      have hih (ω : Ω) := ih ω (hbr ω)
      refine ⟨fun q a b v v' hagree ↦ ?_, fun j T v v' hagree C' hC' hP' ↦ ?_⟩
      · dsimp only
        have hrun (u : (s : S) → D s) :
            (mixR QuantumBridge.X QuantumBridge.Z m m₀).run .instruments
              (QuantumComp.bind (compileMixAux π (sb u) (QuantumComp.primBind ⟨Ω, nextO, ins⟩ next)) k) =
            (ins.frame (mixR QuantumBridge.X QuantumBridge.Z m m₀).D).bind fun ω ↦
              (mixR QuantumBridge.X QuantumBridge.Z m m₀).run .instruments
                (QuantumComp.bind (compileMixAux π (sb u) (next ω)) k) := by
          change (mixR QuantumBridge.X QuantumBridge.Z m m₀).run .instruments
            (QuantumComp.primBind (o := ⟨Ω, nextO, ins⟩) fun ω ↦ (compileMixAux π (sb u) (next ω)).bind k) = _
          exact QuantumRuntime.run_primBind _ .instruments ⟨Ω, nextO, ins⟩ _
        rw [hrun v, hrun v', DSubInstrument.branch_bind_apply, DSubInstrument.branch_bind_apply]
        have hsum (u : (s : S) → D s) :
            Summable fun ω ↦ (((mixR QuantumBridge.X QuantumBridge.Z m m₀).run .instruments
              (QuantumComp.bind (compileMixAux π (sb u) (next ω)) k)).branch q)
              ((ins.frame (mixR QuantumBridge.X QuantumBridge.Z m m₀).D).branch ω (ρ u)) :=
          ((ins.frame (mixR QuantumBridge.X QuantumBridge.Z m m₀).D).isCPTNIFamily.comp_eval
            (fun ω ↦ ((mixR QuantumBridge.X QuantumBridge.Z m m₀).run .instruments
              (QuantumComp.bind (compileMixAux π (sb u) (next ω)) k)).isCPTNIFamily) q).summable_apply (ρ u)
        rw [matrix_tsum_apply' _ (hsum v), matrix_tsum_apply' _ (hsum v')]
        exact tsum_congr fun ω ↦ (hih ω).1 q a b v v' hagree
      · have hqw (u : (s : S) → D s) :
            (mixR QuantumBridge.X QuantumBridge.Z m m₀).queryWeight .instruments (fun i ↦ diagMass (C' i))
              (QuantumComp.bind (compileMixAux π (sb u) (QuantumComp.primBind ⟨Ω, nextO, ins⟩ next)) k) (ρ u) j =
            ∑' ω : Ω, (mixR QuantumBridge.X QuantumBridge.Z m m₀).queryWeight .instruments (fun i ↦ diagMass (C' i))
              (QuantumComp.bind (compileMixAux π (sb u) (next ω)) k)
              ((ins.frame (mixR QuantumBridge.X QuantumBridge.Z m m₀).D).branch ω (ρ u)) j := by
          change (mixR QuantumBridge.X QuantumBridge.Z m m₀).queryWeight .instruments (fun i ↦ diagMass (C' i))
            (QuantumComp.primBind ⟨Ω, nextO, ins⟩ fun ω ↦ QuantumComp.bind (compileMixAux π (sb u) (next ω)) k) (ρ u) j = _
          exact QuantumRuntime.queryWeight_primBind (mixR QuantumBridge.X QuantumBridge.Z m m₀)
            .instruments (w := fun i ↦ diagMass (C' i)) ⟨Ω, nextO, ins⟩ _ _ _
        dsimp only
        rw [hqw v, hqw v']
        exact tsum_congr fun ω ↦ (hih ω).2 j T v v' hagree C' hC' hP'
  | queryBind B port E ℓ next ih =>
      cases port with
      | direct d =>
          have hrew (v : (s : S) → D s) :
              QuantumComp.bind (compileMixAux π (sb v) (QuantumComp.queryBind (Port.direct d) E ℓ next)) k =
              QuantumComp.bind (layerBlock S M' π d E ℓ)
                (fun _ l ↦ by obtain ⟨hEq, _⟩ := l; subst hEq; exact QuantumComp.bind (compileMixAux π (sb v) (next ())) k) := by
            change QuantumComp.bind (QuantumComp.bind (layerBlock S M' π d E ℓ) _) k = _
            dsimp only [QuantumComp.bind]
            refine (IFreeM.bind_assoc _ _ _).trans ?_
            congr 1; funext _ ⟨hEq, _⟩; subst hEq; rfl
          simp_rw [hrew]
          refine lazy_and_viewOn_bind m₀ _ (onlyPorts_readUpdMono_layerBlock π d E ℓ) _
            (fun _ l τ' hτ' ↦ by rcases l with ⟨hEq, _⟩; subst hEq; exact ih () hτ') hρ
      | sign u r =>
          have hrew (v : (s : S) → D s) :
              QuantumComp.bind (compileMixAux π (sb v) (QuantumComp.queryBind (Port.sign u r) E ℓ next)) k =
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
                                      exact QuantumComp.bind (compileMixAux π (sb v) (next (ans v u r y))) k) := by
            change QuantumComp.bind (QuantumComp.bind (frameBlock (sb v u r) E ℓ) _) k = _
            unfold frameBlock sb twoPhaseBlock
            simp only [frameComp_qcomp_bind]
            dsimp only [FreeM₂.bind, QuantumComp₂.bind, QuantumComp.bind]
            refine (IFreeM.bind_assoc _ _ _).trans ?_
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
          have hmono_k_cont (w : (s : S) → D s) (y : β u r) :
              OnlyPorts ReadUpdMono (QuantumComp.bind (compileMixAux π (sb w) (next (ans w u r y))) k) :=
            onlyPorts_bind
              (onlyPorts_compileMixAux π (sb w)
                (fun d' E' {_} ℓ' ↦ onlyPorts_readUpdMono_layerBlock π d' E' ℓ')
                (fun u' r' ↦ onlyPorts_readUpdMono_twoPhaseBlock (phase1 u' r') (hmono1 u' r')
                  (T₀ u' r') (fun v ↦ entries v u' r') (fun v ↦ ans v u' r') w)
                (next (ans w u r y)))
              hk
          refine lazy_and_viewOn_bind m₀ _
            (onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by
              subst hEq; exact onlyPorts_frameComp E _ (hmono1 u r))
            _ (fun _ l₁ τ₁ hτ₁ ↦ ?_) hρ
          rcases l₁ with ⟨hEq₁, y⟩; subst hEq₁
          refine lazy_and_viewOn_bind_frameRec m₀ (T₀ u r y) E _ (fun τ₂ hτ₂ hs₂ ↦ ?_) hτ₁
          refine lazy_and_viewOn_bind_progOnly m₀ (T₀ u r y)
            (fun v ↦ frameComp E (mixProgList (S := S) (M' := M') (entries v u r y)))
            (fun v v' ha ↦ by rw [hent u r y v v' ha])
            (fun v ↦ onlyPorts_frameComp E _ (onlyPorts_progOnly_mixProgList (entries v u r y)))
            (fun v _ l₃ ↦ match l₃ with
              | ⟨hEq₃, _⟩ => by subst hEq₃; exact QuantumComp.bind (compileMixAux π (sb v) (next (ans v u r y))) k)
            (fun v _ l₃ ↦ by rcases l₃ with ⟨hEq₃, _⟩; subst hEq₃; exact hmono_k_cont v y)
            (fun _ l₃ τ₃ hτ₃ hs₃ ↦ ?_) hτ₂ hs₂
          rcases l₃ with ⟨hEq₃, _⟩; subst hEq₃
          refine ⟨fun q a b v v' hagree ↦ ?_, fun j T v v' hagree C' hC' hP' ↦ ?_⟩
          · dsimp only
            by_cases hT : T₀ u r y ⊆ labMix m₀ q.1 a ∪ labMix m₀ q.1 b
            · rw [hans u r y v v' (hagree.mono hT)]
              exact (ih (ans v' u r y) hτ₃).1 q a b v v' hagree
            · have hz (w : (s : S) → D s) :
                  (((mixR QuantumBridge.X QuantumBridge.Z m m₀).run .instruments
                    (QuantumComp.bind (compileMixAux π (sb w) (next (ans w u r y))) k)).branch q (τ₃ w)) a b = 0 := by
                by_contra hne
                have hs := suppAt_of_const m₀ _ (hmono_k_cont w y) (hs₃ w) q a b hne
                exact hT (hs.1.trans Finset.subset_union_left)
              rw [hz v, hz v']
          · by_cases hT : T₀ u r y ⊆ T
            · dsimp only
              rw [hans u r y v v' (hagree.mono hT)]
              exact (ih (ans v' u r y) hτ₃).2 j T v v' hagree C' hC' hP'
            · dsimp only
              rw [queryWeight_zero_of_suppAt_not_sub m₀ (T₀ u r y) _ (hmono_k_cont v y) (τ₃ v) (hs₃ v) j T hT C' hC',
                queryWeight_zero_of_suppAt_not_sub m₀ (T₀ u r y) _ (hmono_k_cont v' y) (τ₃ v') (hs₃ v') j T hT C' hC']

end PolyCompileInv

/-! ## Section 2: Symbolic classical randomizer on `mixSpec` -/

section PolyRetry

variable {X Z S M' : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {m : ℕ}

/-- Polymorphic bounded retry loop on `mixSpec` (never touches concrete Keccak types). -/
noncomputable def mixRetry {α : Type} (step : ℕ → QComp (mixSpec X Z S M' m) U U (Option α)) :
    ℕ → ℕ → QComp (mixSpec X Z S M' m) U U (Option α)
  | 0, _ => IFreeM.pure ⟨rfl, none⟩
  | attempts + 1, c =>
      (step c).bind fun res ↦
        match res with
        | some a => IFreeM.pure ⟨rfl, some a⟩
        | none => mixRetry step attempts (c + 1)

theorem onlyPorts_mixRetry {P : (mixSpec X Z S M' m).Port → Prop} {α : Type}
    (step : ℕ → QComp (mixSpec X Z S M' m) U U (Option α))
    (hstep : ∀ c, OnlyPorts P (step c)) :
    ∀ (attempts c : ℕ), OnlyPorts P (mixRetry step attempts c)
  | 0, _ => trivial
  | attempts + 1, c =>
      onlyPorts_qcomp_bind (hstep c) fun res ↦
        match res with
        | some _ => trivial
        | none => onlyPorts_mixRetry step hstep attempts (c + 1)

theorem isChargeBound_mixRetry (κ : (mixSpec X Z S M' m).Port → ℕ) {α : Type}
    (step : ℕ → QComp (mixSpec X Z S M' m) U U (Option α)) {b : ℕ}
    (hstep : ∀ c, IFreeM.IsChargeBound (step c) (portCharge κ) b) :
    ∀ (attempts c : ℕ), IFreeM.IsChargeBound (mixRetry step attempts c) (portCharge κ) (b * attempts)
  | 0, _ => IFreeM.isChargeBound_pure _ _
  | attempts + 1, c => by
      dsimp only [mixRetry]
      refine (FreeM₂.isChargeBound_bind (n₁ := b) (n₂ := b * attempts) (hstep c) fun res ↦ ?_).mono
        (n₂ := b * (attempts + 1)) (by rw [Nat.mul_succ, add_comm])
      cases res with
      | some a => exact (IFreeM.isChargeBound_pure _ 0).mono (Nat.zero_le _)
      | none => exact isChargeBound_mixRetry κ step hstep attempts (c + 1)

theorem detOnLabel_mixRetry [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
    [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M']
    (t : Triple X Z) (m₀ : Finset S × M') {α : Type}
    (step : ℕ → QComp (mixSpec X Z S M' m) U U (Option α)) (val : ℕ → Option α)
    (hstep : ∀ c, DetOnLabel (m := m) t m₀ (step c) (val c) ∅)
    (specVal : ℕ → ℕ → Option α)
    (h0 : ∀ c, specVal 0 c = none)
    (hsucc : ∀ attempts c, specVal (attempts + 1) c =
      match val c with | some a => some a | none => specVal attempts (c + 1)) :
    ∀ (attempts c : ℕ), DetOnLabel (m := m) t m₀ (mixRetry step attempts c) (specVal attempts c) ∅
  | 0, c => by rw [h0 c]; exact detOnLabel_pure (m := m) t m₀ none
  | attempts + 1, c => by
      rw [hsucc attempts c, show (∅ : Finset S) = ∅ ∪ ∅ from rfl]
      refine detOnLabel_bind (hstep c) ?_
      cases val c with
      | some a => exact detOnLabel_pure (m := m) t m₀ (some a)
      | none => exact detOnLabel_mixRetry t m₀ step val hstep specVal h0 hsucc attempts (c + 1)

theorem isChargeBound_mono_charge {sp : QuantumOracleSpec.{0, 0}} {Y : QReg → Type}
    {c₁ c₂ : ∀ A : QReg, (Cmds sp).A A → ℕ}
    (hle : ∀ A cmd, c₁ A cmd ≤ c₂ A cmd) :
    ∀ {A : QReg} (x : QuantumComp LocalSig.instruments sp Y A) {n : ℕ},
      IFreeM.IsChargeBound x c₂ n → IFreeM.IsChargeBound x c₁ n
  | _, .pure _, _, _ => trivial
  | _, .liftBind cmd next, n, h => by
      have h' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 h
      refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2
        ⟨(hle _ cmd).trans h'.1, fun b ↦ ?_⟩
      exact (isChargeBound_mono_charge hle (next b) (h'.2 b)).mono
        (Nat.sub_le_sub_left (hle _ cmd) n)

end PolyRetry

section MixRandomizer

variable {S M' : Type} [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] {m : ℕ}

/-- Single candidate trial of `Spec.randomizer` on `mixSpec` via `mixSpongeHash`. -/
noncomputable def mixRandStep (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P root : Word) (e : ℕ) (msg : Msg) (R0 c : ℕ) :
    QComp (mixSpec QuantumBridge.X QuantumBridge.Z S M' m) U U (Option (Bytes × List ℕ)) :=
  let R := be N ((R0 + c) % 2 ^ (8 * N))
  (mixSpongeHash π (blocks (digitsInput R P.toList root.toList msg.toList e))).bind fun out ↦
    let x := digitsOfWord (wordOf160 (truncate160 out))
    IFreeM.pure ⟨rfl, if x.sum = T then some (R, x) else none⟩

/-- Symbolic classical implementation of `Spec.randomizer` on `mixSpec` via `mixRetry`. -/
noncomputable def mixRandomizerAux (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P root : Word) (e : ℕ) (msg : Msg) (R0 attempts c : ℕ) :
    QComp (mixSpec QuantumBridge.X QuantumBridge.Z S M' m) U U (Option (Bytes × List ℕ)) :=
  mixRetry (mixRandStep π P root e msg R0) attempts c

theorem detOnLabel_mixRandomizerAux
    (t : Triple QuantumBridge.X QuantumBridge.Z) (m₀ : Finset S × M')
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P root : Word) (e : ℕ) (msg : Msg) (R0 attempts c : ℕ) :
    DetOnLabel (m := m) t m₀ (mixRandomizerAux π P root e msg R0 attempts c)
      (Spec.runFixed (spongeViewInv (spongePerm t π))
        (Spec.randomizer P.toList root.toList e msg.toList R0 attempts c)) ∅ :=
  detOnLabel_mixRetry t m₀ (mixRandStep π P root e msg R0)
    (fun k ↦
      let R := be N ((R0 + k) % 2 ^ (8 * N))
      let x := digitsOfWord (H160 (spongePerm t π) (digitsInput R P.toList root.toList msg.toList e))
      if x.sum = T then some (R, x) else none)
    (fun k ↦ by
      rw [show (∅ : Finset S) = ∅ ∪ ∅ from rfl]
      exact detOnLabel_bind (detOnLabel_mixSpongeHash t m₀ π _) (detOnLabel_pure (m := m) t m₀ _))
    (fun att k ↦ Spec.runFixed (spongeViewInv (spongePerm t π))
      (Spec.randomizer P.toList root.toList e msg.toList R0 att k))
    (fun k ↦ by rw [Spec.randomizer, Spec.runFixed_pure])
    (fun att k ↦ by
      dsimp only [Spec.randomizer]
      rw [Spec.runFixed_bind, runFixed_digits_eq_H160, spongeView_spongeViewInv]
      split_ifs with hsum
      · rw [Spec.runFixed_pure]
      · rfl)
    attempts c

omit [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem onlyPorts_mixSpongeHash_general {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]
    [Fintype Z] [DecidableEq Z] [AddCommGroup Z]
    {P : (mixSpec X Z S M' m).Port → Prop}
    (hK : ∀ x, P (.inl (.inl (.inl (.inr (.readK x fun m' _ ↦ m'))))))
    (hK' : ∀ x, P (.inl (.inl (.inl (.inr (.readK' x fun m' _ ↦ m'))))))
    (hH : ∀ z, P (.inl (.inl (.inl (.inr (.readH z fun m' _ ↦ m'))))))
    (π : Equiv.Perm (X × Z)) (bs : List X) :
    OnlyPorts P (mixSpongeHash (S := S) (M' := M') (m := m) π bs) := by
  have hstep : ∀ s b, OnlyPorts P (mixReadStep (S := S) (M' := M') (m := m) π s b) := fun s b ↦
    onlyPorts_qcomp_bind ⟨hK _, fun _ _ ↦ trivial⟩ fun _ ↦
      onlyPorts_qcomp_bind ⟨hK' _, fun _ _ ↦ trivial⟩ fun _ ↦
        onlyPorts_qcomp_bind ⟨hH _, fun _ _ ↦ trivial⟩ fun _ ↦ trivial
  have habs : ∀ s bs, OnlyPorts P (mixReadAbsorb (S := S) (M' := M') (m := m) π s bs) := fun s bs ↦ by
    induction bs generalizing s with
    | nil => trivial
    | cons b bs ih => exact onlyPorts_qcomp_bind (hstep s b) fun s' ↦ ih s'
  exact onlyPorts_qcomp_bind (habs (0, 0) bs) fun _ ↦ trivial

omit [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem onlyPorts_preservesHwLab_mixRandomizerAux
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P root : Word) (e : ℕ) (msg : Msg) (R0 attempts c : ℕ) :
    OnlyPorts (PreservesHwLab (X := QuantumBridge.X) (Z := QuantumBridge.Z) (S := S) (M' := M') (m := m))
      (mixRandomizerAux π P root e msg R0 attempts c) :=
  onlyPorts_mixRetry (step := mixRandStep π P root e msg R0) (fun k ↦ by
    dsimp only [mixRandStep]
    exact onlyPorts_qcomp_bind (onlyPorts_mixSpongeHash_general (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) π _) fun _ ↦ trivial) attempts c

omit [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem onlyPorts_readUpdMono_mixRandomizerAux
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P root : Word) (e : ℕ) (msg : Msg) (R0 attempts c : ℕ) :
    OnlyPorts (ReadUpdMono (X := QuantumBridge.X) (Z := QuantumBridge.Z) (S := S) (M' := M') (m := m))
      (mixRandomizerAux π P root e msg R0 attempts c) :=
  onlyPorts_mono (fun i hi ↦ by
    rcases i with (((_ | (⟨_, upd⟩ | ⟨_, upd⟩ | ⟨_, upd⟩)) | _) | _) | _ <;>
      first | exact trivial | exact fun _ m' o ↦ (hi m' o).symm.subset)
    (onlyPorts_preservesHwLab_mixRandomizerAux π P root e msg R0 attempts c)

omit [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem onlyPorts_allowed_mixRandomizerAux (L : Hw QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P root : Word) (e : ℕ) (msg : Msg) (R0 attempts c : ℕ) :
    OnlyPorts (AllowedPort (S := S) (M' := M') (m := m) L)
      (mixRandomizerAux π P root e msg R0 attempts c) :=
  onlyPorts_mono (fun i hi ↦ by rcases i with (((_ | _) | _) | _) | _ <;> first | exact trivial | exact hi.elim)
    (onlyPorts_preservesHwLab_mixRandomizerAux π P root e msg R0 attempts c)

omit [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem onlyPorts_noScalar_mixRandomizerAux
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P root : Word) (e : ℕ) (msg : Msg) (R0 attempts c : ℕ) :
    OnlyPorts (NoScalarPort (X := QuantumBridge.X) (Z := QuantumBridge.Z) (S := S) (M' := M') (m := m))
      (mixRandomizerAux π P root e msg R0 attempts c) :=
  onlyPorts_mono (fun i hi ↦ by rcases i with (((_ | _) | _) | _) | _ <;> first | exact trivial | exact hi)
    (onlyPorts_preservesHwLab_mixRandomizerAux π P root e msg R0 attempts c)

/-- Every `readK` port called by `mixRandomizerAux` queries a 1-block `DIGITS` entering block, whose
byte 124 equals `padFirst` (hence is disjoint from every `CHAIN` entering block). -/
def ReadKIsDigits : (mixSpec QuantumBridge.X QuantumBridge.Z S M' m).Port → Prop
  | .inl (.inl (.inl (.inr (.readK y _)))) => byteOfRate y 124 (by decide) = padFirst
  | _ => True

omit [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem onlyPorts_readKIsDigits_mixRandomizerAux
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P root : Word) (e : ℕ) (msg : Msg) (R0 attempts c : ℕ) :
    OnlyPorts (ReadKIsDigits (S := S) (M' := M') (m := m))
      (mixRandomizerAux π P root e msg R0 attempts c) :=
  onlyPorts_mixRetry _ (fun k ↦ by
    have hR : (be N ((R0 + k) % 2 ^ (8 * N))).length = N := Spec.Calls.be_length N _
    have hP : P.toList.length = N := Vector.length_toList
    have hrt : root.toList.length = N := Vector.length_toList
    have hm : msg.toList.length = MSG_LEN := Vector.length_toList
    have hlen : (digitsInput (be N ((R0 + k) % 2 ^ (8 * N))) P.toList root.toList msg.toList e).length = 124 :=
      digitsInput_length hR hP hrt hm e
    have hb : blocks (digitsInput (be N ((R0 + k) % 2 ^ (8 * N))) P.toList root.toList msg.toList e) =
        [QuantumBridge.blockOf (padBlock padFirst (digitsInput (be N ((R0 + k) % 2 ^ (8 * N))) P.toList root.toList msg.toList e))] :=
      blocks_of_lt_136 (by rw [hlen]; decide)
    have hbyte : byteOfRate
        ((0 : QuantumBridge.X) +
          QuantumBridge.blockOf (padBlock padFirst (digitsInput (be N ((R0 + k) % 2 ^ (8 * N))) P.toList root.toList msg.toList e)))
        124 (by decide) = padFirst := by
      rw [zero_add]
      have h1 := digits_head_byte124 hR hP hrt hm e
      simpa [hb] using h1
    have hhash : OnlyPorts (ReadKIsDigits (S := S) (M' := M') (m := m))
        (mixSpongeHash π (blocks (digitsInput (be N ((R0 + k) % 2 ^ (8 * N))) P.toList root.toList msg.toList e))) := by
      rw [hb]
      unfold mixSpongeHash mixReadAbsorb mixReadStep
      refine onlyPorts_qcomp_bind (onlyPorts_qcomp_bind (onlyPorts_qcomp_bind ⟨hbyte, fun _ _ ↦ trivial⟩
        fun _ ↦ onlyPorts_qcomp_bind ⟨trivial, fun _ _ ↦ trivial⟩
        fun _ ↦ onlyPorts_qcomp_bind ⟨trivial, fun _ _ ↦ trivial⟩
        fun _ ↦ trivial) fun _ ↦ trivial) fun _ ↦ trivial
    exact onlyPorts_qcomp_bind hhash fun _ ↦ trivial) attempts c

omit [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem isChargeBound_mixRandomizerAux
    (κ : (mixSpec QuantumBridge.X QuantumBridge.Z S M' m).Port → ℕ) {c₀ : ℕ}
    (hκ : ∀ r : HwRead QuantumBridge.X QuantumBridge.Z (Finset S × M'),
      κ (.inl (.inl (.inl (.inr r)))) ≤ c₀)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P root : Word) (e : ℕ) (msg : Msg) (R0 attempts c : ℕ) :
    IFreeM.IsChargeBound (mixRandomizerAux (S := S) (M' := M') (m := m) π P root e msg R0 attempts c)
      (portCharge κ) (3 * c₀ * attempts) :=
  isChargeBound_mixRetry κ (mixRandStep π P root e msg R0) (fun k ↦ by
    dsimp only [mixRandStep]
    have hbl : (blocks (digitsInput (be N ((R0 + k) % 2 ^ (8 * N))) P.toList root.toList msg.toList e)).length = 1 :=
      blocks_digits_length (Spec.Calls.be_length N _) Vector.length_toList Vector.length_toList
        Vector.length_toList e
    have h1 := isChargeBound_mixSpongeHash (S := S) (M' := M') (m := m) κ hκ π
      (blocks (digitsInput (be N ((R0 + k) % 2 ^ (8 * N))) P.toList root.toList msg.toList e))
    rw [hbl, mul_one] at h1
    exact (FreeM₂.isChargeBound_bind (n₁ := 3 * c₀) (n₂ := 0) h1 fun _ ↦
      IFreeM.isChargeBound_pure _ 0).mono (Nat.le_of_eq (Nat.add_zero _))) attempts c

end MixRandomizer

/-! ## Section 3: Main Run-1 hidden-chain bound (`unopenedChainHit_bound`) -/

section UnopenedMain

private abbrev X := QuantumBridge.X
private abbrev Z := QuantumBridge.Z

private theorem sigRand_constructed (e : Idx) {R : Bytes} (hR : R.length = N)
    (ends : Fin V → Word) (path : Fin H → Word) :
    (sigRand (be 4 e.val ++ R ++ endsBytes ends ++ pathBytes path)).toList = R := by
  have hbe : (be 4 e.val).length = 4 := Spec.Calls.be_length 4 e.val
  have hends : (endsBytes ends).length = V * N := wordsBytes_length ends
  have hpath : (pathBytes path).length = H * N := wordsBytes_length path
  have hlen : (be 4 e.val ++ R ++ endsBytes ends ++ pathBytes path).length = SIG := by
    simp only [List.length_append, hbe, hR, hends, hpath, SIG, V, N, H]
  rw [sigRand_toList hlen]
  rw [show be 4 e.val ++ R ++ endsBytes ends ++ pathBytes path =
      be 4 e.val ++ (R ++ (endsBytes ends ++ pathBytes path)) by simp [List.append_assoc]]
  rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append,
    List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem isChargeBound_logged_direct {I : Type} {R : I → QReg} {n : ℕ} {α : Type}
    {x : QComp (spec R n) U U α} {q : ℕ}
    (hq : IFreeM.IsChargeBound x (charge directPort) q) :
    IFreeM.IsChargeBound (logged x) (charge directPort) q := by
  have go : ∀ {A : QReg} (y : QComp (spec R n) A U α)
      (log : Log n) (k : ℕ), IFreeM.IsChargeBound y (charge directPort) k →
        IFreeM.IsChargeBound (logSigns logLeaf y log) (charge directPort) k := by
    intro A y
    induction y using IFreeM.inductionOn with
    | pure _ _ => intro _ _ _; trivial
    | liftBind _ cmd next ih =>
        intro log k h
        rcases cmd with o | ⟨p, E, ℓ⟩
        · have h' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 h
          exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h'.1, fun b ↦ ih b log _ (h'.2 b)⟩
        · cases p with
          | direct d =>
              have h' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 h
              exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h'.1, fun b ↦ ih b log _ (h'.2 b)⟩
          | sign u r =>
              have h' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 h
              exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h'.1, fun b ↦ ih b _ _ (h'.2 b)⟩
  exact go x [] q hq

private theorem isChargeBound_logged_sign {I : Type} {R : I → QReg} {n : ℕ} {α : Type}
    {x : QComp (spec R n) U U α} {s : ℕ}
    (hs : IFreeM.IsChargeBound x (charge signPort) s) :
    IFreeM.IsChargeBound (logged x) (charge signPort) s := by
  have go : ∀ {A : QReg} (y : QComp (spec R n) A U α)
      (log : Log n) (k : ℕ), IFreeM.IsChargeBound y (charge signPort) k →
        IFreeM.IsChargeBound (logSigns logLeaf y log) (charge signPort) k := by
    intro A y
    induction y using IFreeM.inductionOn with
    | pure _ _ => intro _ _ _; trivial
    | liftBind _ cmd next ih =>
        intro log k h
        rcases cmd with o | ⟨p, E, ℓ⟩
        · have h' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 h
          exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h'.1, fun b ↦ ih b log _ (h'.2 b)⟩
        · cases p with
          | direct d =>
              have h' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 h
              exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h'.1, fun b ↦ ih b log _ (h'.2 b)⟩
          | sign u r =>
              have h' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 h
              exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h'.1, fun b ↦ ih b _ _ (h'.2 b)⟩
  exact go x [] s hs

private theorem filter_card_mul_inv_le {α : Type} [Fintype α] [Nonempty α]
    {p : α → Prop} [DecidablePred p] {a c : ℕ} (ha : 0 < a)
    (h : (Finset.univ.filter p).card * a ≤ c * Fintype.card α) :
    ((Finset.univ.filter p).card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ ≤ (c : ℝ≥0∞) * (a : ℝ≥0∞)⁻¹ := by
  have h1 : ((Finset.univ.filter p).card : ℝ≥0∞) * (a : ℝ≥0∞) ≤ (c : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞) := by
    exact_mod_cast h
  have hcard0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ha0 : (a : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  calc ((Finset.univ.filter p).card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹
      = (((Finset.univ.filter p).card : ℝ≥0∞) * (a : ℝ≥0∞)) *
          ((a : ℝ≥0∞)⁻¹ * (Fintype.card α : ℝ≥0∞)⁻¹) := by
        rw [← mul_assoc, mul_assoc _ (a : ℝ≥0∞), ENNReal.mul_inv_cancel ha0 (ENNReal.natCast_ne_top a),
          mul_one]
    _ ≤ ((c : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)) * ((a : ℝ≥0∞)⁻¹ * (Fintype.card α : ℝ≥0∞)⁻¹) :=
        mul_le_mul_left h1 _
    _ = (c : ℝ≥0∞) * (a : ℝ≥0∞)⁻¹ := by
        rw [mul_assoc, mul_left_comm (Fintype.card α : ℝ≥0∞), ← mul_assoc,
          mul_assoc (c : ℝ≥0∞), ENNReal.mul_inv_cancel hcard0 (ENNReal.natCast_ne_top _), mul_one]

private noncomputable irreducible_def cfilter {α : Type} [Fintype α] (p : α → Prop) : Finset α :=
  @Finset.filter α p (Classical.decPred p) Finset.univ

private def leafCont {sp : QuantumOracleSpec.{0, 0}} {B : QReg} {α β : Type}
    (f : α → QComp sp B B β) :
    ∀ u, QuantumComp₂.Leaf B α u → QuantumComp LocalSig.instruments sp (QuantumComp₂.Leaf B β) u
  | _, ⟨hEq, a⟩ => hEq.symm ▸ (f a : QuantumComp LocalSig.instruments sp (QuantumComp₂.Leaf B β) B)

private theorem mem_cfilter_of {α : Type} [Fintype α] {p : α → Prop} {a : α} (h : p a) :
    a ∈ cfilter p := by
  rw [cfilter_def]
  exact (@Finset.mem_filter α p (Classical.decPred p) Finset.univ a).mpr ⟨Finset.mem_univ a, h⟩

private theorem cfilter_card_eq_filter_card {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (cfilter p).card = (Finset.univ.filter p).card := by
  rw [cfilter_def]; congr 1; exact Finset.filter_congr_decidable _ _ _

private theorem cfilter_card_mul_inv_le {α : Type} [Fintype α] [Nonempty α]
    {p : α → Prop} (d₂ : DecidablePred p) {a c : ℕ} (ha : 0 < a)
    (h : (@Finset.filter _ p d₂ Finset.univ).card * a ≤ c * Fintype.card α) :
    ((cfilter p).card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ ≤ (c : ℝ≥0∞) * (a : ℝ≥0∞)⁻¹ := by
  rw [cfilter_card_eq_filter_card]
  have heq : (Finset.univ.filter p) = (@Finset.filter _ p d₂ Finset.univ) := by
    ext x; simp
  rw [heq]
  exact filter_card_mul_inv_le ha h

private theorem cfilter_polyFinKey_card_mul_inv_le
    {X Z Word' Upper Coord : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]
    [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z]
    [Fintype Word'] [DecidableEq Word'] [Nonempty Word']
    [Fintype Upper] [DecidableEq Upper] [Nonempty Upper] [Fintype Coord]
    [DecidableEq Coord]
    (π : Equiv.Perm (X × Z)) (inKey : Coord → Word' → X) (s : Coord) (z' : Z) :
    ((cfilter fun d : PolyChainVal Word' Z Upper ↦ polyFinKey π inKey s d = z').card : ℝ≥0∞) *
      (Fintype.card (PolyChainVal Word' Z Upper) : ℝ≥0∞)⁻¹ ≤ (Fintype.card Z : ℝ≥0∞)⁻¹ := by
  have hc := card_polyFinKey_eq (Upper := Upper) π inKey s z'
  have hle := cfilter_card_mul_inv_le _ (a := Fintype.card Z) (c := 1) Fintype.card_pos
    (by rw [one_mul]; exact hc.le)
  simpa only [Nat.cast_one, one_mul] using hle

private theorem cfilter_polyMidKey_card_mul_inv_le
    {X Z Word' Upper Coord : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]
    [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z]
    [Fintype Word'] [DecidableEq Word'] [Nonempty Word']
    [Fintype Upper] [DecidableEq Upper] [Nonempty Upper] [Fintype Coord]
    [DecidableEq Coord]
    {G : ℕ} (π : Equiv.Perm (X × Z)) (hπ : PermGood π G) (inKey : Coord → Word' → X)
    (s : Coord) (x' : X) :
    ((cfilter fun d : PolyChainVal Word' Z Upper ↦ polyMidKey π inKey s d = x').card : ℝ≥0∞) *
      (Fintype.card (PolyChainVal Word' Z Upper) : ℝ≥0∞)⁻¹ ≤
      (G : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ := by
  have hc := card_polyMidKey_eq_le (Upper := Upper) hπ inKey s x'
  exact cfilter_card_mul_inv_le _ (a := Fintype.card Z) (c := G) Fintype.card_pos hc

private theorem cfilter_fst_card_mul_inv {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [Nonempty B] (a : A) :
    ((cfilter fun d : A × B ↦ d.1 = a).card : ℝ≥0∞) *
      (Fintype.card (A × B) : ℝ≥0∞)⁻¹ = (Fintype.card A : ℝ≥0∞)⁻¹ := by
  have hcard : (cfilter fun d : A × B ↦ d.1 = a).card * Fintype.card A =
      Fintype.card (A × B) := by
    have heq : (cfilter fun d : A × B ↦ d.1 = a) =
        ({a} : Finset A) ×ˢ (Finset.univ : Finset B) := by
      rw [cfilter_def]; ext ⟨a', b⟩; simp [eq_comm]
    rw [heq, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ,
      Fintype.card_prod, mul_comm]
  have h1 : ((cfilter fun d : A × B ↦ d.1 = a).card : ℝ≥0∞) * (Fintype.card A : ℝ≥0∞) =
      (Fintype.card (A × B) : ℝ≥0∞) := by
    simpa only [Nat.cast_mul] using congrArg (Nat.cast (R := ℝ≥0∞)) hcard
  have hab0 : (Fintype.card (A × B) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have : Nonempty A := ⟨a⟩; exact Fintype.card_ne_zero)
  have hflt0 : ((cfilter fun d : A × B ↦ d.1 = a).card : ℝ≥0∞) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1; exact hab0 h1.symm
  rw [← h1, ENNReal.mul_inv (Or.inl hflt0) (Or.inl (ENNReal.natCast_ne_top _)),
    ← mul_assoc, ENNReal.mul_inv_cancel hflt0 (ENNReal.natCast_ne_top _), one_mul]

private theorem cfilter_chainVal_fst_card_mul_inv (w : Word) :
    ((cfilter fun d : ChainVal ↦ d.1 = w).card : ℝ≥0∞) *
      (Fintype.card ChainVal : ℝ≥0∞)⁻¹ = (2 ^ 160 : ℝ≥0∞)⁻¹ := by
  have h := cfilter_fst_card_mul_inv (A := Word) (B := QuantumBridge.Z × QuantumBridge.Z × Upper928) w
  rw [card_word] at h
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

private noncomputable irreducible_def cimage {α β : Type} [Fintype α] [DecidableEq β]
    (f : α → β) : Finset β :=
  Finset.univ.image f

private theorem mem_cimage_of {α β : Type} [Fintype α] [DecidableEq β] (f : α → β) (a : α) :
    f a ∈ cimage f := by
  rw [cimage_def]; exact Finset.mem_image_of_mem f (Finset.mem_univ a)

private theorem card_cimage_le {α β : Type} [Fintype α] [DecidableEq β] (f : α → β) :
    (cimage f).card ≤ Fintype.card α := by
  rw [cimage_def]; exact Finset.card_image_le.trans (by rw [Finset.card_univ])

private theorem evalDist₂_le_evalDistMap {sp : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime sp)
    {A B : QReg} {α γ : Type} [MeasurableSpace α] [MeasurableSpace γ]
    (x : QComp sp A B α) (ρ : SubState A) (f : α → γ)
    {E₁ : Set α} {E₂ : Set γ} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (h : ∀ a ∈ E₁, f a ∈ E₂) :
    R.evalDist₂ .instruments x ρ E₁ ≤ R.evalDistMap .instruments x ρ (fun p ↦ f p.2.2) E₂ := by
  rw [QuantumRuntime.evalDist₂_eq_evalDistMap]
  let x' : QuantumComp LocalSig.instruments sp (QuantumComp₂.Leaf B α) A := x
  change R.evalDistMap .instruments x' ρ (QuantumComp₂.leafEquiv B α).symm E₁ ≤
    R.evalDistMap .instruments x' ρ (fun p ↦ f p.2.2) E₂
  rw [QuantumRuntime.evalDistMap_apply _ _ _ _ _ hE₁, QuantumRuntime.evalDistMap_apply _ _ _ _ _ hE₂]
  refine tsum_le_tsum fun p ↦ mul_le_mul_right ?_ _
  have heq : (QuantumComp₂.leafEquiv B α).symm p = p.2.2 := by
    rcases p with ⟨u, ⟨hEq, a⟩⟩; subst hEq; rfl
  rw [heq]
  by_cases hp : p.2.2 ∈ E₁
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (h _ hp), Pi.one_apply, Pi.one_apply]
  · rw [Set.indicator_of_notMem hp]; exact zero_le

private theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (E : Set α) : (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem evalDistMap_mix1R_apply_eq_avg_consistent
    {X Z S M' : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Nonempty X]
    [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z]
    [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] {m : ℕ}
    (L : Hw X Z) (m₀ : Finset S × M')
    {Y : QReg → Type} {A : QReg} (x : QuantumComp LocalSig.instruments (mixSpec X Z S M' m) Y A)
    (hx : OnlyPorts (AllowedPort L) x) (ρ : SubState A) {γ : Type*} [MeasurableSpace γ]
    (f : (Σ u, Y u) → γ) (E : Set γ) :
    (mix1R X Z m L m₀).evalDistMap .instruments x ρ f E =
      avg (fun t : ConsistentT X Z L ↦ (fnMixR t.val m₀).evalDistMap .instruments x ρ f E) := by
  rw [evalDistMap_mix1R_eq_avg_consistent L m₀ x hx ρ f, measure_finset_sum_apply]
  unfold avg
  simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum]

private theorem sum_image_avg_mul_le {α β : Type} [Fintype α] [Nonempty α] [DecidableEq β]
    (f : α → β) (g : β → ℝ≥0∞) (C : ℝ≥0∞) (hC : ∀ b, (∃ a, f a = b) → g b ≤ C) :
    (∑ b ∈ Finset.univ.image f, avg (fun a ↦ flag (f a = b)) * g b) ≤ C := by
  calc (∑ b ∈ Finset.univ.image f, avg (fun a ↦ flag (f a = b)) * g b)
      ≤ ∑ b ∈ Finset.univ.image f, avg (fun a ↦ flag (f a = b)) * C := by
        refine Finset.sum_le_sum fun b hb ↦ mul_le_mul_right (hC b ?_) _
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hb
        exact ⟨a, ha⟩
    _ = (∑ b ∈ Finset.univ.image f, avg (fun a ↦ flag (f a = b))) * C := (Finset.sum_mul _ _ _).symm
    _ = 1 * C := by
        congr 1
        rw [← avg_finset_sum]
        have hpt (a : α) : (∑ b ∈ Finset.univ.image f, flag (f a = b)) = 1 := by
          rw [Finset.sum_eq_single (f a)
            (fun b _ hne ↦ flag_false (Ne.symm hne))
            (fun h ↦ absurd (Finset.mem_image_of_mem f (Finset.mem_univ a)) h)]
          exact flag_true rfl
        rw [avg_congr hpt, avg_const]
    _ = C := one_mul C

/-- **Core fixed-`(P, π, surr, R0, v3, W)` bound on `mix1R` → `mixR` for Run 1.** -/
theorem fixed_W_unopened_bound (b : Fin (H + 1)) {n m q s : ℕ} (a : Adversary (Rpm m) n)
    (ha : Bounded a q s)
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)} (hπ : PermGood π 18) {P : Fin n → Word} (hP : GoodP P)
    (surr : Fin n → Fin H → Word) (R0 : Fin n → Idx → Msg → Word) (v3 : Fin n → Idx → Fin V → Word)
    {W : Hw QuantumBridge.X QuantumBridge.Z} (hW : ∃ t₀, pubHw b π P v3 surr t₀ = W) :
    letI : MeasurableSpace (Output n) := ⊤
    avg (fun v : ChainCoord n → ChainVal ↦
        flag (NoChainColl π P v ∧ DisjointHw W (chainHw π P v3 v)) *
        avg (fun t : ConsistentT QuantumBridge.X QuantumBridge.Z (unionHw W (chainHw π P v3 v)) ↦
          lawOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t.val π))))
            (detachedHonest b n (P, startsOf v, surr, R0) (spongeViewInv (spongePerm t.val π))) a
            {o | UnopenedChainHit b (spongePerm t.val π) (P, startsOf v, surr, R0) o})) ≤
      (((240 : ℝ≥0∞) * (2 ^ 160 : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ) +
        (4 * ((6 * q : ℕ) * (((m * (6 * q) : ℕ) : ℝ≥0∞) *
          ((2 ^ 160 : ℝ≥0∞)⁻¹ + (18 * (n * 2 ^ H * V * 3) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹)))) ^ (2⁻¹ : ℝ) +
        (((3 * s * ATTEMPTS : ℕ) : ℝ≥0∞) *
          ((18 * (n * 2 ^ H * V * 3) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹)) ^ (2⁻¹ : ℝ)) ^ 2 := by
  let _ : MeasurableSpace (Output n) := ⊤
  obtain ⟨t₀, ht₀⟩ := hW
  -- Fixed public nodes, roots, Merkle paths, and public keys determined solely by `W`:
  let pubNodeW (u : Fin n) (z j : ℕ) : Word :=
    pubNode b (spongePerm t₀ π) (P u) (v3 u) (surr u) z j
  let rootW (u : Fin n) : Word := pubNodeW u H 0
  let pathW (u : Fin n) (e : Idx) : Fin H → Word :=
    fun z ↦ pubNodeW u z.val ((e.val / 2 ^ z.val).xor 1)
  let pkW : Fin n → PK := fun u ↦ (P u).toList ++ (rootW u).toList
  have hnode_eq : ∀ {t : Triple X Z}, Consistent W t →
      ∀ (u : Fin n) (z j : ℕ), IsActiveNode b z j ∨ IsSurrogateNode b z j →
        pubNode b (spongePerm t π) (P u) (v3 u) (surr u) z j = pubNodeW u z j := by
    intro t ht u z j hnode
    have hval := HwRun.val_eq_of_consistent (pubTreeRun b π P v3 surr) (t₁ := t₀) (t₂ := t)
      (by change Consistent (pubHw b π P v3 surr t₀) t; rwa [ht₀])
    have h1 := pubTreeRun_val b π P v3 surr t (hwEmpty X Z) u z j hnode
    have h2 := pubTreeRun_val b π P v3 surr t₀ (hwEmpty X Z) u z j hnode
    rw [← h1, hval, h2]
  -- Fixed components of the compiled `mixSpec` program:
  let m₀ : Finset (ChainCoord n) × Unit := (∅, ())
  let pre : QComp (mixSpec X Z (ChainCoord n) Unit m) U U Unit :=
    mixProgList (entriesOfHw W)
  let phase1 (u : Fin n) (r : Req) :
      QComp (mixSpec X Z (ChainCoord n) Unit m) U U (Option (Bytes × List ℕ)) :=
    if 2 ^ b.val ≤ r.1.val then QuantumComp₂.pure none
    else mixRandomizerAux π (P u) (rootW u) r.1.val r.2 (toNat (R0 u r.1 r.2).toList) ATTEMPTS 0
  let T₀ (u : Fin n) (r : Req) : Option (Bytes × List ℕ) → Finset (ChainCoord n)
    | none => ∅
    | some (_, x) => Finset.univ.filter fun s : ChainCoord n ↦
        s.1 = u ∧ s.2.1 = r.1 ∧ x.getD s.2.2.1.val 0 ≤ s.2.2.2.val
  let chainEntries (v : ChainCoord n → ChainVal) (s : ChainCoord n) : List (HwEntry X Z) :=
    [.k (chainInKey P s (v s).1) (v s).2.1,
     .k' (chainMidKey π P s (v s)) (v s).2.2.1,
     .h (chainFinKey π P s (v s)) (chainHVal π P v3 v s)]
  let entries (v : ChainCoord n → ChainVal) (u : Fin n) (r : Req)
      (y : Option (Bytes × List ℕ)) : List (HwEntry X Z) :=
    (T₀ u r y).toList.flatMap (chainEntries v)
  let ans (v : ChainCoord n → ChainVal) (u : Fin n) (r : Req) :
      Option (Bytes × List ℕ) → QuantumGame.Resp
    | none => none
    | some (Rb, x) => some (be 4 r.1.val ++ Rb ++
        endsBytes (fun i ↦ if h : x.getD i.val 0 < 3 then
          (v (u, r.1, i, ⟨x.getD i.val 0, h⟩)).1 else v3 u r.1 i) ++
        pathBytes (pathW u r.1))
  let signBlock (v : ChainCoord n → ChainVal) (u : Fin n) (r : Req) :
      QComp (mixSpec X Z (ChainCoord n) Unit m) U U QuantumGame.Resp :=
    twoPhaseBlock (phase1 u r) (T₀ u r) (fun w ↦ entries w u r) (fun w ↦ ans w u r) v
  let fullProg (v : ChainCoord n → ChainVal) :
      QComp (mixSpec X Z (ChainCoord n) Unit m) U U (Output n × Finset (ChainCoord n)) :=
    pre.bind fun _ ↦ (compileMix π (signBlock v) (logged (a pkW))).bind readRecPost
  -- Hardwired table `L_ext v` and covering sets `Hh v`, `Hk v`, `Hk' v`:
  let L_ext (v : ChainCoord n → ChainVal) : Hw X Z := unionHw W (chainHw π P v3 v)
  let Hh (v : ChainCoord n → ChainVal) : Set Z :=
    {z | W.1 z ≠ none ∨ ∃ s, chainFinKey π P s (v s) = z}
  let Hk (v : ChainCoord n → ChainVal) : Set X :=
    {x | W.2.1 x ≠ none ∨ ∃ s, chainInKey P s (v s).1 = x}
  let Hk' (v : ChainCoord n → ChainVal) : Set X :=
    {x | W.2.2 x ≠ none ∨ ∃ s, chainMidKey π P s (v s) = x}
  -- `v`-dependent target event on `((o, opened), v)`:
  let WinV (v : ChainCoord n → ChainVal) (p : Output n × Finset (ChainCoord n)) : Prop :=
    NoChainColl π P v ∧ DisjointHw W (chainHw π P v3 v) ∧
      ∃ (i : Fin V) (d : Fin 3),
        (p.1.1.1, sigIdx p.1.1.2.2, i, d) ∉ p.2 ∧
        sigVals p.1.1.2.2 i = (v (p.1.1.1, sigIdx p.1.1.2.2, i, d)).1
  let _ : MeasurableSpace ((Output n × Finset (ChainCoord n)) × (ChainCoord n → ChainVal)) := ⊤
  let E_win : Set ((Output n × Finset (ChainCoord n)) × (ChainCoord n → ChainVal)) :=
    {q | WinV q.2 q.1}
  -- Step 1: `entries` and `ans` depend on `v` only on `T₀ u r y`:
  have hent_agree : ∀ u r y v v', Agree (T₀ u r y) v v' → entries v u r y = entries v' u r y := by
    intro u r y v v' hagree
    dsimp only [entries]
    refine List.flatMap_congr fun s hs ↦ ?_
    have hsT : s ∈ T₀ u r y := Finset.mem_toList.mp hs
    have hvs : v s = v' s := hagree s hsT
    have hnext : nextChainWord v3 v s = nextChainWord v3 v' s := by
      unfold nextChainWord
      split_ifs with hlt
      · have hs' : (s.1, s.2.1, s.2.2.1, ⟨s.2.2.2.val + 1, hlt⟩) ∈ T₀ u r y := by
          cases y with
          | none => simp [T₀] at hsT
          | some p =>
              simp only [T₀, Finset.mem_filter, Finset.mem_univ, true_and] at hsT ⊢
              exact ⟨hsT.1, hsT.2.1, by omega⟩
        rw [hagree _ hs']
      · rfl
    dsimp only [chainEntries]
    simp only [chainMidKey, polyMidKey, chainFinKey, polyFinKey, chainHVal, hvs, hnext]
  have hans_agree : ∀ u r y v v', Agree (T₀ u r y) v v' → ans v u r y = ans v' u r y := by
    intro u r y v v' hagree
    cases y with
    | none => rfl
    | some p =>
        rcases p with ⟨Rb, x⟩
        dsimp only [ans]
        congr 4; funext i
        split_ifs with hlt
        · have hsT : (u, r.1, i, ⟨x.getD i.val 0, hlt⟩) ∈ T₀ u r (some (Rb, x)) := by
            simp [T₀]
          rw [hagree _ hsT]
        · rfl
  -- Step 2: `Covers (L_ext v) (Hh v) (Hk v) (Hk' v)` and `OnlyPorts (AllowedPort (L_ext v)) (fullProg v)`:
  have hcov (v : ChainCoord n → ChainVal) : Covers (L_ext v) (Hh v) (Hk v) (Hk' v) := by
    refine ⟨fun z hz ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [L_ext, unionHw] at hz
      cases h1 : W.1 z with
      | some w => exact Or.inl (by simp [h1])
      | none =>
          rw [h1] at hz
          have h2 : (chainHw π P v3 v).1 z ≠ none := by simpa using hz
          dsimp only [chainHw, polyChainHw] at h2
          split_ifs at h2 with hex
          · exact Or.inr hex
          · exact absurd rfl h2
    · simp only [L_ext, unionHw] at hx
      cases h1 : W.2.1 x with
      | some w => exact Or.inl (by simp [h1])
      | none =>
          rw [h1] at hx
          have h2 : (chainHw π P v3 v).2.1 x ≠ none := by simpa using hx
          dsimp only [chainHw, polyChainHw] at h2
          split_ifs at h2 with hex
          · exact Or.inr hex
          · exact absurd rfl h2
    · simp only [L_ext, unionHw] at hx
      cases h1 : W.2.2 x with
      | some w => exact Or.inl (by simp [h1])
      | none =>
          rw [h1] at hx
          have h2 : (chainHw π P v3 v).2.2 x ≠ none := by simpa using hx
          dsimp only [chainHw, polyChainHw] at h2
          split_ifs at h2 with hex
          · exact Or.inr hex
          · exact absurd rfl h2
  have hsubW (v : ChainCoord n → ChainVal) : SubHw W (L_ext v) :=
    ⟨fun z x h ↦ by simp [L_ext, unionHw, h],
     fun x z h ↦ by simp [L_ext, unionHw, h],
     fun x z h ↦ by simp [L_ext, unionHw, h]⟩
  have hent_inDom (v : ChainCoord n → ChainVal) (s : ChainCoord n) (e : HwEntry X Z)
      (he : e ∈ chainEntries v s) : e.InDom (L_ext v) := by
    have hch : e.InDom (chainHw π P v3 v) := by
      simp only [chainEntries, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · dsimp only [HwEntry.InDom, chainHw, polyChainHw]
        rw [dite_eq_left ⟨s, rfl⟩]; simp
      · dsimp only [HwEntry.InDom, chainHw, polyChainHw]
        rw [dite_eq_left ⟨s, rfl⟩]; simp
      · dsimp only [HwEntry.InDom, chainHw, polyChainHw]
        rw [dite_eq_left ⟨s, rfl⟩]; simp
    cases e with
    | h z _ =>
        simp only [HwEntry.InDom, L_ext, unionHw] at hch ⊢
        cases W.1 z <;> simp [hch]
    | k x _ =>
        simp only [HwEntry.InDom, L_ext, unionHw] at hch ⊢
        cases W.2.1 x <;> simp [hch]
    | k' x _ =>
        simp only [HwEntry.InDom, L_ext, unionHw] at hch ⊢
        cases W.2.2 x <;> simp [hch]
  have hallow (v : ChainCoord n → ChainVal) :
      OnlyPorts (AllowedPort (L_ext v)) (fullProg v) := by
    refine onlyPorts_bind (onlyPorts_mixProgList (L_ext v) (entriesOfHw W)
      (fun e he ↦ mem_entriesOfHw_inDom (hsubW v) e he)) fun _ ⟨hEq, _⟩ ↦ by
      subst hEq
      refine onlyPorts_bind (onlyPorts_compileMixAux π (signBlock v)
        (fun d E _ ℓ ↦ onlyPorts_allowed_layerBlock (L_ext v) π d E ℓ)
        (fun u r ↦ onlyPorts_twoPhaseBlock (phase1 u r) (T₀ u r) (entries v u r) (ans v u r)
          (by
            dsimp only [phase1]; split_ifs
            · exact trivial
            · exact onlyPorts_allowed_mixRandomizerAux (L_ext v) π _ _ _ _ _ _ _)
          (fun _ ↦ trivial)
          (fun y ↦ onlyPorts_mixProgList (L_ext v) (entries v u r y) fun e he ↦ by
            obtain ⟨s, _, hes⟩ := List.mem_flatMap.mp he
            exact hent_inDom v s e hes)) _) fun _ ⟨hEq2, o⟩ ↦ by
        subst hEq2
        exact onlyPorts_allowed_readRecPost (L_ext v) o
  -- Step 3: Exact comparison of LHS to `uavg (mix1R.evalDistMap (fullProg v) ... E_win)`:
  have hlhs_le :
      avg (fun v : ChainCoord n → ChainVal ↦
          flag (NoChainColl π P v ∧ DisjointHw W (chainHw π P v3 v)) *
          avg (fun t : ConsistentT X Z (unionHw W (chainHw π P v3 v)) ↦
            lawOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t.val π))))
              (detachedHonest b n (P, startsOf v, surr, R0) (spongeViewInv (spongePerm t.val π))) a
              {o | UnopenedChainHit b (spongePerm t.val π) (P, startsOf v, surr, R0) o})) ≤
      uavg (fun v : ChainCoord n → ChainVal ↦
        (mix1R X Z m (L_ext v) m₀).evalDistMap .instruments (fullProg v) (SubState.basis ())
          (fun p ↦ (p.2.2, v)) E_win) := by
    unfold avg uavg
    gcongr with v _
    dsimp only
    by_cases hgood : NoChainColl π P v ∧ DisjointHw W (chainHw π P v3 v)
    · rw [flag_true hgood, one_mul]
      rw [evalDistMap_mix1R_apply_eq_avg_consistent (L_ext v) m₀ (fullProg v) (hallow v)
        (SubState.basis ()) (fun p ↦ (p.2.2, v)) E_win]
      refine avg_mono fun t ↦ ?_
      have hconsW : Consistent W t.val := by
        rw [consistent_iff_forall]
        have ht := (consistent_iff_forall (L_ext v) t.val).1 t.consistent
        exact ⟨fun z x h ↦ ht.1 z x (by simp [L_ext, unionHw, h]),
               fun x z h ↦ ht.2.1 x z (by simp [L_ext, unionHw, h]),
               fun x z h ↦ ht.2.2 x z (by simp [L_ext, unionHw, h])⟩
      have hconsC : Consistent (chainHw π P v3 v) t.val := by
        rw [consistent_iff_forall]
        have ht := (consistent_iff_forall (L_ext v) t.val).1 t.consistent
        have hd := hgood.2
        refine ⟨fun z x h ↦ ht.1 z x ?_, fun x z h ↦ ht.2.1 x z ?_, fun x z h ↦ ht.2.2 x z ?_⟩
        · have hW0 : W.1 z = none := by by_contra hne; exact hd.1 z ⟨hne, by simp [h]⟩
          simp [L_ext, unionHw, hW0, h]
        · have hW0 : W.2.1 x = none := by by_contra hne; exact hd.2.1 x ⟨hne, by simp [h]⟩
          simp [L_ext, unionHw, hW0, h]
        · have hW0 : W.2.2 x = none := by by_contra hne; exact hd.2.2 x ⟨hne, by simp [h]⟩
          simp [L_ext, unionHw, hW0, h]
      have hcv := chainVal_of_consistent_chainHw hP hgood.1 hconsC
      have hnode_eq_starts (u : Fin n) (z j : ℕ) (hnode : IsActiveNode b z j ∨ IsSurrogateNode b z j) :
          nodeVal b (spongePerm t.val π) (P u) (startsOf v u) (surr u) z j = pubNodeW u z j := by
        rw [← pubNode_eq_nodeVal b (fun e i ↦ (hcv u e i).2.symm) z j]
        exact hnode_eq hconsW u z j hnode
      have hroot_act : IsActiveNode b H 0 := by
        by_cases hbH : H ≤ b.val
        · exact Or.inl ⟨hbH, by positivity⟩
        · exact Or.inr ⟨by omega, le_rfl, rfl⟩
      have hroot_eq (u : Fin n) :
          rootVal b (spongePerm t.val π) (P u) (startsOf v u) (surr u) = rootW u :=
        hnode_eq_starts u H 0 (Or.inl hroot_act)
      have hpath_eq (u : Fin n) (e : Idx) (he : e.val < 2 ^ b.val) :
          honestPath b (spongePerm t.val π) (P u) (startsOf v u) (surr u) e = pathW u e := by
        funext z
        refine hnode_eq_starts u z.val ((e.val / 2 ^ z.val).xor 1) ?_
        by_cases hzb : z.val < b.val
        · left; left
          refine ⟨le_of_lt hzb, ?_⟩
          have hdiv : e.val / 2 ^ z.val < 2 ^ (b.val - z.val) := by
            rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (le_of_lt hzb)]
            exact he
          exact Nat.xor_lt_two_pow hdiv (Nat.one_lt_two_pow (by omega))
        · right
          have hbz : b.val ≤ z.val := by omega
          have hltz : e.val < 2 ^ z.val := lt_of_lt_of_le he (Nat.pow_le_pow_right (by decide) hbz)
          have hq0 : e.val / 2 ^ z.val = 0 := Nat.div_eq_of_lt hltz
          exact ⟨hbz, z.isLt, by rw [hq0]; rfl⟩
      have hpk_eq :
          (detachedHonest b n (P, startsOf v, surr, R0) (spongeViewInv (spongePerm t.val π))).pk = pkW := by
        funext u
        simp only [detachedHonest, pkW]
        rw [(runFixed_treeFromStarts_eq b (spongeViewInv (spongePerm t.val π)) (P u) (startsOf v u) (surr u)).1,
          spongeView_spongeViewInv, hroot_eq u]
      -- `Δ` reconstructing `T₀ u r y` from `(u, r, resp)`:
      let Δ (u : Fin n) (r : Req) : QuantumGame.Resp → Finset (ChainCoord n)
        | none => ∅
        | some sig_s => Finset.univ.filter fun s : ChainCoord n ↦
            s.1 = u ∧ s.2.1 = r.1 ∧
            (digitsOfWord (H160 (spongePerm t.val π) (digitsInput (sigRand sig_s).toList (P u).toList
              (rootW u).toList r.2.toList r.1.val))).getD s.2.2.1.val 0 ≤ s.2.2.2.val
      have hsign_det (u : Fin n) (r : Req) :
          DetOnLabel (m := m) t.val m₀ (signBlock v u r)
            ((detachedHonest b n (P, startsOf v, surr, R0) (spongeViewInv (spongePerm t.val π))).sign u r)
            (Δ u r ((detachedHonest b n (P, startsOf v, surr, R0) (spongeViewInv (spongePerm t.val π))).sign u r)) := by
        have hent_match (y : Option (Bytes × List ℕ)) (e : HwEntry X Z)
            (he : e ∈ entries v u r y) : e.Matches t.val := by
          obtain ⟨s, _, hes⟩ := List.mem_flatMap.mp he
          have hc := (consistent_iff_forall (chainHw π P v3 v) t.val).1 hconsC
          simp only [chainEntries, List.mem_cons, List.not_mem_nil, or_false] at hes
          rcases hes with rfl | rfl | rfl
          · exact hc.2.1 _ _ (chainHw_k_of_goodP π hP v3 v s)
          · exact hc.2.2 _ _ (chainHw_k'_of_noColl hgood.1 s)
          · exact hc.1 _ _ (chainHw_h_of_noColl hgood.1 s)
        by_cases hge : 2 ^ b.val ≤ r.1.val
        · have hds : (detachedHonest b n (P, startsOf v, surr, R0)
              (spongeViewInv (spongePerm t.val π))).sign u r = none := by
            simp only [detachedHonest, detachedSign, hge, ↓reduceIte, Spec.runFixed_pure]
          rw [hds]
          unfold signBlock twoPhaseBlock
          dsimp only [phase1]
          simp only [hge, ↓reduceIte]
          have hunion : Δ u r none = ∅ ∪ (T₀ u r none ∪ (∅ ∪ ∅)) := by
            simp [Δ, T₀]
          rw [hunion]
          refine detOnLabel_bind (detOnLabel_pure t.val m₀ none) ?_
          refine detOnLabel_bind (detOnLabel_mixRec t.val m₀ _) ?_
          refine detOnLabel_bind (detOnLabel_mixProgList t.val m₀ _ (hent_match none)) ?_
          exact detOnLabel_pure t.val m₀ _
        have hlt_b : r.1.val < 2 ^ b.val := Nat.lt_of_not_ge hge
        have hph := detOnLabel_mixRandomizerAux (m := m) t.val m₀ π (P u) (rootW u) r.1.val r.2
          (toNat (R0 u r.1 r.2).toList) ATTEMPTS 0
        have hblock : DetOnLabel (m := m) t.val m₀ (signBlock v u r)
            (ans v u r (Spec.runFixed (spongeViewInv (spongePerm t.val π))
              (Spec.randomizer (P u).toList (rootW u).toList r.1.val r.2.toList
                (toNat (R0 u r.1 r.2).toList) ATTEMPTS 0)))
            (T₀ u r (Spec.runFixed (spongeViewInv (spongePerm t.val π))
              (Spec.randomizer (P u).toList (rootW u).toList r.1.val r.2.toList
                (toNat (R0 u r.1 r.2).toList) ATTEMPTS 0))) := by
          unfold signBlock twoPhaseBlock
          dsimp only [phase1]
          simp only [hge, ↓reduceIte]
          have hunion : T₀ u r (Spec.runFixed (spongeViewInv (spongePerm t.val π))
              (Spec.randomizer (P u).toList (rootW u).toList r.1.val r.2.toList
                (toNat (R0 u r.1 r.2).toList) ATTEMPTS 0)) =
              ∅ ∪ (T₀ u r (Spec.runFixed (spongeViewInv (spongePerm t.val π))
                (Spec.randomizer (P u).toList (rootW u).toList r.1.val r.2.toList
                  (toNat (R0 u r.1 r.2).toList) ATTEMPTS 0)) ∪ (∅ ∪ ∅)) := by
            rw [Finset.empty_union, Finset.union_empty, Finset.union_empty]
          rw [hunion]
          refine detOnLabel_bind hph ?_
          refine detOnLabel_bind (detOnLabel_mixRec t.val m₀ _) ?_
          refine detOnLabel_bind (detOnLabel_mixProgList t.val m₀ _ (hent_match _)) ?_
          exact detOnLabel_pure t.val m₀ _
        have hsign_eq :
            (detachedHonest b n (P, startsOf v, surr, R0) (spongeViewInv (spongePerm t.val π))).sign u r =
            ans v u r (Spec.runFixed (spongeViewInv (spongePerm t.val π))
              (Spec.randomizer (P u).toList (rootW u).toList r.1.val r.2.toList
                (toNat (R0 u r.1 r.2).toList) ATTEMPTS 0)) ∧
            Δ u r ((detachedHonest b n (P, startsOf v, surr, R0) (spongeViewInv (spongePerm t.val π))).sign u r) =
            T₀ u r (Spec.runFixed (spongeViewInv (spongePerm t.val π))
              (Spec.randomizer (P u).toList (rootW u).toList r.1.val r.2.toList
                (toNat (R0 u r.1 r.2).toList) ATTEMPTS 0)) := by
          cases hrand : Spec.runFixed (spongeViewInv (spongePerm t.val π))
              (Spec.randomizer (P u).toList (rootW u).toList r.1.val r.2.toList
                (toNat (R0 u r.1 r.2).toList) ATTEMPTS 0) with
          | none =>
              have hds : (detachedHonest b n (P, startsOf v, surr, R0)
                  (spongeViewInv (spongePerm t.val π))).sign u r = none := by
                simp only [detachedHonest, detachedSign, hge, ↓reduceIte, Spec.runFixed_bind]
                rw [(runFixed_treeFromStarts_eq b _ (P u) (startsOf v u) (surr u)).1,
                  spongeView_spongeViewInv, hroot_eq u, hrand, Spec.runFixed_pure]
              rw [hds]; exact ⟨rfl, rfl⟩
          | some p =>
              rcases p with ⟨Rb, x⟩
              obtain ⟨hRlen, hx_eq, _⟩ := randomizer_eq_some (spongeViewInv (spongePerm t.val π))
                (P u) (rootW u) r.1 r.2 (toNat (R0 u r.1 r.2).toList) ATTEMPTS 0 hrand
              rw [spongeView_spongeViewInv] at hx_eq
              have hds : (detachedHonest b n (P, startsOf v, surr, R0)
                  (spongeViewInv (spongePerm t.val π))).sign u r =
                  ans v u r (some (Rb, x)) := by
                simp only [detachedHonest, detachedSign, hge, ↓reduceIte, Spec.runFixed_bind]
                rw [(runFixed_treeFromStarts_eq b _ (P u) (startsOf v u) (surr u)).1,
                  spongeView_spongeViewInv, hroot_eq u, hrand, Spec.runFixed_bind, Spec.runFixed_bind,
                  Spec.runFixed_pure]
                have hvals := runFixed_mapM_zipIdx_ofFn (spongeViewInv (spongePerm t.val π))
                  (fun i : Fin V ↦ (startsOf v u r.1 i).toList)
                  (fun start i ↦ chain (P u).toList r.1.val i start 0 (x.getD i 0))
                  (fun i : Fin V ↦ (chainVal (spongePerm t.val π) (P u) (startsOf v u) r.1 i (x.getD i.val 0)).toList)
                  (fun i ↦ by
                    have h1 := runFixed_chain_eq (spongeViewInv (spongePerm t.val π)) (P u) r.1.val i.val 0
                      (x.getD i.val 0) (startsOf v u r.1 i)
                    simpa only [chainVal, spongeView_spongeViewInv, Nat.sub_zero] using h1)
                have hpath_run := runFixed_pathFromStarts_eq b (spongeViewInv (spongePerm t.val π))
                  (P u) (startsOf v u) (surr u) r.1 hlt_b
                rw [spongeView_spongeViewInv, hpath_eq u r.1 hlt_b] at hpath_run
                rw [hvals, hpath_run]
                have hends_eq :
                    (List.ofFn fun i : Fin V ↦
                      (chainVal (spongePerm t.val π) (P u) (startsOf v u) r.1 i (x.getD i.val 0)).toList).flatten =
                    endsBytes (fun i ↦ if h : x.getD i.val 0 < 3 then
                      (v (u, r.1, i, ⟨x.getD i.val 0, h⟩)).1 else v3 u r.1 i) := by
                  unfold endsBytes wordsBytes
                  refine congrArg List.flatten (congrArg List.ofFn (funext fun i ↦ congrArg Vector.toList ?_))
                  dsimp only
                  split_ifs with hlt
                  · exact (hcv u r.1 i).1 ⟨x.getD i.val 0, hlt⟩
                  · have hlt4 : x.getD i.val 0 < 4 := by
                      rw [hx_eq]; exact digitsOfWord_getD_lt _ i.isLt
                    have h3 : x.getD i.val 0 = 3 := by omega
                    rw [h3, (hcv u r.1 i).2]
                dsimp only [ans, pathBytes, wordsBytes]
                rw [hends_eq]
              rw [hds]
              refine ⟨rfl, ?_⟩
              dsimp only [Δ, ans, T₀]
              rw [sigRand_constructed r.1 hRlen _ _, ← hx_eq]
        rw [hsign_eq.2, hsign_eq.1]
        exact hblock
      have hpre_det : DetOnLabel (m := m) t.val m₀ pre () ∅ :=
        detOnLabel_mixProgList t.val m₀ (entriesOfHw W) fun e he ↦ mem_entriesOfHw_matches W hconsW e he
      have hfn := evalDistMap_pre_compileMix_logged_readRec_fnMixR t.val m₀ π
        (detachedHonest b n (P, startsOf v, surr, R0) (spongeViewInv (spongePerm t.val π))).sign
        Δ (signBlock v) hsign_det pre hpre_det (a pkW) (SubState.basis ()) (fun p ↦ (p, v))
      have hfn_apply := congrArg (fun μ ↦ μ E_win) hfn
      refine le_trans ?_ (le_of_eq hfn_apply.symm)
      unfold lawOf
      rw [hpk_eq]
      refine evalDist₂_le_evalDistMap _ (logged (a pkW)) (SubState.basis ())
        (fun o ↦ ((o, m₀.1 ∪ labelOfLog Δ o.2), v))
        MeasurableSpace.measurableSet_top MeasurableSpace.measurableSet_top fun o hhit ↦ ?_
      rcases hhit with ⟨_, i, d, hval, hstrict⟩
      refine ⟨hgood.1, hgood.2, i, d, ?_, ?_⟩
      · intro hin
        simp only [m₀, Finset.empty_union] at hin
        have hmem_log : ∃ entry ∈ o.2,
            (o.1.1, sigIdx o.1.2.2, i, d) ∈ Δ entry.1.1 entry.1.2 entry.2 := by
          have go : ∀ (l : Log n) (acc : Finset (ChainCoord n)) (s : ChainCoord n),
              s ∈ l.foldl (fun a e ↦ a ∪ Δ e.1.1 e.1.2 e.2) acc →
              s ∈ acc ∨ ∃ entry ∈ l, s ∈ Δ entry.1.1 entry.1.2 entry.2 := fun l ↦ by
            induction l with
            | nil => intro acc s hs; exact Or.inl hs
            | cons hd tl ih =>
                intro acc s hs
                rcases ih (acc ∪ Δ hd.1.1 hd.1.2 hd.2) s hs with hacc | ⟨e', he', hs'⟩
                · rcases Finset.mem_union.mp hacc with ha | hhd
                  · exact Or.inl ha
                  · exact Or.inr ⟨hd, List.mem_cons_self, hhd⟩
                · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hs'⟩
          rcases go o.2 ∅ _ hin with hemp | hex
          · exact absurd hemp (Finset.notMem_empty _)
          · exact hex
        obtain ⟨entry, hent_mem, hsd⟩ := hmem_log
        cases hr : entry.2 with
        | none =>
            rw [hr] at hsd
            exact (Finset.notMem_empty _ hsd).elim
        | some sig_s =>
            rw [hr] at hsd
            simp only [Δ, Finset.mem_filter, Finset.mem_univ, true_and] at hsd
            have hlt := hstrict entry hent_mem hsd.1.symm hsd.2.1.symm sig_s hr
            dsimp only at hlt
            rw [hroot_eq o.1.1, hsd.1, hsd.2.1] at hlt
            omega
      · rw [hval, (hcv o.1.1 (sigIdx o.1.2.2) i).1 d]
    · rw [flag_false hgood, zero_mul]; exact zero_le
  -- Step 4: `Lazy` and `ViewByOn` for `fullProg` on `mixR`:
  have hlazy_view :
      (∀ q : Σ u, QuantumComp₂.Leaf U (Output n × Finset (ChainCoord n)) u,
        Lazy (labMix m₀ q.1) fun v ↦
          ((mixR X Z m m₀).run .instruments (fullProg v)).branch q
            ((SubState.basis ()).matrix ⊗ₖ (mixR X Z m m₀).init.matrix)) ∧
      (∀ j, ViewByOn (mixR X Z m m₀) .instruments isNonProgPort labHw fullProg
        (fun _ ↦ (SubState.basis ()).matrix ⊗ₖ (mixR X Z m m₀).init.matrix) j) := by
    have hinit_lazy : Lazy (labMix m₀ U)
        (fun _ : ChainCoord n → ChainVal ↦ (SubState.basis ()).matrix ⊗ₖ (mixR X Z m m₀).init.matrix) :=
      fun _ _ _ _ _ ↦ rfl
    refine lazy_and_viewOn_bind m₀ pre
      (onlyPorts_mono (fun i hi ↦ by
        rcases i with ((_ | _) | _) | _ <;> first | exact trivial | exact absurd trivial hi)
        (onlyPorts_progOnly_mixProgList (entriesOfHw W))) _
      (fun _ l σ₁ hσ₁ ↦ ?_) hinit_lazy
    rcases l with ⟨hEq, _⟩; subst hEq; dsimp only
    exact lazy_and_viewOn_compileMixAux_bind m₀ π phase1
      (fun u r ↦ by
        dsimp only [phase1]; split_ifs
        · exact trivial
        · exact onlyPorts_readUpdMono_mixRandomizerAux π _ _ _ _ _ _ _)
      T₀ entries hent_agree ans hans_agree (logged (a pkW))
      (leafCont readRecPost)
      (fun _ l ↦ by rcases l with ⟨hEq, o⟩; subst hEq; exact onlyPorts_readUpdMono_readRecPost o)
      hσ₁
  -- Step 5: `ChainHwInv W (chainEntries v)` at all layer/read queries, and `opened = labHw r` at leaves:
  have hinv_and_opened (v : ChainCoord n → ChainVal) :
      (∀ (o : Output n) (opened : Finset (ChainCoord n)) (r : (mixR X Z m m₀).D),
        (((mixR X Z m m₀).run .instruments (fullProg v)).branch ⟨U, ⟨rfl, (o, opened)⟩⟩
          ((SubState.basis ()).matrix ⊗ₖ (mixR X Z m m₀).init.matrix)) ((), r) ((), r) ≠ 0 →
        opened = labHw r) ∧
      (mixR X Z m m₀).ForallQueries .instruments (QueryInvPred m₀ (ChainHwInv W (chainEntries v)))
        (fullProg v) ((SubState.basis ()).matrix ⊗ₖ (mixR X Z m m₀).init.matrix) := by
    have hinit : RegSupp (m := m) m₀ (fun d ↦ labHw d = ∅)
        ((SubState.basis ()).matrix ⊗ₖ (mixR X Z m m₀).init.matrix) :=
      regSupp_init (X := X) (Z := Z) (m := m) m₀ (A := U) (SubState.basis (A := U.carrier) ())
        (P := fun d ↦ labHw d = ∅) (fun _ ↦ rfl)
    have hafter_pre := regSupp_and_fq_bind_progList m₀ (inv := ChainHwInv W (chainEntries v))
      (P := fun d ↦ labHw d = ∅) (R := fun _ ↦ True)
      (fun d d' _ hlab hp ↦ hlab.trans hp)
      (leafCont fun _ : Unit ↦ (compileMix π (signBlock v) (logged (a pkW))).bind readRecPost)
      (entriesOfHw W)
      (fun τ hτ ↦ by
        have hτ_inv : RegSupp (m := m) m₀ (ChainHwInv W (chainEntries v)) τ :=
          hτ.mono fun d ⟨hlab, hentW⟩ ↦
            ⟨⟨fun z hz ↦ by
                cases hWz : W.1 z with
                | none => exact absurd hWz hz
                | some val => exact hentW _ (mem_entriesOfHw_h hWz),
              fun x hx ↦ by
                cases hWx : W.2.1 x with
                | none => exact absurd hWx hx
                | some val => exact hentW _ (mem_entriesOfHw_k hWx),
              fun x hx ↦ by
                cases hWx : W.2.2 x with
                | none => exact absurd hWx hx
                | some val => exact hentW _ (mem_entriesOfHw_k' hWx)⟩,
             fun s hs ↦ by rw [hlab] at hs; exact absurd hs (Finset.notMem_empty s)⟩
        exact ⟨fun _ _ _ _ _ _ ↦ ⟨trivial, trivial⟩,
          fq_compileMixAux_twoPhase_bind m₀ π W (chainEntries v)
            phase1 (fun u r ↦ by
              dsimp only [phase1]; split_ifs
              · exact trivial
              · exact onlyPorts_preservesHwLab_mixRandomizerAux π _ _ _ _ _ _ _)
            T₀ (entries v)
            (fun u r y s hs e he ↦ List.mem_flatMap.mpr ⟨s, Finset.mem_toList.mpr hs, he⟩)
            (ans v) (logged (a pkW))
            (leafCont readRecPost)
            (fun _ l σ' ↦ by rcases l with ⟨hEq, o⟩; subst hEq; exact (readRecPost_leaf_opened m₀ o σ').2)
            hτ_inv⟩) hinit
    refine ⟨fun o opened r hne ↦ ?_, hafter_pre.2⟩
    have hassoc : fullProg v =
        (pre.bind fun _ ↦ compileMix π (signBlock v) (logged (a pkW))).bind readRecPost := by
      dsimp only [fullProg]
      exact (FreeM₂.bind_assoc pre _ _).symm
    rw [hassoc] at hne
    exact opened_eq_labHw_of_bind_readRecPost m₀ _ _ o opened r hne
  -- Step 6: Charge bounds (`mixClock ≤ 6 * q`, `isLayerPort ≤ 6 * q`, `isReadPort ≤ 3 * s * ATTEMPTS`):
  have hclock (v : ChainCoord n → ChainVal) :
      IFreeM.IsChargeBound (fullProg v) (portCharge (mixClock X Z (ChainCoord n) Unit m)) (6 * q) := by
    have hsb (u : Fin n) (r : Req) :
        IFreeM.IsChargeBound (signBlock v u r) (portCharge (mixClock X Z (ChainCoord n) Unit m)) 0 := by
      unfold signBlock twoPhaseBlock
      have h1 : IFreeM.IsChargeBound (phase1 u r)
          (portCharge (mixClock X Z (ChainCoord n) Unit m)) 0 := by
        dsimp only [phase1]; split_ifs
        · exact IFreeM.isChargeBound_pure _ 0
        · have h := isChargeBound_mixRandomizerAux (mixClock X Z (ChainCoord n) Unit m) (c₀ := 0)
            (fun _ ↦ by simp only [mixClock, mixCls]; exact le_rfl) π (P u) (rootW u) r.1.val r.2
            (toNat (R0 u r.1 r.2).toList) ATTEMPTS 0
          simpa only [mul_zero, zero_mul] using h
      have hrec (y : Option (Bytes × List ℕ)) :
          IFreeM.IsChargeBound (mixRec (X := X) (Z := Z) (M' := Unit) (m := m) (T₀ u r y))
            (portCharge (mixClock X Z (ChainCoord n) Unit m)) 0 := by
        refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2
          ⟨by simp only [portCharge, mixClock, mixCls]; exact le_rfl, fun _ ↦ ?_⟩
        exact (isChargeBound_portCharge_primBind_iff _ _ _ 0).2 fun _ ↦ IFreeM.isChargeBound_pure _ 0
      have hent (y : Option (Bytes × List ℕ)) :=
        isChargeBound_mixProgList (S := ChainCoord n) (M' := Unit) (m := m)
          (mixClock X Z (ChainCoord n) Unit m) (fun _ ↦ by simp only [mixClock, mixCls]; rfl) (entries v u r y)
      exact (FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0) h1 fun y ↦
        (FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0) (hrec y) fun _ ↦
          (FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0) (hent y) fun _ ↦
            IFreeM.isChargeBound_pure _ 0).mono (n₂ := 0) (by omega)).mono
          (n₂ := 0) (by omega)).mono (n₂ := 0) (by omega)
    have hpre_c := isChargeBound_mixProgList (S := ChainCoord n) (M' := Unit) (m := m)
      (mixClock X Z (ChainCoord n) Unit m) (fun _ ↦ by simp only [mixClock, mixCls]; rfl) (entriesOfHw W)
    have hcomp_c := isChargeBound_compileMix_clock π (signBlock v) hsb
      (isChargeBound_logged_direct (ha pkW).1) (isChargeBound_logged_sign (ha pkW).2)
    have hpost_c (o : Output n) := isChargeBound_readRecPost (mixClock X Z (ChainCoord n) Unit m)
      (by simp only [mixClock, mixCls]; rfl) o
    exact (FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 6 * q) hpre_c fun _ ↦
      (FreeM₂.isChargeBound_bind (n₁ := 6 * q) (n₂ := 0) hcomp_c hpost_c).mono (n₂ := 6 * q) (by omega)).mono
      (n₂ := 6 * q) (by omega)
  have hlayer_c (v : ChainCoord n → ChainVal) :
      IFreeM.IsChargeBound (fullProg v) (portCharge fun i ↦ if isLayerPort i then 1 else 0) (6 * q) := by
    have hle : ∀ (A : QReg) (cmd : (Cmds (mixSpec X Z (ChainCoord n) Unit m)).A A),
        portCharge (fun i ↦ if isLayerPort i then 1 else 0) A cmd ≤
        portCharge (mixClock X Z (ChainCoord n) Unit m) A cmd := by
      intro A cmd
      rcases cmd with _ | ⟨i, _, _⟩
      · exact le_rfl
      · rcases i with (((_ | _) | _) | _) | _ <;> simp [portCharge, isLayerPort, mixClock, mixCls]
    exact isChargeBound_mono_charge hle (fullProg v) (hclock v)
  have hread_c (v : ChainCoord n → ChainVal) :
      IFreeM.IsChargeBound (fullProg v) (portCharge fun i ↦ if isReadPort i then 1 else 0)
        (3 * s * ATTEMPTS) := by
    let κr : (mixSpec X Z (ChainCoord n) Unit m).Port → ℕ := fun i ↦ if isReadPort i then 1 else 0
    have hsb (u : Fin n) (r : Req) :
        IFreeM.IsChargeBound (signBlock v u r) (portCharge κr) (3 * ATTEMPTS) := by
      unfold signBlock twoPhaseBlock
      have h1 : IFreeM.IsChargeBound (phase1 u r) (portCharge κr) (3 * ATTEMPTS) := by
        dsimp only [phase1]; split_ifs
        · exact (IFreeM.isChargeBound_pure _ 0).mono (Nat.zero_le _)
        · have h := isChargeBound_mixRandomizerAux κr (c₀ := 1)
            (fun _ ↦ by simp only [κr, isReadPort, ↓reduceIte]; exact le_rfl) π (P u) (rootW u) r.1.val r.2
            (toNat (R0 u r.1 r.2).toList) ATTEMPTS 0
          rwa [mul_one] at h
      have hrec (y : Option (Bytes × List ℕ)) :
          IFreeM.IsChargeBound (mixRec (X := X) (Z := Z) (M' := Unit) (m := m) (T₀ u r y))
            (portCharge κr) 0 := by
        refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨by simp [portCharge, κr, isReadPort], fun _ ↦ ?_⟩
        exact (isChargeBound_portCharge_primBind_iff _ _ _ 0).2 fun _ ↦ IFreeM.isChargeBound_pure _ 0
      have hent (y : Option (Bytes × List ℕ)) :=
        isChargeBound_mixProgList (S := ChainCoord n) (M' := Unit) (m := m) κr
          (fun _ ↦ by simp [κr, isReadPort]) (entries v u r y)
      exact (FreeM₂.isChargeBound_bind (n₁ := 3 * ATTEMPTS) (n₂ := 0) h1 fun y ↦
        (FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0) (hrec y) fun _ ↦
          (FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0) (hent y) fun _ ↦
            IFreeM.isChargeBound_pure _ 0).mono (n₂ := 0) (by omega)).mono
          (n₂ := 0) (by omega)).mono (n₂ := 3 * ATTEMPTS) (by omega)
    have hpre_c := isChargeBound_mixProgList (S := ChainCoord n) (M' := Unit) (m := m) κr
      (fun _ ↦ by simp [κr, isReadPort]) (entriesOfHw W)
    have hcomp_c := isChargeBound_compileMixAux π (signBlock v) κr (c_d := 0) (c_s := 3 * ATTEMPTS)
      (fun _ ↦ by simp [κr, isReadPort]) hsb (logged (a pkW)) q s
      (isChargeBound_logged_direct (ha pkW).1) (isChargeBound_logged_sign (ha pkW).2)
    have hpost_c (o : Output n) := isChargeBound_readRecPost κr (by simp [κr, isReadPort]) o
    refine (FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := q * (6 * 0) + s * (3 * ATTEMPTS)) hpre_c fun _ ↦
      (FreeM₂.isChargeBound_bind (n₁ := q * (6 * 0) + s * (3 * ATTEMPTS)) (n₂ := 0) hcomp_c hpost_c).mono
        (n₂ := q * (6 * 0) + s * (3 * ATTEMPTS)) (by omega)).mono (n₂ := 3 * s * ATTEMPTS) ?_
    simp only [Nat.mul_zero, zero_add]
    rw [mul_left_comm, mul_assoc]
  have hnoScalar (v : ChainCoord n → ChainVal) :
      OnlyPorts (NoScalarPort (X := X) (Z := Z) (S := ChainCoord n) (M' := Unit) (m := m)) (fullProg v) := by
    refine onlyPorts_bind (onlyPorts_mono (fun i hi ↦ by
        rcases i with ((_ | _) | _) | _ <;> first | exact trivial | exact absurd trivial hi)
        (onlyPorts_progOnly_mixProgList (entriesOfHw W))) fun _ ⟨hEq, _⟩ ↦ by
      subst hEq; dsimp only
      refine onlyPorts_bind (onlyPorts_compileMixAux π (signBlock v)
        (fun d E _ ℓ ↦ onlyPorts_noScalar_layerBlock π d E ℓ)
        (fun u r ↦ onlyPorts_twoPhaseBlock (phase1 u r) (T₀ u r) (entries v u r) (ans v u r)
          (by
            dsimp only [phase1]; split_ifs
            · exact trivial
            · exact onlyPorts_noScalar_mixRandomizerAux π _ _ _ _ _ _ _)
          (fun _ ↦ trivial)
          (fun y ↦ onlyPorts_mono (fun i hi ↦ by
            rcases i with ((_ | _) | _) | _ <;> first | exact trivial | exact absurd trivial hi)
            (onlyPorts_progOnly_mixProgList (entries v u r y)))) _)
        fun _ ⟨hEq2, o⟩ ↦ by subst hEq2; dsimp only; exact onlyPorts_noScalar_readRecPost o
  -- Step 7: Hidden-cell predictors (`sh`, `sk`, `sk'`, `Fh`, `Fk`, `Fk'`) and `κ_lane`, `κ_read`:
  let sh : Z → HwReg X Z (Finset (ChainCoord n) × Unit) → Finset (ChainCoord n) :=
    fun _ _ ↦ Finset.univ
  let Fh : Z → HwReg X Z (Finset (ChainCoord n) × Unit) → ChainCoord n →
      (ChainCoord n → ChainVal) → Finset ChainVal :=
    fun z _ s _ ↦ cfilter fun d : ChainVal ↦ chainFinKey π P s d = z
  let sk' : X → HwReg X Z (Finset (ChainCoord n) × Unit) → Finset (ChainCoord n) :=
    fun _ _ ↦ Finset.univ
  let Fk' : X → HwReg X Z (Finset (ChainCoord n) × Unit) → ChainCoord n →
      (ChainCoord n → ChainVal) → Finset ChainVal :=
    fun y _ s _ ↦ cfilter fun d : ChainVal ↦ chainMidKey π P s d = y
  let sk : X → HwReg X Z (Finset (ChainCoord n) × Unit) → Finset (ChainCoord n) :=
    fun y _ ↦
      if h : ∃ p : ChainCoord n × Word, chainInKey P p.1 p.2 = y then {h.choose.1} else ∅
  let Fk : X → HwReg X Z (Finset (ChainCoord n) × Unit) → ChainCoord n →
      (ChainCoord n → ChainVal) → Finset ChainVal :=
    fun y _ _ _ ↦
      if h : ∃ p : ChainCoord n × Word, chainInKey P p.1 p.2 = y then
        cfilter fun d : ChainVal ↦ d.1 = h.choose.2
      else ∅
  let κ_read : ℝ≥0∞ := (18 * (n * 2 ^ H * V * 3) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹
  let κ_lane : ℝ≥0∞ := (2 ^ 160 : ℝ≥0∞)⁻¹ + κ_read
  have hκh (z : Z) (r : HwReg X Z (Finset (ChainCoord n) × Unit)) (v : ChainCoord n → ChainVal) :
      ∑ s ∈ sh z r, ((Fh z r s v).card : ℝ≥0∞) * (Fintype.card ChainVal : ℝ≥0∞)⁻¹ ≤ κ_read := by
    have hterm (s : ChainCoord n) :
        ((Fh z r s v).card : ℝ≥0∞) * (Fintype.card ChainVal : ℝ≥0∞)⁻¹ ≤ (2 ^ 512 : ℝ≥0∞)⁻¹ := by
      have hle := cfilter_polyFinKey_card_mul_inv_le (Upper := Upper928) π (chainInKey P) s z
      rw [card_keccakCapacity] at hle
      simpa only [Fh, chainFinKey, Nat.cast_pow, Nat.cast_ofNat] using hle
    calc ∑ s ∈ sh z r, ((Fh z r s v).card : ℝ≥0∞) * (Fintype.card ChainVal : ℝ≥0∞)⁻¹
        ≤ ∑ _s : ChainCoord n, (2 ^ 512 : ℝ≥0∞)⁻¹ := Finset.sum_le_sum fun s _ ↦ hterm s
      _ = (Fintype.card (ChainCoord n) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ κ_read := by
          dsimp only [κ_read]; rw [card_chainCoord]
          have h18 : ((n * 2 ^ H * V * 3 : ℕ) : ℝ≥0∞) ≤ (18 * (n * 2 ^ H * V * 3) : ℝ≥0∞) := by
            push_cast; exact le_mul_of_one_le_left zero_le (by norm_num)
          exact mul_le_mul_left h18 _
  have hκk' (y : X) (r : HwReg X Z (Finset (ChainCoord n) × Unit)) (v : ChainCoord n → ChainVal) :
      ∑ s ∈ sk' y r, ((Fk' y r s v).card : ℝ≥0∞) * (Fintype.card ChainVal : ℝ≥0∞)⁻¹ ≤ κ_read := by
    have hterm (s : ChainCoord n) :
        ((Fk' y r s v).card : ℝ≥0∞) * (Fintype.card ChainVal : ℝ≥0∞)⁻¹ ≤
          (18 : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ := by
      have hle := cfilter_polyMidKey_card_mul_inv_le (Upper := Upper928) π hπ (chainInKey P) s y
      rw [card_keccakCapacity] at hle
      simpa only [Fk', chainMidKey, Nat.cast_ofNat, Nat.cast_pow] using hle
    calc ∑ s ∈ sk' y r, ((Fk' y r s v).card : ℝ≥0∞) * (Fintype.card ChainVal : ℝ≥0∞)⁻¹
        ≤ ∑ _s : ChainCoord n, (18 : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ := Finset.sum_le_sum fun s _ ↦ hterm s
      _ = (Fintype.card (ChainCoord n) : ℝ≥0∞) * ((18 : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = κ_read := by
          dsimp only [κ_read]; rw [card_chainCoord, ← mul_assoc, mul_comm _ (18 : ℝ≥0∞)]
          push_cast; rfl
  have hκk (y : X) (r : HwReg X Z (Finset (ChainCoord n) × Unit)) (v : ChainCoord n → ChainVal) :
      ∑ s ∈ sk y r, ((Fk y r s v).card : ℝ≥0∞) * (Fintype.card ChainVal : ℝ≥0∞)⁻¹ ≤ κ_lane := by
    dsimp only [sk, Fk]
    split_ifs with hex
    · rw [Finset.sum_singleton, cfilter_chainVal_fst_card_mul_inv]
      exact le_self_add
    · rw [Finset.sum_empty]; exact zero_le
  have hhh (v : ChainCoord n → ChainVal) (z : Z) (r : HwReg X Z (Finset (ChainCoord n) × Unit))
      (hinv : ChainHwInv W (chainEntries v) r) (hz : z ∈ Hh v) (hnone : r.2.1.1 z = none) :
      ∃ s ∈ sh z r, s ∉ labHw r ∧ v s ∈ Fh z r s v := by
    rcases hz with hWz | ⟨s, hs⟩
    · exact absurd hnone (hinv.1.1 z hWz)
    · refine ⟨s, Finset.mem_univ s, fun hmem ↦ ?_, mem_cfilter_of hs⟩
      have hdom := hinv.2 s hmem (.h (chainFinKey π P s (v s)) (chainHVal π P v3 v s))
        (by simp only [chainEntries, List.mem_cons, true_or, or_true])
      rw [hs] at hdom
      exact hdom hnone
  have hkk' (v : ChainCoord n → ChainVal) (y : X) (r : HwReg X Z (Finset (ChainCoord n) × Unit))
      (hinv : ChainHwInv W (chainEntries v) r) (hy : y ∈ Hk' v) (hnone : r.2.1.2.2 y = none) :
      ∃ s ∈ sk' y r, s ∉ labHw r ∧ v s ∈ Fk' y r s v := by
    rcases hy with hWy | ⟨s, hs⟩
    · exact absurd hnone (hinv.1.2.2 y hWy)
    · refine ⟨s, Finset.mem_univ s, fun hmem ↦ ?_, mem_cfilter_of hs⟩
      have hdom := hinv.2 s hmem (.k' (chainMidKey π P s (v s)) (v s).2.2.1)
        (by simp only [chainEntries, List.mem_cons, true_or, or_true])
      rw [hs] at hdom
      exact hdom hnone
  have hkk (v : ChainCoord n → ChainVal) (y : X) (r : HwReg X Z (Finset (ChainCoord n) × Unit))
      (hinv : ChainHwInv W (chainEntries v) r) (hy : y ∈ Hk v) (hnone : r.2.1.2.1 y = none) :
      ∃ s ∈ sk y r, s ∉ labHw r ∧ v s ∈ Fk y r s v := by
    rcases hy with hWy | ⟨s, hs⟩
    · exact absurd hnone (hinv.1.2.1 y hWy)
    · have hex : ∃ p : ChainCoord n × Word, chainInKey P p.1 p.2 = y := ⟨(s, (v s).1), hs⟩
      have heq := chainInKey_injective hP (a₁ := hex.choose) (a₂ := (s, (v s).1))
        (hex.choose_spec.trans hs.symm)
      have hs_eq : hex.choose.1 = s := congrArg Prod.fst heq
      have hw_eq : hex.choose.2 = (v s).1 := congrArg Prod.snd heq
      refine ⟨s, ?_, fun hmem ↦ ?_, ?_⟩
      · dsimp only [sk]; rw [dite_eq_left hex, hs_eq]; exact Finset.mem_singleton_self s
      · have hdom := hinv.2 s hmem (.k (chainInKey P s (v s).1) (v s).2.1)
          (by simp only [chainEntries, List.mem_cons, true_or])
        rw [hs] at hdom
        exact hdom hnone
      · dsimp only [Fk]; rw [dite_eq_left hex, hw_eq]
        exact mem_cfilter_of rfl
  -- Step 8: Averaged lane mass bound `μ`:
  have hμ : uavg (fun v ↦ (mixR X Z m m₀).totalWeight .instruments
        (mixLaneMass (ChainCoord n) Unit m (Hh v) (Hk v) (Hk' v)) (fullProg v)
        ((SubState.basis ()).matrix ⊗ₖ (mixR X Z m m₀).init.matrix)) ≤
      ((m * (6 * q) : ℕ) : ℝ≥0∞) * κ_lane :=
    uavg_mixLaneMass_le m₀ fullProg (SubState.basis ()) hlazy_view.2 Hh Hk Hk'
      (fun v ↦ ChainHwInv W (chainEntries v))
      (fun v ↦ ForallQueries.mono .instruments
        (fun i E σ h p hp hl ↦ h p hp (Or.inl hl)) (hinv_and_opened v).2)
      sh sk sk' Fh Fk Fk'
      (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
      hhh hkk hkk' κ_lane
      (fun z r v ↦ (hκh z r v).trans le_add_self) hκk
      (fun y r v ↦ (hκk' y r v).trans le_add_self)
      hlayer_c
      (fun v ↦ onlyPorts_mono (fun i hi ↦ by
        rcases i with (((_ | _) | _) | _) | _ <;> first | exact trivial | exact hi) (hnoScalar v))
  -- Step 9: Averaged read mass bound `ν` (replacing `Hk v` by `Hk_read := {x | W.2.1 x ≠ none}`):
  let Hk_read : (ChainCoord n → ChainVal) → Set X := fun _ ↦ {x | W.2.1 x ≠ none}
  have hread_k_digits (v : ChainCoord n → ChainVal) :
      OnlyPorts (ReadKIsDigits (S := ChainCoord n) (M' := Unit) (m := m)) (fullProg v) := by
    refine onlyPorts_bind (onlyPorts_mono (fun i hi ↦ by
        rcases i with ((_ | _) | _) | _ <;> first | exact trivial | exact absurd trivial hi)
        (onlyPorts_progOnly_mixProgList (entriesOfHw W))) fun _ ⟨hEq, _⟩ ↦ by
      subst hEq; dsimp only
      refine onlyPorts_bind (onlyPorts_compileMixAux π (signBlock v)
        (fun d E _ ℓ ↦ onlyPorts_mono (fun i hi ↦ by
          cases i with | inl _ => exact hi.elim | inr _ => exact trivial)
          (onlyPorts_isLayerPort_layerBlock π d E ℓ))
        (fun u r ↦ onlyPorts_twoPhaseBlock (phase1 u r) (T₀ u r) (entries v u r) (ans v u r)
          (by
            dsimp only [phase1]; split_ifs
            · exact trivial
            · exact onlyPorts_readKIsDigits_mixRandomizerAux π _ _ _ _ _ _ _)
          (fun _ ↦ trivial)
          (fun y ↦ onlyPorts_mono (fun i hi ↦ by
            rcases i with ((_ | _) | _) | _ <;> first | exact trivial | exact absurd trivial hi)
            (onlyPorts_progOnly_mixProgList (entries v u r y)))) _)
        fun _ ⟨hEq2, o⟩ ↦ by subst hEq2; dsimp only; exact onlyPorts_readRecPost_of trivial o
  have hread_le (v : ChainCoord n → ChainVal) :
      (mixR X Z m m₀).totalWeight .instruments (mixReadMass m (Hh v) (Hk v) (Hk' v)) (fullProg v)
          ((SubState.basis ()).matrix ⊗ₖ (mixR X Z m m₀).init.matrix) ≤
        (mixR X Z m m₀).totalWeight .instruments (mixReadMass m (Hh v) (Hk_read v) (Hk' v)) (fullProg v)
          ((SubState.basis ()).matrix ⊗ₖ (mixR X Z m m₀).init.matrix) := by
    refine totalWeight_le_of_forallQueries (mixR X Z m m₀)
      (ForallQueries.mono .instruments (fun i E σ hi ↦ ?_)
        (forallQueries_of_onlyPorts _ (mixR X Z m m₀) (fullProg v) (hread_k_digits v) _))
    refine mixReadMass_le_of_k_iff (fun y upd hEq ↦ ?_) _
    subst hEq
    constructor
    · rintro (hWy | ⟨s, hs⟩)
      · exact hWy
      · exfalso
        have h0 : byteOfRate y 124 (by decide) = 0 := by
          rw [← hs]
          exact chain_head_byte124 (P s.1) s.2.1.val s.2.2.1.val s.2.2.2.val Vector.length_toList
        have h1 : byteOfRate y 124 (by decide) = padFirst := hi
        exact absurd (h0.symm.trans h1) (by decide)
    · exact Or.inl
  have hν : uavg (fun v ↦ (mixR X Z m m₀).totalWeight .instruments
        (mixReadMass m (Hh v) (Hk v) (Hk' v)) (fullProg v)
        ((SubState.basis ()).matrix ⊗ₖ (mixR X Z m m₀).init.matrix)) ≤
      ((3 * s * ATTEMPTS : ℕ) : ℝ≥0∞) * κ_read := by
    refine (uavg_mono hread_le).trans ?_
    exact uavg_mixReadMass_le m₀ fullProg (SubState.basis ()) hlazy_view.2 Hh Hk_read Hk'
      (fun v ↦ ChainHwInv W (chainEntries v))
      (fun v ↦ ForallQueries.mono .instruments
        (fun i E σ h p hp hr ↦ h p hp (Or.inr hr)) (hinv_and_opened v).2)
      sh (fun _ _ ↦ ∅) sk' Fh (fun _ _ _ _ ↦ ∅) Fk'
      (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
      hhh (fun v y r hinv hy hnone ↦ absurd hnone (hinv.1.2.1 y hy)) hkk' κ_read
      hκh (fun _ _ _ ↦ by rw [Finset.sum_empty]; exact zero_le) hκk' hread_c
  -- Step 10: Leaf guessing bound `δ = 240 / 2^160` on `mixR`:
  let srcs (p : Output n × Finset (ChainCoord n)) : Finset (ChainCoord n) :=
    cimage fun ij : Fin V × Fin 3 ↦ (p.1.1.1, sigIdx p.1.1.2.2, ij.1, ij.2)
  let Bad (p : Output n × Finset (ChainCoord n)) (s : ChainCoord n) : Finset ChainVal :=
    cfilter fun d : ChainVal ↦ d.1 = sigVals p.1.1.2.2 s.2.2.1
  have hleaf : uavg (fun v ↦ (mixR X Z m m₀).evalDistMap .instruments (fullProg v) (SubState.basis ())
        (fun p ↦ (p.2.2, v)) E_win) ≤ (240 : ℝ≥0∞) * (2 ^ 160 : ℝ≥0∞)⁻¹ := by
    refine uavg_leaf_hit_le m₀ fullProg (SubState.basis ())
      (fun p ↦ hlazy_view.1 ⟨U, ⟨rfl, p⟩⟩) WinV srcs Bad
      (fun v p r hne ⟨_, _, i, d, hnot, hval⟩ ↦ ?_)
      ((240 : ℝ≥0∞) * (2 ^ 160 : ℝ≥0∞)⁻¹)
      (fun p ↦ ?_)
    · have hop := (hinv_and_opened v).1 p.1 p.2 r hne
      refine ⟨(p.1.1.1, sigIdx p.1.1.2.2, i, d),
        mem_cimage_of (fun ij : Fin V × Fin 3 ↦ (p.1.1.1, sigIdx p.1.1.2.2, ij.1, ij.2)) (i, d),
        fun h ↦ hnot (hop.symm ▸ h),
        mem_cfilter_of hval.symm⟩
    · calc ∑ s ∈ srcs p, ((Bad p s).card : ℝ≥0∞) * (Fintype.card ChainVal : ℝ≥0∞)⁻¹
          = ∑ _s ∈ srcs p, (2 ^ 160 : ℝ≥0∞)⁻¹ :=
            Finset.sum_congr rfl fun s _ ↦ cfilter_chainVal_fst_card_mul_inv (sigVals p.1.1.2.2 s.2.2.1)
        _ = ((srcs p).card : ℝ≥0∞) * (2 ^ 160 : ℝ≥0∞)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (240 : ℝ≥0∞) * (2 ^ 160 : ℝ≥0∞)⁻¹ := by
            have hc : (srcs p).card ≤ 240 :=
              (card_cimage_le _).trans (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; decide)
            exact mul_le_mul_left (by exact_mod_cast hc) _
  -- Step 11: Combine via `Difference.uavg_win_mix1R_le_total`:
  refine hlhs_le.trans ?_
  have hdiff := uavg_win_mix1R_le_total .instruments m L_ext Hh Hk Hk' hcov m₀ fullProg
    (fun _ ↦ SubState.basis ()) (fun v p ↦ (p.2.2, v)) (E := E_win) MeasurableSpace.measurableSet_top
    (6 * q) hclock (((m * (6 * q) : ℕ) : ℝ≥0∞) * κ_lane) (((3 * s * ATTEMPTS : ℕ) : ℝ≥0∞) * κ_read)
    hμ hν
  refine hdiff.trans ?_
  dsimp only [κ_lane, κ_read]
  exact pow_le_pow_left' (add_le_add (add_le_add (ENNReal.rpow_le_rpow hleaf (by norm_num)) le_rfl) le_rfl) 2

/-- **Run 1 Master Bound (`UnopenedChainHit`)** on the detached `GoodP` world at pruning `b`. -/
theorem unopenedChainHit_bound (b : Fin (H + 1)) {n m q s : ℕ} (a : Adversary (Rpm m) n)
    (ha : Bounded a q s) :
    detachedEventWin b n m a (fun k φ o ↦ UnopenedChainHit b φ k o) ≤
      ((2 : ℝ≥0∞) ^ 777)⁻¹ + ((2 : ℝ≥0∞) ^ 1856)⁻¹ +
      (19 * (n * 2 ^ H * V * 3) ^ 2 : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ +
      ((n * (14 * 2 ^ H) : ℕ) : ℝ≥0∞) * (2 ^ 160 : ℝ≥0∞)⁻¹ +
      (19 * (n * 2 ^ H * V * 3) * (n * (14 * 2 ^ H)) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ +
      (((240 : ℝ≥0∞) * (2 ^ 160 : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ) +
        (4 * ((6 * q : ℕ) * (((m * (6 * q) : ℕ) : ℝ≥0∞) *
          ((2 ^ 160 : ℝ≥0∞)⁻¹ + (18 * (n * 2 ^ H * V * 3) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹)))) ^ (2⁻¹ : ℝ) +
        (((3 * s * ATTEMPTS : ℕ) : ℝ≥0∞) *
          ((18 * (n * 2 ^ H * V * 3) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹)) ^ (2⁻¹ : ℝ)) ^ 2 := by
  let _ : MeasurableSpace (Output n) := ⊤
  set C_run : ℝ≥0∞ :=
    (((240 : ℝ≥0∞) * (2 ^ 160 : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ) +
      (4 * ((6 * q : ℕ) * (((m * (6 * q) : ℕ) : ℝ≥0∞) *
        ((2 ^ 160 : ℝ≥0∞)⁻¹ + (18 * (n * 2 ^ H * V * 3) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹)))) ^ (2⁻¹ : ℝ) +
      (((3 * s * ATTEMPTS : ℕ) : ℝ≥0∞) *
        ((18 * (n * 2 ^ H * V * 3) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹)) ^ (2⁻¹ : ℝ)) ^ 2
  set C_cpl : ℝ≥0∞ :=
    (19 * (n * 2 ^ H * V * 3) ^ 2 : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ +
    ((n * (14 * 2 ^ H) : ℕ) : ℝ≥0∞) * (2 ^ 160 : ℝ≥0∞)⁻¹ +
    (19 * (n * 2 ^ H * V * 3) * (n * (14 * 2 ^ H)) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹
  -- Step 1: Rewrite `detachedEventWin` via `avg_perm_eq_spongePerm` and split on `GoodPerm π`:
  have h1 : detachedEventWin b n m a (fun k φ o ↦ UnopenedChainHit b φ k o) =
      avg (fun π : Equiv.Perm (X × Z) ↦
        avg (fun P : Fin n → Word ↦
          flag (GoodP P) *
          avg (fun sr : (Fin n → Fin H → Word) × (Fin n → Idx → Msg → Word) ↦
            avg (fun starts : Fin n → Idx → Fin V → Word ↦
              avg (fun t : Triple X Z ↦
                lawOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t π))))
                  (detachedHonest b n (P, starts, sr.1, sr.2) (spongeViewInv (spongePerm t π))) a
                  {o | UnopenedChainHit b (spongePerm t π) (P, starts, sr.1, sr.2) o}))))) := by
    unfold detachedEventWin
    rw [avg_prod, avg_perm_eq_spongePerm]
    refine avg_congr fun π ↦ ?_
    rw [avg_comm]
    simp_rw [avg_mul_left]
    rw [avg_prod (f := fun k : DetachedKey n ↦ _)]
    refine avg_congr fun P ↦ ?_
    dsimp only
    rw [avg_mul_left]
    refine congrArg (flag (GoodP P) * ·) ?_
    rw [avg_prod (f := fun p : (Fin n → Idx → Fin V → Word) ×
        ((Fin n → Fin H → Word) × (Fin n → Idx → Msg → Word)) ↦ _), avg_comm]
    refine avg_congr fun sr ↦ avg_congr fun starts ↦ avg_congr fun t ↦ ?_
    rw [spongeView_spongeViewInv]
  -- Step 2: Bound the inner `(starts, t)` average for every `GoodPerm π` and `GoodP P`:
  have hinner (π : Equiv.Perm (X × Z)) (hπ : GoodPerm π) (P : Fin n → Word) (hP : GoodP P)
      (sr : (Fin n → Fin H → Word) × (Fin n → Idx → Msg → Word)) :
      avg (fun starts : Fin n → Idx → Fin V → Word ↦
        avg (fun t : Triple X Z ↦
          lawOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t π))))
            (detachedHonest b n (P, starts, sr.1, sr.2) (spongeViewInv (spongePerm t π))) a
            {o | UnopenedChainHit b (spongePerm t π) (P, starts, sr.1, sr.2) o})) ≤ C_cpl + C_run := by
    have hcpl := avg_starts_t_le_chain_pub b hπ.1 hP sr.1
      (fun starts t ↦
        lawOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t π))))
          (detachedHonest b n (P, starts, sr.1, sr.2) (spongeViewInv (spongePerm t π))) a
          {o | UnopenedChainHit b (spongePerm t π) (P, starts, sr.1, sr.2) o})
      (fun starts t ↦ lawOf_le_one _ _ _ _)
    refine hcpl.trans ?_
    refine add_le_add le_rfl ?_
    calc avg (fun v3 : Fin n → Idx → Fin V → Word ↦
            ∑ W ∈ Finset.univ.image (pubHw b π P v3 sr.1),
              avg (fun t : Triple X Z ↦ flag (pubHw b π P v3 sr.1 t = W)) *
              avg (fun v : ChainCoord n → ChainVal ↦
                flag (NoChainColl π P v ∧ DisjointHw W (chainHw π P v3 v)) *
                avg (fun t : ConsistentT X Z (unionHw W (chainHw π P v3 v)) ↦
                  lawOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t.val π))))
                    (detachedHonest b n (P, startsOf v, sr.1, sr.2) (spongeViewInv (spongePerm t.val π))) a
                    {o | UnopenedChainHit b (spongePerm t.val π) (P, startsOf v, sr.1, sr.2) o})))
        ≤ avg (fun _ : Fin n → Idx → Fin V → Word ↦ C_run) :=
          avg_mono fun v3 ↦ sum_image_avg_mul_le (pubHw b π P v3 sr.1) _ C_run
            (fun _ hW ↦ fixed_W_unopened_bound b a ha hπ.1 hP sr.1 sr.2 v3 hW)
      _ = C_run := avg_const _
  -- Step 3: Average over `(surr, R0)`, `P`, and `π`:
  rw [h1]
  have hpi (π : Equiv.Perm (X × Z)) :
      avg (fun P : Fin n → Word ↦
        flag (GoodP P) *
        avg (fun sr : (Fin n → Fin H → Word) × (Fin n → Idx → Msg → Word) ↦
          avg (fun starts : Fin n → Idx → Fin V → Word ↦
            avg (fun t : Triple X Z ↦
              lawOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t π))))
                (detachedHonest b n (P, starts, sr.1, sr.2) (spongeViewInv (spongePerm t π))) a
                {o | UnopenedChainHit b (spongePerm t π) (P, starts, sr.1, sr.2) o})))) ≤
      flag (¬GoodPerm π) + (C_cpl + C_run) := by
    by_cases hπ : GoodPerm π
    · rw [flag_false (not_not.2 hπ), zero_add]
      calc avg (fun P : Fin n → Word ↦ flag (GoodP P) * _)
          ≤ avg (fun _ : Fin n → Word ↦ C_cpl + C_run) := avg_mono fun P ↦ by
            by_cases hP : GoodP P
            · rw [flag_true hP, one_mul]
              exact (avg_mono fun sr ↦ hinner π hπ P hP sr).trans_eq (avg_const _)
            · rw [flag_false hP, zero_mul]; exact zero_le
        _ = C_cpl + C_run := avg_const _
    · rw [flag_true hπ]
      refine le_trans ?_ le_self_add
      calc avg (fun P : Fin n → Word ↦ flag (GoodP P) * _)
          ≤ avg (fun _ : Fin n → Word ↦ (1 : ℝ≥0∞)) := avg_mono fun P ↦ by
            refine (mul_le_mul_left (flag_le_one _) _).trans ?_
            rw [one_mul]
            exact (avg_mono fun _ ↦ (avg_mono fun _ ↦ (avg_mono fun _ ↦ lawOf_le_one _ _ _ _).trans_eq
              (avg_const _)).trans_eq (avg_const _)).trans_eq (avg_const _)
        _ = 1 := avg_const _
  calc avg (fun π : Equiv.Perm (X × Z) ↦ _)
      ≤ avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬GoodPerm π) + (C_cpl + C_run)) := avg_mono hpi
    _ = avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬GoodPerm π)) + (C_cpl + C_run) := by
        rw [avg_add, avg_const]
    _ ≤ (((2 : ℝ≥0∞) ^ 777)⁻¹ + ((2 : ℝ≥0∞) ^ 1856)⁻¹) + (C_cpl + C_run) :=
        add_le_add avg_not_goodPerm_le le_rfl
    _ = ((2 : ℝ≥0∞) ^ 777)⁻¹ + ((2 : ℝ≥0∞) ^ 1856)⁻¹ +
        (19 * (n * 2 ^ H * V * 3) ^ 2 : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ +
        ((n * (14 * 2 ^ H) : ℕ) : ℝ≥0∞) * (2 ^ 160 : ℝ≥0∞)⁻¹ +
        (19 * (n * 2 ^ H * V * 3) * (n * (14 * 2 ^ H)) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ +
        C_run := by
        simp only [C_cpl, add_assoc]

end UnopenedMain

end leanXMSS.QuantumGame.Xmss.UnopenedBound

end
