module

public import Proof.Quantum.Xmss.MixBridge
public import Proof.Quantum.Xmss.SpongeLayout
public import Proof.Quantum.Sponge.Assembly.Prep

@[expose] public section

/-!
# Classical blocks, framing, and `compileMix` equivalence on `fnMixR`

Connects compiled parallel programs on `mixSpec` (with classical prefix, classical signing blocks,
and classical verification suffix) to fixed-permutation execution against
`runtimeOf (unitaryOracle (rpmPAct m σ)) sign` where `spongeView σ = spongePerm t π`:

1. **Framing semantics (`run_frameComp_branch_apply`, `run_frameBlock_branch_apply`)**:
   running `frameComp E x` on any runtime `R` acts independently on every `(e₁, e₂)`-block of the
   spectator register `E`.
2. **Deterministic classical blocks (`DetOn`)**: classical `U → U` blocks on `fnMixR t m₀` that
   preserve `Consistent b.1 t` and output a deterministic answer `ans` independent of the classical
   register state. Instantiated for `mixReadH`/`K`/`K'`, `mixProgH`/`K`/`K'`, `mixRec`,
   `mixProgList`, and `mixSpongeHash`.
3. **Full `compileMix` equivalence (`evalDistMap_compileMix_fnMixR`,
   `evalDistMap_pre_compileMix_post_fnMixR`)**: via `DiagConsistent` and partial trace over
   `ClsReg`, running `pre ;; compileMix π signBlock x ;; post` on `fnMixR t m₀` yields the exact
   same output distribution as running `x` against `spongePerm t π` and `sign` and post-composing
   with `g`.
-/

open IPFunctor Matrix MeasureTheory
open scoped ENNReal Kronecker Classical ComplexOrder

namespace leanXMSS.QuantumGame.Xmss.CompileBridge

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
open _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly _root_.Quantum.Parallel
open leanXMSS.QuantumGame leanXMSS.QuantumGame.Parallel
open leanXMSS.QuantumGame.Parallel.Qrpm.Round
open leanXMSS.QuantumGame.Xmss.Schedule
open leanXMSS.QuantumGame.Xmss.MixBridge

/-! ## Framing semantics and `OnlyPorts` preservation -/

section FrameRun

variable {sp : QuantumOracleSpec.{0, 0}}

theorem onlyPorts_bind {P : sp.Port → Prop} {X Y : QReg → Type} {A : QReg}
    {x : QuantumComp LocalSig.instruments sp X A}
    {k : ∀ u, X u → QuantumComp LocalSig.instruments sp Y u}
    (hx : OnlyPorts P x) (hk : ∀ u y, OnlyPorts P (k u y)) :
    OnlyPorts P (x.bind k) := by
  induction x using QuantumComp.inductionOn with
  | pure B y => exact hk B y
  | primBind B o k' ih => exact fun b ↦ ih b.down (hx b)
  | queryBind B i E ℓ k' ih => exact ⟨hx.1, fun r ↦ ih r.down (hx.2 r)⟩

theorem onlyPorts_act {P : sp.Port → Prop} {A B : QReg} {α : Type}
    (ins : SubInstrument A B α) :
    OnlyPorts P (QComp.act (spec := sp) ins) :=
  fun _ ↦ trivial

theorem onlyPorts_frameComp {P : sp.Port → Prop} (E : QReg) {B : QReg} {α : Type} :
    ∀ {C : QReg} (x : QComp sp C B α), OnlyPorts P x → OnlyPorts P (frameComp E x)
  | _, .pure _, _ => trivial
  | _, .liftBind (.prim ⟨_, _, _⟩) k, hx => fun b ↦ onlyPorts_frameComp E (k b) (hx b)
  | _, .liftBind (.query _ _ _) k, hx =>
      ⟨hx.1, fun r ↦ onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by
        subst hEq; exact onlyPorts_frameComp E (k r) (hx.2 r)⟩

theorem onlyPorts_frameBlock {P : sp.Port → Prop} {C B A : QReg} {α : Type}
    {blk : QComp sp C B α} (h : OnlyPorts P blk) (E : QReg) (ℓ : A ≃ C × E) :
    OnlyPorts P (frameBlock blk E ℓ) :=
  onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by
    subst hEq; exact onlyPorts_frameComp E blk h

private theorem branch_queryStep_apply (R : QuantumRuntime sp) (i : sp.Port) (E : QReg) {A : QReg}
    (ℓ : A ≃ sp.In i × E) (r : sp.Result i) (ρ : Matrix (A × R.D) (A × R.D) ℂ)
    (b₁ b₂ : sp.Out i) (e₁ e₂ : E) (d₁ d₂ : R.D) :
    ((R.queryStep i E ℓ).branch r ρ) ((b₁, e₁), d₁) ((b₂, e₂), d₂) =
      ((R.step i).branch r (ρ.submatrix
        (fun p : sp.In i × R.D ↦ (ℓ.symm (p.1, e₁), p.2))
        (fun p : sp.In i × R.D ↦ (ℓ.symm (p.1, e₂), p.2)))) (b₁, d₁) (b₂, d₂) := by
  have h1 : (R.queryStep i E ℓ).branch r =
      (SubInstrument.relabel (queryEquivOut (sp.Out i) R.D E)).branch () ∘ₗ
        (((R.step i).frame E).branch r) ∘ₗ
          (SubInstrument.relabel (queryEquivIn ℓ R.D)).branch () := by
    rw [QuantumRuntime.queryStep, SubInstrument.bind, DSubInstrument.branch_bind_unit,
      DSubInstrument.branch_bind_bind_unit_ret, LinearMap.comp_assoc]
  rw [h1, LinearMap.comp_apply, LinearMap.comp_apply, SubInstrument.relabel_branch_apply,
    submatrix_apply, DSubInstrument.branch_frame_apply, MatrixMap.amplify_apply,
    SubInstrument.relabel_branch_apply, submatrix_submatrix]
  rfl

private theorem matrix_tsum_apply {ι A B : Type*} (f : ι → Matrix A B ℂ)
    (hf : Summable f) (a : A) (b : B) : (∑' i, f i) a b = ∑' i, f i a b :=
  ((Pi.hasSum.mp (Pi.hasSum.mp hf.hasSum a)) b).tsum_eq.symm

private theorem run_act (R : QuantumRuntime sp) {A B : QReg} {α : Type}
    (ins : SubInstrument A B α) :
    R.run .instruments (QComp.act (spec := sp) ins) =
      DSubInstrument.bind (ins.frame R.D) fun a ↦
        DSubInstrument.ret (fun p : Σ u, QuantumComp₂.Leaf B α u ↦ p.1 × R.D) ⟨B, ⟨rfl, a⟩⟩ :=
  (QuantumRuntime.run_primBind R .instruments (X := QuantumComp₂.Leaf B α)
    (o := (⟨α, fun _ ↦ B, ins⟩ : LocalSig.instruments.Op A))
    (fun a ↦ QuantumComp.pure (⟨rfl, a⟩ : QuantumComp₂.Leaf B α B))).trans
    (congrArg _ (funext fun _ ↦ QuantumRuntime.run_pure R .instruments _))

private theorem run_act_bind (R : QuantumRuntime sp) {A B : QReg} {Y : QReg → Type} {α : Type}
    (ins : SubInstrument A B α)
    (k : ∀ u, QuantumComp₂.Leaf B α u → QuantumComp LocalSig.instruments sp Y u) :
    R.run .instruments (QuantumComp.bind (QComp.act ins) k) =
      DSubInstrument.bind (ins.frame R.D) fun a ↦ R.run .instruments (k B ⟨rfl, a⟩) := by
  rw [R.run_bind .instruments (QComp.act ins) k, run_act, DSubInstrument.bind_assoc]
  exact congrArg _ (funext fun a ↦ DSubInstrument.ret_bind _ _)

/-- Running `frameComp E x` on any runtime `R` acts blockwise on each `(e₁, e₂)`-slice of `E`. -/
theorem run_frameComp_branch_apply (R : QuantumRuntime sp) (E : QReg) {B : QReg} {α : Type}
    {C : QReg} (x : QComp sp C B α) (a : α)
    (ρ : Matrix ((QReg.of (C × E)) × R.D) ((QReg.of (C × E)) × R.D) ℂ)
    (b₁ b₂ : B) (e₁ e₂ : E) (d₁ d₂ : R.D) :
    ((R.run .instruments (frameComp E x)).branch ⟨QReg.of (B × E), ⟨rfl, a⟩⟩ ρ)
      ((b₁, e₁), d₁) ((b₂, e₂), d₂) =
    ((R.run .instruments x).branch ⟨B, ⟨rfl, a⟩⟩
      (ρ.submatrix (fun p : C × R.D ↦ ((p.1, e₁), p.2))
        (fun p : C × R.D ↦ ((p.1, e₂), p.2)))) (b₁, d₁) (b₂, d₂) := by
  induction x using QuantumComp.inductionOn generalizing b₁ b₂ e₁ e₂ d₁ d₂ with
  | pure C l =>
      rcases l with ⟨hEq, a'⟩
      subst hEq
      have hfc : frameComp (sp := sp) E
          (QuantumComp.pure (spec := sp) (⟨rfl, a'⟩ : QuantumComp₂.Leaf C α C)) =
          QuantumComp.pure (spec := sp)
            (⟨rfl, a'⟩ : QuantumComp₂.Leaf (QReg.of (C × E)) α (QReg.of (C × E))) := rfl
      rw [hfc, QuantumRuntime.run_pure, QuantumRuntime.run_pure]
      by_cases ha : a' = a
      · subst ha
        simp only [DSubInstrument.branch_ret_self, LinearMap.id_apply, submatrix_apply]
      · have h1 : (⟨QReg.of (C × E), ⟨rfl, a'⟩⟩ : Σ u, QuantumComp₂.Leaf (QReg.of (C × E)) α u) ≠
            ⟨QReg.of (C × E), ⟨rfl, a⟩⟩ := fun h ↦ ha (by cases h; rfl)
        have h2 : (⟨C, ⟨rfl, a'⟩⟩ : Σ u, QuantumComp₂.Leaf C α u) ≠ ⟨C, ⟨rfl, a⟩⟩ :=
          fun h ↦ ha (by cases h; rfl)
        rw [DSubInstrument.branch_ret_of_ne _ h1.symm, DSubInstrument.branch_ret_of_ne _ h2.symm]
        rfl
  | primBind C o k ih =>
      rcases o with ⟨Ω, nextO, ins⟩
      have hfc : frameComp (sp := sp) E
          (QuantumComp.primBind (L := LocalSig.instruments) (spec := sp) ⟨Ω, nextO, ins⟩ k) =
          QuantumComp.primBind (L := LocalSig.instruments) (spec := sp)
            ⟨Ω, fun ω ↦ QReg.of (nextO ω × E), ins.frame E⟩
            fun ω ↦ frameComp E (k ω) := rfl
      rw [hfc, QuantumRuntime.run_primBind]
      erw [QuantumRuntime.run_primBind]
      dsimp only [LocalSig.Interp.instruments]
      let P1 := (ins.frame E).frame R.D
      let K1 : ∀ ω : Ω, DSubInstrument ((nextO ω × E) × R.D)
          (Σ u, QuantumComp₂.Leaf (QReg.of (B × E)) α u) (fun p ↦ p.1 × R.D) :=
        fun ω ↦ R.run .instruments (frameComp E (k ω))
      let P2 := ins.frame R.D
      let K2 : ∀ ω : Ω, DSubInstrument (nextO ω × R.D)
          (Σ u, QuantumComp₂.Leaf B α u) (fun p ↦ p.1 × R.D) :=
        fun ω ↦ R.run .instruments (k ω)
      rw [DSubInstrument.branch_bind_apply P1 K1]
      erw [DSubInstrument.branch_bind_apply P2 K2]
      have hs1 := (P1.isCPTNIFamily.comp_eval (fun ω ↦ (K1 ω).isCPTNIFamily)
        ⟨QReg.of (B × E), ⟨rfl, a⟩⟩).summable_apply ρ
      have hs2 := (P2.isCPTNIFamily.comp_eval (fun ω ↦ (K2 ω).isCPTNIFamily)
        ⟨B, ⟨rfl, a⟩⟩).summable_apply (ρ.submatrix
          (fun p : C × R.D ↦ ((p.1, e₁), p.2)) (fun p : C × R.D ↦ ((p.1, e₂), p.2)))
      simp only [LinearMap.comp_apply] at hs1 hs2
      refine (matrix_tsum_apply (fun ω ↦ (K1 ω).branch ⟨QReg.of (B × E), ⟨rfl, a⟩⟩ (P1.branch ω ρ))
          hs1 ((b₁, e₁), d₁) ((b₂, e₂), d₂)).trans
        ((tsum_congr fun ω ↦ ?_).trans
          (matrix_tsum_apply (fun ω ↦ (K2 ω).branch ⟨B, ⟨rfl, a⟩⟩ (P2.branch ω _))
            hs2 (b₁, d₁) (b₂, d₂)).symm)
      rw [ih ω (P1.branch ω ρ) b₁ b₂ e₁ e₂ d₁ d₂]
      have hsub : (P1.branch ω ρ).submatrix
            (fun p : nextO ω × R.D ↦ ((p.1, e₁), p.2))
            (fun p : nextO ω × R.D ↦ ((p.1, e₂), p.2)) =
          P2.branch ω (ρ.submatrix
            (fun p : C × R.D ↦ ((p.1, e₁), p.2))
            (fun p : C × R.D ↦ ((p.1, e₂), p.2))) := by
        ext ⟨y₁, z₁⟩ ⟨y₂, z₂⟩
        simp only [P1, P2, DSubInstrument.branch_frame_apply, submatrix_apply, MatrixMap.amplify_apply,
          submatrix_submatrix]
        rfl
      rw [hsub]
  | queryBind C i E' ℓ' k ih =>
      let ℓ₁ : (QReg.of (C × E)).carrier ≃ (sp.In i).carrier × (QReg.of (E' × E)).carrier :=
        (ℓ'.prodCongr (Equiv.refl E)).trans (Equiv.prodAssoc _ _ _)
      have hfc : frameComp E (QuantumComp.queryBind i E' ℓ' k) =
          QuantumComp.queryBind i (QReg.of (E' × E)) ℓ₁ fun r ↦
            QuantumComp.bind
              (QComp.act (A := QReg.of (sp.Out i × QReg.of (E' × E)))
                (B := QReg.of ((sp.Out i × E') × E))
                (SubInstrument.relabel (Equiv.prodAssoc (sp.Out i) E' E).symm))
              fun _ l ↦ by obtain ⟨hEq, _⟩ := l; subst hEq; exact frameComp E (k r) := rfl
      rw [hfc, QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind]
      let P1 := R.queryStep i (QReg.of (E' × E)) ℓ₁
      let K1 : sp.Result i →
          DSubInstrument ((sp.Out i × (E' × E)) × R.D)
            (Σ u, QuantumComp₂.Leaf (QReg.of (B × E)) α u) (fun p ↦ p.1 × R.D) := fun r ↦
        R.run .instruments (QuantumComp.bind
          (QComp.act (A := QReg.of (sp.Out i × QReg.of (E' × E)))
            (B := QReg.of ((sp.Out i × E') × E))
            (SubInstrument.relabel (Equiv.prodAssoc (sp.Out i) E' E).symm))
          fun _ l ↦ by obtain ⟨hEq, _⟩ := l; subst hEq; exact frameComp E (k r))
      let P2 := R.queryStep i E' ℓ'
      let K2 : sp.Result i →
          DSubInstrument ((sp.Out i × E') × R.D)
            (Σ u, QuantumComp₂.Leaf B α u) (fun p ↦ p.1 × R.D) := fun r ↦
        R.run .instruments (k r)
      rw [DSubInstrument.branch_bind_apply P1 K1]
      erw [DSubInstrument.branch_bind_apply P2 K2]
      have hs1 := (P1.isCPTNIFamily.comp_eval (fun r ↦ (K1 r).isCPTNIFamily)
        ⟨QReg.of (B × E), ⟨rfl, a⟩⟩).summable_apply ρ
      have hs2 := (P2.isCPTNIFamily.comp_eval (fun r ↦ (K2 r).isCPTNIFamily)
        ⟨B, ⟨rfl, a⟩⟩).summable_apply (ρ.submatrix
          (fun p : C × R.D ↦ ((p.1, e₁), p.2)) (fun p : C × R.D ↦ ((p.1, e₂), p.2)))
      simp only [LinearMap.comp_apply] at hs1 hs2
      refine (matrix_tsum_apply (fun r ↦ (K1 r).branch ⟨QReg.of (B × E), ⟨rfl, a⟩⟩ (P1.branch r ρ))
          hs1 ((b₁, e₁), d₁) ((b₂, e₂), d₂)).trans
        ((tsum_congr fun r ↦ ?_).trans
          (matrix_tsum_apply (fun r ↦ (K2 r).branch ⟨B, ⟨rfl, a⟩⟩ (P2.branch r _))
            hs2 (b₁, d₁) (b₂, d₂)).symm)
      have hbind : K1 r =
          DSubInstrument.bind ((SubInstrument.relabel (Equiv.prodAssoc (sp.Out i) E' E).symm).frame R.D)
            fun _ ↦ R.run .instruments (frameComp E (k r)) :=
        run_act_bind R _ _
      rw [hbind, DSubInstrument.branch_bind_unit, LinearMap.comp_apply,
        ih r _ b₁ b₂ e₁ e₂ d₁ d₂]
      have hsub : ((((SubInstrument.relabel (Equiv.prodAssoc (sp.Out i) E' E).symm).frame R.D).branch ()
            (P1.branch r ρ)).submatrix
            (fun p : (sp.Out i × E') × R.D ↦ ((p.1, e₁), p.2))
            (fun p : (sp.Out i × E') × R.D ↦ ((p.1, e₂), p.2))) =
          P2.branch r (ρ.submatrix
            (fun p : C × R.D ↦ ((p.1, e₁), p.2))
            (fun p : C × R.D ↦ ((p.1, e₂), p.2))) := by
        ext ⟨⟨o₁, e₁'⟩, z₁⟩ ⟨⟨o₂, e₂'⟩, z₂⟩
        rw [submatrix_apply, SubInstrument.frame_relabel,
          SubInstrument.relabel_branch_apply, submatrix_apply]
        dsimp only [P1, P2, Equiv.prodCongr_symm, Equiv.symm_symm, Equiv.refl_symm,
          Equiv.prodCongr_apply, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.map_apply]
        rw [branch_queryStep_apply, branch_queryStep_apply]
        rfl
      rw [hsub]

theorem run_qcomp_bind (R : QuantumRuntime sp) {A B C : QReg} {α β : Type}
    (x : QComp sp A B α) (k : α → QComp sp B C β) :
    R.run .instruments (x.bind k) =
      (R.run .instruments x).bind fun p ↦
        match p with | ⟨_, ⟨hEq, a⟩⟩ => by subst hEq; exact R.run .instruments (k a) :=
  (R.run_bind .instruments x _).trans (congrArg _ (funext fun ⟨_, ⟨hEq, _⟩⟩ ↦ by subst hEq; rfl))

/-- Running `frameBlock blk E ℓ` on `R` applies `ℓ` on the input, runs `blk` blockwise on each
`(e₁, e₂)`-slice of `E`, and returns on `B × E`. -/
theorem run_frameBlock_branch_apply (R : QuantumRuntime sp) {C B A : QReg} {α : Type}
    (blk : QComp sp C B α) (E : QReg) (ℓ : A ≃ C × E) (a : α)
    (ρ : Matrix (A × R.D) (A × R.D) ℂ) (b₁ b₂ : B) (e₁ e₂ : E) (d₁ d₂ : R.D) :
    ((R.run .instruments (frameBlock blk E ℓ)).branch ⟨QReg.of (B × E), ⟨rfl, a⟩⟩ ρ)
      ((b₁, e₁), d₁) ((b₂, e₂), d₂) =
    ((R.run .instruments blk).branch ⟨B, ⟨rfl, a⟩⟩
      (ρ.submatrix (fun p : C × R.D ↦ (ℓ.symm (p.1, e₁), p.2))
        (fun p : C × R.D ↦ (ℓ.symm (p.1, e₂), p.2)))) (b₁, d₁) (b₂, d₂) := by
  have hrun : R.run .instruments (frameBlock blk E ℓ) =
      DSubInstrument.bind ((SubInstrument.relabel ℓ).frame R.D)
        fun _ ↦ R.run .instruments (frameComp E blk) := by
    unfold frameBlock
    rw [run_qcomp_bind, run_act, DSubInstrument.bind_assoc]
    exact congrArg _ (funext fun _ ↦ DSubInstrument.ret_bind _ _)
  rw [hrun, DSubInstrument.branch_bind_unit, LinearMap.comp_apply,
    run_frameComp_branch_apply R E blk a _ b₁ b₂ e₁ e₂ d₁ d₂]
  have hsub : ((((SubInstrument.relabel ℓ).frame R.D).branch () ρ).submatrix
        (fun p : C × R.D ↦ ((p.1, e₁), p.2)) (fun p : C × R.D ↦ ((p.1, e₂), p.2))) =
      ρ.submatrix (fun p : C × R.D ↦ (ℓ.symm (p.1, e₁), p.2))
        (fun p : C × R.D ↦ (ℓ.symm (p.1, e₂), p.2)) := by
    ext ⟨c₁, z₁⟩ ⟨c₂, z₂⟩
    simp only [submatrix_apply, SubInstrument.frame_relabel,
      SubInstrument.relabel_branch_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
  rw [hsub]

end FrameRun

/-! ## `OnlyPorts` for `layerCore`, `layerBlock`, and `compileMix` -/

section OnlyPortsMix

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]
  [Fintype Z] [DecidableEq Z] [AddCommGroup Z]
  {S M' : Type} {m : ℕ}

theorem onlyPorts_layerCore (L : Hw X Z) (π : Equiv.Perm (X × Z)) (d : Fin m → Bool) :
    OnlyPorts (AllowedPort (S := S) (M' := M') (m := m) L) (layerCore S M' π d) := by
  have hv (c : Fin m → SpongePort) :
      OnlyPorts (AllowedPort (S := S) (M' := M') (m := m) L) (vecCall S M' d c) :=
    onlyPorts_bind ⟨trivial, fun _ ↦ trivial⟩ fun _ ⟨hEq, _⟩ ↦ by subst hEq; exact onlyPorts_act _
  have hb : ∀ {A B C : QReg} {α β : Type}
      {x : QComp (mixSpec X Z S M' m) A B α} {k : α → QComp (mixSpec X Z S M' m) B C β},
      OnlyPorts (AllowedPort L) x → (∀ a, OnlyPorts (AllowedPort L) (k a)) →
      OnlyPorts (AllowedPort L) (x.bind k) := fun hx hk ↦
    onlyPorts_bind hx fun _ ⟨hEq, a⟩ ↦ by subst hEq; exact hk a
  unfold layerCore layerBody
  refine hb ?_ fun _ ↦ onlyPorts_act _
  refine hb (onlyPorts_act _) fun _ ↦ ?_
  refine hb (onlyPorts_act _) fun _ ↦ ?_
  refine hb (hv _) fun _ ↦ ?_
  refine hb (onlyPorts_act _) fun _ ↦ ?_
  refine hb (hv _) fun _ ↦ ?_
  refine hb (onlyPorts_act _) fun _ ↦ ?_
  refine hb (hv _) fun _ ↦ ?_
  refine hb (onlyPorts_act _) fun _ ↦ ?_
  refine hb (onlyPorts_act _) fun _ ↦ ?_
  refine hb (onlyPorts_act _) fun _ ↦ ?_
  refine hb (hv _) fun _ ↦ ?_
  refine hb (onlyPorts_act _) fun _ ↦ ?_
  refine hb (hv _) fun _ ↦ ?_
  refine hb (onlyPorts_act _) fun _ ↦ ?_
  exact hb (hv _) fun _ ↦ onlyPorts_act _

end OnlyPortsMix

section OnlyPortsCompile

open QuantumBridge

variable {S M' : Type} {m n : ℕ}

theorem onlyPorts_compileMixAux (L : Hw X Z) (π : Equiv.Perm (X × Z))
    (signBlock : Fin n → Req → QComp (mixSpec X Z S M' m) U U QuantumGame.Resp)
    (hs : ∀ u r, OnlyPorts (AllowedPort L) (signBlock u r)) {Y : QReg → Type} :
    ∀ {C : QReg} (x : IFreeM (Cmds (spec (Rpm m) n)) Y C),
      OnlyPorts (AllowedPort L) (compileMixAux (S := S) (M' := M') π signBlock x)
  | _, .pure _ => trivial
  | _, .liftBind (.prim _) next => fun b ↦ onlyPorts_compileMixAux L π signBlock hs (next b)
  | _, .liftBind (.query (.direct d) E ℓ) next =>
      onlyPorts_bind (onlyPorts_frameBlock (onlyPorts_layerCore L π d) E ℓ) fun _ ⟨hEq, _⟩ ↦ by
        subst hEq; exact onlyPorts_compileMixAux L π signBlock hs (next ⟨()⟩)
  | _, .liftBind (.query (.sign u r) E ℓ) next =>
      onlyPorts_bind (onlyPorts_frameBlock (hs u r) E ℓ) fun _ ⟨hEq, ans⟩ ↦ by
        subst hEq; exact onlyPorts_compileMixAux L π signBlock hs (next ⟨ans⟩)

theorem onlyPorts_compileMix (L : Hw X Z) (π : Equiv.Perm (X × Z))
    (signBlock : Fin n → Req → QComp (mixSpec X Z S M' m) U U QuantumGame.Resp)
    (hs : ∀ u r, OnlyPorts (AllowedPort L) (signBlock u r)) {α : Type}
    (x : QComp (spec (Rpm m) n) U U α) :
    OnlyPorts (AllowedPort L) (compileMix (S := S) (M' := M') π signBlock x) :=
  onlyPorts_compileMixAux L π signBlock hs x

end OnlyPortsCompile

/-! ## Classical primitives and deterministic execution on `fnMixR` -/

section ClsBlocks

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]
  [Fintype Z] [DecidableEq Z] [AddCommGroup Z]
  {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']
  {m : ℕ}

/-- A `U → U` block is deterministic with output `ans` on `fnMixR t m₀` if from every classical
basis state `b` with `Consistent b.1 t`, it transitions deterministically to a basis state `b'`
with `Consistent b'.1 t` and emits outcome `ans`. -/
def DetOn (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M') {α : Type}
    (blk : QComp (mixSpec X Z S M' m) U U α) (ans : α) : Prop :=
  ∀ b : ClsReg X Z S M', Consistent b.1 t →
    ∃ b' : ClsReg X Z S M', Consistent b'.1 t ∧
      ∀ a : α,
        ((fnMixR (m := m) t m₀).run .instruments blk).branch ⟨U, ⟨rfl, a⟩⟩
          (Matrix.single ((), b) ((), b) 1) =
        if a = ans then Matrix.single ((), b') ((), b') 1 else 0

theorem detOn_pure (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M') {α : Type} (a : α) :
    DetOn (m := m) t m₀ (IFreeM.pure ⟨rfl, a⟩) a := fun b hb ↦ ⟨b, hb, fun a' ↦ by
  erw [QuantumRuntime.run_pure]
  by_cases h : a' = a
  · subst h; simp [DSubInstrument.branch_ret_self]
  · have hne : (⟨U, ⟨rfl, a'⟩⟩ : Σ u, QuantumComp₂.Leaf U α u) ≠ ⟨U, ⟨rfl, a⟩⟩ :=
      fun he ↦ h (by cases he; rfl)
    rw [DSubInstrument.branch_ret_of_ne _ hne]
    simp [h]⟩

theorem detOn_bind {t : (Z → X) × (X → Z) × (X → Z)} {m₀ : Finset S × M'}
    {α β : Type} {x : QComp (mixSpec X Z S M' m) U U α}
    {k : α → QComp (mixSpec X Z S M' m) U U β} {a : α} {c : β}
    (hx : DetOn t m₀ x a) (hk : DetOn t m₀ (k a) c) :
    DetOn t m₀ (x.bind k) c := fun b hb ↦ by
  obtain ⟨b₁, hb₁, hxb⟩ := hx b hb
  obtain ⟨b₂, hb₂, hkb⟩ := hk b₁ hb₁
  refine ⟨b₂, hb₂, fun c' ↦ ?_⟩
  rw [run_qcomp_bind, DSubInstrument.branch_bind_apply]
  rw [tsum_eq_single (⟨U, ⟨rfl, a⟩⟩ : Σ u, QuantumComp₂.Leaf U α u)]
  · simp only [hxb a, ↓reduceIte]
    exact hkb c'
  · rintro ⟨u, ⟨hEq, a'⟩⟩ hp
    subst hEq
    have hne : a' ≠ a := fun h ↦ hp (by subst h; rfl)
    simp only [hxb a', hne, ↓reduceIte, map_zero]

/-- Direct classical `readH` call returning `Option X`. -/
noncomputable def mixReadH (z : Z) (upd : (Finset S × M') → Option X → (Finset S × M')) :
    QComp (mixSpec X Z S M' m) U U (Option X) :=
  IFreeM.liftBind (.query (.inl (.inl (.inl (.inr (.readH z upd))))) U (Equiv.prodPUnit Unit).symm)
    fun r ↦ QuantumComp.bind
      (QComp.act (B := U) (SubInstrument.relabel (Equiv.prodPUnit Unit)))
      fun _ l ↦ by obtain ⟨hEq, _⟩ := l; subst hEq; exact IFreeM.pure ⟨rfl, r.down.1⟩

/-- Direct classical `readK` call returning `Option Z`. -/
noncomputable def mixReadK (x : X) (upd : (Finset S × M') → Option Z → (Finset S × M')) :
    QComp (mixSpec X Z S M' m) U U (Option Z) :=
  IFreeM.liftBind (.query (.inl (.inl (.inl (.inr (.readK x upd))))) U (Equiv.prodPUnit Unit).symm)
    fun r ↦ QuantumComp.bind
      (QComp.act (B := U) (SubInstrument.relabel (Equiv.prodPUnit Unit)))
      fun _ l ↦ by obtain ⟨hEq, _⟩ := l; subst hEq; exact IFreeM.pure ⟨rfl, r.down.1⟩

/-- Direct classical `readK'` call returning `Option Z`. -/
noncomputable def mixReadK' (x : X) (upd : (Finset S × M') → Option Z → (Finset S × M')) :
    QComp (mixSpec X Z S M' m) U U (Option Z) :=
  IFreeM.liftBind (.query (.inl (.inl (.inl (.inr (.readK' x upd))))) U (Equiv.prodPUnit Unit).symm)
    fun r ↦ QuantumComp.bind
      (QComp.act (B := U) (SubInstrument.relabel (Equiv.prodPUnit Unit)))
      fun _ l ↦ by obtain ⟨hEq, _⟩ := l; subst hEq; exact IFreeM.pure ⟨rfl, r.down.1⟩

/-- Direct classical `programH` call returning `Unit`. -/
noncomputable def mixProgH (z : Z) (v : X) : QComp (mixSpec X Z S M' m) U U Unit :=
  IFreeM.liftBind (.query (.inl (.inl (.inr (.programH z v)))) U (Equiv.prodPUnit Unit).symm)
    fun _ ↦ QuantumComp.bind
      (QComp.act (B := U) (SubInstrument.relabel (Equiv.prodPUnit Unit)))
      fun _ l ↦ by obtain ⟨hEq, _⟩ := l; subst hEq; exact IFreeM.pure ⟨rfl, ()⟩

/-- Direct classical `programK` call returning `Unit`. -/
noncomputable def mixProgK (x : X) (v : Z) : QComp (mixSpec X Z S M' m) U U Unit :=
  IFreeM.liftBind (.query (.inl (.inl (.inr (.programK x v)))) U (Equiv.prodPUnit Unit).symm)
    fun _ ↦ QuantumComp.bind
      (QComp.act (B := U) (SubInstrument.relabel (Equiv.prodPUnit Unit)))
      fun _ l ↦ by obtain ⟨hEq, _⟩ := l; subst hEq; exact IFreeM.pure ⟨rfl, ()⟩

/-- Direct classical `programK'` call returning `Unit`. -/
noncomputable def mixProgK' (x : X) (v : Z) : QComp (mixSpec X Z S M' m) U U Unit :=
  IFreeM.liftBind (.query (.inl (.inl (.inr (.programK' x v)))) U (Equiv.prodPUnit Unit).symm)
    fun _ ↦ QuantumComp.bind
      (QComp.act (B := U) (SubInstrument.relabel (Equiv.prodPUnit Unit)))
      fun _ l ↦ by obtain ⟨hEq, _⟩ := l; subst hEq; exact IFreeM.pure ⟨rfl, ()⟩

/-- Direct classical `rec` call recording `T : Finset S` and returning `Unit`. -/
noncomputable def mixRec (T : Finset S) : QComp (mixSpec X Z S M' m) U U Unit :=
  IFreeM.liftBind (.query (.inl (.inr T)) U (Equiv.prodPUnit Unit).symm)
    fun _ ↦ QuantumComp.bind
      (QComp.act (B := U) (SubInstrument.relabel (Equiv.prodPUnit Unit)))
      fun _ l ↦ by obtain ⟨hEq, _⟩ := l; subst hEq; exact IFreeM.pure ⟨rfl, ()⟩

/-- Direct classical `rec ∅` call returning the recorded coordinate set `Finset S`. -/
noncomputable def mixReadRec : QComp (mixSpec X Z S M' m) U U (Finset S) :=
  IFreeM.liftBind (.query (.inl (.inr (∅ : Finset S))) U (Equiv.prodPUnit Unit).symm)
    fun r ↦ QuantumComp.bind
      (QComp.act (B := U) (SubInstrument.relabel (Equiv.prodPUnit Unit)))
      fun _ l ↦ by obtain ⟨hEq, _⟩ := l; subst hEq; exact IFreeM.pure ⟨rfl, r.down.1⟩

/-- Label-tracking strengthening of `DetOn`: additionally asserts `b'.2.1 = b.2.1 ∪ Δ`. -/
def DetOnLabel (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M') {α : Type}
    (blk : QComp (mixSpec X Z S M' m) U U α) (ans : α) (Δ : Finset S) : Prop :=
  ∀ b : ClsReg X Z S M', Consistent b.1 t →
    ∃ b' : ClsReg X Z S M', Consistent b'.1 t ∧ b'.2.1 = b.2.1 ∪ Δ ∧
      ∀ a : α,
        ((fnMixR (m := m) t m₀).run .instruments blk).branch ⟨U, ⟨rfl, a⟩⟩
          (Matrix.single ((), b) ((), b) 1) =
        if a = ans then Matrix.single ((), b') ((), b') 1 else 0

theorem DetOnLabel.toDetOn {t : (Z → X) × (X → Z) × (X → Z)} {m₀ : Finset S × M'} {α : Type}
    {blk : QComp (mixSpec X Z S M' m) U U α} {ans : α} {Δ : Finset S}
    (h : DetOnLabel t m₀ blk ans Δ) : DetOn t m₀ blk ans :=
  fun b hb ↦ let ⟨b', hb', _, hdet⟩ := h b hb; ⟨b', hb', hdet⟩

theorem detOnLabel_pure (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M') {α : Type} (a : α) :
    DetOnLabel (m := m) t m₀ (IFreeM.pure ⟨rfl, a⟩) a ∅ := fun b hb ↦ by
  refine ⟨b, hb, by simp, fun a' ↦ ?_⟩
  erw [QuantumRuntime.run_pure]
  by_cases ha : a' = a
  · subst ha; simp [DSubInstrument.branch_ret_self]
  · have hne : (⟨U, ⟨rfl, a'⟩⟩ : Σ u, QuantumComp₂.Leaf U α u) ≠ ⟨U, ⟨rfl, a⟩⟩ :=
      fun he ↦ ha (by cases he; rfl)
    rw [DSubInstrument.branch_ret_of_ne _ hne]; simp [ha]

theorem detOnLabel_bind {t : (Z → X) × (X → Z) × (X → Z)} {m₀ : Finset S × M'}
    {α β : Type} {x : QComp (mixSpec X Z S M' m) U U α}
    {k : α → QComp (mixSpec X Z S M' m) U U β} {a : α} {c : β} {Δ₁ Δ₂ : Finset S}
    (hx : DetOnLabel t m₀ x a Δ₁) (hk : DetOnLabel t m₀ (k a) c Δ₂) :
    DetOnLabel t m₀ (x.bind k) c (Δ₁ ∪ Δ₂) := fun b hb ↦ by
  obtain ⟨b₁, hb₁, hlab₁, hxb⟩ := hx b hb
  obtain ⟨b₂, hb₂, hlab₂, hkb⟩ := hk b₁ hb₁
  refine ⟨b₂, hb₂, by rw [hlab₂, hlab₁, Finset.union_assoc], fun c' ↦ ?_⟩
  rw [run_qcomp_bind, DSubInstrument.branch_bind_apply]
  rw [tsum_eq_single (⟨U, ⟨rfl, a⟩⟩ : Σ u, QuantumComp₂.Leaf U α u)]
  · simp only [hxb a, ↓reduceIte]; exact hkb c'
  · rintro ⟨u, ⟨hEq, a'⟩⟩ hp; subst hEq
    have hne : a' ≠ a := fun h ↦ hp (by subst h; rfl)
    simp only [hxb a', hne, ↓reduceIte, map_zero]

/-- Shared evaluation helper for a single deterministic classical step wrapped as a
`queryStep` on `U` followed by `relabel (prodPUnit Unit)` and `pure (out r)`. -/
private theorem detOn_cls_aux {R α : Type} (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (step : SubInstrument (U × ClsReg X Z S M') (U × ClsReg X Z S M') R)
    (qs : SubInstrument (U × ClsReg X Z S M') ((U × U) × ClsReg X Z S M') R)
    (K : R → Matrix (U × ClsReg X Z S M') (U × ClsReg X Z S M') ℂ)
    (res : ClsReg X Z S M' → R) (next : ClsReg X Z S M' → ClsReg X Z S M')
    (hqs_branch : ∀ r, qs.branch r =
      (SubInstrument.relabel (queryEquivOut U (ClsReg X Z S M') U)).branch () ∘ₗ
        ((step.frame U).branch r) ∘ₗ
          (SubInstrument.relabel (queryEquivIn (Equiv.prodPUnit Unit).symm (ClsReg X Z S M'))).branch ())
    (hstep : ∀ r, step.branch r = MatrixMap.conj (K r))
    (hK : ∀ r b' b, K r ((), b') ((), b) = if res b = r ∧ b' = next b then 1 else 0)
    (out : R → α) (ans : α)
    (hout : ∀ b, Consistent b.1 t → out (res b) = ans)
    (hnext : ∀ b, Consistent b.1 t → Consistent (next b).1 t)
    (blk : QComp (mixSpec X Z S M' m) U U α)
    (hrun : (fnMixR (m := m) t m₀).run .instruments blk =
      DSubInstrument.bind qs fun r ↦ DSubInstrument.bind
        ((SubInstrument.relabel (Equiv.prodPUnit Unit)).frame (ClsReg X Z S M'))
        fun _ ↦ DSubInstrument.ret
          (fun p : Σ u, QuantumComp₂.Leaf U α u ↦ p.1 × ClsReg X Z S M') ⟨U, ⟨rfl, out r⟩⟩) :
    ∀ b : ClsReg X Z S M', Consistent b.1 t →
      Consistent (next b).1 t ∧
      ∀ a : α,
        ((fnMixR (m := m) t m₀).run .instruments blk).branch ⟨U, ⟨rfl, a⟩⟩
          (Matrix.single ((), b) ((), b) 1) =
        if a = ans then Matrix.single ((), next b) ((), next b) 1 else 0 := fun b hb ↦ by
  refine ⟨hnext b hb, fun a ↦ ?_⟩
  rw [hrun, DSubInstrument.branch_bind_apply]
  have hqs (r : R) :
      qs.branch r (Matrix.single ((), b) ((), b) 1) =
        if res b = r then Matrix.single (((), ()), next b) (((), ()), next b) 1 else 0 := by
    ext ⟨⟨o₁, v₁⟩, b₁⟩ ⟨⟨o₂, v₂⟩, b₂⟩
    have ho₁ : o₁ = () := Subsingleton.elim _ _; subst ho₁
    have hv₁ : v₁ = () := Subsingleton.elim _ _; subst hv₁
    have ho₂ : o₂ = () := Subsingleton.elim _ _; subst ho₂
    have hv₂ : v₂ = () := Subsingleton.elim _ _; subst hv₂
    have hqOut (c : ClsReg X Z S M') :
        (queryEquivOut U (ClsReg X Z S M') U).symm (((), ()), c) = (((), c), ()) := rfl
    have hqIn (p : U × ClsReg X Z S M') :
        (queryEquivIn (Equiv.prodPUnit Unit).symm (ClsReg X Z S M')).symm (p, ()) = ((), p.2) := by
      rcases p with ⟨⟨⟩, _⟩; rfl
    rw [hqs_branch r, LinearMap.comp_apply, LinearMap.comp_apply, SubInstrument.relabel_branch_apply,
      submatrix_apply, DSubInstrument.branch_frame_apply, MatrixMap.amplify_apply,
      SubInstrument.relabel_branch_apply, submatrix_submatrix, hstep r]
    simp only [hqOut, Function.comp_apply, hqIn, MatrixMap.conj_apply, Matrix.mul_apply,
      conjTranspose_apply, submatrix_apply, Matrix.single_apply]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    have hinner (x : ClsReg X Z S M') :
        (∑ y : U × ClsReg X Z S M',
          K r ((), b₁) y *
            if ((), b) = ((), y.2) ∧ ((), b) = ((), x) then (1 : ℂ) else 0) =
        K r ((), b₁) ((), b) * (if b = x then 1 else 0) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_unique]
      rw [Finset.sum_eq_single b (fun y _ hy ↦ by simp [Ne.symm hy]) (by simp)]
      simp
    simp_rw [hinner]
    rw [Finset.sum_eq_single b (fun x _ hx ↦ by simp [Ne.symm hx]) (by simp)]
    simp only [↓reduceIte, mul_one, hK]
    by_cases hr : res b = r
    · by_cases h1' : b₁ = next b <;> by_cases h2' : b₂ = next b <;> simp [hr, h1', h2', eq_comm]
    · simp [hr]
  rw [tsum_eq_single (res b)]
  · rw [hqs (res b)]
    simp only [↓reduceIte]
    rw [DSubInstrument.branch_bind_unit, LinearMap.comp_apply]
    have hrel : (((SubInstrument.relabel (Equiv.prodPUnit Unit)).frame (ClsReg X Z S M')).branch ()
        (Matrix.single (((), ()), next b) (((), ()), next b) 1)) =
        Matrix.single ((), next b) ((), next b) 1 := by
      ext ⟨u₁, b₁⟩ ⟨u₂, b₂⟩
      have hu₁ : u₁ = () := Subsingleton.elim _ _; subst hu₁
      have hu₂ : u₂ = () := Subsingleton.elim _ _; subst hu₂
      simp [SubInstrument.frame_relabel, SubInstrument.relabel_branch_apply, Matrix.single_apply]
    rw [hrel, hout b hb]
    by_cases ha : a = ans
    · subst ha
      simp [DSubInstrument.branch_ret_self]
    · have hne : (⟨U, ⟨rfl, a⟩⟩ : Σ u, QuantumComp₂.Leaf U α u) ≠ ⟨U, ⟨rfl, ans⟩⟩ :=
        fun h ↦ ha (by cases h; rfl)
      rw [DSubInstrument.branch_ret_of_ne _ hne, ite_eq_right (fun h ↦ absurd h ha)]; rfl
  · intro r hr
    rw [hqs r, ite_eq_right (fun h ↦ hr h.symm), map_zero]

private theorem queryStep_cls_branch (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (i : (mixSpec X Z S M' m).Port)
    (hiIn : (mixSpec X Z S M' m).In i = U)
    (r : (mixSpec X Z S M' m).Result i) :
    ((fnMixR (m := m) t m₀).queryStep (A := U) i U (by rw [hiIn]; exact (Equiv.prodPUnit Unit).symm)).branch r =
      (SubInstrument.relabel (queryEquivOut ((mixSpec X Z S M' m).Out i) (ClsReg X Z S M') U)).branch () ∘ₗ
        ((((fnMixR (m := m) t m₀).step i).frame U).branch r) ∘ₗ
          (SubInstrument.relabel (queryEquivIn (by rw [hiIn]; exact (Equiv.prodPUnit Unit).symm)
            (ClsReg X Z S M'))).branch () := by
  rw [QuantumRuntime.queryStep, SubInstrument.bind, DSubInstrument.branch_bind_unit,
    DSubInstrument.branch_bind_bind_unit_ret, LinearMap.comp_assoc]

private theorem run_relabel_pure {α : Type} (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (v : α) :
    (fnMixR (m := m) t m₀).run .instruments
      (QuantumComp.bind (Y := QuantumComp₂.Leaf U α)
        (QComp.act (A := QReg.of (Unit × Unit)) (B := U) (SubInstrument.relabel (Equiv.prodPUnit Unit)))
        fun _ l ↦ by obtain ⟨hEq, _⟩ := l; subst hEq; exact IFreeM.pure ⟨rfl, v⟩) =
    DSubInstrument.bind ((SubInstrument.relabel (Equiv.prodPUnit Unit)).frame (ClsReg X Z S M'))
      fun _ ↦ DSubInstrument.ret
        (fun p : Σ u, QuantumComp₂.Leaf U α u ↦ p.1 × ClsReg X Z S M') ⟨U, ⟨rfl, v⟩⟩ :=
  (run_act_bind (fnMixR (m := m) t m₀) (A := QReg.of (Unit × Unit)) (B := U)
    (SubInstrument.relabel (Equiv.prodPUnit Unit)) _).trans
    (congrArg _ (funext fun _ ↦ QuantumRuntime.run_pure (fnMixR (m := m) t m₀) .instruments _))

private theorem run_query_cls (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (i : (mixSpec X Z S M' m).Port)
    (ℓ : U.carrier ≃ ((mixSpec X Z S M' m).In i).carrier × U.carrier)
    {Y : QReg → Type}
    (k : ULift ((mixSpec X Z S M' m).Result i) →
      QuantumComp LocalSig.instruments (mixSpec X Z S M' m) Y (QReg.of ((mixSpec X Z S M' m).Out i × U))) :
    (fnMixR (m := m) t m₀).run .instruments (IFreeM.liftBind (.query i U ℓ) k) =
      DSubInstrument.bind ((fnMixR (m := m) t m₀).queryStep i U ℓ)
        fun r ↦ (fnMixR (m := m) t m₀).run .instruments (k ⟨r⟩) :=
  QuantumRuntime.run_queryBind (fnMixR (m := m) t m₀) .instruments i U ℓ (fun r ↦ k ⟨r⟩)

private theorem detClsKraus_apply_ite {B R : Type} {dB : DecidableEq B} {dR : DecidableEq R}
    (res : B → R) (next : B → B) (r : R) (b' b : B) [Decidable (res b = r ∧ b' = next b)] :
    @detClsKraus B R dB dR res next r ((), b') ((), b) =
      if res b = r ∧ b' = next b then 1 else 0 := by
  simp only [detClsKraus, kroneckerMap_apply, Matrix.one_apply, of_apply, ↓reduceIte, one_mul]
  by_cases h : res b = r ∧ b' = next b <;> simp [h]

theorem run_mixReadRec_on_single (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (b : ClsReg X Z S M') (a : Finset S) :
    ((fnMixR (m := m) t m₀).run .instruments mixReadRec).branch ⟨U, ⟨rfl, a⟩⟩
        (Matrix.single ((), b) ((), b) 1) =
      if a = b.2.1 then Matrix.single ((), b) ((), b) 1 else 0 := by
  let i : (mixSpec X Z S M' m).Port := .inl (.inr (∅ : Finset S))
  let st : SubInstrument (U × ClsReg X Z S M') (U × ClsReg X Z S M') (Finset S × M') :=
    (fnMixR (m := m) t m₀).step i
  let qs : SubInstrument (U × ClsReg X Z S M') ((U × U) × ClsReg X Z S M') (Finset S × M') :=
    (fnMixR (m := m) t m₀).queryStep (A := U) i U (Equiv.prodPUnit Unit).symm
  let K : (Finset S × M') → Matrix (U × ClsReg X Z S M') (U × ClsReg X Z S M') ℂ :=
    fnMixKraus t i
  have hrun : (fnMixR (m := m) t m₀).run .instruments mixReadRec =
      DSubInstrument.bind qs
        fun r ↦ DSubInstrument.bind ((SubInstrument.relabel (Equiv.prodPUnit Unit)).frame (ClsReg X Z S M'))
          fun _ ↦ DSubInstrument.ret (fun p : Σ u, QuantumComp₂.Leaf U (Finset S) u ↦ p.1 × ClsReg X Z S M')
            ⟨U, ⟨rfl, r.1⟩⟩ :=
    (run_query_cls t m₀ i (Equiv.prodPUnit Unit).symm _).trans
      (congrArg _ (funext fun r ↦ run_relabel_pure t m₀ r.1))
  have hqs (r : Finset S × M') :
      qs.branch r (Matrix.single ((), b) ((), b) 1) =
        if b.2 = r then Matrix.single (((), ()), b) (((), ()), b) 1 else 0 := by
    have hqb : qs.branch r =
        (SubInstrument.relabel (queryEquivOut U (ClsReg X Z S M') U)).branch () ∘ₗ
          ((st.frame U).branch r) ∘ₗ
            (SubInstrument.relabel (queryEquivIn (Equiv.prodPUnit Unit).symm (ClsReg X Z S M'))).branch () :=
      queryStep_cls_branch t m₀ i rfl r
    have hst : st.branch r = MatrixMap.conj (K r) := fnMixR_branch t m₀ i r
    ext ⟨⟨o₁, v₁⟩, b₁⟩ ⟨⟨o₂, v₂⟩, b₂⟩
    have ho₁ : o₁ = () := Subsingleton.elim _ _; subst ho₁
    have hv₁ : v₁ = () := Subsingleton.elim _ _; subst hv₁
    have ho₂ : o₂ = () := Subsingleton.elim _ _; subst ho₂
    have hv₂ : v₂ = () := Subsingleton.elim _ _; subst hv₂
    have hqOut (c : ClsReg X Z S M') :
        (queryEquivOut U (ClsReg X Z S M') U).symm (((), ()), c) = (((), c), ()) := rfl
    have hqIn (p : U × ClsReg X Z S M') :
        (queryEquivIn (Equiv.prodPUnit Unit).symm (ClsReg X Z S M')).symm (p, ()) = ((), p.2) := by
      rcases p with ⟨⟨⟩, _⟩; rfl
    rw [hqb, LinearMap.comp_apply, LinearMap.comp_apply, SubInstrument.relabel_branch_apply,
      submatrix_apply, DSubInstrument.branch_frame_apply, MatrixMap.amplify_apply,
      SubInstrument.relabel_branch_apply, submatrix_submatrix, hst]
    simp only [hqOut, Function.comp_apply, hqIn, MatrixMap.conj_apply, Matrix.mul_apply,
      conjTranspose_apply, submatrix_apply, Matrix.single_apply]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    have hinner (x : ClsReg X Z S M') :
        (∑ y : U × ClsReg X Z S M',
          K r ((), b₁) y *
            if ((), b) = ((), y.2) ∧ ((), b) = ((), x) then (1 : ℂ) else 0) =
        K r ((), b₁) ((), b) * (if b = x then 1 else 0) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_unique]
      rw [Finset.sum_eq_single b (fun y _ hy ↦ by simp [Ne.symm hy]) (by simp)]
      simp
    simp_rw [hinner]
    rw [Finset.sum_eq_single b (fun x _ hx ↦ by simp [Ne.symm hx]) (by simp)]
    have hK (c' c : ClsReg X Z S M') :
        K r ((), c') ((), c) = if c.2 = r ∧ c' = (c.1, (c.2.1 ∪ ∅, c.2.2)) then 1 else 0 :=
      detClsKraus_apply_ite _ _ r c' c
    simp only [↓reduceIte, mul_one, hK, Finset.union_empty]
    by_cases hr : b.2 = r
    · subst hr
      by_cases h1' : b₁ = b <;> by_cases h2' : b₂ = b
      · subst h1'; subst h2'; simp
      · subst h1'; simp [h2', Ne.symm h2']
      · subst h2'; simp [h1', Ne.symm h1']
      · simp [h1', h2', Ne.symm h1', Ne.symm h2']
    · simp [hr]
  rw [hrun, DSubInstrument.branch_bind_apply]
  rw [tsum_eq_single b.2]
  · rw [hqs b.2]
    simp only [↓reduceIte]
    rw [DSubInstrument.branch_bind_unit, LinearMap.comp_apply]
    have hrel : (((SubInstrument.relabel (Equiv.prodPUnit Unit)).frame (ClsReg X Z S M')).branch ()
        (Matrix.single (((), ()), b) (((), ()), b) 1)) = Matrix.single ((), b) ((), b) 1 := by
      ext ⟨u₁, b₁⟩ ⟨u₂, b₂⟩
      have hu₁ : u₁ = () := Subsingleton.elim _ _; subst hu₁
      have hu₂ : u₂ = () := Subsingleton.elim _ _; subst hu₂
      simp [SubInstrument.frame_relabel, SubInstrument.relabel_branch_apply, Matrix.single_apply]
    rw [hrel]
    by_cases ha : a = b.2.1
    · subst ha; simp [DSubInstrument.branch_ret_self]
    · have hne : (⟨U, ⟨rfl, a⟩⟩ : Σ u, QuantumComp₂.Leaf U (Finset S) u) ≠ ⟨U, ⟨rfl, b.2.1⟩⟩ :=
        fun h ↦ ha (by cases h; rfl)
      rw [DSubInstrument.branch_ret_of_ne _ hne, ite_eq_right (fun h ↦ absurd h ha)]; rfl
  · intro r hr; rw [hqs r, ite_eq_right (fun h ↦ hr h.symm), map_zero]

theorem detOnLabel_mixReadH (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (z : Z) (upd : (Finset S × M') → Option X → (Finset S × M'))
    (hupd : ∀ m' o, (upd m' o).1 = m'.1) :
    DetOnLabel (m := m) t m₀ (mixReadH z upd) (some (t.1 z)) ∅ := fun b hb ↦ by
  let i : (mixSpec X Z S M' m).Port := .inl (.inl (.inl (.inr (.readH z upd))))
  have h := detOn_cls_aux t m₀ ((fnMixR (m := m) t m₀).step i)
    ((fnMixR (m := m) t m₀).queryStep i U (Equiv.prodPUnit Unit).symm)
    (fnMixKraus t i)
    (fun b' ↦ (some ((overwrite b'.1 t).1 z), b'.2))
    (fun b' ↦ (b'.1, upd b'.2 (some ((overwrite b'.1 t).1 z))))
    (fun r ↦ queryStep_cls_branch t m₀ i rfl r)
    (fun r ↦ fnMixR_branch t m₀ i r)
    (fun r b' b ↦ by dsimp only [i, fnMixKraus]; exact detClsKraus_apply_ite _ _ r b' b)
    Prod.fst (some (t.1 z)) (fun b hb ↦ by change some ((overwrite b.1 t).1 z) = _; rw [hb])
    (fun _ hb ↦ hb) (mixReadH z upd)
    ((run_query_cls t m₀ i (Equiv.prodPUnit Unit).symm _).trans
      (congrArg _ (funext fun r ↦ run_relabel_pure t m₀ r.1))) b hb
  exact ⟨_, h.1, by simp [hupd], h.2⟩

theorem detOn_mixReadH (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (z : Z) (upd : (Finset S × M') → Option X → (Finset S × M')) :
    DetOn (m := m) t m₀ (mixReadH z upd) (some (t.1 z)) := fun b hb ↦ by
  let i : (mixSpec X Z S M' m).Port := .inl (.inl (.inl (.inr (.readH z upd))))
  have h := detOn_cls_aux t m₀ ((fnMixR (m := m) t m₀).step i)
    ((fnMixR (m := m) t m₀).queryStep i U (Equiv.prodPUnit Unit).symm)
    (fnMixKraus t i)
    (fun b' ↦ (some ((overwrite b'.1 t).1 z), b'.2))
    (fun b' ↦ (b'.1, upd b'.2 (some ((overwrite b'.1 t).1 z))))
    (fun r ↦ queryStep_cls_branch t m₀ i rfl r)
    (fun r ↦ fnMixR_branch t m₀ i r)
    (fun r b' b ↦ by dsimp only [i, fnMixKraus]; exact detClsKraus_apply_ite _ _ r b' b)
    Prod.fst (some (t.1 z)) (fun b hb ↦ by change some ((overwrite b.1 t).1 z) = _; rw [hb])
    (fun _ hb ↦ hb) (mixReadH z upd)
    ((run_query_cls t m₀ i (Equiv.prodPUnit Unit).symm _).trans
      (congrArg _ (funext fun r ↦ run_relabel_pure t m₀ r.1))) b hb
  exact ⟨_, h.1, h.2⟩

theorem detOnLabel_mixReadK (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (x : X) (upd : (Finset S × M') → Option Z → (Finset S × M'))
    (hupd : ∀ m' o, (upd m' o).1 = m'.1) :
    DetOnLabel (m := m) t m₀ (mixReadK x upd) (some (t.2.1 x)) ∅ := fun b hb ↦ by
  let i : (mixSpec X Z S M' m).Port := .inl (.inl (.inl (.inr (.readK x upd))))
  have h := detOn_cls_aux t m₀ ((fnMixR (m := m) t m₀).step i)
    ((fnMixR (m := m) t m₀).queryStep i U (Equiv.prodPUnit Unit).symm)
    (fnMixKraus t i)
    (fun b' ↦ (some ((overwrite b'.1 t).2.1 x), b'.2))
    (fun b' ↦ (b'.1, upd b'.2 (some ((overwrite b'.1 t).2.1 x))))
    (fun r ↦ queryStep_cls_branch t m₀ i rfl r)
    (fun r ↦ fnMixR_branch t m₀ i r)
    (fun r b' b ↦ by dsimp only [i, fnMixKraus]; exact detClsKraus_apply_ite _ _ r b' b)
    Prod.fst (some (t.2.1 x)) (fun b hb ↦ by change some ((overwrite b.1 t).2.1 x) = _; rw [hb])
    (fun _ hb ↦ hb) (mixReadK x upd)
    ((run_query_cls t m₀ i (Equiv.prodPUnit Unit).symm _).trans
      (congrArg _ (funext fun r ↦ run_relabel_pure t m₀ r.1))) b hb
  exact ⟨_, h.1, by simp [hupd], h.2⟩

theorem detOn_mixReadK (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (x : X) (upd : (Finset S × M') → Option Z → (Finset S × M')) :
    DetOn (m := m) t m₀ (mixReadK x upd) (some (t.2.1 x)) := fun b hb ↦ by
  let i : (mixSpec X Z S M' m).Port := .inl (.inl (.inl (.inr (.readK x upd))))
  have h := detOn_cls_aux t m₀ ((fnMixR (m := m) t m₀).step i)
    ((fnMixR (m := m) t m₀).queryStep i U (Equiv.prodPUnit Unit).symm)
    (fnMixKraus t i)
    (fun b' ↦ (some ((overwrite b'.1 t).2.1 x), b'.2))
    (fun b' ↦ (b'.1, upd b'.2 (some ((overwrite b'.1 t).2.1 x))))
    (fun r ↦ queryStep_cls_branch t m₀ i rfl r)
    (fun r ↦ fnMixR_branch t m₀ i r)
    (fun r b' b ↦ by dsimp only [i, fnMixKraus]; exact detClsKraus_apply_ite _ _ r b' b)
    Prod.fst (some (t.2.1 x)) (fun b hb ↦ by change some ((overwrite b.1 t).2.1 x) = _; rw [hb])
    (fun _ hb ↦ hb) (mixReadK x upd)
    ((run_query_cls t m₀ i (Equiv.prodPUnit Unit).symm _).trans
      (congrArg _ (funext fun r ↦ run_relabel_pure t m₀ r.1))) b hb
  exact ⟨_, h.1, h.2⟩

theorem detOnLabel_mixReadK' (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (x : X) (upd : (Finset S × M') → Option Z → (Finset S × M'))
    (hupd : ∀ m' o, (upd m' o).1 = m'.1) :
    DetOnLabel (m := m) t m₀ (mixReadK' x upd) (some (t.2.2 x)) ∅ := fun b hb ↦ by
  let i : (mixSpec X Z S M' m).Port := .inl (.inl (.inl (.inr (.readK' x upd))))
  have h := detOn_cls_aux t m₀ ((fnMixR (m := m) t m₀).step i)
    ((fnMixR (m := m) t m₀).queryStep i U (Equiv.prodPUnit Unit).symm)
    (fnMixKraus t i)
    (fun b' ↦ (some ((overwrite b'.1 t).2.2 x), b'.2))
    (fun b' ↦ (b'.1, upd b'.2 (some ((overwrite b'.1 t).2.2 x))))
    (fun r ↦ queryStep_cls_branch t m₀ i rfl r)
    (fun r ↦ fnMixR_branch t m₀ i r)
    (fun r b' b ↦ by dsimp only [i, fnMixKraus]; exact detClsKraus_apply_ite _ _ r b' b)
    Prod.fst (some (t.2.2 x)) (fun b hb ↦ by change some ((overwrite b.1 t).2.2 x) = _; rw [hb])
    (fun _ hb ↦ hb) (mixReadK' x upd)
    ((run_query_cls t m₀ i (Equiv.prodPUnit Unit).symm _).trans
      (congrArg _ (funext fun r ↦ run_relabel_pure t m₀ r.1))) b hb
  exact ⟨_, h.1, by simp [hupd], h.2⟩

theorem detOn_mixReadK' (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (x : X) (upd : (Finset S × M') → Option Z → (Finset S × M')) :
    DetOn (m := m) t m₀ (mixReadK' x upd) (some (t.2.2 x)) := fun b hb ↦ by
  let i : (mixSpec X Z S M' m).Port := .inl (.inl (.inl (.inr (.readK' x upd))))
  have h := detOn_cls_aux t m₀ ((fnMixR (m := m) t m₀).step i)
    ((fnMixR (m := m) t m₀).queryStep i U (Equiv.prodPUnit Unit).symm)
    (fnMixKraus t i)
    (fun b' ↦ (some ((overwrite b'.1 t).2.2 x), b'.2))
    (fun b' ↦ (b'.1, upd b'.2 (some ((overwrite b'.1 t).2.2 x))))
    (fun r ↦ queryStep_cls_branch t m₀ i rfl r)
    (fun r ↦ fnMixR_branch t m₀ i r)
    (fun r b' b ↦ by dsimp only [i, fnMixKraus]; exact detClsKraus_apply_ite _ _ r b' b)
    Prod.fst (some (t.2.2 x)) (fun b hb ↦ by change some ((overwrite b.1 t).2.2 x) = _; rw [hb])
    (fun _ hb ↦ hb) (mixReadK' x upd)
    ((run_query_cls t m₀ i (Equiv.prodPUnit Unit).symm _).trans
      (congrArg _ (funext fun r ↦ run_relabel_pure t m₀ r.1))) b hb
  exact ⟨_, h.1, h.2⟩

theorem detOnLabel_mixProgH (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (z : Z) (v : X) (hv : t.1 z = v) :
    DetOnLabel (m := m) t m₀ (mixProgH z v) () ∅ := fun b hb ↦ by
  let i : (mixSpec X Z S M' m).Port := .inl (.inl (.inr (.programH z v)))
  have h := detOn_cls_aux t m₀ ((fnMixR (m := m) t m₀).step i)
    ((fnMixR (m := m) t m₀).queryStep i U (Equiv.prodPUnit Unit).symm)
    (fnMixKraus t i)
    (fun b' ↦ ((none : Option X), b'.1.1 z))
    (fun b' ↦ ((Function.update b'.1.1 z (some v), b'.1.2.1, b'.1.2.2), b'.2))
    (fun r ↦ queryStep_cls_branch t m₀ i rfl r)
    (fun r ↦ fnMixR_branch t m₀ i r)
    (fun r b' b ↦ by dsimp only [i, fnMixKraus]; exact detClsKraus_apply_ite _ _ r b' b)
    (fun _ ↦ ()) () (fun _ _ ↦ rfl)
    (fun b hb ↦ by
      have hb1 : (overwrite b.1 t).1 = t.1 := congrArg Prod.fst hb
      have hb2 : (overwrite b.1 t).2.1 = t.2.1 := congrArg (fun p ↦ p.2.1) hb
      have hb3 : (overwrite b.1 t).2.2 = t.2.2 := congrArg (fun p ↦ p.2.2) hb
      refine Prod.ext (funext fun z' ↦ ?_) (Prod.ext hb2 hb3)
      by_cases hz : z' = z
      · subst hz; simp [overwrite, hv]
      · simpa [overwrite, Function.update_of_ne hz] using congrFun hb1 z')
    (mixProgH z v)
    ((run_query_cls t m₀ i (Equiv.prodPUnit Unit).symm _).trans
      (congrArg _ (funext fun _ ↦ run_relabel_pure t m₀ ()))) b hb
  exact ⟨_, h.1, by simp, h.2⟩

theorem detOn_mixProgH (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (z : Z) (v : X) (hv : t.1 z = v) :
    DetOn (m := m) t m₀ (mixProgH z v) () :=
  (detOnLabel_mixProgH t m₀ z v hv).toDetOn

theorem detOnLabel_mixProgK (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (x : X) (v : Z) (hv : t.2.1 x = v) :
    DetOnLabel (m := m) t m₀ (mixProgK x v) () ∅ := fun b hb ↦ by
  let i : (mixSpec X Z S M' m).Port := .inl (.inl (.inr (.programK x v)))
  have h := detOn_cls_aux t m₀ ((fnMixR (m := m) t m₀).step i)
    ((fnMixR (m := m) t m₀).queryStep i U (Equiv.prodPUnit Unit).symm)
    (fnMixKraus t i)
    (fun b' ↦ ((none : Option Z), b'.1.2.1 x))
    (fun b' ↦ ((b'.1.1, Function.update b'.1.2.1 x (some v), b'.1.2.2), b'.2))
    (fun r ↦ queryStep_cls_branch t m₀ i rfl r)
    (fun r ↦ fnMixR_branch t m₀ i r)
    (fun r b' b ↦ by dsimp only [i, fnMixKraus]; exact detClsKraus_apply_ite _ _ r b' b)
    (fun _ ↦ ()) () (fun _ _ ↦ rfl)
    (fun b hb ↦ by
      have hb1 : (overwrite b.1 t).1 = t.1 := congrArg Prod.fst hb
      have hb2 : (overwrite b.1 t).2.1 = t.2.1 := congrArg (fun p ↦ p.2.1) hb
      have hb3 : (overwrite b.1 t).2.2 = t.2.2 := congrArg (fun p ↦ p.2.2) hb
      refine Prod.ext hb1 (Prod.ext (funext fun x' ↦ ?_) hb3)
      by_cases hx : x' = x
      · subst hx; simp [overwrite, hv]
      · simpa [overwrite, Function.update_of_ne hx] using congrFun hb2 x')
    (mixProgK x v)
    ((run_query_cls t m₀ i (Equiv.prodPUnit Unit).symm _).trans
      (congrArg _ (funext fun _ ↦ run_relabel_pure t m₀ ()))) b hb
  exact ⟨_, h.1, by simp, h.2⟩

theorem detOn_mixProgK (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (x : X) (v : Z) (hv : t.2.1 x = v) :
    DetOn (m := m) t m₀ (mixProgK x v) () :=
  (detOnLabel_mixProgK t m₀ x v hv).toDetOn

theorem detOnLabel_mixProgK' (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (x : X) (v : Z) (hv : t.2.2 x = v) :
    DetOnLabel (m := m) t m₀ (mixProgK' x v) () ∅ := fun b hb ↦ by
  let i : (mixSpec X Z S M' m).Port := .inl (.inl (.inr (.programK' x v)))
  have h := detOn_cls_aux t m₀ ((fnMixR (m := m) t m₀).step i)
    ((fnMixR (m := m) t m₀).queryStep i U (Equiv.prodPUnit Unit).symm)
    (fnMixKraus t i)
    (fun b' ↦ ((none : Option Z), b'.1.2.2 x))
    (fun b' ↦ ((b'.1.1, b'.1.2.1, Function.update b'.1.2.2 x (some v)), b'.2))
    (fun r ↦ queryStep_cls_branch t m₀ i rfl r)
    (fun r ↦ fnMixR_branch t m₀ i r)
    (fun r b' b ↦ by dsimp only [i, fnMixKraus]; exact detClsKraus_apply_ite _ _ r b' b)
    (fun _ ↦ ()) () (fun _ _ ↦ rfl)
    (fun b hb ↦ by
      have hb1 : (overwrite b.1 t).1 = t.1 := congrArg Prod.fst hb
      have hb2 : (overwrite b.1 t).2.1 = t.2.1 := congrArg (fun p ↦ p.2.1) hb
      have hb3 : (overwrite b.1 t).2.2 = t.2.2 := congrArg (fun p ↦ p.2.2) hb
      refine Prod.ext hb1 (Prod.ext hb2 (funext fun x' ↦ ?_))
      by_cases hx : x' = x
      · subst hx; simp [overwrite, hv]
      · simpa [overwrite, Function.update_of_ne hx] using congrFun hb3 x')
    (mixProgK' x v)
    ((run_query_cls t m₀ i (Equiv.prodPUnit Unit).symm _).trans
      (congrArg _ (funext fun _ ↦ run_relabel_pure t m₀ ()))) b hb
  exact ⟨_, h.1, by simp, h.2⟩

theorem detOn_mixProgK' (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (x : X) (v : Z) (hv : t.2.2 x = v) :
    DetOn (m := m) t m₀ (mixProgK' x v) () :=
  (detOnLabel_mixProgK' t m₀ x v hv).toDetOn

theorem detOnLabel_mixRec (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M') (T : Finset S) :
    DetOnLabel (m := m) t m₀ (mixRec T) () T := fun b hb ↦ by
  let i : (mixSpec X Z S M' m).Port := .inl (.inr T)
  have h := detOn_cls_aux t m₀ ((fnMixR (m := m) t m₀).step i)
    ((fnMixR (m := m) t m₀).queryStep i U (Equiv.prodPUnit Unit).symm)
    (fnMixKraus t i)
    (fun b' ↦ b'.2) (fun b' ↦ (b'.1, (b'.2.1 ∪ T, b'.2.2)))
    (fun r ↦ queryStep_cls_branch t m₀ i rfl r)
    (fun r ↦ fnMixR_branch t m₀ i r)
    (fun r b' b ↦ by dsimp only [i, fnMixKraus]; exact detClsKraus_apply_ite _ _ r b' b)
    (fun _ ↦ ()) () (fun _ _ ↦ rfl) (fun _ hb ↦ hb) (mixRec T)
    ((run_query_cls t m₀ i (Equiv.prodPUnit Unit).symm _).trans
      (congrArg _ (funext fun _ ↦ run_relabel_pure t m₀ ()))) b hb
  exact ⟨_, h.1, rfl, h.2⟩

theorem detOn_mixRec (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M') (T : Finset S) :
    DetOn (m := m) t m₀ (mixRec T) () :=
  (detOnLabel_mixRec t m₀ T).toDetOn

/-! ### Hardwiring lists and classical sponge evaluation -/

/-- A single entry to hardwire via `programH`/`programK`/`programK'`. -/
inductive HwEntry (X Z : Type) where
  | h (z : Z) (v : X)
  | k (x : X) (v : Z)
  | k' (x : X) (v : Z)

def HwEntry.Matches (e : HwEntry X Z) (t : (Z → X) × (X → Z) × (X → Z)) : Prop :=
  match e with
  | .h z v => t.1 z = v
  | .k x v => t.2.1 x = v
  | .k' x v => t.2.2 x = v

def HwEntry.InDom (e : HwEntry X Z) (L : Hw X Z) : Prop :=
  match e with
  | .h z _ => L.1 z ≠ none
  | .k x _ => L.2.1 x ≠ none
  | .k' x _ => L.2.2 x ≠ none

noncomputable def mixProgEntry : HwEntry X Z → QComp (mixSpec X Z S M' m) U U Unit
  | .h z v => mixProgH z v
  | .k x v => mixProgK x v
  | .k' x v => mixProgK' x v

noncomputable def mixProgList : List (HwEntry X Z) → QComp (mixSpec X Z S M' m) U U Unit
  | [] => IFreeM.pure ⟨rfl, ()⟩
  | e :: es => (mixProgEntry e).bind fun _ ↦ mixProgList es

omit [AddCommGroup X] [AddCommGroup Z] [Fintype S] [DecidableEq S]
  [Fintype M'] [DecidableEq M'] in
theorem onlyPorts_mixProgList (L : Hw X Z) :
    ∀ es : List (HwEntry X Z), (∀ e ∈ es, e.InDom L) →
      OnlyPorts (AllowedPort (S := S) (M' := M') (m := m) L) (mixProgList es)
  | [], _ => trivial
  | e :: es, h => by
      refine onlyPorts_bind ?_ fun _ ⟨hEq, _⟩ ↦ by
        subst hEq; exact onlyPorts_mixProgList L es fun e' he' ↦ h e' (List.mem_cons_of_mem e he')
      have he := h e List.mem_cons_self
      cases e with
      | h z v => exact ⟨he, fun _ ↦ onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by subst hEq; trivial⟩
      | k x v => exact ⟨he, fun _ ↦ onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by subst hEq; trivial⟩
      | k' x v => exact ⟨he, fun _ ↦ onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by subst hEq; trivial⟩

theorem detOn_mixProgList (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M') :
    ∀ es : List (HwEntry X Z), (∀ e ∈ es, e.Matches t) →
      DetOn (m := m) t m₀ (mixProgList es) ()
  | [], _ => detOn_pure t m₀ ()
  | e :: es, h => by
      refine detOn_bind (a := ()) ?_
        (detOn_mixProgList t m₀ es fun e' he' ↦ h e' (List.mem_cons_of_mem e he'))
      have he := h e List.mem_cons_self
      cases e with
      | h z v => exact detOn_mixProgH t m₀ z v he
      | k x v => exact detOn_mixProgK t m₀ x v he
      | k' x v => exact detOn_mixProgK' t m₀ x v he

omit [AddCommGroup X] [AddCommGroup Z] [Fintype S] [DecidableEq S]
  [Fintype M'] [DecidableEq M'] in
theorem isChargeBound_mixProgList (κ : (mixSpec X Z S M' m).Port → ℕ)
    (hκ : ∀ p : HwProg X Z, κ (.inl (.inl (.inr p))) = 0) :
    ∀ es : List (HwEntry X Z), IFreeM.IsChargeBound (mixProgList es) (portCharge κ) 0
  | [] => IFreeM.isChargeBound_pure _ _
  | e :: es => by
      have he : IFreeM.IsChargeBound (mixProgEntry (S := S) (M' := M') (m := m) e)
          (portCharge κ) 0 := by
        cases e with
        | h z v =>
            refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨by simp [portCharge, hκ], fun _ ↦ ?_⟩
            refine (IFreeM.isChargeBound_bind (n₁ := 0) (n₂ := 0)
              ((isChargeBound_portCharge_primBind_iff κ _ _ 0).2 fun _ ↦ IFreeM.isChargeBound_pure _ 0)
              fun _ ⟨hEq, _⟩ ↦ by subst hEq; exact IFreeM.isChargeBound_pure _ 0).mono (by simp [portCharge, hκ])
        | k x v =>
            refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨by simp [portCharge, hκ], fun _ ↦ ?_⟩
            refine (IFreeM.isChargeBound_bind (n₁ := 0) (n₂ := 0)
              ((isChargeBound_portCharge_primBind_iff κ _ _ 0).2 fun _ ↦ IFreeM.isChargeBound_pure _ 0)
              fun _ ⟨hEq, _⟩ ↦ by subst hEq; exact IFreeM.isChargeBound_pure _ 0).mono (by simp [portCharge, hκ])
        | k' x v =>
            refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨by simp [portCharge, hκ], fun _ ↦ ?_⟩
            refine (IFreeM.isChargeBound_bind (n₁ := 0) (n₂ := 0)
              ((isChargeBound_portCharge_primBind_iff κ _ _ 0).2 fun _ ↦ IFreeM.isChargeBound_pure _ 0)
              fun _ ⟨hEq, _⟩ ↦ by subst hEq; exact IFreeM.isChargeBound_pure _ 0).mono (by simp [portCharge, hκ])
      exact (FreeM₂.isChargeBound_bind he fun _ ↦ isChargeBound_mixProgList κ hκ es).mono (by simp)

/-- One classical sponge absorption step using `readK`, `readK'`, `readH` (no metadata change). -/
noncomputable def mixReadStep (π : Equiv.Perm (X × Z)) (s : X × Z) (b : X) :
    QComp (mixSpec X Z S M' m) U U (X × Z) :=
  (mixReadK (s.1 + b) (fun m' _ ↦ m')).bind fun ok ↦
    let p := π (s.1 + b, s.2 + ok.getD 0)
    (mixReadK' p.1 (fun m' _ ↦ m')).bind fun ok' ↦
      (mixReadH (p.2 + ok'.getD 0) (fun m' _ ↦ m')).bind fun oh ↦
        IFreeM.pure ⟨rfl, (p.1 + oh.getD 0, p.2 + ok'.getD 0)⟩

/-- Classical sponge absorption of a list of rate blocks via `readK`/`readK'`/`readH`. -/
noncomputable def mixReadAbsorb (π : Equiv.Perm (X × Z)) :
    X × Z → List X → QComp (mixSpec X Z S M' m) U U (X × Z)
  | s, [] => IFreeM.pure ⟨rfl, s⟩
  | s, b :: bs => (mixReadStep π s b).bind fun s' ↦ mixReadAbsorb π s' bs

/-- Classical sponge hash evaluation via `mixReadAbsorb`. -/
noncomputable def mixSpongeHash (π : Equiv.Perm (X × Z)) (bs : List X) :
    QComp (mixSpec X Z S M' m) U U X :=
  (mixReadAbsorb π (0, 0) bs).bind fun s ↦ IFreeM.pure ⟨rfl, s.1⟩

omit [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem onlyPorts_mixReadStep (L : Hw X Z) (π : Equiv.Perm (X × Z)) (s : X × Z) (b : X) :
    OnlyPorts (AllowedPort (S := S) (M' := M') (m := m) L) (mixReadStep π s b) := by
  refine onlyPorts_bind ⟨trivial, fun _ ↦ onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by subst hEq; trivial⟩
    fun _ ⟨hEq, ok⟩ ↦ by
      subst hEq
      refine onlyPorts_bind ⟨trivial, fun _ ↦ onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by subst hEq; trivial⟩
        fun _ ⟨hEq, ok'⟩ ↦ by
          subst hEq
          refine onlyPorts_bind ⟨trivial, fun _ ↦ onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by subst hEq; trivial⟩
            fun _ ⟨hEq, _⟩ ↦ by subst hEq; trivial

omit [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem onlyPorts_mixReadAbsorb (L : Hw X Z) (π : Equiv.Perm (X × Z)) :
    ∀ s bs, OnlyPorts (AllowedPort (S := S) (M' := M') (m := m) L) (mixReadAbsorb π s bs)
  | _, [] => trivial
  | s, b :: bs => onlyPorts_bind (onlyPorts_mixReadStep L π s b) fun _ ⟨hEq, s'⟩ ↦ by
      subst hEq; exact onlyPorts_mixReadAbsorb L π s' bs

omit [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem onlyPorts_mixSpongeHash (L : Hw X Z) (π : Equiv.Perm (X × Z)) (bs : List X) :
    OnlyPorts (AllowedPort (S := S) (M' := M') (m := m) L) (mixSpongeHash π bs) :=
  onlyPorts_bind (onlyPorts_mixReadAbsorb L π (0, 0) bs) fun _ ⟨hEq, _⟩ ↦ by subst hEq; trivial

theorem detOnLabel_mixProgList (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (entries : List (HwEntry X Z)) (h : ∀ e ∈ entries, e.Matches t) :
    DetOnLabel (m := m) t m₀ (mixProgList entries) () ∅ := by
  induction entries with
  | nil => exact detOnLabel_pure t m₀ ()
  | cons e es ih =>
      have he : DetOnLabel (m := m) t m₀ (mixProgEntry e) () ∅ := by
        cases e with
        | h z v => exact detOnLabel_mixProgH t m₀ z v (h _ (List.mem_cons_self ..))
        | k x v => exact detOnLabel_mixProgK t m₀ x v (h _ (List.mem_cons_self ..))
        | k' x v => exact detOnLabel_mixProgK' t m₀ x v (h _ (List.mem_cons_self ..))
      rw [show (∅ : Finset S) = ∅ ∪ ∅ from rfl]
      exact detOnLabel_bind he (ih fun e' he' ↦ h e' (List.mem_cons_of_mem _ he'))

theorem detOnLabel_mixReadStep (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (π : Equiv.Perm (X × Z)) (s : X × Z) (b : X) :
    DetOnLabel (m := m) t m₀ (mixReadStep π s b) (absorbStep (spongePerm t π) s b) ∅ := by
  rcases t with ⟨h, k, k'⟩
  unfold mixReadStep
  rw [show (∅ : Finset S) = ∅ ∪ (∅ ∪ (∅ ∪ ∅)) from rfl]
  refine detOnLabel_bind (detOnLabel_mixReadK (h, k, k') m₀ (s.1 + b) _ (fun _ _ ↦ rfl)) ?_
  refine detOnLabel_bind (detOnLabel_mixReadK' (h, k, k') m₀ _ _ (fun _ _ ↦ rfl)) ?_
  refine detOnLabel_bind (detOnLabel_mixReadH (h, k, k') m₀ _ _ (fun _ _ ↦ rfl)) ?_
  simpa only [Option.getD_some, absorbStep, spongePerm_apply] using
    detOnLabel_pure (m := m) (h, k, k') m₀ (absorbStep (spongePerm (h, k, k') π) s b)

theorem detOnLabel_mixReadAbsorb (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (π : Equiv.Perm (X × Z)) :
    ∀ s bs, DetOnLabel (m := m) t m₀ (mixReadAbsorb π s bs) (bs.foldl (absorbStep (spongePerm t π)) s) ∅
  | s, [] => detOnLabel_pure t m₀ s
  | s, b :: bs => by
      rw [show (∅ : Finset S) = ∅ ∪ ∅ from rfl]
      exact detOnLabel_bind (detOnLabel_mixReadStep t m₀ π s b)
        (detOnLabel_mixReadAbsorb t m₀ π (absorbStep (spongePerm t π) s b) bs)

theorem detOnLabel_mixSpongeHash (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (π : Equiv.Perm (X × Z)) (bs : List X) :
    DetOnLabel (m := m) t m₀ (mixSpongeHash π bs) (spongeHash (spongePerm t π) bs) ∅ := by
  unfold mixSpongeHash spongeHash absorb
  rw [show (∅ : Finset S) = ∅ ∪ ∅ from rfl]
  exact detOnLabel_bind (detOnLabel_mixReadAbsorb t m₀ π (0, 0) bs) (detOnLabel_pure t m₀ _)

theorem detOn_mixReadStep (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (π : Equiv.Perm (X × Z)) (s : X × Z) (b : X) :
    DetOn (m := m) t m₀ (mixReadStep π s b) (absorbStep (spongePerm t π) s b) := by
  rcases t with ⟨h, k, k'⟩
  unfold mixReadStep
  refine detOn_bind (detOn_mixReadK (h, k, k') m₀ (s.1 + b) _) ?_
  refine detOn_bind (detOn_mixReadK' (h, k, k') m₀ _ _) ?_
  refine detOn_bind (detOn_mixReadH (h, k, k') m₀ _ _) ?_
  simpa only [Option.getD_some, absorbStep, spongePerm_apply] using
    detOn_pure (m := m) (h, k, k') m₀ (absorbStep (spongePerm (h, k, k') π) s b)

theorem detOn_mixReadAbsorb (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (π : Equiv.Perm (X × Z)) :
    ∀ s bs, DetOn (m := m) t m₀ (mixReadAbsorb π s bs) (bs.foldl (absorbStep (spongePerm t π)) s)
  | s, [] => detOn_pure t m₀ s
  | s, b :: bs => detOn_bind (detOn_mixReadStep t m₀ π s b)
      (detOn_mixReadAbsorb t m₀ π (absorbStep (spongePerm t π) s b) bs)

theorem detOn_mixSpongeHash (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (π : Equiv.Perm (X × Z)) (bs : List X) :
    DetOn (m := m) t m₀ (mixSpongeHash π bs) (spongeHash (spongePerm t π) bs) :=
  detOn_bind (detOn_mixReadAbsorb t m₀ π (0, 0) bs) (detOn_pure t m₀ _)

omit [AddCommGroup X] [AddCommGroup Z] [Fintype S] [DecidableEq S]
  [Fintype M'] [DecidableEq M'] in
theorem isChargeBound_mixReadK (κ : (mixSpec X Z S M' m).Port → ℕ) {c : ℕ}
    (x : X) (upd : (Finset S × M') → Option Z → (Finset S × M'))
    (hκ : κ (.inl (.inl (.inl (.inr (.readK x upd))))) ≤ c) :
    IFreeM.IsChargeBound (mixReadK (S := S) (M' := M') (m := m) x upd) (portCharge κ) c := by
  refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨hκ, fun _ ↦ ?_⟩
  refine (IFreeM.isChargeBound_bind (n₁ := 0) (n₂ := 0)
    ((isChargeBound_portCharge_primBind_iff κ _ _ 0).2 fun _ ↦ IFreeM.isChargeBound_pure _ 0)
    fun _ ⟨hEq, _⟩ ↦ by subst hEq; exact IFreeM.isChargeBound_pure _ 0).mono (Nat.zero_le _)

omit [AddCommGroup X] [AddCommGroup Z] [Fintype S] [DecidableEq S]
  [Fintype M'] [DecidableEq M'] in
theorem isChargeBound_mixReadK' (κ : (mixSpec X Z S M' m).Port → ℕ) {c : ℕ}
    (x : X) (upd : (Finset S × M') → Option Z → (Finset S × M'))
    (hκ : κ (.inl (.inl (.inl (.inr (.readK' x upd))))) ≤ c) :
    IFreeM.IsChargeBound (mixReadK' (S := S) (M' := M') (m := m) x upd) (portCharge κ) c := by
  refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨hκ, fun _ ↦ ?_⟩
  refine (IFreeM.isChargeBound_bind (n₁ := 0) (n₂ := 0)
    ((isChargeBound_portCharge_primBind_iff κ _ _ 0).2 fun _ ↦ IFreeM.isChargeBound_pure _ 0)
    fun _ ⟨hEq, _⟩ ↦ by subst hEq; exact IFreeM.isChargeBound_pure _ 0).mono (Nat.zero_le _)

omit [AddCommGroup X] [AddCommGroup Z] [Fintype S] [DecidableEq S]
  [Fintype M'] [DecidableEq M'] in
theorem isChargeBound_mixReadH (κ : (mixSpec X Z S M' m).Port → ℕ) {c : ℕ}
    (z : Z) (upd : (Finset S × M') → Option X → (Finset S × M'))
    (hκ : κ (.inl (.inl (.inl (.inr (.readH z upd))))) ≤ c) :
    IFreeM.IsChargeBound (mixReadH (S := S) (M' := M') (m := m) z upd) (portCharge κ) c := by
  refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨hκ, fun _ ↦ ?_⟩
  refine (IFreeM.isChargeBound_bind (n₁ := 0) (n₂ := 0)
    ((isChargeBound_portCharge_primBind_iff κ _ _ 0).2 fun _ ↦ IFreeM.isChargeBound_pure _ 0)
    fun _ ⟨hEq, _⟩ ↦ by subst hEq; exact IFreeM.isChargeBound_pure _ 0).mono (Nat.zero_le _)

omit [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem isChargeBound_mixReadStep (κ : (mixSpec X Z S M' m).Port → ℕ) {c : ℕ}
    (hκ : ∀ r : HwRead X Z (Finset S × M'), κ (.inl (.inl (.inl (.inr r)))) ≤ c)
    (π : Equiv.Perm (X × Z)) (s : X × Z) (b : X) :
    IFreeM.IsChargeBound (mixReadStep (S := S) (M' := M') (m := m) π s b) (portCharge κ) (3 * c) := by
  unfold mixReadStep
  refine (FreeM₂.isChargeBound_bind (isChargeBound_mixReadK κ _ _ (hκ _)) fun _ ↦
    FreeM₂.isChargeBound_bind (isChargeBound_mixReadK' κ _ _ (hκ _)) fun _ ↦
    FreeM₂.isChargeBound_bind (isChargeBound_mixReadH κ _ _ (hκ _)) fun _ ↦
      IFreeM.isChargeBound_pure _ 0).mono (by omega)

omit [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem isChargeBound_mixReadAbsorb (κ : (mixSpec X Z S M' m).Port → ℕ) {c : ℕ}
    (hκ : ∀ r : HwRead X Z (Finset S × M'), κ (.inl (.inl (.inl (.inr r)))) ≤ c)
    (π : Equiv.Perm (X × Z)) :
    ∀ s bs, IFreeM.IsChargeBound (mixReadAbsorb (S := S) (M' := M') (m := m) π s bs)
      (portCharge κ) (3 * c * bs.length)
  | _, [] => IFreeM.isChargeBound_pure _ _
  | s, b :: bs =>
      (FreeM₂.isChargeBound_bind (isChargeBound_mixReadStep κ hκ π s b) fun s' ↦
        isChargeBound_mixReadAbsorb κ hκ π s' bs).mono (by simp [Nat.mul_add]; omega)

omit [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
theorem isChargeBound_mixSpongeHash (κ : (mixSpec X Z S M' m).Port → ℕ) {c : ℕ}
    (hκ : ∀ r : HwRead X Z (Finset S × M'), κ (.inl (.inl (.inl (.inr r)))) ≤ c)
    (π : Equiv.Perm (X × Z)) (bs : List X) :
    IFreeM.IsChargeBound (mixSpongeHash (S := S) (M' := M') (m := m) π bs)
      (portCharge κ) (3 * c * bs.length) := by
  unfold mixSpongeHash
  exact (FreeM₂.isChargeBound_bind (isChargeBound_mixReadAbsorb κ hκ π (0, 0) bs) fun _ ↦
    IFreeM.isChargeBound_pure _ 0).mono (by simp)

end ClsBlocks

/-! ## `compileMix` equivalence on `fnMixR` via partial trace over `ClsReg` -/

section DiagCls

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']

/-- A density matrix on `C × ClsReg X Z S M'` is classically diagonal and supported on
hardwiring tables `W` consistent with `t`. -/
def DiagConsistent (t : (Z → X) × (X → Z) × (X → Z)) {C : Type}
    (ρ : Matrix (C × ClsReg X Z S M') (C × ClsReg X Z S M') ℂ) : Prop :=
  ∀ c₁ c₂ b₁ b₂, ρ (c₁, b₁) (c₂, b₂) ≠ 0 → b₁ = b₂ ∧ Consistent b₁.1 t

/-- Partial trace over `ClsReg X Z S M'`, outputting a matrix on `C × Unit`. -/
noncomputable def ptraceCls {C : Type}
    (ρ : Matrix (C × ClsReg X Z S M') (C × ClsReg X Z S M') ℂ) :
    Matrix (C × Unit) (C × Unit) ℂ :=
  Matrix.of fun p q ↦ ∑ b : ClsReg X Z S M', ρ (p.1, b) (q.1, b)

omit [DecidableEq S] [DecidableEq M'] in
theorem trace_ptraceCls {C : Type} [Fintype C]
    (ρ : Matrix (C × ClsReg X Z S M') (C × ClsReg X Z S M') ℂ) :
    (ptraceCls ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, ptraceCls, of_apply]
  rw [Fintype.sum_prod_type (f := fun p : C × Unit ↦ ∑ b : ClsReg X Z S M', ρ (p.1, b) (p.1, b)),
    Fintype.sum_prod_type (f := fun p : C × ClsReg X Z S M' ↦ ρ p p)]
  simp only [Fintype.sum_unique]

omit [Fintype S] [Fintype M'] in
theorem diagConsistent_kronecker_single {C : Type} (t : (Z → X) × (X → Z) × (X → Z))
    (M : Matrix C C ℂ) (b : ClsReg X Z S M') (hb : Consistent b.1 t) :
    DiagConsistent t (M ⊗ₖ Matrix.single b b 1) := by
  intro c₁ c₂ b₁ b₂ hne
  simp only [kroneckerMap_apply, Matrix.single_apply] at hne
  by_cases h : b = b₁ ∧ b = b₂
  · rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, hb⟩
  · simp [h] at hne

theorem ptraceCls_kronecker_single {C : Type} (M : Matrix C C ℂ) (b : ClsReg X Z S M') :
    ptraceCls (M ⊗ₖ Matrix.single b b 1) = M ⊗ₖ Matrix.single () () 1 := by
  ext ⟨c₁, u₁⟩ ⟨c₂, u₂⟩
  have hu₁ : u₁ = () := Subsingleton.elim _ _; subst hu₁
  have hu₂ : u₂ = () := Subsingleton.elim _ _; subst hu₂
  simp only [ptraceCls, of_apply, kroneckerMap_apply, Matrix.single_apply, and_self, ↓reduceIte,
    mul_one]
  rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [Ne.symm hb']) (by simp)]
  simp

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype S] [DecidableEq S]
  [Fintype M'] [DecidableEq M'] in
private theorem diagConsistent_add {C : Type} {t : (Z → X) × (X → Z) × (X → Z)}
    {ρ₁ ρ₂ : Matrix (C × ClsReg X Z S M') (C × ClsReg X Z S M') ℂ}
    (h₁ : DiagConsistent t ρ₁) (h₂ : DiagConsistent t ρ₂) :
    DiagConsistent t (ρ₁ + ρ₂) := fun c₁ c₂ b₁ b₂ hne ↦ by
  by_cases h0 : ρ₁ (c₁, b₁) (c₂, b₂) = 0
  · apply h₂ c₁ c₂ b₁ b₂
    intro h0'; exact hne (by simp [h0, h0'])
  · exact h₁ c₁ c₂ b₁ b₂ h0

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype S] [DecidableEq S]
  [Fintype M'] [DecidableEq M'] in
private theorem diagConsistent_sum {ι C : Type} {t : (Z → X) × (X → Z) × (X → Z)}
    (s : Finset ι) (f : ι → Matrix (C × ClsReg X Z S M') (C × ClsReg X Z S M') ℂ)
    (hf : ∀ i ∈ s, DiagConsistent t (f i)) :
    DiagConsistent t (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => intro _ _ _ _ h; simp at h
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact diagConsistent_add (hf i (Finset.mem_insert_self i s))
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype S] [DecidableEq S]
  [Fintype M'] [DecidableEq M'] in
private theorem diagConsistent_tsum {ι C : Type} {t : (Z → X) × (X → Z) × (X → Z)}
    (f : ι → Matrix (C × ClsReg X Z S M') (C × ClsReg X Z S M') ℂ)
    (hf_sum : Summable f) (hf : ∀ i, DiagConsistent t (f i)) :
    DiagConsistent t (∑' i, f i) := fun c₁ c₂ b₁ b₂ hne ↦ by
  rw [matrix_tsum_apply f hf_sum] at hne
  by_contra hbad
  have hzero : ∀ i, f i (c₁, b₁) (c₂, b₂) = 0 := fun i ↦ by
    by_contra h0; exact hbad (hf i c₁ c₂ b₁ b₂ h0)
  exact hne (by simp [hzero])

omit [DecidableEq S] [DecidableEq M'] in
private theorem ptraceCls_sum {ι C : Type} (s : Finset ι)
    (f : ι → Matrix (C × ClsReg X Z S M') (C × ClsReg X Z S M') ℂ) :
    ptraceCls (∑ i ∈ s, f i) = ∑ i ∈ s, ptraceCls (f i) := by
  ext ⟨c₁, u₁⟩ ⟨c₂, u₂⟩
  simp only [ptraceCls, of_apply, Matrix.sum_apply]
  rw [Finset.sum_comm]

omit [DecidableEq S] [DecidableEq M'] in
private theorem ptraceCls_tsum {ι C : Type}
    (f : ι → Matrix (C × ClsReg X Z S M') (C × ClsReg X Z S M') ℂ)
    (hf : Summable f) (hg : Summable fun i ↦ ptraceCls (f i)) :
    ptraceCls (∑' i, f i) = ∑' i, ptraceCls (f i) := by
  ext ⟨c₁, u₁⟩ ⟨c₂, u₂⟩
  rw [matrix_tsum_apply _ hg]
  simp only [ptraceCls, of_apply]
  have hpt : ∀ b : ClsReg X Z S M', (∑' i, f i) (c₁, b) (c₂, b) = ∑' i, f i (c₁, b) (c₂, b) :=
    fun b ↦ matrix_tsum_apply f hf (c₁, b) (c₂, b)
  simp_rw [hpt]
  exact (Summable.tsum_finsetSum fun b _ ↦
    Pi.summable.mp (Pi.summable.mp hf (c₁, b)) (c₂, b)).symm

private theorem diagConsistent_submatrix_eq {C : Type} {t : (Z → X) × (X → Z) × (X → Z)}
    {ρ : Matrix (C × ClsReg X Z S M') (C × ClsReg X Z S M') ℂ}
    (hρ : DiagConsistent t ρ) :
    ρ = ∑ b : ClsReg X Z S M',
      (ρ.submatrix (·, b) (·, b)) ⊗ₖ Matrix.single b b 1 := by
  ext ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, submatrix_apply, Matrix.single_apply]
  by_cases hb : b₁ = b₂
  · subst hb
    rw [Finset.sum_eq_single b₁ (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp
  · rw [Finset.sum_eq_zero fun b _ ↦ by
      by_cases h1 : b = b₁
      · subst h1; simp [hb]
      · simp [h1]]
    by_contra hne
    exact hb (hρ c₁ c₂ b₁ b₂ hne).1

omit [DecidableEq S] [DecidableEq M'] in
private theorem prim_step_diagCls {C : QReg} {Ω : Type} {nextO : Ω → QReg}
    (ins : DSubInstrument C Ω fun ω ↦ nextO ω) (t : (Z → X) × (X → Z) × (X → Z))
    (ρ : Matrix (C × ClsReg X Z S M') (C × ClsReg X Z S M') ℂ)
    (hρ : DiagConsistent t ρ) (ω : Ω) :
    DiagConsistent t ((ins.frame (ClsReg X Z S M')).branch ω ρ) ∧
    ptraceCls ((ins.frame (ClsReg X Z S M')).branch ω ρ) =
      (ins.frame Unit).branch ω (ptraceCls ρ) := by
  constructor
  · intro c₁ c₂ b₁ b₂ hne
    simp only [DSubInstrument.branch_frame_apply, MatrixMap.amplify_apply] at hne
    by_contra hbad
    have hsub0 : ρ.submatrix (·, b₁) (·, b₂) = 0 := by
      ext x₁ x₂
      simp only [submatrix_apply, Matrix.zero_apply]
      by_contra h0
      exact hbad (hρ x₁ x₂ b₁ b₂ h0)
    rw [hsub0, map_zero] at hne
    exact hne rfl
  · ext ⟨c₁, u₁⟩ ⟨c₂, u₂⟩
    have hu₁ : u₁ = () := Subsingleton.elim _ _; subst hu₁
    have hu₂ : u₂ = () := Subsingleton.elim _ _; subst hu₂
    have hsub : (ptraceCls ρ).submatrix (·, ()) (·, ()) =
        ∑ b : ClsReg X Z S M', ρ.submatrix (·, b) (·, b) := by
      ext x₁ x₂; simp [ptraceCls, submatrix_apply, Matrix.sum_apply]
    rw [ptraceCls, of_apply]
    dsimp only
    rw [DSubInstrument.branch_frame_apply, DSubInstrument.branch_frame_apply]
    simp_rw [MatrixMap.amplify_apply]
    rw [hsub, map_sum, Matrix.sum_apply]

private theorem lift_diagConsistent_step {C₁ C₂ : Type} {t : (Z → X) × (X → Z) × (X → Z)}
    (Φ₁ : Matrix (C₁ × ClsReg X Z S M') (C₁ × ClsReg X Z S M') ℂ →ₗ[ℂ]
      Matrix (C₂ × ClsReg X Z S M') (C₂ × ClsReg X Z S M') ℂ)
    (Φ₂ : Matrix (C₁ × Unit) (C₁ × Unit) ℂ →ₗ[ℂ] Matrix (C₂ × Unit) (C₂ × Unit) ℂ)
    (hsingle : ∀ (M : Matrix C₁ C₁ ℂ) (b : ClsReg X Z S M'), Consistent b.1 t →
      DiagConsistent t (Φ₁ (M ⊗ₖ Matrix.single b b 1)) ∧
      ptraceCls (Φ₁ (M ⊗ₖ Matrix.single b b 1)) = Φ₂ (M ⊗ₖ Matrix.single () () 1))
    (ρ : Matrix (C₁ × ClsReg X Z S M') (C₁ × ClsReg X Z S M') ℂ)
    (hρ : DiagConsistent t ρ) :
    DiagConsistent t (Φ₁ ρ) ∧ ptraceCls (Φ₁ ρ) = Φ₂ (ptraceCls ρ) := by
  have hsum : Φ₁ ρ = ∑ b : ClsReg X Z S M', Φ₁ (ρ.submatrix (·, b) (·, b) ⊗ₖ Matrix.single b b 1) := by
    conv_lhs => rw [diagConsistent_submatrix_eq hρ]
    rw [map_sum]
  rw [hsum]
  have hterm (b : ClsReg X Z S M') :
      DiagConsistent t (Φ₁ (ρ.submatrix (·, b) (·, b) ⊗ₖ Matrix.single b b 1)) ∧
      ptraceCls (Φ₁ (ρ.submatrix (·, b) (·, b) ⊗ₖ Matrix.single b b 1)) =
        Φ₂ (ρ.submatrix (·, b) (·, b) ⊗ₖ Matrix.single () () 1) := by
    by_cases hb : Consistent b.1 t
    · exact hsingle (ρ.submatrix (·, b) (·, b)) b hb
    · have hzero : ρ.submatrix (·, b) (·, b) = 0 := by
        ext x₁ x₂
        simp only [submatrix_apply, Matrix.zero_apply]
        by_contra h0
        exact hb (hρ x₁ x₂ b b h0).2
      rw [hzero, zero_kronecker, zero_kronecker, map_zero, map_zero]
      exact ⟨fun _ _ _ _ h ↦ absurd rfl h, by ext ⟨_, _⟩ ⟨_, _⟩; simp [ptraceCls]⟩
  refine ⟨diagConsistent_sum _ _ fun b _ ↦ (hterm b).1, ?_⟩
  rw [ptraceCls_sum, Finset.sum_congr rfl fun b _ ↦ (hterm b).2, ← map_sum]
  congr 1
  ext ⟨c₁, u₁⟩ ⟨c₂, u₂⟩
  have hu₁ : u₁ = () := Subsingleton.elim _ _; subst hu₁
  have hu₂ : u₂ = () := Subsingleton.elim _ _; subst hu₂
  simp [Matrix.sum_apply, ptraceCls, kroneckerMap_apply, submatrix_apply]

private theorem lift_diagConsistent_zero {C₁ C₂ : Type} {t : (Z → X) × (X → Z) × (X → Z)}
    (Φ₁ : Matrix (C₁ × ClsReg X Z S M') (C₁ × ClsReg X Z S M') ℂ →ₗ[ℂ]
      Matrix (C₂ × ClsReg X Z S M') (C₂ × ClsReg X Z S M') ℂ)
    (hsingle : ∀ (M : Matrix C₁ C₁ ℂ) (b : ClsReg X Z S M'), Consistent b.1 t →
      Φ₁ (M ⊗ₖ Matrix.single b b 1) = 0)
    (ρ : Matrix (C₁ × ClsReg X Z S M') (C₁ × ClsReg X Z S M') ℂ)
    (hρ : DiagConsistent t ρ) :
    Φ₁ ρ = 0 := by
  conv_lhs => rw [diagConsistent_submatrix_eq hρ]
  rw [map_sum]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hb : Consistent b.1 t
  · exact hsingle _ b hb
  · have hzero : ρ.submatrix (·, b) (·, b) = 0 := by
      ext x₁ x₂
      simp only [submatrix_apply, Matrix.zero_apply]
      by_contra h0
      exact hb (hρ x₁ x₂ b b h0).2
    rw [hzero, zero_kronecker, map_zero]

private theorem trace_diagConsistent_of_single {t : (Z → X) × (X → Z) × (X → Z)}
    (Φ : Matrix (U × ClsReg X Z S M') (U × ClsReg X Z S M') ℂ →ₗ[ℂ]
      Matrix (U × ClsReg X Z S M') (U × ClsReg X Z S M') ℂ)
    {P : Prop} [Decidable P]
    (hsingle : ∀ c : ClsReg X Z S M', Consistent c.1 t →
      ∃ c' : ClsReg X Z S M',
        Φ (Matrix.single ((), c) ((), c) 1) = if P then Matrix.single ((), c') ((), c') 1 else 0)
    (M : Matrix (U × ClsReg X Z S M') (U × ClsReg X Z S M') ℂ)
    (hM : DiagConsistent t M) :
    (Φ M).trace = if P then M.trace else 0 := by
  have hsum : Φ M = ∑ c : ClsReg X Z S M', Φ (M.submatrix (·, c) (·, c) ⊗ₖ Matrix.single c c 1) := by
    conv_lhs => rw [diagConsistent_submatrix_eq hM]
    rw [map_sum]
  have hMsum : M.trace = ∑ c : ClsReg X Z S M', (M.submatrix (·, c) (·, c) ⊗ₖ Matrix.single c c 1).trace := by
    conv_lhs => rw [diagConsistent_submatrix_eq hM]
    rw [Matrix.trace_sum]
  rw [hsum, Matrix.trace_sum]
  by_cases hP : P
  · simp only [hP, ↓reduceIte]
    rw [hMsum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hc : Consistent c.1 t
    · obtain ⟨c', hdet⟩ := hsingle c hc
      have hsub : M.submatrix (·, c) (·, c) ⊗ₖ Matrix.single c c 1 =
          M ((), c) ((), c) • Matrix.single ((), c) ((), c) 1 := by
        ext ⟨⟨⟩, c₁⟩ ⟨⟨⟩, c₂⟩
        simp [kroneckerMap_apply, submatrix_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hsub, map_smul, hdet]
      simp only [hP, ↓reduceIte, Matrix.trace_smul]
      have htr1 : (Matrix.single ((), c') ((), c') (1 : ℂ)).trace = 1 := by
        simp [Matrix.trace, Matrix.diag, Matrix.single_apply]
      have htr2 : (Matrix.single ((), c) ((), c) (1 : ℂ)).trace = 1 := by
        simp [Matrix.trace, Matrix.diag, Matrix.single_apply]
      rw [htr1, htr2]
    · have hzero : M.submatrix (·, c) (·, c) = 0 := by
        ext ⟨⟩ ⟨⟩
        simp only [submatrix_apply, Matrix.zero_apply]
        by_contra h0; exact hc (hM () () c c h0).2
      rw [hzero, zero_kronecker, map_zero, Matrix.trace_zero]
  · simp only [hP, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hc : Consistent c.1 t
    · obtain ⟨c', hdet⟩ := hsingle c hc
      have hsub : M.submatrix (·, c) (·, c) ⊗ₖ Matrix.single c c 1 =
          M ((), c) ((), c) • Matrix.single ((), c) ((), c) 1 := by
        ext ⟨⟨⟩, c₁⟩ ⟨⟨⟩, c₂⟩
        simp [kroneckerMap_apply, submatrix_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hsub, map_smul, hdet]
      simp only [hP, ↓reduceIte, smul_zero, Matrix.trace_zero]
    · have hzero : M.submatrix (·, c) (·, c) = 0 := by
        ext ⟨⟩ ⟨⟩
        simp only [submatrix_apply, Matrix.zero_apply]
        by_contra h0; exact hc (hM () () c c h0).2
      rw [hzero, zero_kronecker, map_zero, Matrix.trace_zero]

end DiagCls

section PolyLayer

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]
  [Fintype Z] [DecidableEq Z] [AddCommGroup Z]
  {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']
  {m : ℕ}

private theorem fnMixR_layer_step (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (c : Fin m → SpongePort) :
    ((fnMixR (m := m) t m₀).step (.inr c)).branch () =
      MatrixMap.conj (basisMatrix (tableOracleEquiv
        (layerRead (fun p (b : ClsReg X Z S M') ↦ funAt (overwrite b.1 t) p) c))) := by
  erw [fnMixR_branch]
  rfl

private theorem layerBlock_on_single_poly (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (π : Equiv.Perm (X × Z)) (d : Fin m → Bool) (E : QReg) {A : QReg}
    (ℓ : A ≃ reg m (rpmReg (X × Z)) d × E) (M : Matrix A A ℂ) (b : ClsReg X Z S M') :
    let rd := fun p (b' : ClsReg X Z S M') ↦ funAt (overwrite b'.1 t) p
    ((fnMixR (m := m) t m₀).run .instruments (layerBlock S M' π d E ℓ)).branch
        ⟨QReg.of (reg m (rpmReg (X × Z)) d × E), ⟨rfl, ()⟩⟩ (M ⊗ₖ Matrix.single b b 1) =
      (Matrix.of fun p q : reg m (rpmReg (X × Z)) d × E ↦
        M (ℓ.symm ((act m (rpmAct (phiOf rd π b)) d).symm p.1, p.2))
          (ℓ.symm ((act m (rpmAct (phiOf rd π b)) d).symm q.1, q.2))) ⊗ₖ Matrix.single b b 1 := by
  intro rd
  have hcore : ((fnMixR (m := m) t m₀).run .instruments (layerCore S M' π d)).branch
        ⟨reg m (rpmReg (X × Z)) d, ⟨rfl, ()⟩⟩ =
      MatrixMap.conj (basisMatrix
        fun q : reg m (rpmReg (X × Z)) d × ClsReg X Z S M' ↦
          (act m (rpmAct (phiOf rd π q.2)) d q.1, q.2)) :=
    runsAs_layerCore (S := S) (M' := M') (Q := fnMixR (m := m) t m₀) rd
      (fnMixR_layer_step t m₀) π d
  let e : reg m (rpmReg (X × Z)) d × ClsReg X Z S M' ≃
      reg m (rpmReg (X × Z)) d × ClsReg X Z S M' :=
    { toFun := fun q ↦ (act m (rpmAct (phiOf rd π q.2)) d q.1, q.2)
      invFun := fun q ↦ ((act m (rpmAct (phiOf rd π q.2)) d).symm q.1, q.2)
      left_inv := fun ⟨x, c⟩ ↦ by simp
      right_inv := fun ⟨x, c⟩ ↦ by simp }
  have hcore_e : ((fnMixR (m := m) t m₀).run .instruments (layerCore S M' π d)).branch
        ⟨reg m (rpmReg (X × Z)) d, ⟨rfl, ()⟩⟩ =
      MatrixMap.conj (basisMatrix (e : _ → _)) :=
    hcore
  ext ⟨⟨o₁, e₁⟩, b₁⟩ ⟨⟨o₂, e₂⟩, b₂⟩
  rw [layerBlock, run_frameBlock_branch_apply, hcore_e, conj_basisMatrix_equiv]
  simp only [submatrix_apply, kroneckerMap_apply, Matrix.single_apply, Matrix.of_apply]
  change M (ℓ.symm ((act m (rpmAct (phiOf rd π b₁)) d).symm o₁, e₁))
      (ℓ.symm ((act m (rpmAct (phiOf rd π b₂)) d).symm o₂, e₂)) *
      (if b = b₁ ∧ b = b₂ then 1 else 0) = _
  by_cases h1 : b = b₁ <;> by_cases h2 : b = b₂
  · subst h1; subst h2; simp
  · subst h1; simp [h2]
  · subst h2; simp [h1]
  · simp [h1, h2]

end PolyLayer

section CompileEquiv

open QuantumBridge

variable {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']
  {m n : ℕ}

/-- Inverse of `spongeView`: transport a permutation on `X × Z` back to `Model.KeccakState`. -/
def spongeViewInv (φ : Equiv.Perm (X × Z)) : Equiv.Perm Model.KeccakState :=
  keccakStateEquiv.symm.permCongr φ

theorem spongeView_spongeViewInv (φ : Equiv.Perm (X × Z)) :
    spongeView (spongeViewInv φ) = φ := by
  apply Equiv.ext
  rintro ⟨x, z⟩
  simp [spongeView, spongeViewInv, Equiv.permCongr_apply]

theorem spongeViewInv_spongeView (σ : Equiv.Perm Model.KeccakState) :
    spongeViewInv (spongeView σ) = σ := by
  apply Equiv.ext
  intro s
  simp [spongeView, spongeViewInv, Equiv.permCongr_apply]

omit [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] in
private theorem phiOf_fnMixR_eq (t : (Z → X) × (X → Z) × (X → Z)) (π : Equiv.Perm (X × Z))
    (b : ClsReg X Z S M') (hb : Consistent b.1 t) :
    phiOf (fun p (b' : ClsReg X Z S M') ↦ funAt (overwrite b'.1 t) p) π b = spongePerm t π := by
  simp only [phiOf, rdH, rdK, rdK', funAt]
  have h1 : (overwrite b.1 t).1 = t.1 := congrArg Prod.fst hb
  have h2 : (overwrite b.1 t).2.1 = t.2.1 := congrArg (fun p ↦ p.2.1) hb
  have h3 : (overwrite b.1 t).2.2 = t.2.2 := congrArg (fun p ↦ p.2.2) hb
  rw [h1, h2, h3]

private theorem layerBlock_on_single (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (π : Equiv.Perm (X × Z)) (d : Fin m → Bool) (E : QReg) {A : QReg}
    (ℓ : A ≃ Rpm m d × E) (M : Matrix A A ℂ) (b : ClsReg X Z S M') (hb : Consistent b.1 t) :
    ((fnMixR (m := m) t m₀).run .instruments (layerBlock S M' π d E ℓ)).branch
        ⟨QReg.of (Rpm m d × E), ⟨rfl, ()⟩⟩ (M ⊗ₖ Matrix.single b b 1) =
      ((((unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t π)))).queryStep d E ℓ).branch ()
        (M ⊗ₖ Matrix.single () () 1)).submatrix (·, ()) (·, ())) ⊗ₖ Matrix.single b b 1 := by
  rw [layerBlock_on_single_poly t m₀ π d E ℓ M b]
  congr 1
  set σ : Equiv.Perm Model.KeccakState := spongeViewInv (spongePerm t π)
  have hact_eq : act m (rpmAct (phiOf (fun p (b' : ClsReg X Z S M') ↦ funAt (overwrite b'.1 t) p) π b)) d =
      rpmPAct m σ d := by
    simp only [rpmPAct, rpmAction, σ, spongeView_spongeViewInv]
    rw [phiOf_fnMixR_eq t π b hb]
  ext ⟨o₁, e₁⟩ ⟨o₂, e₂⟩
  rw [Matrix.of_apply, submatrix_apply, hact_eq]
  erw [branch_queryStep_apply]
  dsimp only [unitaryOracle]
  rw [SubInstrument.frame_relabel]
  erw [SubInstrument.relabel_branch_apply]
  simp only [submatrix_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply, kroneckerMap_apply]
  erw [Matrix.single_apply]
  simp

private theorem frameBlock_detOn_on_single (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    {α : Type} {blk : QComp (mixSpec X Z S M' m) U U α} {ans : α}
    (hblk : DetOn t m₀ blk ans) (E : QReg) {A : QReg} (ℓ : A ≃ U × E)
    (M : Matrix A A ℂ) (b : ClsReg X Z S M') (hb : Consistent b.1 t) :
    ∃ b' : ClsReg X Z S M', Consistent b'.1 t ∧
      ∀ a : α,
        ((fnMixR (m := m) t m₀).run .instruments (frameBlock blk E ℓ)).branch
            ⟨QReg.of (U × E), ⟨rfl, a⟩⟩ (M ⊗ₖ Matrix.single b b 1) =
        if a = ans then
          ((SubInstrument.relabel ℓ).branch () M) ⊗ₖ Matrix.single b' b' 1
        else 0 := by
  obtain ⟨b', hb', hdet⟩ := hblk b hb
  refine ⟨b', hb', fun a ↦ ?_⟩
  ext ⟨⟨u₁, e₁⟩, b₁⟩ ⟨⟨u₂, e₂⟩, b₂⟩
  have hu₁ : u₁ = () := Subsingleton.elim _ _; subst hu₁
  have hu₂ : u₂ = () := Subsingleton.elim _ _; subst hu₂
  rw [run_frameBlock_branch_apply]
  have hsub : (M ⊗ₖ Matrix.single b b 1).submatrix
        (fun p : Unit × ClsReg X Z S M' ↦ (ℓ.symm (p.1, e₁), p.2))
        (fun p : Unit × ClsReg X Z S M' ↦ (ℓ.symm (p.1, e₂), p.2)) =
      M (ℓ.symm ((), e₁)) (ℓ.symm ((), e₂)) • Matrix.single ((), b) ((), b) 1 := by
    ext ⟨v₁, c₁⟩ ⟨v₂, c₂⟩
    have hv₁ : v₁ = () := Subsingleton.elim _ _; subst hv₁
    have hv₂ : v₂ = () := Subsingleton.elim _ _; subst hv₂
    simp [submatrix_apply, kroneckerMap_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hsub, map_smul, hdet a]
  by_cases ha : a = ans
  · simp [ha, SubInstrument.relabel_branch_apply, submatrix_apply, kroneckerMap_apply,
      Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
  · simp [ha]

private theorem signQueryStep_apply {σ : Equiv.Perm Model.KeccakState}
    (sign : Fin n → Req → QuantumGame.Resp) (u : Fin n) (r : Req) (E : QReg) {A : QReg}
    (ℓ : A ≃ U × E) (a : QuantumGame.Resp) (ρ : Matrix (A × Unit) (A × Unit) ℂ) :
    ((runtimeOf (unitaryOracle (rpmPAct m σ)) sign).queryStep (.sign u r) E ℓ).branch a ρ =
      if a = sign u r then
        ((SubInstrument.relabel ℓ).branch () (ρ.submatrix (·, ()) (·, ()))) ⊗ₖ Matrix.single () () 1
      else 0 := by
  ext ⟨⟨u₁, e₁⟩, v₁⟩ ⟨⟨u₂, e₂⟩, v₂⟩
  have hu₁ : u₁ = () := Subsingleton.elim _ _; subst hu₁
  have hu₂ : u₂ = () := Subsingleton.elim _ _; subst hu₂
  change (((runtimeOf (unitaryOracle (rpmPAct m σ)) sign).queryStep (.sign u r) E ℓ).branch a ρ)
      (((), e₁), v₁) (((), e₂), v₂) = _
  have hv₁ : v₁ = () := by cases v₁; rfl
  have hv₂ : v₂ = () := by cases v₂; rfl
  subst hv₁; subst hv₂
  erw [branch_queryStep_apply]
  simp only [runtimeOf, unitaryOracle, DSubInstrument.branch_frame_apply, SubInstrument.branch_pure]
  by_cases ha : a = sign u r
  · subst ha
    simp only [↓reduceIte, Pi.single_eq_same, SubInstrument.relabel_branch_apply, submatrix_apply,
      kroneckerMap_apply, Matrix.single_apply, and_self, mul_one]
    erw [MatrixMap.amplify_apply]
    simp [LinearMap.id_apply, submatrix_apply]
  · simp only [ha, ↓reduceIte, Pi.single_eq_of_ne ha, Matrix.zero_apply]
    erw [MatrixMap.amplify_apply]
    simp [LinearMap.zero_apply]

private theorem direct_step_diagCls (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (π : Equiv.Perm (X × Z)) (d : Fin m → Bool) (E : QReg) {C : QReg}
    (ℓ : C ≃ Rpm m d × E) (ρ : Matrix (C × ClsReg X Z S M') (C × ClsReg X Z S M') ℂ)
    (hρ : DiagConsistent t ρ) :
    DiagConsistent t (((fnMixR (m := m) t m₀).run .instruments
        (layerBlock S M' π d E ℓ)).branch ⟨QReg.of (Rpm m d × E), ⟨rfl, ()⟩⟩ ρ) ∧
    ptraceCls (((fnMixR (m := m) t m₀).run .instruments
        (layerBlock S M' π d E ℓ)).branch ⟨QReg.of (Rpm m d × E), ⟨rfl, ()⟩⟩ ρ) =
      ((unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t π)))).queryStep d E ℓ).branch ()
        (ptraceCls ρ) :=
  lift_diagConsistent_step
    (((fnMixR (m := m) t m₀).run .instruments (layerBlock S M' π d E ℓ)).branch
      ⟨QReg.of (Rpm m d × E), ⟨rfl, ()⟩⟩)
    (((unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t π)))).queryStep d E ℓ).branch ())
    (fun M b hb ↦ by
      rw [layerBlock_on_single t m₀ π d E ℓ M b hb]
      refine ⟨diagConsistent_kronecker_single t _ b hb, ?_⟩
      rw [ptraceCls_kronecker_single]
      ext ⟨x₁, u₁⟩ ⟨x₂, u₂⟩
      have hu₁ : u₁ = () := Subsingleton.elim _ _; subst hu₁
      have hu₂ : u₂ = () := Subsingleton.elim _ _; subst hu₂
      simp [kroneckerMap_apply, submatrix_apply]
      rfl)
    ρ hρ

private theorem sign_step_diagCls (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (π : Equiv.Perm (X × Z)) (sign : Fin n → Req → QuantumGame.Resp)
    (signBlock : Fin n → Req → QComp (mixSpec X Z S M' m) U U QuantumGame.Resp)
    (hsign : ∀ u r, DetOn (m := m) t m₀ (signBlock u r) (sign u r))
    (u : Fin n) (r : Req) (E : QReg) {C : QReg} (ℓ : C ≃ U × E)
    (ρ : Matrix (C × ClsReg X Z S M') (C × ClsReg X Z S M') ℂ)
    (hρ : DiagConsistent t ρ) (a : QuantumGame.Resp) :
    DiagConsistent t (((fnMixR (m := m) t m₀).run .instruments
        (frameBlock (signBlock u r) E ℓ)).branch ⟨QReg.of (U × E), ⟨rfl, a⟩⟩ ρ) ∧
    ptraceCls (((fnMixR (m := m) t m₀).run .instruments
        (frameBlock (signBlock u r) E ℓ)).branch ⟨QReg.of (U × E), ⟨rfl, a⟩⟩ ρ) =
      ((runtimeOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t π)))) sign).queryStep
        (.sign u r) E ℓ).branch a (ptraceCls ρ) ∧
    (a ≠ sign u r →
      ((fnMixR (m := m) t m₀).run .instruments
        (frameBlock (signBlock u r) E ℓ)).branch ⟨QReg.of (U × E), ⟨rfl, a⟩⟩ ρ = 0) := by
  have hmain := lift_diagConsistent_step
    (((fnMixR (m := m) t m₀).run .instruments (frameBlock (signBlock u r) E ℓ)).branch
      ⟨QReg.of (U × E), ⟨rfl, a⟩⟩)
    (((runtimeOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t π)))) sign).queryStep
      (.sign u r) E ℓ).branch a)
    (fun M b hb ↦ by
      obtain ⟨b', hb', hfb⟩ := frameBlock_detOn_on_single t m₀ (hsign u r) E ℓ M b hb
      rw [hfb a]
      erw [signQueryStep_apply]
      by_cases ha : a = sign u r
      · subst ha
        simp only [↓reduceIte]
        refine ⟨diagConsistent_kronecker_single t _ b' hb', ?_⟩
        rw [ptraceCls_kronecker_single]
        have hsub : (M ⊗ₖ Matrix.single () () (1 : ℂ)).submatrix (·, ()) (·, ()) = M := by
          ext x₁ x₂; simp [submatrix_apply, kroneckerMap_apply]
        rw [hsub]
      · simp only [ha, ↓reduceIte]
        exact ⟨fun _ _ _ _ h ↦ absurd rfl h, by ext ⟨_, _⟩ ⟨_, _⟩; simp [ptraceCls]⟩)
    ρ hρ
  refine ⟨hmain.1, hmain.2, fun hne ↦
    lift_diagConsistent_zero
      (((fnMixR (m := m) t m₀).run .instruments (frameBlock (signBlock u r) E ℓ)).branch
        ⟨QReg.of (U × E), ⟨rfl, a⟩⟩)
      (fun M b hb ↦ by
        obtain ⟨_, _, hfb⟩ := frameBlock_detOn_on_single t m₀ (hsign u r) E ℓ M b hb
        rw [hfb a, ite_eq_right (fun h ↦ hne h)])
      ρ hρ⟩

private theorem run_compileMixAux_fnMixR (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (π : Equiv.Perm (X × Z)) (sign : Fin n → Req → QuantumGame.Resp)
    (signBlock : Fin n → Req → QComp (mixSpec X Z S M' m) U U QuantumGame.Resp)
    (hsign : ∀ u r, DetOn (m := m) t m₀ (signBlock u r) (sign u r)) {Y : QReg → Type}
    {C : QReg} (x : QuantumComp LocalSig.instruments (spec (Rpm m) n) Y C)
    (ρ : Matrix (C × ClsReg X Z S M') (C × ClsReg X Z S M') ℂ)
    (hρ : DiagConsistent t ρ) (p : Σ u, Y u) :
    DiagConsistent t (((fnMixR (m := m) t m₀).run .instruments
        (compileMixAux (S := S) (M' := M') π signBlock x)).branch p ρ) ∧
    ptraceCls (((fnMixR (m := m) t m₀).run .instruments
        (compileMixAux (S := S) (M' := M') π signBlock x)).branch p ρ) =
      ((runtimeOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t π)))) sign).run
        .instruments x).branch p (ptraceCls ρ) := by
  set Rorig := runtimeOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t π)))) sign
  induction x using QuantumComp.inductionOn with
  | pure C y =>
      have hcma : compileMixAux (S := S) (M' := M') π signBlock
          (QuantumComp.pure (spec := spec (Rpm m) n) y) =
          QuantumComp.pure (spec := mixSpec X Z S M' m) y := rfl
      rw [hcma, QuantumRuntime.run_pure, QuantumRuntime.run_pure]
      by_cases hp : p = ⟨C, y⟩
      · subst hp
        rw [DSubInstrument.branch_ret_self, DSubInstrument.branch_ret_self]
        exact ⟨hρ, rfl⟩
      · rw [DSubInstrument.branch_ret_of_ne (fun q : Σ u, Y u ↦ q.1 × ClsReg X Z S M') hp,
          DSubInstrument.branch_ret_of_ne (fun q : Σ u, Y u ↦ q.1 × Rorig.D.carrier) hp]
        refine ⟨fun _ _ _ _ h ↦ absurd rfl h, ?_⟩
        erw [LinearMap.zero_apply, LinearMap.zero_apply]
        ext ⟨c₁, u₁⟩ ⟨c₂, u₂⟩
        simp only [ptraceCls, of_apply, Matrix.zero_apply, Finset.sum_const_zero]
        rfl
  | primBind C o next ih =>
      rcases o with ⟨Ω, nextO, ins⟩
      have hcma : compileMixAux (S := S) (M' := M') π signBlock
          (QuantumComp.primBind (L := LocalSig.instruments) (spec := spec (Rpm m) n) ⟨Ω, nextO, ins⟩ next) =
          QuantumComp.primBind (L := LocalSig.instruments) (spec := mixSpec X Z S M' m) ⟨Ω, nextO, ins⟩
            fun ω ↦ compileMixAux (S := S) (M' := M') π signBlock (next ω) := rfl
      rw [hcma, QuantumRuntime.run_primBind]
      erw [QuantumRuntime.run_primBind]
      dsimp only [LocalSig.Interp.instruments]
      let P1 := ins.frame (ClsReg X Z S M')
      let K1 : ∀ ω : Ω, DSubInstrument (nextO ω × ClsReg X Z S M') (Σ u, Y u)
          (fun q ↦ q.1 × ClsReg X Z S M') := fun ω ↦
        (fnMixR (m := m) t m₀).run .instruments (compileMixAux π signBlock (next ω))
      let P2 := ins.frame Rorig.D.carrier
      let K2 : ∀ ω : Ω, DSubInstrument (nextO ω × Rorig.D.carrier) (Σ u, Y u)
          (fun q ↦ q.1 × Rorig.D.carrier) := fun ω ↦
        Rorig.run .instruments (next ω)
      rw [DSubInstrument.branch_bind_apply P1 K1]
      erw [DSubInstrument.branch_bind_apply P2 K2]
      have hstep (ω : Ω) := prim_step_diagCls ins t ρ hρ ω
      have hsum1 : Summable fun ω ↦ (K1 ω).branch p (P1.branch ω ρ) := by
        simpa only [LinearMap.comp_apply] using
          (P1.isCPTNIFamily.comp_eval (fun ω ↦ (K1 ω).isCPTNIFamily) p).summable_apply ρ
      have hsum2 : Summable fun ω ↦
          (((K2 ω).branch p (P2.branch ω (ptraceCls ρ))) : Matrix (p.1 × Unit) (p.1 × Unit) ℂ) :=
        (P2.isCPTNIFamily.comp_eval (fun ω ↦ (K2 ω).isCPTNIFamily) p).summable_apply (ptraceCls ρ)
      have hcongr (ω : Ω) :
          ptraceCls ((K1 ω).branch p (P1.branch ω ρ)) = (K2 ω).branch p (P2.branch ω (ptraceCls ρ)) := by
        rw [(ih ω (P1.branch ω ρ) (hstep ω).1).2, (hstep ω).2]
        rfl
      have hsum2' : Summable fun ω ↦ ptraceCls ((K1 ω).branch p (P1.branch ω ρ)) := by
        simp_rw [hcongr]
        exact hsum2
      refine ⟨diagConsistent_tsum _ hsum1 fun ω ↦ (ih ω (P1.branch ω ρ) (hstep ω).1).1, ?_⟩
      rw [ptraceCls_tsum _ hsum1 hsum2']
      exact tsum_congr hcongr
  | queryBind C port E ℓ next ih =>
      cases port with
      | direct d =>
          have hrunL : (fnMixR (m := m) t m₀).run .instruments
              (compileMixAux (S := S) (M' := M') π signBlock
                (QuantumComp.queryBind (spec := spec (Rpm m) n) (.direct d) E ℓ next)) =
              ((fnMixR (m := m) t m₀).run .instruments (layerBlock S M' π d E ℓ)).bind fun q ↦
                match q with
                | ⟨_, ⟨hEq, _⟩⟩ => by
                    subst hEq
                    exact (fnMixR (m := m) t m₀).run .instruments
                      (compileMixAux (S := S) (M' := M') π signBlock (next ())) :=
            (QuantumRuntime.run_bind (fnMixR (m := m) t m₀) .instruments
              (layerBlock S M' π d E ℓ) _).trans
              (congrArg _ (funext fun ⟨_, ⟨hEq, _⟩⟩ ↦ by subst hEq; rfl))
          rw [hrunL, QuantumRuntime.run_queryBind, DSubInstrument.branch_bind_apply]
          erw [DSubInstrument.branch_bind_unit, LinearMap.comp_apply]
          have huniq : ∀ q : Σ u, QuantumComp₂.Leaf (QReg.of (reg m (rpmReg (X × Z)) d × E)) Unit u,
              q = ⟨QReg.of (reg m (rpmReg (X × Z)) d × E), ⟨rfl, ()⟩⟩ := by
            rintro ⟨u, ⟨hEq, ⟨⟩⟩⟩; subst hEq; rfl
          rw [tsum_eq_single ⟨QReg.of (reg m (rpmReg (X × Z)) d × E), ⟨rfl, ()⟩⟩
            fun q hq ↦ absurd (huniq q) hq]
          have hmid := direct_step_diagCls t m₀ π d E ℓ ρ hρ
          have hnext := ih () _ hmid.1
          refine ⟨hnext.1, ?_⟩
          rw [hnext.2, hmid.2]
          rfl
      | sign u r =>
          have hrunL : (fnMixR (m := m) t m₀).run .instruments
              (compileMixAux (S := S) (M' := M') π signBlock
                (QuantumComp.queryBind (spec := spec (Rpm m) n) (.sign u r) E ℓ next)) =
              ((fnMixR (m := m) t m₀).run .instruments (frameBlock (signBlock u r) E ℓ)).bind fun q ↦
                match q with
                | ⟨_, ⟨hEq, ans⟩⟩ => by
                    subst hEq
                    exact (fnMixR (m := m) t m₀).run .instruments
                      (compileMixAux (S := S) (M' := M') π signBlock (next ans)) :=
            (QuantumRuntime.run_bind (fnMixR (m := m) t m₀) .instruments
              (frameBlock (signBlock u r) E ℓ) _).trans
              (congrArg _ (funext fun ⟨_, ⟨hEq, _⟩⟩ ↦ by subst hEq; rfl))
          rw [hrunL, QuantumRuntime.run_queryBind, DSubInstrument.branch_bind_apply]
          erw [DSubInstrument.branch_bind_apply]
          have hmid (a : QuantumGame.Resp) := sign_step_diagCls t m₀ π sign signBlock hsign u r E ℓ ρ hρ a
          rw [tsum_eq_single (⟨QReg.of (U × E), ⟨rfl, sign u r⟩⟩ :
              Σ v, QuantumComp₂.Leaf (QReg.of (U × E)) QuantumGame.Resp v)]
          · rw [tsum_eq_single (sign u r)]
            · have hnext := ih (sign u r) _ (hmid (sign u r)).1
              refine ⟨hnext.1, ?_⟩
              rw [hnext.2, (hmid (sign u r)).2.1]
            · intro a ha
              erw [signQueryStep_apply]
              rw [ite_eq_right (fun h ↦ ha h)]
              erw [map_zero]
          · rintro ⟨v, ⟨hEq, a⟩⟩ hq
            subst hEq
            have ha : a ≠ sign u r := fun h ↦ hq (by subst h; rfl)
            rw [(hmid a).2.2 ha, map_zero]

/-- **Main `compileMix` equivalence on `fnMixR`**: running `compileMix π signBlock x` against
`fnMixR t m₀` yields the exact same output law as running `x` against the permutation
`spongeViewInv (spongePerm t π)` and signing oracle `sign`. -/
theorem evalDistMap_compileMix_fnMixR (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M')
    (π : Equiv.Perm (X × Z)) (sign : Fin n → Req → QuantumGame.Resp)
    (signBlock : Fin n → Req → QComp (mixSpec X Z S M' m) U U QuantumGame.Resp)
    (hsign : ∀ u r, DetOn (m := m) t m₀ (signBlock u r) (sign u r))
    {α : Type} (x : QComp (spec (Rpm m) n) U U α) (ρ : SubState U)
    {γ : Type*} [MeasurableSpace γ] (f : (Σ u, QuantumComp₂.Leaf U α u) → γ) :
    (fnMixR (m := m) t m₀).evalDistMap .instruments (compileMix π signBlock x) ρ f =
      (runtimeOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t π)))) sign).evalDistMap
        .instruments x ρ f := by
  have hinit : DiagConsistent t (ρ.matrix ⊗ₖ (fnMixR (m := m) t m₀).init.matrix) := by
    dsimp only [fnMixR]
    rw [SubState.matrix_basis]
    exact diagConsistent_kronecker_single t ρ.matrix (hwEmpty X Z, m₀)
      (by simp [Consistent, overwrite, hwEmpty])
  have hptr : ptraceCls (ρ.matrix ⊗ₖ (fnMixR (m := m) t m₀).init.matrix) =
      ρ.matrix ⊗ₖ (runtimeOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t π)))) sign).init.matrix := by
    dsimp only [fnMixR, runtimeOf, unitaryOracle]
    rw [SubState.matrix_basis, SubState.matrix_basis]
    exact ptraceCls_kronecker_single ρ.matrix (hwEmpty X Z, m₀)
  refine Measure.ext fun E hE ↦ ?_
  rw [QuantumRuntime.evalDistMap_apply (fnMixR (m := m) t m₀) .instruments
      (compileMix π signBlock x) ρ f hE,
    QuantumRuntime.evalDistMap_apply
      (runtimeOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t π)))) sign) .instruments
      x ρ f hE]
  refine tsum_congr fun p ↦ ?_
  have htr := congrArg Matrix.trace
    (run_compileMixAux_fnMixR t m₀ π sign signBlock hsign x _ hinit p).2
  rw [trace_ptraceCls, hptr] at htr
  have hjp1 : ((fnMixR (m := m) t m₀).jointPost .instruments
      (compileMix π signBlock x) ρ p).matrix =
      ((fnMixR (m := m) t m₀).run .instruments (compileMixAux π signBlock x)).branch p
        (ρ.matrix ⊗ₖ (fnMixR (m := m) t m₀).init.matrix) := rfl
  have hjp2 : ((runtimeOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t π)))) sign).jointPost
      .instruments x ρ p).matrix =
      ((runtimeOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t π)))) sign).run .instruments x).branch p
        (ρ.matrix ⊗ₖ (runtimeOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t π)))) sign).init.matrix) := rfl
  rw [hjp1, hjp2, htr]
  rfl

/-- Prepending a deterministic classical prefix `pre` (returning `()`) and appending a
deterministic classical post-processor `post` (returning `g a`) on `fnMixR t m₀` yields the exact
same law as running `x` against `spongePerm t π` and `sign` and mapping outputs through `g`. -/
theorem evalDistMap_pre_compileMix_post_fnMixR (t : (Z → X) × (X → Z) × (X → Z))
    (m₀ : Finset S × M') (π : Equiv.Perm (X × Z)) (sign : Fin n → Req → QuantumGame.Resp)
    (signBlock : Fin n → Req → QComp (mixSpec X Z S M' m) U U QuantumGame.Resp)
    (hsign : ∀ u r, DetOn (m := m) t m₀ (signBlock u r) (sign u r))
    (pre : QComp (mixSpec X Z S M' m) U U Unit) (hpre : DetOn (m := m) t m₀ pre ())
    {α β : Type} (x : QComp (spec (Rpm m) n) U U α)
    (post : α → QComp (mixSpec X Z S M' m) U U β) (g : α → β)
    (hpost : ∀ a, DetOn (m := m) t m₀ (post a) (g a))
    (ρ : SubState U) {γ : Type*} [MeasurableSpace γ] (f : β → γ) :
    (fnMixR (m := m) t m₀).evalDistMap .instruments
        (pre.bind fun _ ↦ (compileMix π signBlock x).bind post) ρ
        (fun p ↦ f p.2.2) =
      (runtimeOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t π)))) sign).evalDistMap
        .instruments x ρ (fun p ↦ f (g p.2.2)) := by
  have hρ_eq : ρ.matrix = ρ.matrix () () • Matrix.single () () 1 := by
    ext ⟨⟩ ⟨⟩
    simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, and_self, ↓reduceIte, mul_one]
  have hpre' : ∃ b₁ : ClsReg X Z S M', Consistent b₁.1 t ∧
      ((fnMixR (m := m) t m₀).run .instruments pre).branch ⟨U, ⟨rfl, ()⟩⟩
        (ρ.matrix ⊗ₖ (fnMixR (m := m) t m₀).init.matrix) =
      ρ.matrix ⊗ₖ Matrix.single b₁ b₁ 1 := by
    obtain ⟨b₁, hb₁, hdet⟩ := hpre (hwEmpty X Z, m₀) (by simp [Consistent, overwrite, hwEmpty])
    refine ⟨b₁, hb₁, ?_⟩
    dsimp only [fnMixR]
    rw [SubState.matrix_basis, hρ_eq, smul_kronecker, map_smul]
    have h1 : (Matrix.single () () (1 : ℂ) ⊗ₖ Matrix.single (hwEmpty X Z, m₀) (hwEmpty X Z, m₀) 1) =
        Matrix.single ((), (hwEmpty X Z, m₀)) ((), (hwEmpty X Z, m₀)) 1 := by
      ext ⟨⟨⟩, b'⟩ ⟨⟨⟩, b''⟩; simp [kroneckerMap_apply, Matrix.single_apply]
    have h2 : (Matrix.single () () (1 : ℂ) ⊗ₖ Matrix.single b₁ b₁ 1) =
        Matrix.single ((), b₁) ((), b₁) 1 := by
      ext ⟨⟨⟩, b'⟩ ⟨⟨⟩, b''⟩; simp [kroneckerMap_apply, Matrix.single_apply]
    rw [h1, hdet ()]
    simp only [↓reduceIte, ← h2, ← smul_kronecker]
  obtain ⟨b₁, hb₁, hpre_b⟩ := hpre'
  set Rorig := runtimeOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t π)))) sign
  have hmid (a : α) :
      DiagConsistent t (((fnMixR (m := m) t m₀).run .instruments (compileMix π signBlock x)).branch
        ⟨U, ⟨rfl, a⟩⟩ (ρ.matrix ⊗ₖ Matrix.single b₁ b₁ 1)) ∧
      ptraceCls (((fnMixR (m := m) t m₀).run .instruments (compileMix π signBlock x)).branch
        ⟨U, ⟨rfl, a⟩⟩ (ρ.matrix ⊗ₖ Matrix.single b₁ b₁ 1)) =
      (Rorig.run .instruments x).branch ⟨U, ⟨rfl, a⟩⟩ (ρ.matrix ⊗ₖ Rorig.init.matrix) := by
    have h := run_compileMixAux_fnMixR t m₀ π sign signBlock hsign x
      (ρ.matrix ⊗ₖ Matrix.single b₁ b₁ 1) (diagConsistent_kronecker_single t ρ.matrix b₁ hb₁)
      ⟨U, ⟨rfl, a⟩⟩
    rw [ptraceCls_kronecker_single] at h
    exact h
  have hpost_tr (a : α) (M : Matrix (U × ClsReg X Z S M') (U × ClsReg X Z S M') ℂ)
      (hM : DiagConsistent t M) (b : β) :
      (((fnMixR (m := m) t m₀).run .instruments (post a)).branch ⟨U, ⟨rfl, b⟩⟩ M).trace =
        if b = g a then M.trace else 0 :=
    trace_diagConsistent_of_single
      (((fnMixR (m := m) t m₀).run .instruments (post a)).branch ⟨U, ⟨rfl, b⟩⟩)
      (fun c hc ↦ by
        obtain ⟨c', _, hdet⟩ := hpost a c hc
        exact ⟨c', hdet b⟩)
      M hM
  let eα : α ≃ Σ u, QuantumComp₂.Leaf U α u :=
    { toFun := fun a ↦ ⟨U, ⟨rfl, a⟩⟩
      invFun := fun ⟨_, ⟨_, a⟩⟩ ↦ a
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ⟨hEq, _⟩⟩ ↦ by subst hEq; rfl }
  let eβ : β ≃ Σ u, QuantumComp₂.Leaf U β u :=
    { toFun := fun b ↦ ⟨U, ⟨rfl, b⟩⟩
      invFun := fun ⟨_, ⟨_, b⟩⟩ ↦ b
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ⟨hEq, _⟩⟩ ↦ by subst hEq; rfl }
  have htr_all (b : β) :
      ENNReal.ofReal (((fnMixR (m := m) t m₀).jointPost .instruments
        (pre.bind fun _ ↦ (compileMix π signBlock x).bind post) ρ ⟨U, ⟨rfl, b⟩⟩).matrix.trace).re =
      ∑' a : α, if b = g a then
        ENNReal.ofReal ((Rorig.jointPost .instruments x ρ ⟨U, ⟨rfl, a⟩⟩).matrix.trace).re
      else 0 := by
    erw [QuantumRuntime.matrix_jointPost]
    erw [run_qcomp_bind]
    rw [DSubInstrument.branch_bind_apply]
    have huniqU : ∀ q : Σ u, QuantumComp₂.Leaf U Unit u, q = ⟨U, ⟨rfl, ()⟩⟩ := by
      rintro ⟨u, ⟨hEq, ⟨⟩⟩⟩; subst hEq; rfl
    rw [tsum_eq_single ⟨U, ⟨rfl, ()⟩⟩ fun q hq ↦ absurd (huniqU q) hq, hpre_b]
    dsimp only
    erw [run_qcomp_bind]
    rw [DSubInstrument.branch_bind_apply]
    let Pmid := (fnMixR (m := m) t m₀).run .instruments (compileMix π signBlock x)
    let Kpost : ∀ p : Σ u, QuantumComp₂.Leaf U α u,
        DSubInstrument (p.1 × ClsReg X Z S M') (Σ u, QuantumComp₂.Leaf U β u)
          (fun q ↦ q.1 × ClsReg X Z S M') :=
      fun p ↦ match p with
        | ⟨_, ⟨hEq, a⟩⟩ => by subst hEq; exact (fnMixR (m := m) t m₀).run .instruments (post a)
    have hρb1_pos : (ρ.matrix ⊗ₖ Matrix.single b₁ b₁ (1 : ℂ)).PosSemidef := by
      have h := (ρ.prod (SubState.basis b₁)).posSemidef
      simpa only [SubState.matrix_prod, SubState.matrix_basis] using h
    have hsumMat : Summable fun p : Σ u, QuantumComp₂.Leaf U α u ↦
        (Kpost p).branch ⟨U, ⟨rfl, b⟩⟩ (Pmid.branch p (ρ.matrix ⊗ₖ Matrix.single b₁ b₁ 1)) :=
      (Pmid.isCPTNIFamily.comp_eval (fun p ↦ (Kpost p).isCPTNIFamily) ⟨U, ⟨rfl, b⟩⟩).summable_apply _
    refine (congrArg (fun M : Matrix (U × ClsReg X Z S M') (U × ClsReg X Z S M') ℂ ↦
      ENNReal.ofReal M.trace.re) (tsum_congr (g := fun p : Σ u, QuantumComp₂.Leaf U α u ↦
        (Kpost p).branch ⟨U, ⟨rfl, b⟩⟩ (Pmid.branch p (ρ.matrix ⊗ₖ Matrix.single b₁ b₁ 1)))
        fun ⟨_, ⟨hEq, _⟩⟩ ↦ by subst hEq; rfl)).trans ?_
    rw [Matrix.ofReal_trace_re_tsum hsumMat (fun p ↦
        (Kpost p).posSemidef_branch_apply _ (Pmid.posSemidef_branch_apply _ hρb1_pos)),
      ← eα.tsum_eq]
    refine tsum_congr fun a ↦ ?_
    dsimp only [eα, Kpost, Pmid, Equiv.coe_fn_mk]
    rw [hpost_tr a _ (hmid a).1 b]
    by_cases hbg : b = g a
    · simp only [hbg, ↓reduceIte]
      have h := congrArg (fun M ↦ M.trace.re) (hmid a).2
      rw [trace_ptraceCls] at h
      rw [h]; rfl
    · simp [hbg]
  refine Measure.ext fun E hE ↦ ?_
  rw [QuantumRuntime.evalDistMap_apply (fnMixR (m := m) t m₀) .instruments
      (pre.bind fun _ ↦ (compileMix π signBlock x).bind post) ρ (fun p ↦ f p.2.2) hE,
    QuantumRuntime.evalDistMap_apply Rorig .instruments x ρ (fun p ↦ f (g p.2.2)) hE]
  rw [← eβ.tsum_eq, ← eα.tsum_eq]
  have hL : (∑' b : β, ENNReal.ofReal (((fnMixR (m := m) t m₀).jointPost .instruments
        (pre.bind fun _ ↦ (compileMix π signBlock x).bind post) ρ (eβ b)).matrix.trace).re *
        E.indicator 1 (f (eβ b).2.2)) =
      ∑' b : β, ∑' a : α, (if b = g a then
        ENNReal.ofReal ((Rorig.jointPost .instruments x ρ ⟨U, ⟨rfl, a⟩⟩).matrix.trace).re else 0) *
        E.indicator 1 (f b) := by
    refine tsum_congr fun b ↦ ?_
    change ENNReal.ofReal (((fnMixR (m := m) t m₀).jointPost .instruments
        (pre.bind fun _ ↦ (compileMix π signBlock x).bind post) ρ ⟨U, ⟨rfl, b⟩⟩).matrix.trace).re *
        E.indicator 1 (f b) = _
    rw [htr_all b, ENNReal.tsum_mul_right]
  rw [hL, tsum_comm]
  refine tsum_congr fun a ↦ ?_
  dsimp only [eα, Equiv.coe_fn_mk]
  rw [tsum_eq_single (g a) fun b hb ↦ by simp [hb]]
  simp

/-- Accumulated label set along a signing log. -/
def labelOfLog (Δ : Fin n → Req → QuantumGame.Resp → Finset S) (log : Log n) : Finset S :=
  log.foldl (fun acc e ↦ acc ∪ Δ e.1.1 e.1.2 e.2) ∅

private theorem labelOfLog_append (Δ : Fin n → Req → QuantumGame.Resp → Finset S)
    (log : Log n) (e : (Fin n × Req) × QuantumGame.Resp) :
    labelOfLog Δ (log ++ [e]) = labelOfLog Δ log ∪ Δ e.1.1 e.1.2 e.2 := by
  simp [labelOfLog, List.foldl_append]

private def DiagConsistentLabel (t : (Z → X) × (X → Z) × (X → Z)) (T : Finset S) {A : Type}
    (ρ : Matrix (A × ClsReg X Z S M') (A × ClsReg X Z S M') ℂ) : Prop :=
  ∀ a₁ a₂ b₁ b₂, ρ (a₁, b₁) (a₂, b₂) ≠ 0 → b₁ = b₂ ∧ Consistent b₁.1 t ∧ b₁.2.1 = T

private theorem diagConsistentLabel_toDiagConsistent {t : (Z → X) × (X → Z) × (X → Z)}
    {T : Finset S} {A : Type} {ρ : Matrix (A × ClsReg X Z S M') (A × ClsReg X Z S M') ℂ}
    (h : DiagConsistentLabel t T ρ) : DiagConsistent t ρ :=
  fun a₁ a₂ b₁ b₂ hne ↦ let ⟨hb, hc, _⟩ := h a₁ a₂ b₁ b₂ hne; ⟨hb, hc⟩

private theorem diagConsistentLabel_kronecker_single (t : (Z → X) × (X → Z) × (X → Z))
    {A : Type} (M : Matrix A A ℂ) (b : ClsReg X Z S M') (hb : Consistent b.1 t) :
    DiagConsistentLabel t b.2.1 (M ⊗ₖ Matrix.single b b 1) := by
  intro a₁ a₂ b₁ b₂ hne
  simp only [kroneckerMap_apply, Matrix.single_apply] at hne
  have h1 : b = b₁ ∧ b = b₂ := by
    by_contra hc; exact hne (by simp [hc])
  rcases h1 with ⟨rfl, rfl⟩
  exact ⟨rfl, hb, rfl⟩

private theorem diagConsistentLabel_tsum {ι : Type*} {A : Type} (t : (Z → X) × (X → Z) × (X → Z))
    (T : Finset S) (f : ι → Matrix (A × ClsReg X Z S M') (A × ClsReg X Z S M') ℂ)
    (hf : Summable f) (h : ∀ i, DiagConsistentLabel t T (f i)) :
    DiagConsistentLabel t T (∑' i, f i) := by
  intro a₁ a₂ b₁ b₂ hne
  rw [matrix_tsum_apply _ hf] at hne
  obtain ⟨i, hi⟩ : ∃ i, f i (a₁, b₁) (a₂, b₂) ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (by simp_rw [hall]; exact tsum_zero)
  exact h i a₁ a₂ b₁ b₂ hi

private theorem lift_diagConsistentLabel {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {t : (Z → X) × (X → Z) × (X → Z)} {T T' : Finset S}
    (Φ : MatrixMap (A × ClsReg X Z S M') (B × ClsReg X Z S M'))
    (hΦ : ∀ (M : Matrix A A ℂ) (b : ClsReg X Z S M'), Consistent b.1 t → b.2.1 = T →
      DiagConsistentLabel t T' (Φ (M ⊗ₖ Matrix.single b b 1)))
    (ρ : Matrix (A × ClsReg X Z S M') (A × ClsReg X Z S M') ℂ)
    (hρ : DiagConsistentLabel t T ρ) :
    DiagConsistentLabel t T' (Φ ρ) := by
  have hdecomp : ρ = ∑ b : ClsReg X Z S M',
      if Consistent b.1 t ∧ b.2.1 = T then
        (ρ.submatrix (·, b) (·, b)) ⊗ₖ Matrix.single b b 1
      else 0 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    rw [Matrix.sum_apply]
    by_cases h0 : ρ (a₁, b₁) (a₂, b₂) = 0
    · rw [h0, Eq.comm]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with hb
      · simp only [kroneckerMap_apply, submatrix_apply, Matrix.single_apply]
        by_cases hbb : b = b₁ ∧ b = b₂
        · rcases hbb with ⟨rfl, rfl⟩; simp [h0]
        · simp [hbb]
      · rfl
    · obtain ⟨rfl, hc, hl⟩ := hρ a₁ a₂ b₁ b₂ h0
      rw [Finset.sum_eq_single b₁]
      · simp [hc, hl, kroneckerMap_apply]
      · intro b _ hb
        split_ifs <;> simp [kroneckerMap_apply, hb]
      · intro hmem; exact absurd (Finset.mem_univ b₁) hmem
  rw [hdecomp, map_sum]
  intro c₁ c₂ b₁ b₂ hne
  rw [Matrix.sum_apply] at hne
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  split_ifs at hb with hcond
  · exact hΦ (ρ.submatrix (·, b) (·, b)) b hcond.1 hcond.2 c₁ c₂ b₁ b₂ hb
  · rw [map_zero, Matrix.zero_apply] at hb; exact absurd rfl hb

private theorem label_compileMixAux_logSigns_fnMixR (t : (Z → X) × (X → Z) × (X → Z))
    (m₀ : Finset S × M') (π : Equiv.Perm (X × Z)) (sign : Fin n → Req → QuantumGame.Resp)
    (Δ : Fin n → Req → QuantumGame.Resp → Finset S)
    (signBlock : Fin n → Req → QComp (mixSpec X Z S M' m) U U QuantumGame.Resp)
    (hsign : ∀ u r, DetOnLabel (m := m) t m₀ (signBlock u r) (sign u r) (Δ u r (sign u r)))
    {B : QReg} {α : Type} {C : QReg} (x : QComp (spec (Rpm m) n) C B α) (T₀ : Finset S)
    (log : Log n) (ρ : Matrix (C × ClsReg X Z S M') (C × ClsReg X Z S M') ℂ)
    (hρ : DiagConsistentLabel t (T₀ ∪ labelOfLog Δ log) ρ)
    (o : α × Log n) :
    DiagConsistentLabel t (T₀ ∪ labelOfLog Δ o.2)
      (((fnMixR (m := m) t m₀).run .instruments
        (compileMixAux (S := S) (M' := M') π signBlock (logSigns logLeaf x log))).branch
          ⟨B, ⟨rfl, o⟩⟩ ρ) := by
  induction x using QuantumComp.inductionOn generalizing log with
  | pure C l =>
      rcases l with ⟨hEq, a⟩; subst hEq
      have hc : compileMixAux (S := S) (M' := M') π signBlock
          (logSigns logLeaf (QuantumComp.pure (spec := spec (Rpm m) n) ⟨rfl, a⟩) log) =
          QuantumComp.pure (spec := mixSpec X Z S M' m) (⟨rfl, (a, log)⟩ : QuantumComp₂.Leaf C (α × Log n) C) := rfl
      rw [hc, QuantumRuntime.run_pure]
      by_cases hp : (⟨C, ⟨rfl, o⟩⟩ : Σ u, QuantumComp₂.Leaf C (α × Log n) u) = ⟨C, ⟨rfl, (a, log)⟩⟩
      · have ho : o = (a, log) := by cases hp; rfl
        subst ho
        rw [DSubInstrument.branch_ret_self]
        exact hρ
      · rw [DSubInstrument.branch_ret_of_ne _ hp]
        intro _ _ _ _ h; exact absurd rfl h
  | primBind C o' next ih =>
      rcases o' with ⟨Ω, nextO, ins⟩
      have hc : compileMixAux (S := S) (M' := M') π signBlock
          (logSigns logLeaf (QuantumComp.primBind (L := LocalSig.instruments) (spec := spec (Rpm m) n)
            ⟨Ω, nextO, ins⟩ next) log) =
          QuantumComp.primBind (L := LocalSig.instruments) (spec := mixSpec X Z S M' m) ⟨Ω, nextO, ins⟩
            fun ω ↦ compileMixAux (S := S) (M' := M') π signBlock (logSigns logLeaf (next ω) log) := rfl
      rw [hc]
      erw [QuantumRuntime.run_primBind, DSubInstrument.branch_bind_apply]
      dsimp only [LocalSig.Interp.instruments]
      have hsum : Summable fun ω : Ω ↦
          (((fnMixR (m := m) t m₀).run .instruments
            (compileMixAux π signBlock (logSigns logLeaf (next ω) log))).branch ⟨B, ⟨rfl, o⟩⟩)
            ((ins.frame (ClsReg X Z S M')).branch ω ρ) :=
        ((ins.frame (ClsReg X Z S M')).isCPTNIFamily.comp_eval
          (fun ω ↦ ((fnMixR (m := m) t m₀).run .instruments
            (compileMixAux π signBlock (logSigns logLeaf (next ω) log))).isCPTNIFamily) _).summable_apply ρ
      refine diagConsistentLabel_tsum t _ _ hsum fun ω ↦ ih ω log _ ?_
      exact lift_diagConsistentLabel ((ins.frame (ClsReg X Z S M')).branch ω)
        (fun M b hb hlab ↦ by
          rw [DSubInstrument.branch_frame_apply]
          have heq : (ins.branch ω).amplify (ClsReg X Z S M') (M ⊗ₖ Matrix.single b b 1) =
              ins.branch ω M ⊗ₖ Matrix.single b b 1 := by
            ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
            rw [MatrixMap.amplify_apply, kroneckerMap_apply, Matrix.single_apply]
            by_cases hbb : b₁ = b ∧ b₂ = b
            · rcases hbb with ⟨hb1, hb2⟩
              rw [hb1, hb2]
              have hs : (M ⊗ₖ Matrix.single b b (1 : ℂ)).submatrix (·, b) (·, b) = M := by
                ext y₁ y₂; simp [kroneckerMap_apply]
              rw [hs]; simp
            · have hs : (M ⊗ₖ Matrix.single b b (1 : ℂ)).submatrix (·, b₁) (·, b₂) = 0 := by
                ext y₁ y₂
                simp only [submatrix_apply, kroneckerMap_apply, Matrix.single_apply, Matrix.zero_apply]
                split_ifs with h
                · exact absurd ⟨h.1.symm, h.2.symm⟩ hbb
                · simp
              rw [hs, map_zero, Matrix.zero_apply]
              split_ifs with h
              · exact absurd ⟨h.1.symm, h.2.symm⟩ hbb
              · simp
          rw [heq, ← hlab]
          exact diagConsistentLabel_kronecker_single t _ b hb)
        ρ hρ
  | queryBind C port E ℓ next ih =>
      cases port with
      | direct d =>
          have hrun : (fnMixR (m := m) t m₀).run .instruments
              (compileMixAux (S := S) (M' := M') π signBlock
                (logSigns logLeaf (QuantumComp.queryBind (spec := spec (Rpm m) n) (.direct d) E ℓ next) log)) =
              ((fnMixR (m := m) t m₀).run .instruments (layerBlock S M' π d E ℓ)).bind fun q ↦
                match q with
                | ⟨_, ⟨hEq, _⟩⟩ => by
                    subst hEq
                    exact (fnMixR (m := m) t m₀).run .instruments
                      (compileMixAux π signBlock (logSigns logLeaf (next ()) log)) :=
            (QuantumRuntime.run_bind (fnMixR (m := m) t m₀) .instruments
              (layerBlock S M' π d E ℓ) _).trans
              (congrArg _ (funext fun ⟨_, ⟨hEq, _⟩⟩ ↦ by subst hEq; rfl))
          rw [hrun, DSubInstrument.branch_bind_apply]
          have huniq : ∀ q : Σ u, QuantumComp₂.Leaf (QReg.of (reg m (rpmReg (X × Z)) d × E)) Unit u,
              q = ⟨QReg.of (reg m (rpmReg (X × Z)) d × E), ⟨rfl, ()⟩⟩ := by
            rintro ⟨u, ⟨hEq, ⟨⟩⟩⟩; subst hEq; rfl
          rw [tsum_eq_single ⟨QReg.of (reg m (rpmReg (X × Z)) d × E), ⟨rfl, ()⟩⟩
            fun q hq ↦ absurd (huniq q) hq]
          refine ih () log _ ?_
          exact lift_diagConsistentLabel
            (((fnMixR (m := m) t m₀).run .instruments (layerBlock S M' π d E ℓ)).branch
              ⟨QReg.of (reg m (rpmReg (X × Z)) d × E), ⟨rfl, ()⟩⟩)
            (fun M b hb hlab ↦ by
              rw [layerBlock_on_single t m₀ π d E ℓ M b hb, ← hlab]
              exact diagConsistentLabel_kronecker_single t _ b hb)
            ρ hρ
      | sign u r =>
          have hrun : (fnMixR (m := m) t m₀).run .instruments
              (compileMixAux (S := S) (M' := M') π signBlock
                (logSigns logLeaf (QuantumComp.queryBind (spec := spec (Rpm m) n) (.sign u r) E ℓ next) log)) =
              ((fnMixR (m := m) t m₀).run .instruments (frameBlock (signBlock u r) E ℓ)).bind fun q ↦
                match q with
                | ⟨_, ⟨hEq, a⟩⟩ => by
                    subst hEq
                    exact (fnMixR (m := m) t m₀).run .instruments
                      (compileMixAux π signBlock (logSigns logLeaf (next a) (log ++ [((u, r), a)]))) :=
            (QuantumRuntime.run_bind (fnMixR (m := m) t m₀) .instruments
              (frameBlock (signBlock u r) E ℓ) _).trans
              (congrArg _ (funext fun ⟨_, ⟨hEq, _⟩⟩ ↦ by subst hEq; rfl))
          rw [hrun, DSubInstrument.branch_bind_apply]
          have hmid_zero (a : QuantumGame.Resp) (hne : a ≠ sign u r) :
              (((fnMixR (m := m) t m₀).run .instruments (frameBlock (signBlock u r) E ℓ)).branch
                ⟨QReg.of (U × E), ⟨rfl, a⟩⟩) ρ = 0 :=
            lift_diagConsistent_zero
              (((fnMixR (m := m) t m₀).run .instruments (frameBlock (signBlock u r) E ℓ)).branch
                ⟨QReg.of (U × E), ⟨rfl, a⟩⟩)
              (fun M b hb ↦ by
                obtain ⟨_, _, hfb⟩ := frameBlock_detOn_on_single t m₀ (hsign u r).toDetOn E ℓ M b hb
                rw [hfb a, ite_eq_right (fun h ↦ hne h)])
              ρ (diagConsistentLabel_toDiagConsistent hρ)
          rw [tsum_eq_single ⟨QReg.of (U × E), ⟨rfl, sign u r⟩⟩]
          · refine ih (sign u r) (log ++ [((u, r), sign u r)]) _ ?_
            rw [labelOfLog_append, ← Finset.union_assoc]
            exact lift_diagConsistentLabel
              (((fnMixR (m := m) t m₀).run .instruments (frameBlock (signBlock u r) E ℓ)).branch
                ⟨QReg.of (U × E), ⟨rfl, sign u r⟩⟩)
              (fun M b hb hlab ↦ by
                obtain ⟨b', hb', hlab', hdet⟩ := hsign u r b hb
                have hfb : ((fnMixR (m := m) t m₀).run .instruments (frameBlock (signBlock u r) E ℓ)).branch
                    ⟨QReg.of (U × E), ⟨rfl, sign u r⟩⟩ (M ⊗ₖ Matrix.single b b 1) =
                    ((SubInstrument.relabel ℓ).branch () M) ⊗ₖ Matrix.single b' b' 1 := by
                  ext ⟨⟨u₁, e₁⟩, b₁⟩ ⟨⟨u₂, e₂⟩, b₂⟩
                  have hu₁ : u₁ = () := Subsingleton.elim _ _; subst hu₁
                  have hu₂ : u₂ = () := Subsingleton.elim _ _; subst hu₂
                  rw [run_frameBlock_branch_apply]
                  have hsub : (M ⊗ₖ Matrix.single b b 1).submatrix
                        (fun p : Unit × ClsReg X Z S M' ↦ (ℓ.symm (p.1, e₁), p.2))
                        (fun p : Unit × ClsReg X Z S M' ↦ (ℓ.symm (p.1, e₂), p.2)) =
                      M (ℓ.symm ((), e₁)) (ℓ.symm ((), e₂)) • Matrix.single ((), b) ((), b) 1 := by
                    ext ⟨v₁, c₁⟩ ⟨v₂, c₂⟩
                    have hv₁ : v₁ = () := Subsingleton.elim _ _; subst hv₁
                    have hv₂ : v₂ = () := Subsingleton.elim _ _; subst hv₂
                    simp [submatrix_apply, kroneckerMap_apply, Matrix.single_apply,
                      Matrix.smul_apply, smul_eq_mul]
                  rw [hsub, map_smul, hdet (sign u r)]
                  simp only [↓reduceIte]
                  simp [SubInstrument.relabel_branch_apply, submatrix_apply, kroneckerMap_apply,
                    Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
                rw [hfb, ← hlab, ← hlab']
                exact diagConsistentLabel_kronecker_single t _ b' hb')
              ρ hρ
          · rintro ⟨u', ⟨hEq, a⟩⟩ hne
            subst hEq
            have ha : a ≠ sign u r := fun h ↦ hne (by subst h; rfl)
            rw [hmid_zero a ha, map_zero]

/-- Running `pre ;; compileMix π signBlock (logged x) ;; (fun o ↦ mixReadRec.bind fun opened ↦ pure (o, opened))`
on `fnMixR t m₀` yields the exact law of `(o, m₀.1 ∪ labelOfLog Δ o.2)` under `logged x` against
`spongePerm t π` and `sign`. -/
theorem evalDistMap_pre_compileMix_logged_readRec_fnMixR (t : (Z → X) × (X → Z) × (X → Z))
    (m₀ : Finset S × M') (π : Equiv.Perm (X × Z)) (sign : Fin n → Req → QuantumGame.Resp)
    (Δ : Fin n → Req → QuantumGame.Resp → Finset S)
    (signBlock : Fin n → Req → QComp (mixSpec X Z S M' m) U U QuantumGame.Resp)
    (hsign : ∀ u r, DetOnLabel (m := m) t m₀ (signBlock u r) (sign u r) (Δ u r (sign u r)))
    (pre : QComp (mixSpec X Z S M' m) U U Unit) (hpre : DetOnLabel (m := m) t m₀ pre () ∅)
    {α : Type} (x : QComp (spec (Rpm m) n) U U α) (ρ : SubState U)
    {γ : Type*} [MeasurableSpace γ] (f : (α × Log n) × Finset S → γ) :
    (fnMixR (m := m) t m₀).evalDistMap .instruments
        (pre.bind fun _ ↦ (compileMix (S := S) (M' := M') π signBlock (logged x)).bind fun o ↦
          mixReadRec.bind fun opened ↦ IFreeM.pure ⟨rfl, (o, opened)⟩)
        ρ (fun p ↦ f p.2.2) =
      (runtimeOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t π)))) sign).evalDistMap
        .instruments (logged x) ρ (fun p ↦ f (p.2.2, m₀.1 ∪ labelOfLog Δ p.2.2.2)) := by
  have hpre' : ∃ b₁ : ClsReg X Z S M', Consistent b₁.1 t ∧ b₁.2.1 = m₀.1 ∧
      ((fnMixR (m := m) t m₀).run .instruments pre).branch ⟨U, ⟨rfl, ()⟩⟩
        (ρ.matrix ⊗ₖ (fnMixR (m := m) t m₀).init.matrix) =
      ρ.matrix ⊗ₖ Matrix.single b₁ b₁ 1 := by
    obtain ⟨b₁, hb₁, hlab₁, hdet⟩ := hpre (hwEmpty X Z, m₀) (by simp [Consistent, overwrite, hwEmpty])
    refine ⟨b₁, hb₁, by simpa using hlab₁, ?_⟩
    have hρm : ρ.matrix = (ρ.matrix () ()) • Matrix.single () () (1 : ℂ) := by
      ext u₁ u₂
      have hu₁ : u₁ = () := Subsingleton.elim _ _; subst hu₁
      have hu₂ : u₂ = () := Subsingleton.elim _ _; subst hu₂
      simp
    rw [hρm, smul_kronecker, map_smul]
    dsimp only [fnMixR]
    rw [SubState.matrix_basis]
    have h1 : (Matrix.single () () (1 : ℂ) ⊗ₖ Matrix.single (hwEmpty X Z, m₀) (hwEmpty X Z, m₀) 1) =
        Matrix.single ((), (hwEmpty X Z, m₀)) ((), (hwEmpty X Z, m₀)) 1 := by
      ext ⟨⟨⟩, b'⟩ ⟨⟨⟩, b''⟩; simp [kroneckerMap_apply, Matrix.single_apply]
    have h2 : (Matrix.single () () (1 : ℂ) ⊗ₖ Matrix.single b₁ b₁ 1) =
        Matrix.single ((), b₁) ((), b₁) 1 := by
      ext ⟨⟨⟩, b'⟩ ⟨⟨⟩, b''⟩; simp [kroneckerMap_apply, Matrix.single_apply]
    rw [h1, hdet ()]
    simp only [↓reduceIte, ← h2, ← smul_kronecker]
  obtain ⟨b₁, hb₁, hlab₁, hpre_b⟩ := hpre'
  set Rorig := runtimeOf (unitaryOracle (rpmPAct m (spongeViewInv (spongePerm t π)))) sign
  let post : (α × Log n) → QComp (mixSpec X Z S M' m) U U ((α × Log n) × Finset S) :=
    fun o ↦ mixReadRec.bind fun opened ↦ IFreeM.pure ⟨rfl, (o, opened)⟩
  have hmid (o : α × Log n) :
      DiagConsistentLabel t (m₀.1 ∪ labelOfLog Δ o.2)
        (((fnMixR (m := m) t m₀).run .instruments (compileMix π signBlock (logged x))).branch
          ⟨U, ⟨rfl, o⟩⟩ (ρ.matrix ⊗ₖ Matrix.single b₁ b₁ 1)) ∧
      ptraceCls (((fnMixR (m := m) t m₀).run .instruments (compileMix π signBlock (logged x))).branch
        ⟨U, ⟨rfl, o⟩⟩ (ρ.matrix ⊗ₖ Matrix.single b₁ b₁ 1)) =
      (Rorig.run .instruments (logged x)).branch ⟨U, ⟨rfl, o⟩⟩ (ρ.matrix ⊗ₖ Rorig.init.matrix) := by
    have h1 := label_compileMixAux_logSigns_fnMixR t m₀ π sign Δ signBlock hsign x m₀.1 []
      (ρ.matrix ⊗ₖ Matrix.single b₁ b₁ 1)
      (by
        simpa [labelOfLog, hlab₁] using diagConsistentLabel_kronecker_single t ρ.matrix b₁ hb₁)
      o
    have h2 := run_compileMixAux_fnMixR t m₀ π sign signBlock (fun u r ↦ (hsign u r).toDetOn)
      (logged x) (ρ.matrix ⊗ₖ Matrix.single b₁ b₁ 1) (diagConsistent_kronecker_single t ρ.matrix b₁ hb₁)
      ⟨U, ⟨rfl, o⟩⟩
    rw [ptraceCls_kronecker_single] at h2
    exact ⟨h1, h2.2⟩
  have hpost_tr (o : α × Log n) (M : Matrix (U × ClsReg X Z S M') (U × ClsReg X Z S M') ℂ)
      (hM : DiagConsistentLabel t (m₀.1 ∪ labelOfLog Δ o.2) M) (q : (α × Log n) × Finset S) :
      (((fnMixR (m := m) t m₀).run .instruments (post o)).branch ⟨U, ⟨rfl, q⟩⟩ M).trace =
        if q = (o, m₀.1 ∪ labelOfLog Δ o.2) then M.trace else 0 := by
    have hdecomp : M = ∑ b : ClsReg X Z S M',
        if Consistent b.1 t ∧ b.2.1 = m₀.1 ∪ labelOfLog Δ o.2 then
          M ((), b) ((), b) • Matrix.single ((), b) ((), b) 1
        else 0 := by
      ext ⟨u₁, b₁'⟩ ⟨u₂, b₂'⟩
      have hu₁ : u₁ = () := Subsingleton.elim _ _; subst hu₁
      have hu₂ : u₂ = () := Subsingleton.elim _ _; subst hu₂
      rw [Matrix.sum_apply]
      by_cases h0 : M ((), b₁') ((), b₂') = 0
      · rw [h0, Eq.comm]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        split_ifs with hb
        · simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
          by_cases hbb : b = b₁' ∧ b = b₂'
          · rcases hbb with ⟨rfl, rfl⟩; simp [h0]
          · simp [hbb]
        · rfl
      · obtain ⟨rfl, hc, hl⟩ := hM () () b₁' b₂' h0
        rw [Finset.sum_eq_single b₁']
        · simp [hc, hl]
        · intro b _ hb; split_ifs <;> simp [hb]
        · intro hm; exact absurd (Finset.mem_univ b₁') hm
    have hsingle (b : ClsReg X Z S M') (hlab : b.2.1 = m₀.1 ∪ labelOfLog Δ o.2) :
        ((fnMixR (m := m) t m₀).run .instruments (post o)).branch ⟨U, ⟨rfl, q⟩⟩
            (Matrix.single ((), b) ((), b) 1) =
          if q = (o, m₀.1 ∪ labelOfLog Δ o.2) then Matrix.single ((), b) ((), b) 1 else 0 := by
      dsimp only [post]
      erw [run_qcomp_bind]
      rw [DSubInstrument.branch_bind_apply]
      rw [tsum_eq_single (⟨U, ⟨rfl, b.2.1⟩⟩ : Σ u, QuantumComp₂.Leaf U (Finset S) u)]
      · rw [run_mixReadRec_on_single t m₀ b b.2.1]
        simp only [↓reduceIte]
        erw [QuantumRuntime.run_pure]
        rw [hlab]
        by_cases hq : q = (o, m₀.1 ∪ labelOfLog Δ o.2)
        · subst hq; simp [DSubInstrument.branch_ret_self]
        · have hne : (⟨U, ⟨rfl, q⟩⟩ : Σ u, QuantumComp₂.Leaf U ((α × Log n) × Finset S) u) ≠
              ⟨U, ⟨rfl, (o, m₀.1 ∪ labelOfLog Δ o.2)⟩⟩ := fun h ↦ hq (by cases h; rfl)
          rw [DSubInstrument.branch_ret_of_ne _ hne]; simp [hq]
      · rintro ⟨u, ⟨hEq, a⟩⟩ hp; subst hEq
        have hne : a ≠ b.2.1 := fun h ↦ hp (by subst h; rfl)
        rw [run_mixReadRec_on_single t m₀ b a, ite_eq_right (fun h ↦ hne h), map_zero]
    conv_lhs => rw [hdecomp]
    rw [map_sum, Matrix.trace_sum]
    by_cases hq : q = (o, m₀.1 ∪ labelOfLog Δ o.2)
    · simp only [hq, ↓reduceIte]
      conv_rhs => rw [hdecomp]
      rw [Matrix.trace_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs with hb
      · rw [map_smul, hsingle b hb.2]; simp only [hq, ↓reduceIte]
      · rw [map_zero]
    · simp only [hq, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with hb
      · rw [map_smul, hsingle b hb.2, ite_eq_right (fun h ↦ hq h), smul_zero, Matrix.trace_zero]
      · rw [map_zero, Matrix.trace_zero]
  let eα : (α × Log n) ≃ Σ u, QuantumComp₂.Leaf U (α × Log n) u :=
    { toFun := fun o ↦ ⟨U, ⟨rfl, o⟩⟩
      invFun := fun ⟨_, ⟨_, o⟩⟩ ↦ o
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ⟨hEq, _⟩⟩ ↦ by subst hEq; rfl }
  let eβ : ((α × Log n) × Finset S) ≃ Σ u, QuantumComp₂.Leaf U ((α × Log n) × Finset S) u :=
    { toFun := fun q ↦ ⟨U, ⟨rfl, q⟩⟩
      invFun := fun ⟨_, ⟨_, q⟩⟩ ↦ q
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ⟨hEq, _⟩⟩ ↦ by subst hEq; rfl }
  have htr_all (q : (α × Log n) × Finset S) :
      ENNReal.ofReal (((fnMixR (m := m) t m₀).jointPost .instruments
        (pre.bind fun _ ↦ (compileMix π signBlock (logged x)).bind post) ρ ⟨U, ⟨rfl, q⟩⟩).matrix.trace).re =
      ∑' o : α × Log n, if q = (o, m₀.1 ∪ labelOfLog Δ o.2) then
        ENNReal.ofReal ((Rorig.jointPost .instruments (logged x) ρ ⟨U, ⟨rfl, o⟩⟩).matrix.trace).re
      else 0 := by
    erw [QuantumRuntime.matrix_jointPost]
    erw [run_qcomp_bind]
    rw [DSubInstrument.branch_bind_apply]
    have huniqU : ∀ u : Σ u, QuantumComp₂.Leaf U Unit u, u = ⟨U, ⟨rfl, ()⟩⟩ := by
      rintro ⟨u, ⟨hEq, ⟨⟩⟩⟩; subst hEq; rfl
    rw [tsum_eq_single ⟨U, ⟨rfl, ()⟩⟩ fun u hu ↦ absurd (huniqU u) hu, hpre_b]
    dsimp only
    erw [run_qcomp_bind]
    rw [DSubInstrument.branch_bind_apply]
    let Pmid := (fnMixR (m := m) t m₀).run .instruments (compileMix π signBlock (logged x))
    let Kpost : ∀ p : Σ u, QuantumComp₂.Leaf U (α × Log n) u,
        DSubInstrument (p.1 × ClsReg X Z S M') (Σ u, QuantumComp₂.Leaf U ((α × Log n) × Finset S) u)
          (fun q' ↦ q'.1 × ClsReg X Z S M') :=
      fun p ↦ match p with
        | ⟨_, ⟨hEq, o⟩⟩ => by subst hEq; exact (fnMixR (m := m) t m₀).run .instruments (post o)
    have hρb1_pos : (ρ.matrix ⊗ₖ Matrix.single b₁ b₁ (1 : ℂ)).PosSemidef := by
      have h := (ρ.prod (SubState.basis b₁)).posSemidef
      simpa only [SubState.matrix_prod, SubState.matrix_basis] using h
    have hsumMat : Summable fun p : Σ u, QuantumComp₂.Leaf U (α × Log n) u ↦
        (Kpost p).branch ⟨U, ⟨rfl, q⟩⟩ (Pmid.branch p (ρ.matrix ⊗ₖ Matrix.single b₁ b₁ 1)) :=
      (Pmid.isCPTNIFamily.comp_eval (fun p ↦ (Kpost p).isCPTNIFamily) ⟨U, ⟨rfl, q⟩⟩).summable_apply _
    refine (congrArg (fun M : Matrix (U × ClsReg X Z S M') (U × ClsReg X Z S M') ℂ ↦
      ENNReal.ofReal M.trace.re) (tsum_congr (g := fun p : Σ u, QuantumComp₂.Leaf U (α × Log n) u ↦
        (Kpost p).branch ⟨U, ⟨rfl, q⟩⟩ (Pmid.branch p (ρ.matrix ⊗ₖ Matrix.single b₁ b₁ 1)))
        fun ⟨_, ⟨hEq, _⟩⟩ ↦ by subst hEq; rfl)).trans ?_
    rw [Matrix.ofReal_trace_re_tsum hsumMat (fun p ↦
        (Kpost p).posSemidef_branch_apply _ (Pmid.posSemidef_branch_apply _ hρb1_pos)),
      ← eα.tsum_eq]
    refine tsum_congr fun o ↦ ?_
    dsimp only [eα, Kpost, Pmid, Equiv.coe_fn_mk]
    rw [hpost_tr o _ (hmid o).1 q]
    by_cases hqg : q = (o, m₀.1 ∪ labelOfLog Δ o.2)
    · simp only [hqg, ↓reduceIte]
      have h := congrArg (fun M ↦ M.trace.re) (hmid o).2
      rw [trace_ptraceCls] at h
      rw [h]; rfl
    · simp [hqg]
  refine Measure.ext fun E hE ↦ ?_
  rw [QuantumRuntime.evalDistMap_apply (fnMixR (m := m) t m₀) .instruments
      (pre.bind fun _ ↦ (compileMix π signBlock (logged x)).bind post) ρ (fun p ↦ f p.2.2) hE,
    QuantumRuntime.evalDistMap_apply Rorig .instruments (logged x) ρ
      (fun p ↦ f (p.2.2, m₀.1 ∪ labelOfLog Δ p.2.2.2)) hE]
  rw [← eβ.tsum_eq, ← eα.tsum_eq]
  have hL : (∑' q : (α × Log n) × Finset S, ENNReal.ofReal (((fnMixR (m := m) t m₀).jointPost .instruments
        (pre.bind fun _ ↦ (compileMix π signBlock (logged x)).bind post) ρ (eβ q)).matrix.trace).re *
        E.indicator 1 (f (eβ q).2.2)) =
      ∑' q : (α × Log n) × Finset S, ∑' o : α × Log n,
        (if q = (o, m₀.1 ∪ labelOfLog Δ o.2) then
          ENNReal.ofReal ((Rorig.jointPost .instruments (logged x) ρ ⟨U, ⟨rfl, o⟩⟩).matrix.trace).re else 0) *
        E.indicator 1 (f q) := by
    refine tsum_congr fun q ↦ ?_
    change ENNReal.ofReal (((fnMixR (m := m) t m₀).jointPost .instruments
        (pre.bind fun _ ↦ (compileMix π signBlock (logged x)).bind post) ρ ⟨U, ⟨rfl, q⟩⟩).matrix.trace).re *
        E.indicator 1 (f q) = _
    rw [htr_all q, ENNReal.tsum_mul_right]
  rw [hL, tsum_comm]
  refine tsum_congr fun o ↦ ?_
  dsimp only [eα, Equiv.coe_fn_mk]
  rw [tsum_eq_single (o, m₀.1 ∪ labelOfLog Δ o.2) fun q hq ↦ by simp [hq]]
  simp

end CompileEquiv

end leanXMSS.QuantumGame.Xmss.CompileBridge

end
