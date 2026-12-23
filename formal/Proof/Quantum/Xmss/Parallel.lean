module

public import Proof.Quantum.Xmss.Game
public import Proof.Quantum.KeccakTypes
public import Proof.Quantum.Parallel.Route
public import Proof.Quantum.Routing.Block
public import Proof.Spec.Fixed

/-!
# Parallel permutation ports, coherent-choice widening, and user padding

Defines the parallel permutation port families for `leanXMSS`:
- `RpmC` uses a classical width and a coherent direction bit for each slot.
- `Rpm` uses a classical width and a classical direction vector.
- `widen` doubles each round's width while preserving depth, signing count and output law.
- `pad`: lifts any `n`-user adversary (`n ≤ N`) to `N` users with identical winning probability
  (`winOf_pad`, `bounded_pad`)
- `PermWorld n`, `permHonest n`, `rpmChoiceWinWithin`, `rpmWin`.
-/

@[expose] public section

open IPFunctor Matrix MeasureTheory
open scoped ENNReal

namespace leanXMSS.QuantumGame

open _root_.Quantum _root_.Quantum.Routing Spec Model QuantumBridge

/-! ## Scalar and coherent-choice RPM actions -/

abbrev rpmReg (S : Type) [Fintype S] [DecidableEq S] : Bool → QReg :=
  fun _ ↦ QReg.of (S × S)

def rpmAct {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S] (π : Equiv.Perm S) :
    Action (rpmReg S)
  | false => oracleEquiv π
  | true => oracleEquiv π.symm

def rpmAction (σ : Equiv.Perm KeccakState) : Action (rpmReg (X × Z)) :=
  rpmAct (spongeView σ)

namespace Choice

variable {R : Bool → QReg} {C : QReg}

/-- Action of a coherent-choice slot: apply `act false` or `act true` according to `e`. -/
def perm (e : C ≃ R false ⊕ R true) (act : Action R) : Equiv.Perm C :=
  (e.trans (Equiv.sumCongr (act false) (act true))).trans e.symm

/-- Single-port coherent-choice action. -/
def choiceAct (e : C ≃ R false ⊕ R true) (act : Action R) : Action (fun _ : Unit ↦ C) :=
  fun _ ↦ perm e act

/-- Normalized dummy states on both ports, fixed by an action. -/
structure Dummies (R : Bool → QReg) where
  d : ∀ b, R b → ℂ
  norm : ∀ b, ∑ t : R b, star (d b t) * d b t = 1

def Dummies.Fixed {R : Bool → QReg} (D : Dummies R) (act : Action R) : Prop :=
  ∀ b t, D.d b (act b t) = D.d b t

abbrev rpmChoiceReg (S : Type) [Fintype S] [DecidableEq S] : QReg :=
  QReg.of (Bool × (S × S))

def rpmSplit (S : Type) [Fintype S] [DecidableEq S] :
    rpmChoiceReg S ≃ rpmReg S false ⊕ rpmReg S true :=
  Equiv.boolProdEquivSum (S × S)

/-- `|x₀⟩ ⊗ |+⟩` on both forward and inverse permutation ports. -/
noncomputable def rpmDummies {S : Type} [Fintype S] [DecidableEq S] (x0 : S) :
    Dummies (rpmReg S) where
  d _ := plus x0
  norm _ := by
    have : Nonempty S := ⟨x0⟩
    exact plus_norm x0

theorem rpmDummies_fixed {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]
    (x0 : S) (π : Equiv.Perm S) : (rpmDummies x0).Fixed (rpmAct π) := by
  rintro (_ | _) t
  exacts [plus_oracleEquiv x0 π t, plus_oracleEquiv x0 π.symm t]

end Choice

/-! ## Parallel port families -/

namespace Parallel

variable {I : Type}

/-- Parallel register family: a port vector `b : Fin P → I` holds the tuple `(j : Fin P) → R (b j)`. -/
def reg (P : ℕ) (R : I → QReg) : (Fin P → I) → QReg :=
  fun b ↦ QReg.of ((j : Fin P) → R (b j))

/-- Parallel basis action: apply `A (b j)` on every lane `j` simultaneously. -/
def act (P : ℕ) {R : I → QReg} (A : Action R) : Action (reg P R) :=
  fun b ↦ Equiv.piCongrRight fun j ↦ A (b j)

/-- Each round chooses its own width and classical direction vector. -/
abbrev Batch := Σ m : ℕ, Fin m → Bool

abbrev Rpm : Batch → QReg :=
  fun i ↦ reg i.1 (rpmReg (X × Z)) i.2

/-- Only the width is classical. Each slot contains a direction qubit. -/
abbrev RpmC : ℕ → QReg :=
  fun m ↦ QReg.of (Fin m → Choice.rpmChoiceReg (X × Z))

def rpmPAct (σ : Equiv.Perm KeccakState) : Action Rpm :=
  fun i ↦ act i.1 (rpmAction σ) i.2

def rpmCAct (σ : Equiv.Perm KeccakState) : Action RpmC :=
  fun _ ↦ Equiv.piCongrRight fun _ ↦ Choice.perm (Choice.rpmSplit (X × Z)) (rpmAction σ)

abbrev slotPort {n : ℕ} : Port n Batch → ℕ := workPort Sigma.fst

/-! ## Isometric query block and direct-call compiler -/

section Compile

variable {I₁ I₂ : Type} {R₁ : I₁ → QReg} {R₂ : I₂ → QReg}

/-- A single direct-oracle simulation block for register `C`. -/
abbrev Block (R : I₂ → QReg) (C : QReg) := QComp (directSpec R) C C Unit

theorem queryStep_unitaryOracle {n : ℕ} (A : Action R₂) (sign : Fin n → Req → Resp)
    (i : I₂) (E : QReg) {A₀ : QReg} (ℓ : A₀.carrier ≃ R₂ i × E) :
    (runtimeOf (unitaryOracle A) sign).queryStep (.direct i) E ℓ =
      (SubInstrument.relabel (ℓ.trans ((A i).prodCongr (Equiv.refl E)))).frame Unit := by
  change (SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ Unit)).bind (fun _ ↦
    (((SubInstrument.relabel (A i)).frame Unit).frame E).bind fun _ ↦
      (SubInstrument.relabel (QuantumRuntime.queryEquivOut (R₂ i) Unit E)).bind fun _ ↦
        SubInstrument.pure ()) = _
  simp only [SubInstrument.frame_relabel, ← SubInstrument.bind_assoc,
    SubInstrument.relabel_bind_relabel]
  have hp : ∀ {P Q : Type} [Fintype P] [Fintype Q] (S : SubInstrument P Q Unit),
      (S.bind fun _ ↦ SubInstrument.pure ()) = S := fun S ↦ SubInstrument.bind_pure S
  rw [hp]
  exact congrArg SubInstrument.relabel (Equiv.ext fun ⟨a, u⟩ ↦ by
    obtain rfl : u = () := rfl
    simp [QuantumRuntime.queryEquivIn, QuantumRuntime.queryEquivOut, Prod.map])

/-- Embed one routed direct query framed on `E`, going from `A` to `QReg.of (C × E)`, making
exactly 1 direct call and 0 signing calls. -/
noncomputable def framedIsoBlock {n : ℕ} {A C W E : QReg} (i : I₂)
    (V : Matrix (R₂ i × W) C ℂ) (hV : Vᴴ * V = 1) (ℓ : A.carrier ≃ C × E) :
    QComp (spec R₂ n) A (QReg.of (C × E)) Unit :=
  (QComp.act (B := QReg.of (C × E)) (SubInstrument.relabel ℓ)).bind fun _ ↦
    (QComp.act (B := QReg.of ((R₂ i × W) × E)) ((Route.prepare V hV).frame E)).bind fun _ ↦
      (QuantumComp₂.query (spec := spec R₂ n) (A := QReg.of ((R₂ i × W) × E)) (.direct i)
        (QReg.of (W × E)) (Equiv.prodAssoc (R₂ i) W E)).bind fun _ ↦
        (QComp.act (B := QReg.of ((R₂ i × W) × E))
          (SubInstrument.relabel (Equiv.prodAssoc (R₂ i) W E).symm)).bind fun _ ↦
          QComp.act (B := QReg.of (C × E)) ((Route.unprepare V hV).frame E)

theorem run₂_framedIsoBlock {n : ℕ} (A_act : Action R₂) (sign : Fin n → Req → Resp)
    {A C W E : QReg} (i : I₂) (V : Matrix (R₂ i × W) C ℂ) (hV : Vᴴ * V = 1)
    (ℓ : A.carrier ≃ C × E) (σ : Equiv.Perm C)
    (h : basisMatrix ((A_act i).prodCongr (Equiv.refl W)) * V = V * basisMatrix σ) :
    (runtimeOf (unitaryOracle A_act) sign).run₂ .instruments (framedIsoBlock (n := n) i V hV ℓ) =
      (SubInstrument.relabel (ℓ.trans (σ.prodCongr (Equiv.refl E)))).frame Unit := by
  unfold framedIsoBlock
  rw [QuantumRuntime.run₂_act_bind, QuantumRuntime.run₂_act_bind, QuantumRuntime.run₂_query_bind,
    QuantumRuntime.run₂_act_bind, QuantumRuntime.run₂_act, queryStep_unitaryOracle]
  have hstep :
      ((SubInstrument.relabel ((Equiv.prodAssoc (R₂ i) W E).trans
        ((A_act i).prodCongr (Equiv.refl (W × E))))).frame Unit).bind (fun _ ↦
          (SubInstrument.relabel (Equiv.prodAssoc (R₂ i) W E).symm).frame Unit) =
      ((SubInstrument.relabel ((A_act i).prodCongr (Equiv.refl W))).frame E).frame Unit := by
    rw [SubInstrument.frame_relabel, SubInstrument.frame_relabel, SubInstrument.relabel_bind_relabel,
      SubInstrument.frame_relabel, SubInstrument.frame_relabel]
    exact congrArg SubInstrument.relabel (Equiv.ext fun ⟨⟨⟨r, w⟩, e⟩, u⟩ ↦ rfl)
  have hmid :
      (((Route.prepare V hV).frame E).frame Unit).bind (fun _ ↦
        ((SubInstrument.relabel ((Equiv.prodAssoc (R₂ i) W E).trans
          ((A_act i).prodCongr (Equiv.refl (W × E))))).frame Unit).bind fun _ ↦
          ((SubInstrument.relabel (Equiv.prodAssoc (R₂ i) W E).symm).frame Unit).bind fun _ ↦
            ((Route.unprepare V hV).frame E).frame Unit) =
      ((SubInstrument.relabel σ).frame E).frame Unit := by
    have hreassoc :
        (((SubInstrument.relabel ((Equiv.prodAssoc (R₂ i) W E).trans
          ((A_act i).prodCongr (Equiv.refl (W × E))))).frame Unit).bind fun _ ↦
          ((SubInstrument.relabel (Equiv.prodAssoc (R₂ i) W E).symm).frame Unit).bind fun _ ↦
            ((Route.unprepare V hV).frame E).frame Unit) =
        (((SubInstrument.relabel ((A_act i).prodCongr (Equiv.refl W))).frame E).frame Unit).bind
          fun _ ↦ ((Route.unprepare V hV).frame E).frame Unit := by
      rw [← SubInstrument.bind_assoc, hstep]
    rw [show (fun _ : Unit ↦
      ((SubInstrument.relabel ((Equiv.prodAssoc (R₂ i) W E).trans
        ((A_act i).prodCongr (Equiv.refl (W × E))))).frame Unit).bind fun _ ↦
        ((SubInstrument.relabel (Equiv.prodAssoc (R₂ i) W E).symm).frame Unit).bind fun _ ↦
          ((Route.unprepare V hV).frame E).frame Unit) =
      fun _ ↦ (((SubInstrument.relabel ((A_act i).prodCongr (Equiv.refl W))).frame E).frame Unit).bind
        fun _ ↦ ((Route.unprepare V hV).frame E).frame Unit from funext fun _ ↦ hreassoc]
    rw [← SubInstrument.frame_bind, ← SubInstrument.frame_bind,
      ← SubInstrument.frame_bind, ← SubInstrument.frame_bind, Route.route hV h]
  have htop :
      ((SubInstrument.relabel ℓ).frame Unit).bind (fun _ ↦ ((SubInstrument.relabel σ).frame E).frame Unit) =
        (SubInstrument.relabel (ℓ.trans (σ.prodCongr (Equiv.refl E)))).frame Unit := by
    rw [SubInstrument.frame_relabel, SubInstrument.frame_relabel, SubInstrument.frame_relabel,
      SubInstrument.relabel_bind_relabel, SubInstrument.frame_relabel]
    exact congrArg SubInstrument.relabel (Equiv.ext fun ⟨a, u⟩ ↦ rfl)
  have hgoal :
      ((SubInstrument.relabel ℓ).frame Unit).bind (fun _ ↦
        (((Route.prepare V hV).frame E).frame Unit).bind (fun _ ↦
          ((SubInstrument.relabel ((Equiv.prodAssoc (R₂ i) W E).trans
            ((A_act i).prodCongr (Equiv.refl (W × E))))).frame Unit).bind fun _ ↦
            ((SubInstrument.relabel (Equiv.prodAssoc (R₂ i) W E).symm).frame Unit).bind fun _ ↦
              (((Route.unprepare V hV).frame E).frame Unit).bind fun a ↦ SubInstrument.pure a)) =
      (SubInstrument.relabel (ℓ.trans (σ.prodCongr (Equiv.refl E)))).frame Unit := by
    simp only [SubInstrument.bind_pure, hmid]
    exact htop
  exact hgoal

/-- Recursion helper for `compileIso`, typed on `IFreeM` so `QuantumComp` and `QComp` share it. -/
noncomputable def compileIsoAux {n : ℕ} {W : I₁ → QReg}
    (port : I₁ → I₂) (V : ∀ i, Matrix (R₂ (port i) × W i) (R₁ i) ℂ)
    (hV : ∀ i, (V i)ᴴ * V i = 1) {X : QReg → Type} :
    {C : QReg} → IFreeM (Cmds (spec R₁ n)) X C → IFreeM (Cmds (spec R₂ n)) X C
  | _, .pure l => .pure l
  | _, .liftBind (.prim o) next => .liftBind (.prim o) fun b ↦ compileIsoAux port V hV (next b)
  | _, .liftBind (.query (.sign u r) E ℓ) next =>
      .liftBind (.query (.sign u r) E ℓ) fun ans ↦ compileIsoAux port V hV (next ans)
  | _, .liftBind (.query (.direct i) E ℓ) next =>
      QuantumComp.bind (framedIsoBlock (port i) (V i) (hV i) ℓ)
        fun _ l ↦ by
          obtain ⟨hEq, _⟩ := l
          subst hEq
          exact compileIsoAux port V hV (next ⟨()⟩)

/-- Program-level wrapper for `compileIsoAux`, preserving `QuantumComp` typing. -/
noncomputable def compileIsoProgram {n : ℕ} {W : I₁ → QReg}
    (port : I₁ → I₂) (V : ∀ i, Matrix (R₂ (port i) × W i) (R₁ i) ℂ)
    (hV : ∀ i, (V i)ᴴ * V i = 1) {X : QReg → Type} {C : QReg}
    (x : QuantumComp LocalSig.instruments (spec R₁ n) X C) :
    QuantumComp LocalSig.instruments (spec R₂ n) X C :=
  compileIsoAux port V hV x

/-- Compile a `spec R₁ n` program into `spec R₂ n` by replacing each `.direct i` call with
`framedIsoBlock`. -/
noncomputable def compileIso {n : ℕ} {W : I₁ → QReg}
    (port : I₁ → I₂) (V : ∀ i, Matrix (R₂ (port i) × W i) (R₁ i) ℂ)
    (hV : ∀ i, (V i)ᴴ * V i = 1) {A B : QReg} {α : Type}
    (x : QComp (spec R₁ n) A B α) : QComp (spec R₂ n) A B α :=
  compileIsoProgram port V hV x

theorem compileIsoAux_logged {n : ℕ} {W : I₁ → QReg}
    (port : I₁ → I₂) (V : ∀ i, Matrix (R₂ (port i) × W i) (R₁ i) ℂ)
    (hV : ∀ i, (V i)ᴴ * V i = 1) {B : QReg} {α : Type} :
    ∀ {C : QReg} (y : QComp (spec R₁ n) C B α) (log : Log n),
      logSigns logLeaf (compileIsoAux port V hV y) log =
        compileIsoAux port V hV (logSigns logLeaf y log)
  | _, .pure _, _ => rfl
  | _, .liftBind (.prim o) next, log =>
      congrArg (IFreeM.liftBind _) (funext fun b ↦ compileIsoAux_logged port V hV (next b) log)
  | _, .liftBind (.query (.sign u r) E ℓ) next, log =>
      congrArg (IFreeM.liftBind _) (funext fun ans ↦
        compileIsoAux_logged port V hV (next ans) (log ++ [((u, r), ans.down)]))
  | _, .liftBind (.query (.direct i) _E ℓ) next, log => by
      change logSigns logLeaf
        ((framedIsoBlock (port i) (V i) (hV i) ℓ).bind fun _ ↦
          compileIsoAux port V hV (next ⟨()⟩)) log =
        (framedIsoBlock (port i) (V i) (hV i) ℓ).bind fun _ ↦
          compileIsoAux port V hV (logSigns logLeaf (next ⟨()⟩) log)
      unfold framedIsoBlock
      simp only [QComp.act, QuantumComp₂.query, QuantumComp₂.pure]
      refine congrArg (IFreeM.liftBind _) (funext fun _ ↦ ?_)
      refine congrArg (IFreeM.liftBind _) (funext fun _ ↦ ?_)
      refine congrArg (IFreeM.liftBind _) (funext fun _ ↦ ?_)
      refine congrArg (IFreeM.liftBind _) (funext fun _ ↦ ?_)
      refine congrArg (IFreeM.liftBind _) (funext fun _ ↦ ?_)
      exact compileIsoAux_logged port V hV (next ⟨()⟩) log

theorem compileIso_logged {n : ℕ} {W : I₁ → QReg}
    (port : I₁ → I₂) (V : ∀ i, Matrix (R₂ (port i) × W i) (R₁ i) ℂ)
    (hV : ∀ i, (V i)ᴴ * V i = 1) {A B : QReg} {α : Type}
    (x : QComp (spec R₁ n) A B α) :
    logged (compileIso port V hV x) = compileIso port V hV (logged x) :=
  compileIsoAux_logged port V hV x []

theorem run₂_compileIso {n : ℕ} {W : I₁ → QReg}
    (port : I₁ → I₂) (V : ∀ i, Matrix (R₂ (port i) × W i) (R₁ i) ℂ)
    (hV : ∀ i, (V i)ᴴ * V i = 1)
    (A₁ : Action R₁) (A₂ : Action R₂) (sign : Fin n → Req → Resp)
    (hinter : ∀ i, basisMatrix ((A₂ (port i)).prodCongr (Equiv.refl (W i))) * V i =
      V i * basisMatrix (A₁ i))
    {A B : QReg} {α : Type} (x : QComp (spec R₁ n) A B α) :
    (runtimeOf (unitaryOracle A₂) sign).run₂ .instruments (compileIso port V hV x) =
      (runtimeOf (unitaryOracle A₁) sign).run₂ .instruments x := by
  induction x using QuantumComp.inductionOn with
  | pure _ l =>
      obtain ⟨hAB, val⟩ := l
      subst hAB
      change (runtimeOf (unitaryOracle A₂) sign).run₂ .instruments (QuantumComp₂.pure val) =
        (runtimeOf (unitaryOracle A₁) sign).run₂ .instruments (QuantumComp₂.pure val)
      rw [QuantumRuntime.run₂_pure, QuantumRuntime.run₂_pure]
      rfl
  | primBind _ o next ih =>
      refine ((runtimeOf (unitaryOracle A₂) sign).run₂_primBind .instruments o
        (fun b ↦ compileIso port V hV (next b))).trans ?_
      refine Eq.trans ?_
        ((runtimeOf (unitaryOracle A₁) sign).run₂_primBind .instruments o next).symm
      exact congrArg (DSubInstrument.bind _) (funext ih)
  | queryBind _ p E ℓ next ih =>
      cases p with
      | sign u r =>
          refine ((runtimeOf (unitaryOracle A₂) sign).run₂_queryBind .instruments (.sign u r) E ℓ
            (fun ans ↦ compileIso port V hV (next ans))).trans ?_
          refine Eq.trans ?_
            ((runtimeOf (unitaryOracle A₁) sign).run₂_queryBind .instruments (.sign u r) E ℓ next).symm
          exact congrArg (DSubInstrument.bind _) (funext ih)
      | direct i =>
          have hbind : compileIso port V hV (QuantumComp.queryBind (.direct i) E ℓ next) =
              (framedIsoBlock (port i) (V i) (hV i) ℓ).bind fun _ ↦
                compileIso port V hV (next ()) := rfl
          refine (congrArg _ hbind).trans ?_
          refine ((runtimeOf (unitaryOracle A₂) sign).run₂_bind .instruments _ _).trans ?_
          rw [run₂_framedIsoBlock A₂ sign (port i) (V i) (hV i) ℓ (A₁ i) (hinter i)]
          refine Eq.trans ?_
            ((runtimeOf (unitaryOracle A₁) sign).run₂_queryBind .instruments (.direct i) E ℓ next).symm
          rw [queryStep_unitaryOracle A₁ sign i E ℓ]
          exact congrArg (DSubInstrument.bind _) (funext fun _ ↦ ih ())

theorem isChargeBound_compileIsoAux_direct {n : ℕ} {W : I₁ → QReg}
    (port : I₁ → I₂) (V : ∀ i, Matrix (R₂ (port i) × W i) (R₁ i) ℂ)
    (hV : ∀ i, (V i)ᴴ * V i = 1) {X : QReg → Type} :
    ∀ {C : QReg} (x : IFreeM (Cmds (spec R₁ n)) X C) {q : ℕ},
      IFreeM.IsChargeBound x (charge directPort) q →
      IFreeM.IsChargeBound (compileIsoAux port V hV x) (charge directPort) q
  | _, .pure _, _, _ => trivial
  | _, .liftBind (.prim _o) next, _, hx =>
      ⟨Nat.zero_le _, fun b ↦ isChargeBound_compileIsoAux_direct port V hV (next b) (hx.2 b)⟩
  | _, .liftBind (.query (.sign _u _r) _E _ℓ) next, _, hx =>
      ⟨Nat.zero_le _, fun ans ↦ isChargeBound_compileIsoAux_direct port V hV (next ans) (hx.2 ans)⟩
  | _, .liftBind (.query (.direct i) _E ℓ) next, q, hx => by
      have h1 : 1 ≤ q := hx.1
      have hnext := isChargeBound_compileIsoAux_direct port V hV (next ⟨()⟩) (hx.2 ⟨()⟩)
      change IFreeM.IsChargeBound
        (QuantumComp.bind (framedIsoBlock (port i) (V i) (hV i) ℓ)
          fun _ l ↦ by obtain ⟨hEq, _⟩ := l; subst hEq; exact compileIsoAux port V hV (next ⟨()⟩))
        (charge directPort) q
      unfold framedIsoBlock
      simp only [QComp.act, QuantumComp₂.query, QuantumComp₂.pure]
      refine ⟨Nat.zero_le _, fun _ ↦ ⟨Nat.zero_le _, fun _ ↦ ⟨h1, fun _ ↦
        ⟨Nat.zero_le _, fun _ ↦ ⟨Nat.zero_le _, fun ⟨⟨⟩⟩ ↦ ?_⟩⟩⟩⟩⟩
      exact hnext

theorem isChargeBound_compileIsoAux_work {n : ℕ} {W : I₁ → QReg}
    (port : I₁ → I₂) (V : ∀ i, Matrix (R₂ (port i) × W i) (R₁ i) ℂ)
    (hV : ∀ i, (V i)ᴴ * V i = 1)
    (w₁ : I₁ → ℕ) (w₂ : I₂ → ℕ) (hw : ∀ i, w₂ (port i) = 2 * w₁ i) {X : QReg → Type} :
    ∀ {C : QReg} (x : IFreeM (Cmds (spec R₁ n)) X C) {q : ℕ},
      IFreeM.IsChargeBound x (charge (workPort w₁)) q →
      IFreeM.IsChargeBound (compileIsoAux port V hV x) (charge (workPort w₂)) (2 * q)
  | _, .pure _, _, _ => trivial
  | _, .liftBind (.prim _o) next, _, hx =>
      ⟨Nat.zero_le _, fun b ↦ isChargeBound_compileIsoAux_work port V hV w₁ w₂ hw (next b) (hx.2 b)⟩
  | _, .liftBind (.query (.sign _u _r) _E _ℓ) next, _, hx =>
      ⟨Nat.zero_le _, fun ans ↦ isChargeBound_compileIsoAux_work port V hV w₁ w₂ hw (next ans) (hx.2 ans)⟩
  | _, .liftBind (.query (.direct i) _E ℓ) next, q, hx => by
      have h1 : w₂ (port i) ≤ 2 * q := (hw i).le.trans (Nat.mul_le_mul_left 2 hx.1)
      have hnext := isChargeBound_compileIsoAux_work port V hV w₁ w₂ hw (next ⟨()⟩) (hx.2 ⟨()⟩)
      change IFreeM.IsChargeBound
        (QuantumComp.bind (framedIsoBlock (port i) (V i) (hV i) ℓ)
          fun _ l ↦ by obtain ⟨hEq, _⟩ := l; subst hEq; exact compileIsoAux port V hV (next ⟨()⟩))
        (charge (workPort w₂)) (2 * q)
      unfold framedIsoBlock
      simp only [QComp.act, QuantumComp₂.query, QuantumComp₂.pure]
      refine ⟨Nat.zero_le _, fun _ ↦ ⟨Nat.zero_le _, fun _ ↦ ⟨h1, fun _ ↦
        ⟨Nat.zero_le _, fun _ ↦ ⟨Nat.zero_le _, fun ⟨⟨⟩⟩ ↦ ?_⟩⟩⟩⟩⟩
      change IFreeM.IsChargeBound _ _ (2 * q - w₂ (port i))
      rw [hw, ← Nat.mul_sub]
      exact hnext

theorem isChargeBound_compileIsoAux_sign {n : ℕ} {W : I₁ → QReg}
    (port : I₁ → I₂) (V : ∀ i, Matrix (R₂ (port i) × W i) (R₁ i) ℂ)
    (hV : ∀ i, (V i)ᴴ * V i = 1) {X : QReg → Type} :
    ∀ {C : QReg} (x : IFreeM (Cmds (spec R₁ n)) X C) {s : ℕ},
      IFreeM.IsChargeBound x (charge signPort) s →
      IFreeM.IsChargeBound (compileIsoAux port V hV x) (charge signPort) s
  | _, .pure _, _, _ => trivial
  | _, .liftBind (.prim _o) next, _, hx =>
      ⟨Nat.zero_le _, fun b ↦ isChargeBound_compileIsoAux_sign port V hV (next b) (hx.2 b)⟩
  | _, .liftBind (.query (.sign _u _r) _E _ℓ) next, _, hx =>
      ⟨hx.1, fun ans ↦ isChargeBound_compileIsoAux_sign port V hV (next ans) (hx.2 ans)⟩
  | _, .liftBind (.query (.direct i) _E ℓ) next, s, hx => by
      have hnext := isChargeBound_compileIsoAux_sign port V hV (next ⟨()⟩) (hx.2 ⟨()⟩)
      change IFreeM.IsChargeBound
        (QuantumComp.bind (framedIsoBlock (port i) (V i) (hV i) ℓ)
          fun _ l ↦ by obtain ⟨hEq, _⟩ := l; subst hEq; exact compileIsoAux port V hV (next ⟨()⟩))
        (charge signPort) s
      unfold framedIsoBlock
      simp only [QComp.act, QuantumComp₂.query, QuantumComp₂.pure]
      refine ⟨Nat.zero_le _, fun _ ↦ ⟨Nat.zero_le _, fun _ ↦ ⟨Nat.zero_le _, fun _ ↦
        ⟨Nat.zero_le _, fun _ ↦ ⟨Nat.zero_le _, fun ⟨⟨⟩⟩ ↦ ?_⟩⟩⟩⟩⟩
      exact hnext

theorem isChargeBound_compileIso_direct {n : ℕ} {W : I₁ → QReg}
    (port : I₁ → I₂) (V : ∀ i, Matrix (R₂ (port i) × W i) (R₁ i) ℂ)
    (hV : ∀ i, (V i)ᴴ * V i = 1) {A B : QReg} {α : Type}
    (x : QComp (spec R₁ n) A B α) {q : ℕ}
    (hx : IFreeM.IsChargeBound x (charge directPort) q) :
    IFreeM.IsChargeBound (compileIso port V hV x) (charge directPort) q :=
  isChargeBound_compileIsoAux_direct port V hV x hx

theorem isChargeBound_compileIso_sign {n : ℕ} {W : I₁ → QReg}
    (port : I₁ → I₂) (V : ∀ i, Matrix (R₂ (port i) × W i) (R₁ i) ℂ)
    (hV : ∀ i, (V i)ᴴ * V i = 1) {A B : QReg} {α : Type}
    (x : QComp (spec R₁ n) A B α) {s : ℕ}
    (hx : IFreeM.IsChargeBound x (charge signPort) s) :
    IFreeM.IsChargeBound (compileIso port V hV x) (charge signPort) s :=
  isChargeBound_compileIsoAux_sign port V hV x hx

end Compile

/-! ## Coherent-choice widening (`P → 2 * P`) -/

section Widen

def pairIdx (P : ℕ) : Fin P × Bool ≃ Fin (2 * P) :=
  (Equiv.prodComm _ _).trans ((finTwoEquiv.symm.prodCongr (Equiv.refl _)).trans finProdFinEquiv)

def pairPorts (P : ℕ) : Fin (2 * P) → Bool :=
  fun k ↦ ((pairIdx P).symm k).2

def pairSlot (P : ℕ) : Fin (2 * P) → Fin P :=
  fun k ↦ ((pairIdx P).symm k).1

section Slot
variable {R : Bool → QReg} {C : QReg} (e : C ≃ R false ⊕ R true)

def pairTag (c : C) : Bool := (e c).isRight

def pairSel : (b : Bool) → C → Option (R b)
  | false, c => (e c).getLeft?
  | true, c => (e c).getRight?

theorem pairTag_perm (A : Action R) (c : C) : pairTag e (Choice.perm e A c) = pairTag e c := by
  rcases h : e c with t | t <;> simp [pairTag, Choice.perm, h]

theorem pairSel_perm (A : Action R) (b : Bool) (c : C) :
    pairSel e b (Choice.perm e A c) = (pairSel e b c).map (A b) := by
  cases b <;> rcases h : e c with t | t <;> simp [pairSel, Choice.perm, h]

def pairAmp (d : ∀ b, R b → ℂ) (b : Bool) (t : R b) (β : Bool) (c : C) : ℂ :=
  if β = b then (if pairSel e b c = some t then 1 else 0) else d b t

def pairGram (b β : Bool) (c c' : C) : ℂ :=
  if β = b then (if pairSel e b c = pairSel e b c' ∧ (pairSel e b c).isSome then 1 else 0) else 1

theorem sum_pairAmp (D : Choice.Dummies R) (b β : Bool) (c c' : C) :
    ∑ t : R b, star (pairAmp e D.d b t β c) * pairAmp e D.d b t β c' = pairGram e b β c c' := by
  unfold pairAmp pairGram
  by_cases hβ : β = b
  · subst hβ
    simp only [↓reduceIte]
    rcases h : pairSel e β c with _ | t₀
    · simp
    · simp only [Option.some.injEq, apply_ite star, star_one, star_zero, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Option.isSome_some, and_true]
      exact if_congr eq_comm rfl rfl
  · simp only [hβ, ↓reduceIte]
    exact D.norm b

theorem sum_pairGram (c c' : C) :
    ∑ β : Bool, star (if β = pairTag e c then (1 : ℂ) else 0) *
        (if β = pairTag e c' then 1 else 0) * ∏ b : Bool, pairGram e b β c c' =
      if c = c' then 1 else 0 := by
  have hcc : (c = c') ↔ (e c = e c') := e.injective.eq_iff.symm
  simp only [hcc, Fintype.sum_bool, Fintype.prod_bool]
  rcases hc : e c with t | t <;> rcases hc' : e c' with t' | t' <;>
    simp [pairTag, pairSel, pairGram, hc, hc']

def pairEmbed (P : ℕ) (d : ∀ b, R b → ℂ) :
    Matrix ((reg (2 * P) R (pairPorts P)).carrier × (QReg.of (Fin P → Bool)).carrier)
      (QReg.of (Fin P → C.carrier)).carrier ℂ :=
  Matrix.of fun x s ↦ (∏ j, if x.2 j = pairTag e (s j) then (1 : ℂ) else 0) *
    ∏ k, pairAmp e d (pairPorts P k) (x.1 k) (x.2 (pairSlot P k)) (s (pairSlot P k))

theorem pairEmbed_isometry (P : ℕ) (D : Choice.Dummies R) :
    (pairEmbed e P D.d)ᴴ * pairEmbed e P D.d = 1 := by
  ext s s'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, pairEmbed, Matrix.of_apply]
  set G : Fin P → Bool → (Fin P → Bool) → ℂ := fun j b w ↦ pairGram e b (w j) (s j) (s' j)
  calc ∑ x : (reg (2 * P) R (pairPorts P)).carrier × (QReg.of (Fin P → Bool)).carrier,
        star ((∏ j, if x.2 j = pairTag e (s j) then (1 : ℂ) else 0) *
          ∏ k, pairAmp e D.d (pairPorts P k) (x.1 k) (x.2 (pairSlot P k)) (s (pairSlot P k))) *
        ((∏ j, if x.2 j = pairTag e (s' j) then (1 : ℂ) else 0) *
          ∏ k, pairAmp e D.d (pairPorts P k) (x.1 k) (x.2 (pairSlot P k)) (s' (pairSlot P k)))
      = ∑ w : Fin P → Bool, (∏ j, star (if w j = pairTag e (s j) then (1 : ℂ) else 0) *
          (if w j = pairTag e (s' j) then 1 else 0)) *
          ∑ x : (k : Fin (2 * P)) → R (pairPorts P k), ∏ k,
            star (pairAmp e D.d (pairPorts P k) (x k) (w (pairSlot P k)) (s (pairSlot P k))) *
              pairAmp e D.d (pairPorts P k) (x k) (w (pairSlot P k)) (s' (pairSlot P k)) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [star_mul', star_prod, Finset.prod_mul_distrib]
        ring
    _ = ∑ w : Fin P → Bool, (∏ j, star (if w j = pairTag e (s j) then (1 : ℂ) else 0) *
          (if w j = pairTag e (s' j) then 1 else 0)) *
          ∏ k, G (pairSlot P k) (pairPorts P k) w := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [← Fintype.prod_sum (fun k (t : R (pairPorts P k)) ↦
          star (pairAmp e D.d (pairPorts P k) t (w (pairSlot P k)) (s (pairSlot P k))) *
            pairAmp e D.d (pairPorts P k) t (w (pairSlot P k)) (s' (pairSlot P k)))]
        simp only [sum_pairAmp e D, G]
    _ = ∑ w : Fin P → Bool, ∏ j, star (if w j = pairTag e (s j) then (1 : ℂ) else 0) *
          (if w j = pairTag e (s' j) then 1 else 0) *
            ∏ b : Bool, pairGram e b (w j) (s j) (s' j) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.prod_mul_distrib (s := Finset.univ)
          (f := fun j ↦ star (if w j = pairTag e (s j) then (1 : ℂ) else 0) *
            (if w j = pairTag e (s' j) then 1 else 0))
          (g := fun j ↦ ∏ b : Bool, pairGram e b (w j) (s j) (s' j))]
        congr 1
        calc ∏ k, G (pairSlot P k) (pairPorts P k) w
            = ∏ a : Fin P × Bool, G (pairSlot P (pairIdx P a)) (pairPorts P (pairIdx P a)) w :=
              (Fintype.prod_equiv (pairIdx P) _ _ fun _ ↦ rfl).symm
          _ = ∏ a : Fin P × Bool, G a.1 a.2 w := by
              simp only [pairSlot, pairPorts, Equiv.symm_apply_apply]
          _ = ∏ j, ∏ b : Bool, G j b w := Fintype.prod_prod_type _
    _ = ∏ j, ∑ β : Bool, star (if β = pairTag e (s j) then (1 : ℂ) else 0) *
          (if β = pairTag e (s' j) then 1 else 0) * ∏ b : Bool, pairGram e b β (s j) (s' j) :=
        (Fintype.prod_sum fun j (β : Bool) ↦ star (if β = pairTag e (s j) then (1 : ℂ) else 0) *
          (if β = pairTag e (s' j) then 1 else 0) * ∏ b : Bool, pairGram e b β (s j) (s' j)).symm
    _ = ∏ j, if s j = s' j then (1 : ℂ) else 0 := by simp only [sum_pairGram]
    _ = if s = s' then 1 else 0 := by
        by_cases h : s = s'
        · subst h; simp
        · obtain ⟨j, hj⟩ : ∃ j, s j ≠ s' j := by
            by_contra hc; exact h (funext fun j ↦ Classical.not_not.mp fun hj ↦ hc ⟨j, hj⟩)
          simp only [h, ↓reduceIte]
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem basisMatrix_mul_pairEmbed (P : ℕ) (D : Choice.Dummies R) {A : Action R} (hD : D.Fixed A) :
    basisMatrix ((act (2 * P) A (pairPorts P)).prodCongr (Equiv.refl (QReg.of (Fin P → Bool)).carrier)) *
        pairEmbed e P D.d =
      pairEmbed e P D.d * basisMatrix (Equiv.piCongrRight fun _ : Fin P ↦ Choice.perm e A) := by
  ext ⟨x, w⟩ s
  rw [basisMatrix_equiv_mul_apply, mul_basisMatrix_apply]
  dsimp only [pairEmbed, Matrix.of_apply]
  have hd : ∀ b t, D.d b ((A b).symm t) = D.d b t := fun b t ↦ by
    simpa using (hD b ((A b).symm t)).symm
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    change (if w j = pairTag e (s j) then (1 : ℂ) else 0) =
      if w j = pairTag e (Choice.perm e A (s j)) then 1 else 0
    rw [pairTag_perm]
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    change pairAmp e D.d (pairPorts P k) ((A (pairPorts P k)).symm (x k)) (w (pairSlot P k))
        (s (pairSlot P k)) =
      pairAmp e D.d (pairPorts P k) (x k) (w (pairSlot P k)) (Choice.perm e A (s (pairSlot P k)))
    unfold pairAmp
    rw [pairSel_perm, hd]
    split_ifs <;> first
      | rfl
      | (rcases h : pairSel e (pairPorts P k) (s (pairSlot P k)) with _ | t₀ <;>
          simp_all [Equiv.eq_symm_apply])

end Slot

/-- Compile each coherent round to twice as many classical-direction slots. -/
noncomputable def widen {n : ℕ} (a : Adversary RpmC n) : Adversary Rpm n :=
  fun pk ↦
    compileIso (R₁ := RpmC) (R₂ := Rpm) (W := fun P ↦ QReg.of (Fin P → Bool))
      (fun P ↦ ⟨2 * P, pairPorts P⟩)
      (fun P ↦ pairEmbed (Choice.rpmSplit (X × Z)) P (Choice.rpmDummies (0 : X × Z)).d)
      (fun P ↦ by convert pairEmbed_isometry (Choice.rpmSplit (X × Z)) P (Choice.rpmDummies (0 : X × Z)))
      (a pk)

theorem bounded_widen {n q w s : ℕ} {a : Adversary RpmC n} (ha : Bounded id a q w s) :
    Bounded Sigma.fst (widen a) q (2 * w) s := fun pk ↦
  ⟨isChargeBound_compileIso_direct _ _ _ (a pk) (ha pk).1,
    isChargeBound_compileIsoAux_work _ _ _ id Sigma.fst (fun _ ↦ rfl) (a pk) (ha pk).2.1,
    isChargeBound_compileIso_sign _ _ _ (a pk) (ha pk).2.2⟩

theorem lawOf_widen {n : ℕ} (σ : Equiv.Perm KeccakState) (h : Honest n)
    (a : Adversary RpmC n) :
    lawOf (unitaryOracle (rpmPAct σ)) h (widen a) =
      lawOf (unitaryOracle (rpmCAct σ)) h a := by
  let : MeasurableSpace (Output n) := ⊤
  unfold lawOf widen QuantumRuntime.evalDist₂
  rw [compileIso_logged]
  rw [run₂_compileIso (A₁ := rpmCAct σ) (A₂ := rpmPAct σ) _ _ _ h.sign (fun P ↦ by
    convert basisMatrix_mul_pairEmbed (Choice.rpmSplit (X × Z)) P (Choice.rpmDummies (0 : X × Z))
      (Choice.rpmDummies_fixed 0 (spongeView σ)) <;> rfl)]
  rfl

theorem winOf_widen {n : ℕ} (σ : Equiv.Perm KeccakState) (h : Honest n)
    (a : Adversary RpmC n) :
    winOf (unitaryOracle (rpmPAct σ)) h (widen a) =
      winOf (unitaryOracle (rpmCAct σ)) h a := by
  unfold winOf
  rw [lawOf_widen]

end Widen

/-! ## User padding (`n ≤ N`) -/

section Pad

variable {n N : ℕ} {T : I → QReg}

def padAux (ι : Fin n ↪ Fin N) {X : QReg → Type} :
    {A : QReg} → IFreeM (Cmds (spec T n)) X A → IFreeM (Cmds (spec T N)) X A
  | _, .pure x => .pure x
  | _, .liftBind (.prim o) next => .liftBind (.prim o) fun b ↦ padAux ι (next b)
  | _, .liftBind (.query (.direct i) E ℓ) next =>
      .liftBind (.query (.direct i) E ℓ) fun r ↦ padAux ι (next r)
  | _, .liftBind (.query (.sign u r) E ℓ) next =>
      .liftBind (.query (.sign (ι u) r) E ℓ) fun ans ↦ padAux ι (next ans)

def padProgram (ι : Fin n ↪ Fin N) {X : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments (spec T n) X A) :
    QuantumComp LocalSig.instruments (spec T N) X A :=
  padAux ι x

/-- Lift an `n`-user adversary to `N` users along an injection `ι : Fin n ↪ Fin N`. -/
def pad (ι : Fin n ↪ Fin N) (a : Adversary T n) : Adversary T N :=
  fun pk ↦ padProgram ι (QuantumComp₂.map (Prod.map ι id) (a (pk ∘ ι)))

theorem isChargeBound_padAux_direct (ι : Fin n ↪ Fin N) {X : QReg → Type} :
    ∀ {A : QReg} (x : IFreeM (Cmds (spec T n)) X A) {k : ℕ},
      IFreeM.IsChargeBound x (charge directPort) k →
      IFreeM.IsChargeBound (padAux ι x) (charge directPort) k
  | _, .pure _, _, _ => trivial
  | _, .liftBind (.prim _o) next, _, hk =>
      ⟨Nat.zero_le _, fun b ↦ isChargeBound_padAux_direct ι (next b) (hk.2 b)⟩
  | _, .liftBind (.query (.direct _i) _E _ℓ) next, _, hk =>
      ⟨hk.1, fun r ↦ isChargeBound_padAux_direct ι (next r) (hk.2 r)⟩
  | _, .liftBind (.query (.sign _u _r) _E _ℓ) next, _, hk =>
      ⟨Nat.zero_le _, fun ans ↦ isChargeBound_padAux_direct ι (next ans) (hk.2 ans)⟩

theorem isChargeBound_padAux_work (width : I → ℕ) (ι : Fin n ↪ Fin N) {X : QReg → Type} :
    ∀ {A : QReg} (x : IFreeM (Cmds (spec T n)) X A) {k : ℕ},
      IFreeM.IsChargeBound x (charge (workPort width)) k →
      IFreeM.IsChargeBound (padAux ι x) (charge (workPort width)) k
  | _, .pure _, _, _ => trivial
  | _, .liftBind (.prim _o) next, _, hk =>
      ⟨Nat.zero_le _, fun b ↦ isChargeBound_padAux_work width ι (next b) (hk.2 b)⟩
  | _, .liftBind (.query (.direct _i) _E _ℓ) next, _, hk =>
      ⟨hk.1, fun r ↦ isChargeBound_padAux_work width ι (next r) (hk.2 r)⟩
  | _, .liftBind (.query (.sign _u _r) _E _ℓ) next, _, hk =>
      ⟨Nat.zero_le _, fun ans ↦ isChargeBound_padAux_work width ι (next ans) (hk.2 ans)⟩

theorem isChargeBound_padAux_sign (ι : Fin n ↪ Fin N) {X : QReg → Type} :
    ∀ {A : QReg} (x : IFreeM (Cmds (spec T n)) X A) {k : ℕ},
      IFreeM.IsChargeBound x (charge signPort) k →
      IFreeM.IsChargeBound (padAux ι x) (charge signPort) k
  | _, .pure _, _, _ => trivial
  | _, .liftBind (.prim _o) next, _, hk =>
      ⟨Nat.zero_le _, fun b ↦ isChargeBound_padAux_sign ι (next b) (hk.2 b)⟩
  | _, .liftBind (.query (.direct _i) _E _ℓ) next, _, hk =>
      ⟨Nat.zero_le _, fun r ↦ isChargeBound_padAux_sign ι (next r) (hk.2 r)⟩
  | _, .liftBind (.query (.sign _u _r) _E _ℓ) next, _, hk =>
      ⟨hk.1, fun ans ↦ isChargeBound_padAux_sign ι (next ans) (hk.2 ans)⟩

theorem isChargeBound_imap {ospec : QuantumOracleSpec.{0, 0}} (c : Charge ospec) {X Y : QReg → Type}
    (f : ∀ u, X u → Y u) :
    ∀ {A : QReg} (x : IFreeM (Cmds ospec) X A) {k : ℕ},
      IFreeM.IsChargeBound x c k → IFreeM.IsChargeBound (x.imap f) c k
  | _, .pure _, _, _ => trivial
  | _, .liftBind _a next, _, hk =>
      ⟨hk.1, fun b ↦ isChargeBound_imap c f (next b) (hk.2 b)⟩

theorem bounded_pad (ι : Fin n ↪ Fin N) {width : I → ℕ} {q w s : ℕ}
    {a : Adversary T n} (ha : Bounded width a q w s) :
    Bounded width (pad ι a) q w s := fun pk ↦
  ⟨isChargeBound_padAux_direct ι _ (isChargeBound_imap (charge directPort) _ (a (pk ∘ ι)) (ha (pk ∘ ι)).1),
   isChargeBound_padAux_work width ι _ (isChargeBound_imap _ _ (a (pk ∘ ι)) (ha (pk ∘ ι)).2.1),
   isChargeBound_padAux_sign ι _ (isChargeBound_imap (charge signPort) _ (a (pk ∘ ι)) (ha (pk ∘ ι)).2.2)⟩

def relabelLog (ι : Fin n ↪ Fin N) (log : Log n) : Log N :=
  log.map fun entry ↦ ((ι entry.1.1, entry.1.2), entry.2)

def relabelOutput (ι : Fin n ↪ Fin N) (o : Output n) : Output N :=
  (Prod.map ι id o.1, relabelLog ι o.2)

theorem wins_relabelOutput (ι : Fin n ↪ Fin N) (h : Honest N) (o : Output n) :
    Wins h (relabelOutput ι o) ↔
      Wins ⟨h.pk ∘ ι, fun u ↦ h.sign (ι u), fun u ↦ h.verify (ι u)⟩ o := by
  obtain ⟨⟨u, m, sig⟩, log⟩ := o
  have hfilt : ((relabelLog ι log).filter fun entry ↦ entry.1.1 = ι u) =
      relabelLog ι (log.filter fun entry ↦ entry.1.1 = u) := by
    induction log with
    | nil => rfl
    | cons e es ih =>
        by_cases he : e.1.1 = u
        · have he' : ι e.1.1 = ι u := congrArg ι he
          change List.filter (fun entry ↦ decide (entry.1.1 = ι u))
              (((ι e.1.1, e.1.2), e.2) :: relabelLog ι es) =
            relabelLog ι (List.filter (fun entry ↦ decide (entry.1.1 = u)) (e :: es))
          rw [List.filter_cons, List.filter_cons, decide_eq_true he', decide_eq_true he]
          exact congrArg (List.cons _) ih
        · have hne : ι e.1.1 ≠ ι u := fun h' ↦ he (ι.injective h')
          change List.filter (fun entry ↦ decide (entry.1.1 = ι u))
              (((ι e.1.1, e.1.2), e.2) :: relabelLog ι es) =
            relabelLog ι (List.filter (fun entry ↦ decide (entry.1.1 = u)) (e :: es))
          rw [List.filter_cons, List.filter_cons, decide_eq_false hne, decide_eq_false he]
          exact ih
  have hnodup : NoTargetIndexReused (ι u) (relabelLog ι log) ↔ NoTargetIndexReused u log := by
    rw [NoTargetIndexReused, NoTargetIndexReused, hfilt]
    simp only [relabelLog, List.map_map]
    rfl
  have hfresh : (∃ entry ∈ relabelLog ι log,
      entry.1.1 = ι u ∧ entry.1.2.2 = m ∧ entry.2 = some sig) ↔
      (∃ entry ∈ log, entry.1.1 = u ∧ entry.1.2.2 = m ∧ entry.2 = some sig) := by
    simp only [relabelLog, List.mem_map]
    constructor
    · rintro ⟨_, ⟨entry, hmem, rfl⟩, hu, hm, hsig⟩
      exact ⟨entry, hmem, ι.injective hu, hm, hsig⟩
    · rintro ⟨entry, hmem, hu, hm, hsig⟩
      exact ⟨((ι entry.1.1, entry.1.2), entry.2), ⟨entry, hmem, rfl⟩, congrArg ι hu, hm, hsig⟩
  simp only [Wins, relabelOutput, Prod.map, id_eq, hnodup, hfresh]

theorem winOf_pad (ι : Fin n ↪ Fin N) (O : QuantumRuntime (directSpec T))
    (h : Honest N) (a : Adversary T n) :
    winOf O h (pad ι a) =
      winOf O ⟨h.pk ∘ ι, fun u ↦ h.sign (ι u), fun u ↦ h.verify (ι u)⟩ a := by
  let : MeasurableSpace (Output N) := ⊤
  let : MeasurableSpace (Output n) := ⊤
  have hrun : ∀ {A : QReg} {X : QReg → Type} (x : QuantumComp LocalSig.instruments (spec T n) X A),
      (runtimeOf O h.sign).run .instruments (padProgram ι x) =
        (runtimeOf O (fun u ↦ h.sign (ι u))).run .instruments x := by
    intro A X x
    induction x using QuantumComp.inductionOn with
    | pure _ y =>
        exact (QuantumRuntime.run_pure (runtimeOf O h.sign) .instruments y).trans
          (QuantumRuntime.run_pure (runtimeOf O (fun u ↦ h.sign (ι u))) .instruments y).symm
    | primBind _ o next ih =>
        change (runtimeOf O h.sign).run .instruments
            (QuantumComp.primBind (spec := spec T N) o fun b ↦ padProgram ι (next b)) =
          (runtimeOf O (fun u ↦ h.sign (ι u))).run .instruments
            (QuantumComp.primBind o next)
        rw [QuantumRuntime.run_primBind, QuantumRuntime.run_primBind]
        exact congrArg (DSubInstrument.bind _) (funext ih)
    | queryBind _ p E ℓ next ih =>
        cases p with
        | direct i =>
            change (runtimeOf O h.sign).run .instruments
                (QuantumComp.queryBind (spec := spec T N) (.direct i) E ℓ
                  fun r ↦ padProgram ι (next r)) =
              (runtimeOf O (fun u ↦ h.sign (ι u))).run .instruments
                (QuantumComp.queryBind (.direct i) E ℓ next)
            rw [QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind]
            exact congrArg (DSubInstrument.bind _) (funext ih)
        | sign u r =>
            change (runtimeOf O h.sign).run .instruments
                (QuantumComp.queryBind (spec := spec T N) (.sign (ι u) r) E ℓ
                  fun ans ↦ padProgram ι (next ans)) =
              (runtimeOf O (fun u ↦ h.sign (ι u))).run .instruments
                (QuantumComp.queryBind (.sign u r) E ℓ next)
            rw [QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind]
            exact congrArg (DSubInstrument.bind _) (funext ih)
  have hlog : logged (pad ι a h.pk) =
      padProgram ι (QuantumComp₂.map (relabelOutput ι) (logged (a (h.pk ∘ ι)))) := by
    suffices ∀ {A : QReg} (x : QComp (spec T n) A U (Forgery n)) (log : Log n),
        logSigns logLeaf (padProgram ι (QuantumComp₂.map (Prod.map ι id) x)) (relabelLog ι log) =
          padProgram ι (QuantumComp₂.map (relabelOutput ι) (logSigns logLeaf x log)) from
      this (a (h.pk ∘ ι)) []
    intro A x
    induction x using QuantumComp.inductionOn with
    | pure _ l => intro _; rfl
    | primBind _ o next ih =>
        intro log
        exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down log)
    | queryBind _ p E ℓ next ih =>
        intro log
        cases p with
        | direct i => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down log)
        | sign u r =>
            refine congrArg (IFreeM.liftBind _) (funext fun ans ↦ ?_)
            have h1 := ih ans.down (log ++ [((u, r), ans.down)])
            have hrel : relabelLog ι (log ++ [((u, r), ans.down)]) =
                relabelLog ι log ++ [((ι u, r), ans.down)] := by
              simp [relabelLog]
            rw [hrel] at h1
            exact h1
  unfold winOf lawOf QuantumRuntime.evalDist₂
  rw [hlog]
  have hrun₂ : (runtimeOf O h.sign).run₂ .instruments
        (padProgram ι (QuantumComp₂.map (relabelOutput ι) (logged (a (h.pk ∘ ι))))) =
      (runtimeOf O (fun u ↦ h.sign (ι u))).run₂ .instruments
        (QuantumComp₂.map (relabelOutput ι) (logged (a (h.pk ∘ ι)))) :=
    congrArg (DSubInstrument.comap _ (QuantumComp₂.leafEquiv U (Output N)).injective) (hrun _)
  rw [hrun₂, QuantumRuntime.run₂_map]
  change (DSubInstrument.outcomeMeasure
    (SubInstrument.map (relabelOutput ι)
      ((runtimeOf O (fun u ↦ h.sign (ι u))).run₂ .instruments (logged (a (h.pk ∘ ι)))))
    ((SubState.basis ()).prod O.init)) {o | Wins h o} = _
  rw [SubInstrument.outcomeMeasure_map_eq_map measurable_from_top,
    Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]
  congr 1
  ext o
  exact wins_relabelOutput ι h o

end Pad

/-! ## Sampled permutation worlds for leanXMSS -/

abbrev PermWorld (n : ℕ) := Equiv.Perm KeccakState × (Fin n → Seed)

/-- Honest `n`-user interface at pruning `b`, permutation `σ`, and seed vector `seeds`. -/
noncomputable def permHonest (b : Fin (H + 1)) (n : ℕ) (w : PermWorld n) : Honest n where
  pk u := (Spec.runFixed w.1 ((Spec.scheme b).generateKeys (w.2 u))).1
  sign u r := Spec.runFixed w.1
    (Spec.sign (Spec.runFixed w.1 ((Spec.scheme b).generateKeys (w.2 u))).2 r.1.val r.2.toList)
  verify u m sig := Spec.runFixed w.1
    ((Spec.scheme b).verify
      (Spec.runFixed w.1 ((Spec.scheme b).generateKeys (w.2 u))).1 m sig)

/-- Winning mass over uniform `(σ, seeds)` against classical-direction RPM oracles. -/
noncomputable def rpmWin (b : Fin (H + 1)) (n : ℕ) (a : Adversary Rpm n) : ℝ≥0∞ :=
  avg fun w : PermWorld n ↦ winOf (unitaryOracle (rpmPAct w.1)) (permHonest b n w) a

/-- Winning mass over uniform `(σ, seeds)` against coherent-direction RPM oracles,
within `q` direct rounds, `W` slots and `s` signing requests. -/
noncomputable def rpmChoiceWinWithin (b : Fin (H + 1)) (n q W s : ℕ)
    (a : Adversary RpmC n) : ℝ≥0∞ :=
  avg fun w : PermWorld n ↦ winWithin id (unitaryOracle (rpmCAct w.1)) (permHonest b n w) q W s a

/-- For `n` users with budgets `(q, W, s)`, widening and stopping reduces `rpmChoiceWinWithin` to
`rpmWin` with at most `2 * W` slots on a `Bounded` adversary. -/
theorem rpmChoiceWinWithin_eq_rpmWin (b : Fin (H + 1)) (n q W s : ℕ)
    (a : Adversary RpmC n) :
    rpmChoiceWinWithin b n q W s a = rpmWin b n (widen (stop id q W s a)) := by
  unfold rpmChoiceWinWithin rpmWin
  refine avg_congr fun w ↦ ?_
  rw [winWithin_eq_stop, winOf_widen]

/-- Padding `n ≤ N` users preserves `rpmWin` exactly. -/
theorem rpmWin_pad (b : Fin (H + 1)) {n N : ℕ} (h : n ≤ N) (a : Adversary Rpm n) :
    rpmWin b n a = rpmWin b N (pad (Fin.castLEEmb h) a) := by
  let ι : Fin n ↪ Fin N := Fin.castLEEmb h
  unfold rpmWin
  rw [avg_prod, avg_prod]
  refine avg_congr fun σ ↦ ?_
  -- Integrate out the `N - n` unused independent seeds.
  let split : (Fin N → Seed) ≃ (Fin n → Seed) × ({j : Fin N // j.val ≥ n} → Seed) :=
    { toFun := fun z ↦ (z ∘ ι, fun j ↦ z j.1)
      invFun := fun p j ↦ if hj : j.val < n then p.1 ⟨j.val, hj⟩ else p.2 ⟨j, Nat.not_lt.mp hj⟩
      left_inv := fun z ↦ funext fun j ↦ by
        dsimp only; split_ifs with hj
        · congr 1
        · rfl
      right_inv := fun ⟨z₁, z₂⟩ ↦ Prod.ext
        (funext fun i ↦ by simp [ι, i.isLt])
        (funext fun ⟨j, hj⟩ ↦ by simp [Nat.not_lt.mpr hj]) }
  rw [← avg_equiv split.symm, avg_prod]
  refine avg_congr fun z₁ ↦ ?_
  have hconst (z₂ : {j : Fin N // j.val ≥ n} → Seed) :
      winOf (unitaryOracle (rpmPAct σ)) (permHonest b N (σ, split.symm (z₁, z₂))) (pad ι a) =
        winOf (unitaryOracle (rpmPAct σ)) (permHonest b n (σ, z₁)) a := by
    rw [winOf_pad]
    have hhon : (⟨(permHonest b N (σ, split.symm (z₁, z₂))).pk ∘ ι,
        fun u ↦ (permHonest b N (σ, split.symm (z₁, z₂))).sign (ι u),
        fun u ↦ (permHonest b N (σ, split.symm (z₁, z₂))).verify (ι u)⟩ : Honest n) =
        permHonest b n (σ, z₁) := by
      have hz : ∀ u : Fin n, split.symm (z₁, z₂) (ι u) = z₁ u := fun u ↦ by simp [split, ι, u.isLt]
      simp [permHonest, Function.comp_def, hz]
    rw [hhon]
  rw [avg_congr hconst, avg_const]

end Parallel

end leanXMSS.QuantumGame
