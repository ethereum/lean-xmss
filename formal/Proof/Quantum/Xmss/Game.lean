module

public import Scheme.Spec
public import Proof.Quantum.Xmss.Average
public import VCVio.Quantum.Oracle.Model
public import VCVio.Quantum.Comp.QueryBound

/-!
# Unified multi-user internal quantum SUF-CMA game for leanXMSS

Proof-internal reformulation of `Model/Quantum/SufCma.lean` for `n` stateful XMSS users.
Provides:
- `Port n I`, `directSpec`, `spec`, `Adversary n R`, `Honest n`, `Wins h o`
- Path-wise logging (`logged`), counting (`countBy`), and budget stopping (`stop`, `Bounded`)
- Exact equivalence between in-budget winning mass `winWithin` and stopped-adversary winning mass
  `winOf _ _ (stop width q w s a)` (`winWithin_eq_stop`)
-/

@[expose] public section

open IPFunctor MeasureTheory
open scoped ENNReal Classical

namespace leanXMSS.QuantumGame

open Spec _root_.Quantum

/-! ## Basic types -/

abbrev Seed := Vector UInt8 32
abbrev PK := Bytes
abbrev Idx := Fin (2 ^ H)
abbrev Msg := Vector UInt8 MSG_LEN
abbrev Req := Idx × Msg
abbrev Resp := Option Bytes
abbrev UnitRegister := QReg.of Unit
abbrev U := UnitRegister

abbrev Forgery (n : ℕ) := Fin n × Msg × Bytes
abbrev Log (n : ℕ) := List ((Fin n × Req) × Resp)
abbrev Output (n : ℕ) := Forgery n × Log n
abbrev CountedOutput (n : ℕ) := Output n × ℕ × ℕ × ℕ

/-- The honest oracle interface for `n` users at a fixed world. -/
structure Honest (n : ℕ) where
  pk : Fin n → PK
  sign : Fin n → Req → Resp
  verify : Fin n → Msg → Bytes → Bool

/-- No two signing requests for `user` in `log` share the same leaf index. -/
def NoTargetIndexReused {n : ℕ} (user : Fin n) (log : Log n) : Prop :=
  ((log.filter fun entry ↦ entry.1.1 = user).map fun entry ↦ entry.1.2.1).Nodup

/-- Winning predicate of the multi-user stateful SUF-CMA game. -/
def Wins {n : ℕ} (h : Honest n) (o : Output n) : Prop :=
  h.verify o.1.1 o.1.2.1 o.1.2.2 = true ∧
    NoTargetIndexReused o.1.1 o.2 ∧
    ¬∃ entry ∈ o.2, entry.1.1 = o.1.1 ∧ entry.1.2.2 = o.1.2.1 ∧ entry.2 = some o.1.2.2

/-- A direct quantum call of port `i`, or a classical signing request `(u, (e, m))`. -/
inductive Port (n : ℕ) (I : Type) where
  | direct (i : I)
  | sign (u : Fin n) (r : Req)

variable {I : Type} (R : I → QReg)

/-- The direct quantum oracle specification. -/
@[reducible] def directSpec : QuantumOracleSpec.{0, 0} where
  Port := I
  In := R
  Out := R
  Result _ := Unit

/-- The adversary's combined oracle specification: direct quantum ports plus classical signing. -/
@[reducible] def spec (n : ℕ) : QuantumOracleSpec.{0, 0} where
  Port := Port n I
  In | .direct i => R i | .sign _ _ => U
  Out | .direct i => R i | .sign _ _ => U
  Result | .direct _ => Unit | .sign _ _ => Resp

/-- An adversary against `n` users with direct quantum ports `R`. -/
abbrev Adversary (n : ℕ) := (Fin n → PK) → QComp (spec R n) U U (Forgery n)

/-- A reversible classical basis action on each direct port. -/
abbrev Action := ∀ i, Equiv.Perm (R i)

/-- The stateless unitary runtime implementing a basis action `A`. -/
noncomputable def unitaryOracle {R : I → QReg} (A : Action R) : QuantumRuntime (directSpec R) where
  D := U
  init := SubState.basis ()
  step i := (SubInstrument.relabel (A i)).frame Unit

/-- Combine a direct runtime `O` with a classical signing function `sign`. -/
noncomputable def runtimeOf {n : ℕ} {R : I → QReg}
    (O : QuantumRuntime (directSpec R)) (sign : Fin n → Req → Resp) :
    QuantumRuntime (spec R n) where
  D := O.D
  init := O.init
  step
    | .direct i => O.step i
    | .sign u r => (SubInstrument.pure (sign u r) : SubInstrument Unit Unit Resp).frame O.D

/-! ## Generic `DSubInstrument` branch helpers -/

section BranchHelpers

variable {A₀ : Type*} [Fintype A₀] {ι κ : Type*} {B₀ : ι → Type*} [∀ i, Fintype (B₀ i)]
  {C : κ → Type*} [∀ c, Fintype (C c)]

theorem branch_bind_eq_zero (P : DSubInstrument A₀ ι B₀) (k : ∀ i, DSubInstrument (B₀ i) κ C)
    (c : κ) (h : ∀ i, (k i).branch c = 0) : (P.bind k).branch c = 0 := by
  rw [DSubInstrument.branch_bind, MatrixMap.familyBind]
  simp only [h, LinearMap.zero_comp]
  exact MatrixMap.familySum_zero

theorem branch_bind_congr (P : DSubInstrument A₀ ι B₀) (k k' : ∀ i, DSubInstrument (B₀ i) κ C)
    (c : κ) (h : ∀ i, (k i).branch c = (k' i).branch c) :
    (P.bind k).branch c = (P.bind k').branch c := by
  rw [DSubInstrument.branch_bind, DSubInstrument.branch_bind, MatrixMap.familyBind,
    MatrixMap.familyBind]
  simp only [h]

end BranchHelpers

/-! ## Commands, charges, counting, logging, and stopping -/

section ProgramOps

variable {ospec : QuantumOracleSpec.{0, 0}}

abbrev Cmds (ospec : QuantumOracleSpec.{0, 0}) :=
  QuantumComp.toIPFunctor LocalSig.instruments.{0} ospec

abbrev Charge (ospec : QuantumOracleSpec.{0, 0}) :=
  (A : QReg) → (Cmds ospec).A A → ℕ

def Charge.OnQueries (c : Charge ospec) : Prop :=
  ∀ (A : QReg) (o : LocalSig.instruments.{0}.Op A), c A (.prim o) = 0

/-- Count rounds, slots and signing requests along every path and pass the totals to the leaf. -/
def countFrom (c e d : Charge ospec) {X Y : QReg → Type} (leaf : ∀ u, X u → ℕ × ℕ × ℕ → Y u) :
    {A : QReg} → IFreeM (Cmds ospec) X A → ℕ × ℕ × ℕ → IFreeM (Cmds ospec) Y A
  | _, .pure x, k => .pure (leaf _ x k)
  | _, .liftBind a next, k =>
      .liftBind a fun b ↦ countFrom c e d leaf (next b) (k.1 + c _ a, k.2.1 + e _ a, k.2.2 + d _ a)

abbrev countLeaf {B : QReg} {α : Type} (u : QReg) (l : QuantumComp₂.Leaf B α u) (k : ℕ × ℕ × ℕ) :
    QuantumComp₂.Leaf B (α × ℕ × ℕ × ℕ) u :=
  ⟨l.1, (l.2, k)⟩

def countBy (c e d : Charge ospec) {A B : QReg} {α : Type} (x : QComp ospec A B α) :
    QComp ospec A B (α × ℕ × ℕ × ℕ) :=
  countFrom c e d countLeaf x (0, 0, 0)

@[simp] theorem countFrom_pure (c e d : Charge ospec) {X Y : QReg → Type}
    (leaf : ∀ u, X u → ℕ × ℕ × ℕ → Y u) {A : QReg} (x : X A) (k : ℕ × ℕ × ℕ) :
    countFrom c e d leaf (.pure x) k = .pure (leaf A x k) := rfl

@[simp] theorem countFrom_liftBind (c e d : Charge ospec) {X Y : QReg → Type}
    (leaf : ∀ u, X u → ℕ × ℕ × ℕ → Y u) {A : QReg}
    (a : (Cmds ospec).A A) (next : (b : (Cmds ospec).B A a) → IFreeM (Cmds ospec) X ((Cmds ospec).src A a b))
    (k : ℕ × ℕ × ℕ) :
    countFrom c e d leaf (.liftBind a next) k =
      .liftBind a fun b ↦ countFrom c e d leaf (next b) (k.1 + c _ a, k.2.1 + e _ a, k.2.2 + d _ a) := rfl

/-- The program that immediately fails with zero mass. -/
noncomputable def abort {X : QReg → Type} {A : QReg} : IFreeM (Cmds ospec) X A :=
  .liftBind (.prim ⟨PEmpty, fun _ ↦ A, DSubInstrument.fail⟩) fun b ↦ b.down.elim

/-- Stop a program before its first command exceeding the remaining round, slot or signing budgets. -/
noncomputable def stopFrom (c e d : Charge ospec) {X : QReg → Type} :
    {A : QReg} → ℕ → ℕ → ℕ → IFreeM (Cmds ospec) X A → IFreeM (Cmds ospec) X A
  | _, _, _, _, .pure x => .pure x
  | _, q, w, s, .liftBind a next =>
      if c _ a ≤ q ∧ e _ a ≤ w ∧ d _ a ≤ s then
        .liftBind a fun b ↦ stopFrom c e d (q - c _ a) (w - e _ a) (s - d _ a) (next b)
      else abort

noncomputable def stopBy (c e d : Charge ospec) (q w s : ℕ) {A B : QReg} {α : Type}
    (x : QComp ospec A B α) : QComp ospec A B α :=
  stopFrom c e d q w s x

theorem stopFrom_liftBind_of_le {c e d : Charge ospec} {X : QReg → Type} {A : QReg} {q w s : ℕ}
    {a : (Cmds ospec).A A}
    {next : (b : (Cmds ospec).B A a) → IFreeM (Cmds ospec) X ((Cmds ospec).src A a b)}
    (h : c A a ≤ q ∧ e A a ≤ w ∧ d A a ≤ s) :
    stopFrom c e d q w s (.liftBind a next) =
      .liftBind a fun b ↦ stopFrom c e d (q - c A a) (w - e A a) (s - d A a) (next b) := by
  rw [stopFrom, ite_eq_left h]

theorem stopFrom_liftBind_of_not {c e d : Charge ospec} {X : QReg → Type} {A : QReg} {q w s : ℕ}
    {a : (Cmds ospec).A A}
    {next : (b : (Cmds ospec).B A a) → IFreeM (Cmds ospec) X ((Cmds ospec).src A a b)}
    (h : ¬(c A a ≤ q ∧ e A a ≤ w ∧ d A a ≤ s)) :
    stopFrom c e d q w s (.liftBind a next) = abort := by
  rw [stopFrom, ite_eq_right h]

theorem isChargeBound_abort (c : Charge ospec) (hc : c.OnQueries) (b : ℕ) {X : QReg → Type}
    {A : QReg} : IFreeM.IsChargeBound (abort : IFreeM (Cmds ospec) X A) c b := by
  refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨?_, fun r ↦ r.down.elim⟩
  rw [hc]
  exact Nat.zero_le b

theorem isChargeBound_stopFrom_left {c e d : Charge ospec} (hc : c.OnQueries)
    {X : QReg → Type} : ∀ {A : QReg} (q w s : ℕ) (x : IFreeM (Cmds ospec) X A),
      IFreeM.IsChargeBound (stopFrom c e d q w s x) c q
  | _, _, _, _, .pure _ => trivial
  | _, q, w, s, .liftBind a next => by
      rw [stopFrom]
      split_ifs with h
      · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2
          ⟨h.1, fun b ↦ isChargeBound_stopFrom_left hc (q - c _ a) (w - e _ a) (s - d _ a) (next b)⟩
      · exact isChargeBound_abort c hc q

theorem isChargeBound_stopFrom_slots {c e d : Charge ospec} (he : e.OnQueries)
    {X : QReg → Type} : ∀ {A : QReg} (q w s : ℕ) (x : IFreeM (Cmds ospec) X A),
      IFreeM.IsChargeBound (stopFrom c e d q w s x) e w
  | _, _, _, _, .pure _ => trivial
  | _, q, w, s, .liftBind a next => by
      rw [stopFrom]
      split_ifs with h
      · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2
          ⟨h.2.1, fun b ↦ isChargeBound_stopFrom_slots he (q - c _ a) (w - e _ a) (s - d _ a) (next b)⟩
      · exact isChargeBound_abort e he w

theorem isChargeBound_stopFrom_right {c e d : Charge ospec} (hd : d.OnQueries)
    {X : QReg → Type} : ∀ {A : QReg} (q w s : ℕ) (x : IFreeM (Cmds ospec) X A),
      IFreeM.IsChargeBound (stopFrom c e d q w s x) d s
  | _, _, _, _, .pure _ => trivial
  | _, q, w, s, .liftBind a next => by
      rw [stopFrom]
      split_ifs with h
      · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2
          ⟨h.2.2, fun b ↦ isChargeBound_stopFrom_right hd (q - c _ a) (w - e _ a) (s - d _ a) (next b)⟩
      · exact isChargeBound_abort d hd s

theorem branch_run_liftBind_eq_zero (Rt : QuantumRuntime ospec) {X : QReg → Type} {A : QReg}
    (a : (Cmds ospec).A A)
    (k : (b : (Cmds ospec).B A a) → IFreeM (Cmds ospec) X ((Cmds ospec).src A a b)) (p : Σ u, X u)
    (h : ∀ b, (Rt.run .instruments (k b)).branch p = 0) :
    (Rt.run .instruments (IFreeM.liftBind a k)).branch p = 0 := by
  cases a with
  | prim o =>
      change (((LocalSig.Interp.instruments o).frame Rt.D).bind fun b ↦
        Rt.run .instruments (k (ULift.up b))).branch p = 0
      exact branch_bind_eq_zero _ _ p fun b ↦ h (ULift.up b)
  | query i E ℓ =>
      change (DSubInstrument.bind (Rt.queryStep i E ℓ) fun r ↦
        Rt.run .instruments (k (ULift.up r))).branch p = 0
      exact branch_bind_eq_zero _ _ p fun r ↦ h (ULift.up r)

theorem branch_run_liftBind_congr (Rt : QuantumRuntime ospec) {X : QReg → Type} {A : QReg}
    (a : (Cmds ospec).A A)
    (k k' : (b : (Cmds ospec).B A a) → IFreeM (Cmds ospec) X ((Cmds ospec).src A a b)) (p : Σ u, X u)
    (h : ∀ b, (Rt.run .instruments (k b)).branch p = (Rt.run .instruments (k' b)).branch p) :
    (Rt.run .instruments (IFreeM.liftBind a k)).branch p =
      (Rt.run .instruments (IFreeM.liftBind a k')).branch p := by
  cases a with
  | prim o =>
      change (((LocalSig.Interp.instruments o).frame Rt.D).bind fun b ↦
          Rt.run .instruments (k (ULift.up b))).branch p =
        (((LocalSig.Interp.instruments o).frame Rt.D).bind fun b ↦
          Rt.run .instruments (k' (ULift.up b))).branch p
      exact branch_bind_congr _ _ _ p fun b ↦ h (ULift.up b)
  | query i E ℓ =>
      change (DSubInstrument.bind (Rt.queryStep i E ℓ) fun r ↦
          Rt.run .instruments (k (ULift.up r))).branch p =
        (DSubInstrument.bind (Rt.queryStep i E ℓ) fun r ↦
          Rt.run .instruments (k' (ULift.up r))).branch p
      exact branch_bind_congr _ _ _ p fun r ↦ h (ULift.up r)

theorem branch_run_abort (Rt : QuantumRuntime ospec) {X : QReg → Type} {A : QReg}
    (p : Σ u, X u) :
    (Rt.run .instruments (abort : IFreeM (Cmds ospec) X A)).branch p = 0 :=
  branch_run_liftBind_eq_zero Rt _ _ p fun b ↦ b.down.elim

theorem branch_run_countFrom_stopFrom (Rt : QuantumRuntime ospec) (c e d : Charge ospec)
    {X Y : QReg → Type} (leaf : ∀ u, X u → ℕ × ℕ × ℕ → Y u)
    (hinj : ∀ u x₁ x₂ k₁ k₂, leaf u x₁ k₁ = leaf u x₂ k₂ → k₁ = k₂)
    {A : QReg} (x : IFreeM (Cmds ospec) X A) (q w s : ℕ) (k : ℕ × ℕ × ℕ)
    (u : QReg) (y : Y u) :
    (Rt.run .instruments (countFrom c e d leaf (stopFrom c e d q w s x) k)).branch ⟨u, y⟩ =
      if ∃ x₀ k₀, leaf u x₀ k₀ = y ∧ k₀.1 ≤ k.1 + q ∧ k₀.2.1 ≤ k.2.1 + w ∧ k₀.2.2 ≤ k.2.2 + s then
        (Rt.run .instruments (countFrom c e d leaf x k)).branch ⟨u, y⟩
      else 0 := by
  classical
  induction x using IFreeM.inductionOn generalizing q w s k with
  | pure A' x₀ =>
      simp only [stopFrom, countFrom]
      by_cases hp : (⟨A', leaf A' x₀ k⟩ : Σ u, Y u) = ⟨u, y⟩
      · obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp hp
        have hex : ∃ x₁ k₁, leaf A' x₁ k₁ = leaf A' x₀ k ∧ k₁.1 ≤ k.1 + q ∧ k₁.2.1 ≤ k.2.1 + w ∧ k₁.2.2 ≤ k.2.2 + s :=
          ⟨x₀, k, rfl, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
        rw [ite_eq_left hex]
      · have hz : (Rt.run .instruments (IFreeM.pure (leaf A' x₀ k))).branch ⟨u, y⟩ = 0 := by
          change (Rt.run .instruments
            (QuantumComp.pure (L := LocalSig.instruments.{0}) (leaf A' x₀ k))).branch ⟨u, y⟩ = 0
          rw [QuantumRuntime.run_pure]
          exact DSubInstrument.branch_ret_of_ne _ (Ne.symm hp)
        rw [hz]
        split_ifs <;> rfl
  | liftBind A' a next ih =>
      rw [stopFrom]
      by_cases h : c A' a ≤ q ∧ e A' a ≤ w ∧ d A' a ≤ s
      · rw [ite_eq_left h]
        have hk1 : k.1 + c _ a + (q - c _ a) = k.1 + q := by omega
        have hkw : k.2.1 + e _ a + (w - e _ a) = k.2.1 + w := by omega
        have hk2 : k.2.2 + d _ a + (s - d _ a) = k.2.2 + s := by omega
        by_cases hex : ∃ x₀ k₀, leaf u x₀ k₀ = y ∧ k₀.1 ≤ k.1 + q ∧ k₀.2.1 ≤ k.2.1 + w ∧ k₀.2.2 ≤ k.2.2 + s
        · rw [ite_eq_left hex]
          refine branch_run_liftBind_congr Rt a _ _ ⟨u, y⟩ fun b ↦ ?_
          have hih := ih b (q - c _ a) (w - e _ a) (s - d _ a) (k.1 + c _ a, k.2.1 + e _ a, k.2.2 + d _ a)
          simpa only [hk1, hkw, hk2, hex, ↓reduceIte] using hih
        · rw [ite_eq_right hex]
          refine branch_run_liftBind_eq_zero Rt a _ ⟨u, y⟩ fun b ↦ ?_
          have hih := ih b (q - c _ a) (w - e _ a) (s - d _ a) (k.1 + c _ a, k.2.1 + e _ a, k.2.2 + d _ a)
          simpa only [hk1, hkw, hk2, hex, ↓reduceIte] using hih
      · rw [ite_eq_right h]
        have habort : countFrom c e d leaf (abort : IFreeM (Cmds ospec) X A') k = abort := by
          unfold abort countFrom; congr 1; funext b; exact b.down.elim
        rw [habort, branch_run_abort]
        symm
        by_cases hex : ∃ x₀ k₀, leaf u x₀ k₀ = y ∧ k₀.1 ≤ k.1 + q ∧ k₀.2.1 ≤ k.2.1 + w ∧ k₀.2.2 ≤ k.2.2 + s
        · rw [ite_eq_left hex]
          have hge : ∀ {B : QReg} (z : IFreeM (Cmds ospec) X B) (k' : ℕ × ℕ × ℕ),
              ¬(k'.1 ≤ k.1 + q ∧ k'.2.1 ≤ k.2.1 + w ∧ k'.2.2 ≤ k.2.2 + s) →
              (Rt.run .instruments (countFrom c e d leaf z k')).branch ⟨u, y⟩ = 0 := by
            intro B z
            induction z using IFreeM.inductionOn with
            | pure B' x₁ =>
                intro k' hnot
                change (Rt.run .instruments
                  (QuantumComp.pure (L := LocalSig.instruments.{0}) (leaf B' x₁ k'))).branch ⟨u, y⟩ = 0
                rw [QuantumRuntime.run_pure]
                refine DSubInstrument.branch_ret_of_ne _ fun heq ↦ ?_
                obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.mp heq
                rw [heq_eq_eq] at hy
                obtain ⟨x₀, k₀, hy₀, hk₀⟩ := hex
                obtain rfl := hinj _ _ _ _ _ (hy.symm.trans hy₀.symm)
                exact hnot hk₀
            | liftBind B' a' next' ih' =>
                intro k' hnot
                exact branch_run_liftBind_eq_zero Rt a' _ ⟨u, y⟩ fun b ↦
                  ih' b _ (by dsimp only; omega)
          exact branch_run_liftBind_eq_zero Rt a _ ⟨u, y⟩ fun b ↦
            hge (next b) _ (by dsimp only; omega)
        · rw [ite_eq_right hex]

theorem evalDist₂_countBy_stopBy (Rt : QuantumRuntime ospec) (c e d : Charge ospec)
    (q w s : ℕ) {A B : QReg} {α : Type} (x : QComp ospec A B α) (ρ : SubState A)
    (E : Set (α × ℕ × ℕ × ℕ)) :
    letI : MeasurableSpace (α × ℕ × ℕ × ℕ) := ⊤
    Rt.evalDist₂ .instruments (countBy c e d (stopBy c e d q w s x)) ρ E =
      Rt.evalDist₂ .instruments (countBy c e d x) ρ (E ∩ {y | y.2.1 ≤ q ∧ y.2.2.1 ≤ w ∧ y.2.2.2 ≤ s}) := by
  classical
  let : MeasurableSpace (α × ℕ × ℕ × ℕ) := ⊤
  have hbranch (y : α × ℕ × ℕ × ℕ) :
      (Rt.run₂ .instruments (countBy c e d (stopBy c e d q w s x))).branch y =
        if y.2.1 ≤ q ∧ y.2.2.1 ≤ w ∧ y.2.2.2 ≤ s then
          (Rt.run₂ .instruments (countBy c e d x)).branch y
        else 0 := by
    have h := branch_run_countFrom_stopFrom Rt c e d (countLeaf (B := B) (α := α))
      (fun _ x₁ x₂ k₁ k₂ heq ↦ by injection heq with _ h2; exact (Prod.mk.inj h2).2)
      x q w s (0, 0, 0) B ⟨rfl, y⟩
    have hiff : (∃ x₀ k₀, countLeaf B x₀ k₀ = ⟨rfl, y⟩ ∧ k₀.1 ≤ 0 + q ∧ k₀.2.1 ≤ 0 + w ∧ k₀.2.2 ≤ 0 + s) ↔
        y.2.1 ≤ q ∧ y.2.2.1 ≤ w ∧ y.2.2.2 ≤ s := by
      constructor
      · rintro ⟨x₀, k₀, heq, h1, hw, h2⟩
        injection heq with _ hy
        have hk : k₀ = y.2 := (Prod.mk.inj hy).2
        subst hk
        exact ⟨by simpa using h1, by simpa using hw, by simpa using h2⟩
      · rintro ⟨h1, hw, h2⟩
        exact ⟨⟨rfl, y.1⟩, y.2, rfl, by simpa using h1, by simpa using hw, by simpa using h2⟩
    simp only [hiff] at h
    exact h
  simp only [QuantumRuntime.evalDist₂,
    DSubInstrument.outcomeMeasure_apply _ _ MeasurableSpace.measurableSet_top]
  refine tsum_congr fun y ↦ ?_
  by_cases hyE : y ∈ E <;> by_cases hyB : y.2.1 ≤ q ∧ y.2.2.1 ≤ w ∧ y.2.2.2 ≤ s <;>
    simp [Set.indicator, hyE, hyB, hbranch y]

end ProgramOps

/-! ## Game-specific charges, logging, stopping, and winning probabilities -/

section Game

variable {n : ℕ} {R : I → QReg}

def directPort : Port n I → ℕ
  | .direct _ => 1
  | .sign _ _ => 0

def workPort (width : I → ℕ) : Port n I → ℕ
  | .direct i => width i
  | .sign _ _ => 0

def signPort : Port n I → ℕ
  | .direct _ => 0
  | .sign _ _ => 1

def charge (cost : Port n I → ℕ) (A : QReg) : QuantumComp.Cmd .instruments (spec R n) A → ℕ
  | .prim _ => 0
  | .query i _ _ => cost i

theorem charge_onQueries (cost : Port n I → ℕ) :
    Charge.OnQueries (ospec := spec R n) (charge cost) :=
  fun _ _ ↦ rfl

variable (width : I → ℕ)

/-- Syntactic query bounds on every path of an `n`-user adversary. -/
def Bounded (a : Adversary R n) (q w s : ℕ) : Prop :=
  ∀ pk, IFreeM.IsChargeBound (a pk) (charge directPort) q ∧
    IFreeM.IsChargeBound (a pk) (charge (workPort width)) w ∧
    IFreeM.IsChargeBound (a pk) (charge signPort) s

def logAfter {A : QReg} : (c : QuantumComp.Cmd .instruments (spec R n) A) → c.Resp → Log n → Log n
  | .query (.sign u r) _ _, b, log => log ++ [((u, r), b.down)]
  | _, _, log => log

def logSigns {X Y : QReg → Type} (leaf : ∀ u, X u → Log n → Y u) :
    {A : QReg} → IFreeM (Cmds (spec R n)) X A → Log n → IFreeM (Cmds (spec R n)) Y A
  | _, .pure x, log => .pure (leaf _ x log)
  | _, .liftBind a next, log =>
      .liftBind a fun b ↦ logSigns leaf (next b) (logAfter a b log)

abbrev logLeaf {B : QReg} {α : Type} (u : QReg) (l : QuantumComp₂.Leaf B α u) (log : Log n) :
    QuantumComp₂.Leaf B (α × Log n) u :=
  ⟨l.1, (l.2, log)⟩

def logged {A B : QReg} {α : Type} (x : QComp (spec R n) A B α) :
    QComp (spec R n) A B (α × Log n) :=
  logSigns logLeaf x []

/-- Stop an adversary before the first command that would exceed any budget. -/
noncomputable def stop (q w s : ℕ) (a : Adversary R n) : Adversary R n :=
  fun pk ↦ stopBy (charge directPort) (charge (workPort width)) (charge signPort) q w s (a pk)

theorem bounded_stop (q w s : ℕ) (a : Adversary R n) : Bounded width (stop width q w s a) q w s :=
  fun pk ↦ ⟨isChargeBound_stopFrom_left (charge_onQueries _) q w s (a pk),
    isChargeBound_stopFrom_slots (charge_onQueries _) q w s (a pk),
    isChargeBound_stopFrom_right (charge_onQueries _) q w s (a pk)⟩

theorem logSigns_stopFrom {X Y : QReg → Type} (leaf : ∀ u, X u → Log n → Y u)
    {A : QReg} (x : IFreeM (Cmds (spec R n)) X A) (q w s : ℕ) (log : Log n) :
    logSigns leaf (stopFrom (charge directPort) (charge (workPort width)) (charge signPort) q w s x) log =
      stopFrom (charge directPort) (charge (workPort width)) (charge signPort) q w s (logSigns leaf x log) := by
  induction x using IFreeM.inductionOn generalizing q w s log with
  | pure _ _ => rfl
  | liftBind _ a next ih =>
      by_cases h : charge directPort _ a ≤ q ∧ charge (workPort width) _ a ≤ w ∧ charge signPort _ a ≤ s
      · rw [stopFrom_liftBind_of_le h]
        change IFreeM.liftBind a _ = stopFrom (charge directPort) (charge (workPort width)) (charge signPort) q w s (IFreeM.liftBind a _)
        rw [stopFrom_liftBind_of_le h]
        exact congrArg (IFreeM.liftBind a) (funext fun b ↦ ih b _ _ _ _)
      · rw [stopFrom_liftBind_of_not h]
        change logSigns leaf abort log = stopFrom (charge directPort) (charge (workPort width)) (charge signPort) q w s (IFreeM.liftBind a _)
        rw [stopFrom_liftBind_of_not h]
        exact congrArg (IFreeM.liftBind _) (funext fun b ↦ b.down.elim)

theorem logged_stopBy {A B : QReg} {α : Type} (x : QComp (spec R n) A B α) (q w s : ℕ) :
    logged (stopBy (charge directPort) (charge (workPort width)) (charge signPort) q w s x) =
      stopBy (charge directPort) (charge (workPort width)) (charge signPort) q w s (logged x) :=
  logSigns_stopFrom width _ x q w s []

/-- Output distribution of `(forgery, log)` against runtime `O` and honest users `h`. -/
noncomputable def lawOf (O : QuantumRuntime (directSpec R)) (h : Honest n) (a : Adversary R n) :
    @Measure (Output n) ⊤ :=
  letI : MeasurableSpace (Output n) := ⊤
  (runtimeOf O h.sign).evalDist₂ .instruments (logged (a h.pk)) (SubState.basis ())

/-- Counted output distribution of `((forgery, log), (rounds, slots, signCount))`. -/
noncomputable def countLawOf (O : QuantumRuntime (directSpec R)) (h : Honest n) (a : Adversary R n) :
    @Measure (CountedOutput n) ⊤ :=
  letI : MeasurableSpace (CountedOutput n) := ⊤
  (runtimeOf O h.sign).evalDist₂ .instruments
    (countBy (charge directPort) (charge (workPort width)) (charge signPort) (logged (a h.pk))) (SubState.basis ())

/-- Winning probability of `a` (uncounted). -/
noncomputable def winOf (O : QuantumRuntime (directSpec R)) (h : Honest n) (a : Adversary R n) :
    ℝ≥0∞ :=
  lawOf O h a {o | Wins h o}

/-- Winning probability of `a` within `q` rounds, `w` slots and `s` signing requests. -/
noncomputable def winWithin (O : QuantumRuntime (directSpec R)) (h : Honest n) (q w s : ℕ)
    (a : Adversary R n) : ℝ≥0∞ :=
  countLawOf width O h a {y | Wins h y.1 ∧ y.2.1 ≤ q ∧ y.2.2.1 ≤ w ∧ y.2.2.2 ≤ s}

theorem winOf_le_one (O : QuantumRuntime (directSpec R)) (h : Honest n) (a : Adversary R n) :
    winOf O h a ≤ 1 := by
  let : MeasurableSpace (Output n) := ⊤
  unfold winOf lawOf QuantumRuntime.evalDist₂
  exact (measure_mono (Set.subset_univ _)).trans (DSubInstrument.outcomeMeasure_apply_univ_le_one _ _)

theorem countLawOf_fst_eq_lawOf (O : QuantumRuntime (directSpec R)) (h : Honest n)
    (a : Adversary R n) (E : Set (Output n)) :
    countLawOf width O h a (Prod.fst ⁻¹' E) = lawOf O h a E := by
  let : MeasurableSpace (Output n) := ⊤
  let : MeasurableSpace (CountedOutput n) := ⊤
  have hcount : ∀ {A : QReg} (x : QComp (spec R n) A U (Output n)) (k : ℕ × ℕ × ℕ),
      (countFrom (charge directPort) (charge (workPort width)) (charge signPort) countLeaf x k).imap (fun _ p ↦ ⟨p.1, p.2.1⟩) = x := by
    intro A x
    induction x using IFreeM.inductionOn with
    | pure _ _ => intro _; rfl
    | liftBind _ cmd next ih =>
        intro k
        exact congrArg (IFreeM.liftBind cmd) (funext fun b ↦ ih b _)
  have hmap : (countBy (charge directPort) (charge (workPort width)) (charge signPort) (logged (a h.pk))).map Prod.fst =
      logged (a h.pk) :=
    hcount (logged (a h.pk)) (0, 0, 0)
  unfold countLawOf lawOf QuantumRuntime.evalDist₂
  have hrun := QuantumRuntime.run₂_map (runtimeOf O h.sign) .instruments Prod.fst
    (countBy (charge directPort) (charge (workPort width)) (charge signPort) (logged (a h.pk)))
  rw [hmap] at hrun
  rw [hrun, SubInstrument.outcomeMeasure_map_eq_map measurable_from_top,
    Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]

/-- The in-budget winning mass of `a` equals the uncounted winning mass of `stop width q w s a`. -/
theorem winWithin_eq_stop (O : QuantumRuntime (directSpec R)) (h : Honest n) (q w s : ℕ)
    (a : Adversary R n) :
    winWithin width O h q w s a = winOf O h (stop width q w s a) := by
  unfold winOf
  rw [← countLawOf_fst_eq_lawOf width]
  unfold countLawOf winWithin stop
  rw [logged_stopBy]
  have h1 := evalDist₂_countBy_stopBy (runtimeOf O h.sign) (charge directPort) (charge (workPort width)) (charge signPort)
    q w s (logged (a h.pk)) (SubState.basis ()) (Prod.fst ⁻¹' {o | Wins h o})
  have hset : (Prod.fst ⁻¹' {o | Wins h o} ∩ {y : CountedOutput n | y.2.1 ≤ q ∧ y.2.2.1 ≤ w ∧ y.2.2.2 ≤ s}) =
      {y : CountedOutput n | Wins h y.1 ∧ y.2.1 ≤ q ∧ y.2.2.1 ≤ w ∧ y.2.2.2 ≤ s} := by
    ext y; simp
  rw [hset] at h1
  exact h1.symm

end Game

end leanXMSS.QuantumGame
