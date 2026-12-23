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
  `winOf _ _ (stop q s a)` (`winWithin_eq_stop`)
- Single-user no-reuse stopping (`stopNoReuse`) which enforces `Bounded _ q (2^H)` with zero loss
  when `n = 1` and `countingMode = {.direct}`.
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
abbrev CountedOutput (n : ℕ) := Output n × ℕ × ℕ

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

/-- Count two charges along every path and pass `(cTotal, dTotal)` to the leaf. -/
def countFrom (c d : Charge ospec) {X Y : QReg → Type} (leaf : ∀ u, X u → ℕ × ℕ → Y u) :
    {A : QReg} → IFreeM (Cmds ospec) X A → ℕ × ℕ → IFreeM (Cmds ospec) Y A
  | _, .pure x, k => .pure (leaf _ x k)
  | _, .liftBind a next, k =>
      .liftBind a fun b ↦ countFrom c d leaf (next b) (k.1 + c _ a, k.2 + d _ a)

abbrev countLeaf {B : QReg} {α : Type} (u : QReg) (l : QuantumComp₂.Leaf B α u) (k : ℕ × ℕ) :
    QuantumComp₂.Leaf B (α × ℕ × ℕ) u :=
  ⟨l.1, (l.2, k)⟩

def countBy (c d : Charge ospec) {A B : QReg} {α : Type} (x : QComp ospec A B α) :
    QComp ospec A B (α × ℕ × ℕ) :=
  countFrom c d countLeaf x (0, 0)

@[simp] theorem countFrom_pure (c d : Charge ospec) {X Y : QReg → Type}
    (leaf : ∀ u, X u → ℕ × ℕ → Y u) {A : QReg} (x : X A) (k : ℕ × ℕ) :
    countFrom c d leaf (.pure x) k = .pure (leaf A x k) := rfl

@[simp] theorem countFrom_liftBind (c d : Charge ospec) {X Y : QReg → Type}
    (leaf : ∀ u, X u → ℕ × ℕ → Y u) {A : QReg}
    (a : (Cmds ospec).A A) (next : (b : (Cmds ospec).B A a) → IFreeM (Cmds ospec) X ((Cmds ospec).src A a b))
    (k : ℕ × ℕ) :
    countFrom c d leaf (.liftBind a next) k =
      .liftBind a fun b ↦ countFrom c d leaf (next b) (k.1 + c _ a, k.2 + d _ a) := rfl

/-- The program that immediately fails with zero mass. -/
noncomputable def abort {X : QReg → Type} {A : QReg} : IFreeM (Cmds ospec) X A :=
  .liftBind (.prim ⟨PEmpty, fun _ ↦ A, DSubInstrument.fail⟩) fun b ↦ b.down.elim

/-- Stop a program before its first command exceeding the remaining budgets `q` (for `c`) or `s`
(for `d`). -/
noncomputable def stopFrom (c d : Charge ospec) {X : QReg → Type} :
    {A : QReg} → ℕ → ℕ → IFreeM (Cmds ospec) X A → IFreeM (Cmds ospec) X A
  | _, _, _, .pure x => .pure x
  | _, q, s, .liftBind a next =>
      if c _ a ≤ q ∧ d _ a ≤ s then
        .liftBind a fun b ↦ stopFrom c d (q - c _ a) (s - d _ a) (next b)
      else abort

noncomputable def stopBy (c d : Charge ospec) (q s : ℕ) {A B : QReg} {α : Type}
    (x : QComp ospec A B α) : QComp ospec A B α :=
  stopFrom c d q s x

theorem stopFrom_liftBind_of_le {c d : Charge ospec} {X : QReg → Type} {A : QReg} {q s : ℕ}
    {a : (Cmds ospec).A A}
    {next : (b : (Cmds ospec).B A a) → IFreeM (Cmds ospec) X ((Cmds ospec).src A a b)}
    (h : c A a ≤ q ∧ d A a ≤ s) :
    stopFrom c d q s (.liftBind a next) =
      .liftBind a fun b ↦ stopFrom c d (q - c A a) (s - d A a) (next b) := by
  rw [stopFrom, ite_eq_left h]

theorem stopFrom_liftBind_of_not {c d : Charge ospec} {X : QReg → Type} {A : QReg} {q s : ℕ}
    {a : (Cmds ospec).A A}
    {next : (b : (Cmds ospec).B A a) → IFreeM (Cmds ospec) X ((Cmds ospec).src A a b)}
    (h : ¬(c A a ≤ q ∧ d A a ≤ s)) :
    stopFrom c d q s (.liftBind a next) = abort := by
  rw [stopFrom, ite_eq_right h]

theorem isChargeBound_abort (c : Charge ospec) (hc : c.OnQueries) (b : ℕ) {X : QReg → Type}
    {A : QReg} : IFreeM.IsChargeBound (abort : IFreeM (Cmds ospec) X A) c b := by
  refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨?_, fun r ↦ r.down.elim⟩
  rw [hc]
  exact Nat.zero_le b

theorem isChargeBound_stopFrom_left {c d : Charge ospec} (hc : c.OnQueries)
    {X : QReg → Type} : ∀ {A : QReg} (q s : ℕ) (x : IFreeM (Cmds ospec) X A),
      IFreeM.IsChargeBound (stopFrom c d q s x) c q
  | _, _, _, .pure _ => trivial
  | _, q, s, .liftBind a next => by
      rw [stopFrom]
      split_ifs with h
      · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2
          ⟨h.1, fun b ↦ isChargeBound_stopFrom_left hc (q - c _ a) (s - d _ a) (next b)⟩
      · exact isChargeBound_abort c hc q

theorem isChargeBound_stopFrom_right {c d : Charge ospec} (hd : d.OnQueries)
    {X : QReg → Type} : ∀ {A : QReg} (q s : ℕ) (x : IFreeM (Cmds ospec) X A),
      IFreeM.IsChargeBound (stopFrom c d q s x) d s
  | _, _, _, .pure _ => trivial
  | _, q, s, .liftBind a next => by
      rw [stopFrom]
      split_ifs with h
      · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2
          ⟨h.2, fun b ↦ isChargeBound_stopFrom_right hd (q - c _ a) (s - d _ a) (next b)⟩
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

theorem branch_run_countFrom_stopFrom (Rt : QuantumRuntime ospec) (c d : Charge ospec)
    {X Y : QReg → Type} (leaf : ∀ u, X u → ℕ × ℕ → Y u)
    (hinj : ∀ u x₁ x₂ k₁ k₂, leaf u x₁ k₁ = leaf u x₂ k₂ → k₁ = k₂)
    {A : QReg} (x : IFreeM (Cmds ospec) X A) (q s : ℕ) (k : ℕ × ℕ)
    (u : QReg) (y : Y u) :
    (Rt.run .instruments (countFrom c d leaf (stopFrom c d q s x) k)).branch ⟨u, y⟩ =
      if ∃ x₀ k₀, leaf u x₀ k₀ = y ∧ k₀.1 ≤ k.1 + q ∧ k₀.2 ≤ k.2 + s then
        (Rt.run .instruments (countFrom c d leaf x k)).branch ⟨u, y⟩
      else 0 := by
  classical
  induction x using IFreeM.inductionOn generalizing q s k with
  | pure A' x₀ =>
      simp only [stopFrom, countFrom]
      by_cases hp : (⟨A', leaf A' x₀ k⟩ : Σ u, Y u) = ⟨u, y⟩
      · obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp hp
        have hex : ∃ x₁ k₁, leaf A' x₁ k₁ = leaf A' x₀ k ∧ k₁.1 ≤ k.1 + q ∧ k₁.2 ≤ k.2 + s :=
          ⟨x₀, k, rfl, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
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
      by_cases h : c A' a ≤ q ∧ d A' a ≤ s
      · rw [ite_eq_left h]
        have hk1 : k.1 + c _ a + (q - c _ a) = k.1 + q := by omega
        have hk2 : k.2 + d _ a + (s - d _ a) = k.2 + s := by omega
        by_cases hex : ∃ x₀ k₀, leaf u x₀ k₀ = y ∧ k₀.1 ≤ k.1 + q ∧ k₀.2 ≤ k.2 + s
        · rw [ite_eq_left hex]
          refine branch_run_liftBind_congr Rt a _ _ ⟨u, y⟩ fun b ↦ ?_
          have hih := ih b (q - c _ a) (s - d _ a) (k.1 + c _ a, k.2 + d _ a)
          simpa only [hk1, hk2, hex, ↓reduceIte] using hih
        · rw [ite_eq_right hex]
          refine branch_run_liftBind_eq_zero Rt a _ ⟨u, y⟩ fun b ↦ ?_
          have hih := ih b (q - c _ a) (s - d _ a) (k.1 + c _ a, k.2 + d _ a)
          simpa only [hk1, hk2, hex, ↓reduceIte] using hih
      · rw [ite_eq_right h]
        have habort : countFrom c d leaf (abort : IFreeM (Cmds ospec) X A') k = abort := by
          unfold abort countFrom; congr 1; funext b; exact b.down.elim
        rw [habort, branch_run_abort]
        symm
        by_cases hex : ∃ x₀ k₀, leaf u x₀ k₀ = y ∧ k₀.1 ≤ k.1 + q ∧ k₀.2 ≤ k.2 + s
        · rw [ite_eq_left hex]
          have hge : ∀ {B : QReg} (z : IFreeM (Cmds ospec) X B) (k' : ℕ × ℕ),
              ¬(k'.1 ≤ k.1 + q ∧ k'.2 ≤ k.2 + s) →
              (Rt.run .instruments (countFrom c d leaf z k')).branch ⟨u, y⟩ = 0 := by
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
                  ih' b _ (by omega)
          exact branch_run_liftBind_eq_zero Rt a _ ⟨u, y⟩ fun b ↦
            hge (next b) _ (by omega)
        · rw [ite_eq_right hex]

theorem evalDist₂_countBy_stopBy (Rt : QuantumRuntime ospec) (c d : Charge ospec)
    (q s : ℕ) {A B : QReg} {α : Type} (x : QComp ospec A B α) (ρ : SubState A)
    (E : Set (α × ℕ × ℕ)) :
    letI : MeasurableSpace (α × ℕ × ℕ) := ⊤
    Rt.evalDist₂ .instruments (countBy c d (stopBy c d q s x)) ρ E =
      Rt.evalDist₂ .instruments (countBy c d x) ρ (E ∩ {y | y.2.1 ≤ q ∧ y.2.2 ≤ s}) := by
  classical
  let : MeasurableSpace (α × ℕ × ℕ) := ⊤
  have hbranch (y : α × ℕ × ℕ) :
      (Rt.run₂ .instruments (countBy c d (stopBy c d q s x))).branch y =
        if y.2.1 ≤ q ∧ y.2.2 ≤ s then
          (Rt.run₂ .instruments (countBy c d x)).branch y
        else 0 := by
    have h := branch_run_countFrom_stopFrom Rt c d (countLeaf (B := B) (α := α))
      (fun _ x₁ x₂ k₁ k₂ heq ↦ by injection heq with _ h2; exact (Prod.mk.inj h2).2)
      x q s (0, 0) B ⟨rfl, y⟩
    have hiff : (∃ x₀ k₀, countLeaf B x₀ k₀ = ⟨rfl, y⟩ ∧ k₀.1 ≤ 0 + q ∧ k₀.2 ≤ 0 + s) ↔
        y.2.1 ≤ q ∧ y.2.2 ≤ s := by
      constructor
      · rintro ⟨x₀, k₀, heq, h1, h2⟩
        injection heq with _ hy
        have hk : k₀ = y.2 := (Prod.mk.inj hy).2
        subst hk
        exact ⟨by simpa using h1, by simpa using h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨rfl, y.1⟩, y.2, rfl, by simpa using h1, by simpa using h2⟩
    simp only [hiff] at h
    exact h
  simp only [QuantumRuntime.evalDist₂,
    DSubInstrument.outcomeMeasure_apply _ _ MeasurableSpace.measurableSet_top]
  refine tsum_congr fun y ↦ ?_
  by_cases hyE : y ∈ E <;> by_cases hyB : y.2.1 ≤ q ∧ y.2.2 ≤ s <;>
    simp [Set.indicator, hyE, hyB, hbranch y]

end ProgramOps

/-! ## Game-specific charges, logging, stopping, and winning probabilities -/

section Game

variable {n : ℕ} {R : I → QReg}

def directPort : Port n I → ℕ
  | .direct _ => 1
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

/-- Syntactic query bounds on every path of an `n`-user adversary. -/
def Bounded (a : Adversary R n) (q s : ℕ) : Prop :=
  ∀ pk, IFreeM.IsChargeBound (a pk) (charge directPort) q ∧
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

/-- Stop an adversary before its `(q + 1)`-st direct call or `(s + 1)`-st signing request. -/
noncomputable def stop (q s : ℕ) (a : Adversary R n) : Adversary R n :=
  fun pk ↦ stopBy (charge directPort) (charge signPort) q s (a pk)

theorem bounded_stop (q s : ℕ) (a : Adversary R n) : Bounded (stop q s a) q s :=
  fun pk ↦ ⟨isChargeBound_stopFrom_left (charge_onQueries _) q s (a pk),
    isChargeBound_stopFrom_right (charge_onQueries _) q s (a pk)⟩

theorem logSigns_stopFrom {X Y : QReg → Type} (leaf : ∀ u, X u → Log n → Y u)
    {A : QReg} (x : IFreeM (Cmds (spec R n)) X A) (q s : ℕ) (log : Log n) :
    logSigns leaf (stopFrom (charge directPort) (charge signPort) q s x) log =
      stopFrom (charge directPort) (charge signPort) q s (logSigns leaf x log) := by
  induction x using IFreeM.inductionOn generalizing q s log with
  | pure _ _ => rfl
  | liftBind _ a next ih =>
      by_cases h : charge directPort _ a ≤ q ∧ charge signPort _ a ≤ s
      · rw [stopFrom_liftBind_of_le h]
        change IFreeM.liftBind a _ = stopFrom (charge directPort) (charge signPort) q s (IFreeM.liftBind a _)
        rw [stopFrom_liftBind_of_le h]
        exact congrArg (IFreeM.liftBind a) (funext fun b ↦ ih b _ _ _)
      · rw [stopFrom_liftBind_of_not h]
        change logSigns leaf abort log = stopFrom (charge directPort) (charge signPort) q s (IFreeM.liftBind a _)
        rw [stopFrom_liftBind_of_not h]
        exact congrArg (IFreeM.liftBind _) (funext fun b ↦ b.down.elim)

theorem logged_stopBy {A B : QReg} {α : Type} (x : QComp (spec R n) A B α) (q s : ℕ) :
    logged (stopBy (charge directPort) (charge signPort) q s x) =
      stopBy (charge directPort) (charge signPort) q s (logged x) :=
  logSigns_stopFrom _ x q s []

/-- Output distribution of `(forgery, log)` against runtime `O` and honest users `h`. -/
noncomputable def lawOf (O : QuantumRuntime (directSpec R)) (h : Honest n) (a : Adversary R n) :
    @Measure (Output n) ⊤ :=
  letI : MeasurableSpace (Output n) := ⊤
  (runtimeOf O h.sign).evalDist₂ .instruments (logged (a h.pk)) (SubState.basis ())

/-- Counted output distribution of `((forgery, log), (directCount, signCount))`. -/
noncomputable def countLawOf (O : QuantumRuntime (directSpec R)) (h : Honest n) (a : Adversary R n) :
    @Measure (CountedOutput n) ⊤ :=
  letI : MeasurableSpace (CountedOutput n) := ⊤
  (runtimeOf O h.sign).evalDist₂ .instruments
    (countBy (charge directPort) (charge signPort) (logged (a h.pk))) (SubState.basis ())

/-- Winning probability of `a` (uncounted). -/
noncomputable def winOf (O : QuantumRuntime (directSpec R)) (h : Honest n) (a : Adversary R n) :
    ℝ≥0∞ :=
  lawOf O h a {o | Wins h o}

/-- Winning probability of `a` within `q` direct calls and `s` signing requests. -/
noncomputable def winWithin (O : QuantumRuntime (directSpec R)) (h : Honest n) (q s : ℕ)
    (a : Adversary R n) : ℝ≥0∞ :=
  countLawOf O h a {y | Wins h y.1 ∧ y.2.1 ≤ q ∧ y.2.2 ≤ s}

theorem winOf_le_one (O : QuantumRuntime (directSpec R)) (h : Honest n) (a : Adversary R n) :
    winOf O h a ≤ 1 := by
  let : MeasurableSpace (Output n) := ⊤
  unfold winOf lawOf QuantumRuntime.evalDist₂
  exact (measure_mono (Set.subset_univ _)).trans (DSubInstrument.outcomeMeasure_apply_univ_le_one _ _)

theorem countLawOf_fst_eq_lawOf (O : QuantumRuntime (directSpec R)) (h : Honest n)
    (a : Adversary R n) (E : Set (Output n)) :
    countLawOf O h a (Prod.fst ⁻¹' E) = lawOf O h a E := by
  let : MeasurableSpace (Output n) := ⊤
  let : MeasurableSpace (CountedOutput n) := ⊤
  have hcount : ∀ {A : QReg} (x : QComp (spec R n) A U (Output n)) (k : ℕ × ℕ),
      (countFrom (charge directPort) (charge signPort) countLeaf x k).imap (fun _ p ↦ ⟨p.1, p.2.1⟩) = x := by
    intro A x
    induction x using IFreeM.inductionOn with
    | pure _ _ => intro _; rfl
    | liftBind _ cmd next ih =>
        intro k
        exact congrArg (IFreeM.liftBind cmd) (funext fun b ↦ ih b _)
  have hmap : (countBy (charge directPort) (charge signPort) (logged (a h.pk))).map Prod.fst =
      logged (a h.pk) :=
    hcount (logged (a h.pk)) (0, 0)
  unfold countLawOf lawOf QuantumRuntime.evalDist₂
  have hrun := QuantumRuntime.run₂_map (runtimeOf O h.sign) .instruments Prod.fst
    (countBy (charge directPort) (charge signPort) (logged (a h.pk)))
  rw [hmap] at hrun
  rw [hrun, SubInstrument.outcomeMeasure_map_eq_map measurable_from_top,
    Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]

/-- The in-budget winning mass of `a` equals the uncounted winning mass of `stop q s a`. -/
theorem winWithin_eq_stop (O : QuantumRuntime (directSpec R)) (h : Honest n) (q s : ℕ)
    (a : Adversary R n) :
    winWithin O h q s a = winOf O h (stop q s a) := by
  unfold winOf
  rw [← countLawOf_fst_eq_lawOf]
  unfold countLawOf winWithin stop
  rw [logged_stopBy]
  have h1 := evalDist₂_countBy_stopBy (runtimeOf O h.sign) (charge directPort) (charge signPort)
    q s (logged (a h.pk)) (SubState.basis ()) (Prod.fst ⁻¹' {o | Wins h o})
  have hset : (Prod.fst ⁻¹' {o | Wins h o} ∩ {y : CountedOutput n | y.2.1 ≤ q ∧ y.2.2 ≤ s}) =
      {y : CountedOutput n | Wins h y.1 ∧ y.2.1 ≤ q ∧ y.2.2 ≤ s} := by
    ext y; simp
  rw [hset] at h1
  exact h1.symm

/-! ## Single-user no-reuse stopping (`n = 1`) -/

section SingleUserNoReuse

/-- Stop a 1-user program before its `(q + 1)`-st direct call or any signing request that reuses a
leaf index already present in `seen`. -/
noncomputable def stopNoReuseFrom {R : I → QReg} {X : QReg → Type} :
    {A : QReg} → ℕ → Finset Idx → IFreeM (Cmds (spec R 1)) X A → IFreeM (Cmds (spec R 1)) X A
  | _, _, _, .pure x => .pure x
  | _, q, seen, .liftBind (.prim o) next =>
      .liftBind (.prim o) fun b ↦ stopNoReuseFrom q seen (next b)
  | _, q, seen, .liftBind (.query (.direct i) E ℓ) next =>
      if 1 ≤ q then
        .liftBind (.query (.direct i) E ℓ) fun r ↦ stopNoReuseFrom (q - 1) seen (next r)
      else abort
  | _, q, seen, .liftBind (.query (.sign u r) E ℓ) next =>
      if r.1 ∉ seen then
        .liftBind (.query (.sign u r) E ℓ) fun ans ↦ stopNoReuseFrom q (insert r.1 seen) (next ans)
      else abort

/-- Stop a 1-user adversary at `q` direct rounds and before any duplicate leaf index. -/
noncomputable def stopNoReuse {R : I → QReg} (q : ℕ) (a : Adversary R 1) : Adversary R 1 :=
  fun pk ↦ stopNoReuseFrom q ∅ (a pk)

theorem isChargeBound_stopNoReuseFrom_direct {R : I → QReg} {X : QReg → Type} :
    ∀ {A : QReg} (q : ℕ) (seen : Finset Idx) (x : IFreeM (Cmds (spec R 1)) X A),
      IFreeM.IsChargeBound (stopNoReuseFrom q seen x) (charge directPort) q
  | _, _, _, .pure _ => trivial
  | _, q, seen, .liftBind (.prim o) next =>
      (IFreeM.isChargeBound_liftBind_iff _ _ _).2
        ⟨Nat.zero_le _, fun b ↦ isChargeBound_stopNoReuseFrom_direct q seen (next b)⟩
  | _, q, seen, .liftBind (.query (.direct i) E ℓ) next => by
      rw [stopNoReuseFrom]
      split_ifs with h
      · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2
          ⟨h, fun r ↦ isChargeBound_stopNoReuseFrom_direct (q - 1) seen (next r)⟩
      · exact isChargeBound_abort _ (charge_onQueries _) q
  | _, q, seen, .liftBind (.query (.sign u r) E ℓ) next => by
      rw [stopNoReuseFrom]
      by_cases h : r.1 ∉ seen
      · rw [ite_eq_left h]
        exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2
          ⟨Nat.zero_le _, fun ans ↦
            isChargeBound_stopNoReuseFrom_direct q (insert r.1 seen) (next ans)⟩
      · rw [ite_eq_right h]
        exact isChargeBound_abort _ (charge_onQueries _) q

theorem isChargeBound_stopNoReuseFrom_sign {R : I → QReg} {X : QReg → Type} :
    ∀ {A : QReg} (q : ℕ) (seen : Finset Idx) (x : IFreeM (Cmds (spec R 1)) X A),
      IFreeM.IsChargeBound (stopNoReuseFrom q seen x) (charge signPort) (2 ^ H - seen.card)
  | _, _, _, .pure _ => trivial
  | _, q, seen, .liftBind (.prim o) next =>
      (IFreeM.isChargeBound_liftBind_iff _ _ _).2
        ⟨Nat.zero_le _, fun b ↦ isChargeBound_stopNoReuseFrom_sign q seen (next b)⟩
  | _, q, seen, .liftBind (.query (.direct i) E ℓ) next => by
      rw [stopNoReuseFrom]
      by_cases h : 1 ≤ q
      · rw [ite_eq_left h]
        exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2
          ⟨Nat.zero_le _, fun r ↦ isChargeBound_stopNoReuseFrom_sign (q - 1) seen (next r)⟩
      · rw [ite_eq_right h]
        exact isChargeBound_abort _ (charge_onQueries _) _
  | _, q, seen, .liftBind (.query (.sign u r) E ℓ) next => by
      rw [stopNoReuseFrom]
      by_cases h : r.1 ∉ seen
      · rw [ite_eq_left h]
        have hlt : seen.card < 2 ^ H := by
          have hsub : insert r.1 seen ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem h, Finset.card_univ, Fintype.card_fin] at hle
          omega
        refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨by simp only [charge, signPort]; omega, fun ans ↦ ?_⟩
        have hrec := isChargeBound_stopNoReuseFrom_sign q (insert r.1 seen) (next ans)
        rw [Finset.card_insert_of_notMem h] at hrec
        have heq : 2 ^ H - seen.card - 1 = 2 ^ H - (seen.card + 1) := by omega
        simpa [charge, signPort, heq] using hrec
      · rw [ite_eq_right h]
        exact isChargeBound_abort _ (charge_onQueries _) _

/-- A no-reuse-stopped 1-user adversary makes at most `q` direct calls and `2^H` signing requests
on every path. -/
theorem bounded_stopNoReuse {R : I → QReg} (q : ℕ) (a : Adversary R 1) :
    Bounded (stopNoReuse q a) q (2 ^ H) := fun pk ↦
  ⟨isChargeBound_stopNoReuseFrom_direct q ∅ (a pk), by
    have h := isChargeBound_stopNoReuseFrom_sign q ∅ (a pk)
    rw [Finset.card_empty, Nat.sub_zero] at h
    exact h⟩

/-- For `n = 1`, stopping on duplicate leaf indices and at `q` direct rounds preserves the exact
winning mass within `{.direct} ≤ q`. -/
theorem winWithin_one_eq_stopNoReuse {R : I → QReg}
    (O : QuantumRuntime (directSpec R)) (h : Honest 1) (q : ℕ) (a : Adversary R 1) :
    countLawOf O h a {y | Wins h y.1 ∧ y.2.1 ≤ q} = winOf O h (stopNoReuse q a) := by
  classical
  let : MeasurableSpace (CountedOutput 1) := ⊤
  let : MeasurableSpace (Output 1) := ⊤
  unfold winOf
  rw [← countLawOf_fst_eq_lawOf]
  have hbranch_aux : ∀ {A : QReg} (x : QComp (spec R 1) A U (Forgery 1))
      (q' : ℕ) (seen : Finset Idx) (log : Log 1) (k : ℕ × ℕ)
      (_hseen : ∀ e, e ∈ seen ↔ ∃ entry ∈ log, entry.1.2.1 = e)
      (_hnodup : (log.map fun entry ↦ entry.1.2.1).Nodup)
      (y : CountedOutput 1),
      ((runtimeOf O h.sign).run .instruments
        (countFrom (charge directPort) (charge signPort) countLeaf
          (logSigns logLeaf (stopNoReuseFrom q' seen x) log) k)).branch ⟨U, ⟨rfl, y⟩⟩ =
        if y.2.1 ≤ k.1 + q' ∧ (y.1.2.map fun entry ↦ entry.1.2.1).Nodup then
          ((runtimeOf O h.sign).run .instruments
            (countFrom (charge directPort) (charge signPort) countLeaf
              (logSigns logLeaf x log) k)).branch ⟨U, ⟨rfl, y⟩⟩
        else 0 := by
    intro A x
    induction x using IFreeM.inductionOn with
    | pure A' l =>
        intro q' seen log k _ hnodup y
        simp only [stopNoReuseFrom, logSigns, countFrom]
        by_cases hp : (⟨A', countLeaf A' (logLeaf A' l log) k⟩ :
            Σ u, QuantumComp₂.Leaf U (CountedOutput 1) u) = ⟨U, ⟨rfl, y⟩⟩
        · obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.mp hp
          rw [heq_eq_eq] at hy
          have hy2 : y = ((l.2, log), k) := by injection hy with _ h2; exact h2.symm
          subst hy2
          rw [ite_eq_left ⟨Nat.le_add_right _ _, hnodup⟩]
        · have hz : ((runtimeOf O h.sign).run .instruments
              (IFreeM.pure (countLeaf A' (logLeaf A' l log) k))).branch ⟨U, ⟨rfl, y⟩⟩ = 0 := by
            change ((runtimeOf O h.sign).run .instruments
              (QuantumComp.pure (L := LocalSig.instruments.{0}) (countLeaf A' (logLeaf A' l log) k))).branch
                ⟨U, ⟨rfl, y⟩⟩ = 0
            rw [QuantumRuntime.run_pure]
            exact DSubInstrument.branch_ret_of_ne _ (Ne.symm hp)
          rw [hz]
          split_ifs <;> rfl
    | liftBind A' cmd next ih =>
        intro q' seen log k hseen hnodup y
        cases cmd with
        | prim o =>
            by_cases hcond : y.2.1 ≤ k.1 + q' ∧ (y.1.2.map fun entry ↦ entry.1.2.1).Nodup
            · rw [ite_eq_left hcond]
              refine branch_run_liftBind_congr (runtimeOf O h.sign) (.prim o) _ _ _ fun b ↦ ?_
              have hih := ih b q' seen log (k.1 + 0, k.2 + 0) hseen hnodup y
              simpa only [add_zero, hcond, and_self, ↓reduceIte, logAfter, charge] using hih
            · rw [ite_eq_right hcond]
              refine branch_run_liftBind_eq_zero (runtimeOf O h.sign) (.prim o) _ _ fun b ↦ ?_
              have hih := ih b q' seen log (k.1 + 0, k.2 + 0) hseen hnodup y
              simpa only [add_zero, hcond, ↓reduceIte, logAfter, charge] using hih
        | query p E ℓ =>
            cases p with
            | direct i =>
                rw [stopNoReuseFrom]
                by_cases hq : 1 ≤ q'
                · rw [ite_eq_left hq]
                  have hkq : k.1 + 1 + (q' - 1) = k.1 + q' := by omega
                  by_cases hcond : y.2.1 ≤ k.1 + q' ∧ (y.1.2.map fun entry ↦ entry.1.2.1).Nodup
                  · rw [ite_eq_left hcond]
                    refine branch_run_liftBind_congr (runtimeOf O h.sign) (.query (.direct i) E ℓ) _ _ _ fun r ↦ ?_
                    have hih := ih r (q' - 1) seen log (k.1 + 1, k.2 + 0) hseen hnodup y
                    simpa only [hkq, hcond, and_self, ↓reduceIte, logAfter, charge, directPort, signPort] using hih
                  · rw [ite_eq_right hcond]
                    refine branch_run_liftBind_eq_zero (runtimeOf O h.sign) (.query (.direct i) E ℓ) _ _ fun r ↦ ?_
                    have hih := ih r (q' - 1) seen log (k.1 + 1, k.2 + 0) hseen hnodup y
                    simpa only [hkq, hcond, ↓reduceIte, logAfter, charge, directPort, signPort] using hih
                · rw [ite_eq_right hq]
                  have hab : countFrom (charge directPort) (charge signPort)
                      (countLeaf (B := U) (α := Output 1))
                      (logSigns (logLeaf (B := U) (α := Forgery 1))
                        (abort (ospec := spec R 1) (X := QuantumComp₂.Leaf U (Forgery 1)) (A := A')) log) k =
                      abort :=
                    congrArg (IFreeM.liftBind _) (funext fun b ↦ b.down.elim)
                  rw [hab, branch_run_abort]
                  symm
                  by_cases hcond : y.2.1 ≤ k.1 + q' ∧ (y.1.2.map fun entry ↦ entry.1.2.1).Nodup
                  · rw [ite_eq_left hcond]
                    have hzero : ∀ {B' : QReg} (z : QComp (spec R 1) B' U (Forgery 1))
                        (log' : Log 1) (k' : ℕ × ℕ), k.1 + q' < k'.1 →
                        ((runtimeOf O h.sign).run .instruments
                          (countFrom (charge directPort) (charge signPort) countLeaf
                            (logSigns logLeaf z log') k')).branch ⟨U, ⟨rfl, y⟩⟩ = 0 := by
                      intro B' z
                      induction z using IFreeM.inductionOn with
                      | pure _ l' =>
                          intro log' k' hlt
                          change ((runtimeOf O h.sign).run .instruments
                            (QuantumComp.pure (L := LocalSig.instruments.{0}) _)).branch _ = 0
                          rw [QuantumRuntime.run_pure]
                          refine DSubInstrument.branch_ret_of_ne _ fun heq ↦ ?_
                          obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.mp heq
                          rw [heq_eq_eq] at hy
                          injection hy with _ h2
                          have hk' : k' = y.2 := (Prod.mk.inj h2).2.symm
                          subst hk'
                          have := hcond.1
                          omega
                      | liftBind _ cmd' next' ih' =>
                          intro log' k' hlt
                          exact branch_run_liftBind_eq_zero (runtimeOf O h.sign) cmd' _ _ fun b ↦
                            ih' b _ _ (by omega)
                    exact branch_run_liftBind_eq_zero (runtimeOf O h.sign) (.query (.direct i) E ℓ) _ _ fun r ↦
                      hzero (next r) _ _ (by simp [charge, directPort]; omega)
                  · rw [ite_eq_right hcond]
            | sign u r =>
                rw [stopNoReuseFrom]
                by_cases hfresh : r.1 ∉ seen
                · rw [ite_eq_left hfresh]
                  have hseen' (ans : Resp) : ∀ e, e ∈ insert r.1 seen ↔
                      ∃ entry ∈ log ++ [((u, r), ans)], entry.1.2.1 = e := by
                    intro e
                    simp only [Finset.mem_insert, hseen, List.mem_append, List.mem_singleton]
                    constructor
                    · rintro (rfl | ⟨entry, hmem, rfl⟩)
                      · exact ⟨((u, r), ans), Or.inr rfl, rfl⟩
                      · exact ⟨entry, Or.inl hmem, rfl⟩
                    · rintro ⟨entry, hmem | rfl, rfl⟩
                      · exact Or.inr ⟨entry, hmem, rfl⟩
                      · exact Or.inl rfl
                  have hnodup' (ans : Resp) :
                      ((log ++ [((u, r), ans)]).map fun entry ↦ entry.1.2.1).Nodup := by
                    rw [List.map_append, List.map_singleton, List.nodup_append]
                    refine ⟨hnodup, List.nodup_singleton _, fun a ha b hb hab ↦ ?_⟩
                    rw [List.mem_singleton] at hb; subst hb; subst hab
                    rw [List.mem_map] at ha
                    obtain ⟨entry, hmem, heq⟩ := ha
                    exact hfresh ((hseen r.1).mpr ⟨entry, hmem, heq⟩)
                  by_cases hcond : y.2.1 ≤ k.1 + q' ∧ (y.1.2.map fun entry ↦ entry.1.2.1).Nodup
                  · rw [ite_eq_left hcond]
                    refine branch_run_liftBind_congr (runtimeOf O h.sign) (.query (.sign u r) E ℓ) _ _ _ fun ans ↦ ?_
                    have hih := ih ans q' (insert r.1 seen) (log ++ [((u, r), ans.down)])
                      (k.1 + 0, k.2 + 1) (hseen' ans.down) (hnodup' ans.down) y
                    simpa only [add_zero, hcond, and_self, ↓reduceIte, logAfter, charge, directPort, signPort] using hih
                  · rw [ite_eq_right hcond]
                    refine branch_run_liftBind_eq_zero (runtimeOf O h.sign) (.query (.sign u r) E ℓ) _ _ fun ans ↦ ?_
                    have hih := ih ans q' (insert r.1 seen) (log ++ [((u, r), ans.down)])
                      (k.1 + 0, k.2 + 1) (hseen' ans.down) (hnodup' ans.down) y
                    simpa only [add_zero, hcond, ↓reduceIte, logAfter, charge, directPort, signPort] using hih
                · rw [ite_eq_right hfresh]
                  have hab : countFrom (charge directPort) (charge signPort)
                      (countLeaf (B := U) (α := Output 1))
                      (logSigns (logLeaf (B := U) (α := Forgery 1))
                        (abort (ospec := spec R 1) (X := QuantumComp₂.Leaf U (Forgery 1)) (A := A')) log) k =
                      abort :=
                    congrArg (IFreeM.liftBind _) (funext fun b ↦ b.down.elim)
                  rw [hab, branch_run_abort]
                  symm
                  by_cases hcond : y.2.1 ≤ k.1 + q' ∧ (y.1.2.map fun entry ↦ entry.1.2.1).Nodup
                  · rw [ite_eq_left hcond]
                    have hdup (ans : Resp) : ¬((log ++ [((u, r), ans)]).map fun entry ↦ entry.1.2.1).Nodup := by
                      rw [List.map_append, List.map_singleton, List.nodup_append]
                      rintro ⟨_, _, hdisj⟩
                      obtain ⟨entry, hmem, heq⟩ := (hseen r.1).mp (Classical.not_not.mp hfresh)
                      exact hdisj r.1 (List.mem_map.mpr ⟨entry, hmem, heq⟩) r.1
                        (List.mem_singleton.mpr rfl) rfl
                    have hzero : ∀ {B' : QReg} (z : QComp (spec R 1) B' U (Forgery 1))
                        (log' : Log 1) (k' : ℕ × ℕ),
                        ¬(log'.map fun entry ↦ entry.1.2.1).Nodup →
                        ((runtimeOf O h.sign).run .instruments
                          (countFrom (charge directPort) (charge signPort) countLeaf
                            (logSigns logLeaf z log') k')).branch ⟨U, ⟨rfl, y⟩⟩ = 0 := by
                      intro B' z
                      induction z using IFreeM.inductionOn with
                      | pure _ l' =>
                          intro log' k' hnd
                          change ((runtimeOf O h.sign).run .instruments
                            (QuantumComp.pure (L := LocalSig.instruments.{0}) _)).branch _ = 0
                          rw [QuantumRuntime.run_pure]
                          refine DSubInstrument.branch_ret_of_ne _ fun heq ↦ ?_
                          obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.mp heq
                          rw [heq_eq_eq] at hy
                          injection hy with _ h2
                          have hlog : log' = y.1.2 := (Prod.mk.inj (Prod.mk.inj h2).1).2.symm
                          subst hlog
                          exact hnd hcond.2
                      | liftBind _ cmd' next' ih' =>
                          intro log' k' hnd
                          have hnd_ext : ∀ (b : (Cmds (spec R 1)).B _ cmd'),
                              ¬((logAfter cmd' b log').map fun entry ↦ entry.1.2.1).Nodup := by
                            intro b
                            cases cmd' with
                            | prim _ => exact hnd
                            | query p' _ _ =>
                                cases p' with
                                | direct _ => exact hnd
                                | sign u' r' =>
                                    intro hok
                                    dsimp only [logAfter] at hok
                                    rw [List.map_append, List.nodup_append] at hok
                                    exact hnd hok.1
                          exact branch_run_liftBind_eq_zero (runtimeOf O h.sign) cmd' _ _ fun b ↦
                            ih' b _ _ (hnd_ext b)
                    exact branch_run_liftBind_eq_zero (runtimeOf O h.sign) (.query (.sign u r) E ℓ) _ _ fun ans ↦
                      hzero (next ans) _ _ (hdup ans.down)
                  · rw [ite_eq_right hcond]
  have hnodup_iff (y : CountedOutput 1) :
      NoTargetIndexReused y.1.1.1 y.1.2 ↔ (y.1.2.map fun entry ↦ entry.1.2.1).Nodup := by
    have hfilt : (y.1.2.filter fun entry ↦ entry.1.1 = y.1.1.1) = y.1.2 := by
      refine List.filter_eq_self.mpr fun entry _ ↦ ?_
      simp [Subsingleton.elim entry.1.1 y.1.1.1]
    simp [NoTargetIndexReused, hfilt]
  unfold countLawOf stopNoReuse QuantumRuntime.evalDist₂
  simp only [DSubInstrument.outcomeMeasure_apply _ _ MeasurableSpace.measurableSet_top]
  refine tsum_congr fun y ↦ ?_
  have hb := hbranch_aux (a h.pk) q ∅ [] (0, 0) (by simp) List.nodup_nil y
  simp only [zero_add] at hb
  by_cases hw : Wins h y.1 <;> by_cases hq : y.2.1 ≤ q
  · have hnd : (y.1.2.map fun entry ↦ entry.1.2.1).Nodup := (hnodup_iff y).mp hw.2.1
    simp only [Set.indicator, Set.mem_ofPred_eq, Set.mem_preimage, hw, hq, and_self, ↓reduceIte]
    have hb' : ((runtimeOf O h.sign).run₂ .instruments
        (countBy (charge directPort) (charge signPort) (logged (stopNoReuseFrom q ∅ (a h.pk))))).branch y =
        ((runtimeOf O h.sign).run₂ .instruments
        (countBy (charge directPort) (charge signPort) (logged (a h.pk)))).branch y := by
      change ((runtimeOf O h.sign).run .instruments
        (countFrom (charge directPort) (charge signPort) countLeaf
          (logSigns logLeaf (stopNoReuseFrom q ∅ (a h.pk)) []) (0, 0))).branch ⟨U, ⟨rfl, y⟩⟩ =
        ((runtimeOf O h.sign).run .instruments
        (countFrom (charge directPort) (charge signPort) countLeaf
          (logSigns logLeaf (a h.pk) []) (0, 0))).branch ⟨U, ⟨rfl, y⟩⟩
      simpa only [hq, hnd, and_self, ↓reduceIte] using hb
    rw [hb']
  · simp only [Set.indicator, Set.mem_ofPred_eq, Set.mem_preimage, hw, hq, and_false, ↓reduceIte,
      mul_zero]
    have hb' : ((runtimeOf O h.sign).run₂ .instruments
        (countBy (charge directPort) (charge signPort) (logged (stopNoReuseFrom q ∅ (a h.pk))))).branch y = 0 := by
      change ((runtimeOf O h.sign).run .instruments
        (countFrom (charge directPort) (charge signPort) countLeaf
          (logSigns logLeaf (stopNoReuseFrom q ∅ (a h.pk)) []) (0, 0))).branch ⟨U, ⟨rfl, y⟩⟩ = 0
      simpa only [hq, false_and, ↓reduceIte] using hb
    rw [hb']; simp
  · simp [Set.indicator, hw]
  · simp [Set.indicator, hw]

end SingleUserNoReuse

end Game

end leanXMSS.QuantumGame
