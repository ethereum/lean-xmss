module

public import Proof.Quantum.Xmss.Parallel
public import Proof.Quantum.Sponge.Simulate
public import Proof.Qrpm.Parallel.Round
public import Proof.Quantum.Sponge.Oracle.Hardwired.Average

@[expose] public section

/-!
# Six-sublayer parallel sponge simulator on `mixSpec`

Compiles any parallel permutation query `d : Fin m → Bool` of `Rpm` into **six synchronized
mixed sublayers** of `Round.mixSpec X Z S M'`:

| direction | 1 | 2 | 3 | add | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| forward (`false`) | `k` | `k'` | `h` | XOR | `h` | `k'` | `k` |
| inverse (`true`) | `h` | `k'` | `k` | XOR | `k` | `k'` | `h` |

* `layerCore S M' π d`: the 6-sublayer block on `Rpm ⟨m, d⟩`, with exact charge `6` on `mixClock`
  (`layerCore_charge`) and zero classical calls.
* `runsAs_layerCore`: against any runtime of `mixSpec` whose sublayer port `.inr ⟨m, c⟩` acts by
  `tableOracleEquiv (layerRead rd c)`, `layerCore` implements `act m (rpmAct (phiOf rd π t)) d`.
* `frameComp` / `frameBlock`: frames any fixed-register `QComp` beside an arbitrary remainder `E`,
  preserving every `portCharge` (`isChargeBound_frameComp`) and running as the framed channel.
* `compileMix`: substitutes `layerBlock` for every `.direct ⟨m, d⟩` call and a supplied classical
  handler `signBlock u r` for every `.sign u r` call, turning an adversary bounded
  by `q` rounds and `W` slots into a `mixSpec` program with at most `6 * q` sublayers and
  `6 * W` slots (`isChargeBound_compileMix_clock`, `isChargeBound_compileMix_slots`).
-/

open IPFunctor Matrix MeasureTheory
open scoped ENNReal Kronecker

namespace leanXMSS.QuantumGame.Xmss.Schedule

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
open leanXMSS.QuantumGame leanXMSS.QuantumGame.Parallel
open leanXMSS.QuantumGame.Parallel.Qrpm.Round

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]
  [Fintype Z] [DecidableEq Z] [AddCommGroup Z]
  {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']
  {m : ℕ}

/-! ## Generic framing of a `QComp` beside a remainder register `E` -/

section Frame

variable {sp : QuantumOracleSpec.{0, 0}}

/-- Frame a `QComp sp C B α` beside an arbitrary spectator register `E`. -/
noncomputable def frameComp (E : QReg) {B : QReg} {α : Type} :
    {C : QReg} → QComp sp C B α → QComp sp (QReg.of (C × E)) (QReg.of (B × E)) α
  | _, .pure a => .pure a
  | _, .liftBind (.prim ⟨Ω, next, ins⟩) k =>
      IFreeM.liftBind (.prim ⟨Ω, fun ω ↦ QReg.of (next ω × E), ins.frame E⟩)
        fun ω ↦ frameComp E (k ω)
  | _, .liftBind (.query i E' ℓ') k =>
      IFreeM.liftBind (.query i (QReg.of (E' × E))
        ((ℓ'.prodCongr (Equiv.refl E)).trans (Equiv.prodAssoc _ _ _)))
        fun r ↦ QuantumComp.bind
          (QComp.act (B := QReg.of ((sp.Out i × E') × E))
            (SubInstrument.relabel (Equiv.prodAssoc (sp.Out i) E' E).symm))
          fun _ l ↦ by
            obtain ⟨hEq, _⟩ := l
            subst hEq
            exact frameComp E (k r)

theorem isChargeBound_frameComp (κ : sp.Port → ℕ) (E : QReg) {B : QReg} {α : Type} :
    ∀ {C : QReg} (x : QComp sp C B α) (n : ℕ),
      IFreeM.IsChargeBound x (portCharge κ) n →
      IFreeM.IsChargeBound (frameComp E x) (portCharge κ) n
  | _, .pure _, _, _ => IFreeM.isChargeBound_pure _ _
  | _, .liftBind (.prim ⟨Ω, nextO, ins⟩) k, n, h => by
      have h' := (IFreeM.isChargeBound_liftBind_iff (P := Cmds sp)
        (c := portCharge κ) (.prim ⟨Ω, nextO, ins⟩) k n).1 h
      refine (IFreeM.isChargeBound_liftBind_iff (P := Cmds sp)
        (c := portCharge κ) _ _ _).2 ⟨Nat.zero_le _, fun ω ↦ ?_⟩
      simp only [portCharge, Nat.sub_zero] at h' ⊢
      exact isChargeBound_frameComp κ E (k ω) n (h'.2 ω)
  | _, .liftBind (.query i E' ℓ') k, n, h => by
      have h' := (IFreeM.isChargeBound_liftBind_iff (P := Cmds sp)
        (c := portCharge κ) (.query i E' ℓ') k n).1 h
      refine (IFreeM.isChargeBound_liftBind_iff (P := Cmds sp)
        (c := portCharge κ) _ _ _).2 ⟨h'.1, fun r ↦ ?_⟩
      have hact : IFreeM.IsChargeBound
          (QComp.act (spec := sp) (A := QReg.of (sp.Out i × QReg.of (E' × E)))
            (B := QReg.of ((sp.Out i × E') × E))
            (SubInstrument.relabel (Equiv.prodAssoc (sp.Out i) E' E).symm))
          (portCharge κ) 0 :=
        (isChargeBound_portCharge_primBind_iff κ _ _ 0).2 fun _ ↦ IFreeM.isChargeBound_pure _ 0
      refine (IFreeM.isChargeBound_bind (n₂ := n - κ i) hact fun _ l ↦ ?_).mono
        (by simp [portCharge])
      rcases l with ⟨hEq, _⟩
      subst hEq
      exact isChargeBound_frameComp κ E (k r) (n - κ i) (h'.2 r)

/-- Run `blk : QComp sp C B α` on the `C`-factor of `A ≃ C × E`, ending on `B × E`. -/
noncomputable def frameBlock {C B A : QReg} {α : Type} (blk : QComp sp C B α) (E : QReg)
    (ℓ : A ≃ C × E) : QComp sp A (QReg.of (B × E)) α :=
  (QComp.act (B := QReg.of (C × E)) (SubInstrument.relabel ℓ)).bind fun _ ↦ frameComp E blk

theorem isChargeBound_frameBlock (κ : sp.Port → ℕ) {C B A : QReg} {α : Type}
    {blk : QComp sp C B α} {n : ℕ} (h : IFreeM.IsChargeBound blk (portCharge κ) n)
    (E : QReg) (ℓ : A ≃ C × E) :
    IFreeM.IsChargeBound (frameBlock blk E ℓ) (portCharge κ) n := by
  refine (FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := n) ?_ fun _ ↦
    isChargeBound_frameComp κ E blk n h).mono (by simp)
  exact (isChargeBound_portCharge_primBind_iff κ _ _ 0).2 fun _ ↦ IFreeM.isChargeBound_pure _ 0

end Frame

/-! ## The six-sublayer schedule -/

/-- The sponge port called at sublayer `t` by a lane of direction `b` (`false`: forward). -/
def schedPort : Bool → Fin 6 → SpongePort
  | false => ![.k, .k', .h, .h, .k', .k]
  | true => ![.h, .k', .k, .k, .k', .h]

/-- The port vector of sublayer `t` of the layer `d`. -/
def sched (d : Fin m → Bool) (t : Fin 6) : Fin m → SpongePort :=
  fun j ↦ schedPort (d j) t

variable (X Z) in
/-- Local gates of a lane of direction `b` in their 8 slots. -/
def gate (π : Equiv.Perm (X × Z)) : Bool → Fin 8 → Equiv.Perm (X × Z)
  | false => ![1, π, 1, 1, negRate X Z, negCap X Z * negRate X Z, negCap X Z * π⁻¹ * negCap X Z,
      negCap X Z]
  | true => ![negRate X Z, negCap X Z * negRate X Z, negCap X Z * π⁻¹ * negCap X Z, negCap X Z, 1,
      π, 1, 1]

variable (X Z) in
/-- A scratch state read as `(Addr p, Resp p)`. -/
def view : (p : SpongePort) →
    X × Z ≃ Addr X Z p × _root_.leanXMSS.QuantumGame.Parallel.Qrpm.Round.Resp X Z p
  | .h => Equiv.prodComm X Z
  | .k => Equiv.refl _
  | .k' => Equiv.refl _

variable (X Z) in
/-- All `m` scratch states viewed as `Lane X Z c`. -/
def laneView (c : Fin m → SpongePort) : (Fin m → X × Z) ≃ Lane X Z c where
  toFun σ := (fun j ↦ (view X Z (c j) (σ j)).1, fun j ↦ (view X Z (c j) (σ j)).2)
  invFun l := fun j ↦ (view X Z (c j)).symm (l.1 j, l.2 j)
  left_inv σ := funext fun j ↦ by simp
  right_inv l := by ext j <;> simp

variable (X Z) in
/-- Working register of one parallel layer: `m` scratch copies alongside the layer register. -/
abbrev Work (d : Fin m → Bool) : QReg :=
  QReg.of ((Fin m → X × Z) × reg m (rpmReg (X × Z)) d)

/-- Extract the query input `(x, z)` from a lane's register. -/
def inOf : (b : Bool) → rpmReg (X × Z) b → (X × Z) × (X × Z)
  | false => id
  | true => id

/-- Allocate `m` scratch copies of the query inputs. -/
def copyAll (d : Fin m → Bool) (x : reg m (rpmReg (X × Z)) d) :
    (Fin m → X × Z) × reg m (rpmReg (X × Z)) d :=
  (fun j ↦ (inOf (d j) (x j)).1, x)

theorem copyAll_injective (d : Fin m → Bool) : Function.Injective (copyAll (X := X) (Z := Z) d) :=
  fun _ _ h ↦ congrArg Prod.snd h

/-- Add a scratch state into a lane's response. -/
def addE : (b : Bool) → X × Z → Equiv.Perm (rpmReg (X × Z) b)
  | false, a => (Equiv.refl (X × Z)).prodCongr (Equiv.addRight a)
  | true, a => (Equiv.refl (X × Z)).prodCongr (Equiv.addRight a)

/-! ## The layer block -/

variable (S M') in
noncomputable def gateStage (π : Equiv.Perm (X × Z)) (d : Fin m → Bool) (g : Fin 8) :
    QComp (mixSpec X Z S M') (Work X Z d) (Work X Z d) Unit :=
  QComp.act (SubInstrument.relabel
    ((Equiv.piCongrRight fun j ↦ gate X Z π (d j) g).prodCongr (Equiv.refl _)))

variable (S M') in
noncomputable def addStage (d : Fin m → Bool) :
    QComp (mixSpec X Z S M') (Work X Z d) (Work X Z d) Unit :=
  QComp.act (SubInstrument.relabel
    (Equiv.prodShear (Equiv.refl _) fun σ ↦ Equiv.piCongrRight fun j ↦ addE (d j) (σ j)))

variable (S M') in
noncomputable def vecCall (d : Fin m → Bool) (c : Fin m → SpongePort) :
    QComp (mixSpec X Z S M') (Work X Z d) (Work X Z d) Unit :=
  (QuantumComp₂.query (L := LocalSig.instruments.{0}) (spec := mixSpec X Z S M') (.inr ⟨m, c⟩)
    (QReg.of (reg m (rpmReg (X × Z)) d)) ((laneView X Z c).prodCongr (Equiv.refl _))).bind
    fun _ ↦ QComp.act (SubInstrument.relabel ((laneView X Z c).symm.prodCongr (Equiv.refl _)))

variable (S M') in
noncomputable def layerBody (π : Equiv.Perm (X × Z)) (d : Fin m → Bool) :
    QComp (mixSpec X Z S M') (QReg.of (reg m (rpmReg (X × Z)) d)) (Work X Z d) Unit :=
  (isoGate.{0} (copyAll d) (copyAll_injective d)).bind fun _ ↦
  (gateStage S M' π d 0).bind fun _ ↦ (vecCall S M' d (sched d 0)).bind fun _ ↦
  (gateStage S M' π d 1).bind fun _ ↦ (vecCall S M' d (sched d 1)).bind fun _ ↦
  (gateStage S M' π d 2).bind fun _ ↦ (vecCall S M' d (sched d 2)).bind fun _ ↦
  (gateStage S M' π d 3).bind fun _ ↦ (addStage S M' d).bind fun _ ↦
  (gateStage S M' π d 4).bind fun _ ↦ (vecCall S M' d (sched d 3)).bind fun _ ↦
  (gateStage S M' π d 5).bind fun _ ↦ (vecCall S M' d (sched d 4)).bind fun _ ↦
  (gateStage S M' π d 6).bind fun _ ↦ (vecCall S M' d (sched d 5)).bind fun _ ↦
  gateStage S M' π d 7

variable (S M') in
/-- **The 6-sublayer parallel permutation block** on `reg m (rpmReg (X × Z)) d`. -/
noncomputable def layerCore (π : Equiv.Perm (X × Z)) (d : Fin m → Bool) :
    QComp (mixSpec X Z S M') (QReg.of (reg m (rpmReg (X × Z)) d))
      (QReg.of (reg m (rpmReg (X × Z)) d)) Unit :=
  (layerBody S M' π d).bind fun _ ↦ coGate.{0} (copyAll d) (copyAll_injective d)

variable (S M') in
/-- **The 6-sublayer block framed beside `E`**, from `A` to `reg m (rpmReg (X × Z)) d × E`. -/
noncomputable def layerBlock (π : Equiv.Perm (X × Z)) (d : Fin m → Bool) (E : QReg) {A : QReg}
    (ℓ : A ≃ reg m (rpmReg (X × Z)) d × E) :
    QComp (mixSpec X Z S M') A (QReg.of (reg m (rpmReg (X × Z)) d × E)) Unit :=
  frameBlock (layerCore S M' π d) E ℓ

/-! ## Charges -/

section Charge

variable (κ : (mixSpec X Z S M').Port → ℕ) {c₀ : ℕ} (hκ : ∀ c, κ (.inr ⟨m, c⟩) ≤ c₀)

theorem gateStage_charge (π : Equiv.Perm (X × Z)) (d : Fin m → Bool) (g : Fin 8) (k : ℕ) :
    IFreeM.IsChargeBound (gateStage S M' π d g) (portCharge κ) k :=
  (isChargeBound_portCharge_primBind_iff κ _ _ k).2 fun _ ↦ IFreeM.isChargeBound_pure _ k

theorem addStage_charge (d : Fin m → Bool) (k : ℕ) :
    IFreeM.IsChargeBound (addStage S M' d) (portCharge κ) k :=
  (isChargeBound_portCharge_primBind_iff κ _ _ k).2 fun _ ↦ IFreeM.isChargeBound_pure _ k

include hκ in
theorem vecCall_charge (d : Fin m → Bool) (c : Fin m → SpongePort) :
    IFreeM.IsChargeBound (vecCall S M' d c) (portCharge κ) c₀ := by
  unfold vecCall
  have hq : IFreeM.IsChargeBound (QuantumComp₂.query (L := LocalSig.instruments.{0})
      (spec := mixSpec X Z S M') (A := Work X Z d) (.inr ⟨m, c⟩) (QReg.of (reg m (rpmReg (X × Z)) d))
      ((laneView X Z c).prodCongr (Equiv.refl _))) (portCharge κ) c₀ :=
    (isChargeBound_portCharge_queryBind_iff κ (.inr ⟨m, c⟩) _ _ _ c₀).2
      ⟨hκ c, fun _ ↦ IFreeM.isChargeBound_pure _ _⟩
  exact (FreeM₂.isChargeBound_bind hq fun _ ↦ (isChargeBound_portCharge_primBind_iff κ _ _ 0).2
    fun _ ↦ IFreeM.isChargeBound_pure _ 0).mono (Nat.add_zero c₀).le

include hκ in
theorem layerCore_charge (π : Equiv.Perm (X × Z)) (d : Fin m → Bool) :
    IFreeM.IsChargeBound (layerCore S M' π d) (portCharge κ) (6 * c₀) := by
  have hg := gateStage_charge (S := S) (M' := M') κ π d
  have hv := vecCall_charge (S := S) (M' := M') κ hκ d
  have hiso : ∀ k, IFreeM.IsChargeBound (isoGate.{0} (spec := mixSpec X Z S M')
      (A := QReg.of (reg m (rpmReg (X × Z)) d)) (B := Work X Z d) (copyAll (X := X) (Z := Z) d)
      (copyAll_injective (X := X) (Z := Z) d)) (portCharge κ) k := fun k ↦
    (isChargeBound_portCharge_primBind_iff κ _ _ k).2 fun _ ↦ IFreeM.isChargeBound_pure _ k
  have hco : ∀ k, IFreeM.IsChargeBound (coGate.{0} (spec := mixSpec X Z S M')
      (A := Work X Z d) (B := QReg.of (reg m (rpmReg (X × Z)) d)) (copyAll (X := X) (Z := Z) d)
      (copyAll_injective (X := X) (Z := Z) d)) (portCharge κ) k := fun k ↦
    (isChargeBound_portCharge_primBind_iff κ _ _ k).2 fun _ ↦ IFreeM.isChargeBound_pure _ k
  have h6 : 6 * c₀ = 0 + (0 + (c₀ + (0 + (c₀ + (0 + (c₀ + (0 + (0 + (0 + (c₀ + (0 + (c₀ +
      (0 + (c₀ + 0)))))))))))))) + 0 := by ring
  rw [h6]
  unfold layerCore layerBody
  refine FreeM₂.isChargeBound_bind ?_ fun _ ↦ hco 0
  refine FreeM₂.isChargeBound_bind (hiso 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hg 0 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hv _) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hg 1 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hv _) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hg 2 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hv _) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hg 3 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (addStage_charge κ d 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hg 4 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hv _) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hg 5 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hv _) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hg 6 0) fun _ ↦ ?_
  exact FreeM₂.isChargeBound_bind (hv _) fun _ ↦ hg 7 0

include hκ in
theorem layerBlock_charge (π : Equiv.Perm (X × Z)) (d : Fin m → Bool) (E : QReg) {A : QReg}
    (ℓ : A ≃ reg m (rpmReg (X × Z)) d × E) :
    IFreeM.IsChargeBound (layerBlock S M' π d E ℓ) (portCharge κ) (6 * c₀) :=
  isChargeBound_frameBlock κ (layerCore_charge κ hκ π d) E ℓ

/-- The charge of a sublayer call `c` at port vector `c` is at most `κ (.inr ⟨m, c⟩)`. -/
theorem vecCall_charge_at (d : Fin m → Bool) (c : Fin m → SpongePort) :
    IFreeM.IsChargeBound (vecCall S M' d c) (portCharge κ) (κ (.inr ⟨m, c⟩)) := by
  unfold vecCall
  have hq : IFreeM.IsChargeBound (QuantumComp₂.query (L := LocalSig.instruments.{0})
      (spec := mixSpec X Z S M') (A := Work X Z d) (.inr ⟨m, c⟩) (QReg.of (reg m (rpmReg (X × Z)) d))
      ((laneView X Z c).prodCongr (Equiv.refl _))) (portCharge κ) (κ (.inr ⟨m, c⟩)) :=
    (isChargeBound_portCharge_queryBind_iff κ (.inr ⟨m, c⟩) _ _ _ _).2
      ⟨le_rfl, fun _ ↦ IFreeM.isChargeBound_pure _ _⟩
  exact (FreeM₂.isChargeBound_bind hq fun _ ↦ (isChargeBound_portCharge_primBind_iff κ _ _ 0).2
    fun _ ↦ IFreeM.isChargeBound_pure _ 0).mono (Nat.add_zero _).le

/-- **The charge of the block, sublayer by sublayer**: the sum of `κ` over the six scheduled port
vectors `sched d t`. -/
theorem layerCore_charge_sched (π : Equiv.Perm (X × Z)) (d : Fin m → Bool) :
    IFreeM.IsChargeBound (layerCore S M' π d) (portCharge κ)
      (∑ t : Fin 6, κ (.inr ⟨m, sched d t⟩)) := by
  have hg := gateStage_charge (S := S) (M' := M') κ π d
  have hv := vecCall_charge_at (S := S) (M' := M') κ d
  have hiso : ∀ k, IFreeM.IsChargeBound (isoGate.{0} (spec := mixSpec X Z S M')
      (A := QReg.of (reg m (rpmReg (X × Z)) d)) (B := Work X Z d) (copyAll (X := X) (Z := Z) d)
      (copyAll_injective (X := X) (Z := Z) d)) (portCharge κ) k := fun k ↦
    (isChargeBound_portCharge_primBind_iff κ _ _ k).2 fun _ ↦ IFreeM.isChargeBound_pure _ k
  have hco : ∀ k, IFreeM.IsChargeBound (coGate.{0} (spec := mixSpec X Z S M')
      (A := Work X Z d) (B := QReg.of (reg m (rpmReg (X × Z)) d)) (copyAll (X := X) (Z := Z) d)
      (copyAll_injective (X := X) (Z := Z) d)) (portCharge κ) k := fun k ↦
    (isChargeBound_portCharge_primBind_iff κ _ _ k).2 fun _ ↦ IFreeM.isChargeBound_pure _ k
  set c : Fin 6 → ℕ := fun t ↦ κ (.inr ⟨m, sched d t⟩) with hc
  have h6 : ∑ t : Fin 6, c t = 0 + (0 + (c 0 + (0 + (c 1 + (0 + (c 2 + (0 + (0 + (0 + (c 3 +
      (0 + (c 4 + (0 + (c 5 + 0)))))))))))))) + 0 := by
    rw [Fin.sum_univ_six]; ring
  rw [h6]
  unfold layerCore layerBody
  refine FreeM₂.isChargeBound_bind ?_ fun _ ↦ hco 0
  refine FreeM₂.isChargeBound_bind (hiso 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hg 0 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hv _) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hg 1 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hv _) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hg 2 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hv _) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hg 3 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (addStage_charge κ d 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hg 4 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hv _) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hg 5 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hv _) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hg 6 0) fun _ ↦ ?_
  exact FreeM₂.isChargeBound_bind (hv _) fun _ ↦ hg 7 0

theorem layerBlock_charge_sched (π : Equiv.Perm (X × Z)) (d : Fin m → Bool) (E : QReg) {A : QReg}
    (ℓ : A ≃ reg m (rpmReg (X × Z)) d × E) :
    IFreeM.IsChargeBound (layerBlock S M' π d E ℓ) (portCharge κ)
      (∑ t : Fin 6, κ (.inr ⟨m, sched d t⟩)) :=
  isChargeBound_frameBlock κ (layerCore_charge_sched κ π d) E ℓ

end Charge

/-! ## The `h` reads of a block -/

section HReads

/-- The number of lanes of a port vector that read the `h` port. -/
def hLanes {w : ℕ} (c : Fin w → SpongePort) : ℕ := (Finset.univ.filter fun j ↦ c j = .h).card

variable (X Z S M') in
/-- The charge counting `h` lanes: a sublayer call pays its number of `h` lanes. -/
def hCount : (mixSpec X Z S M').Port → ℕ
  | .inr ⟨_, c⟩ => hLanes c
  | .inl _ => 0

variable (X Z S M') in
/-- The charge counting sublayers with an `h` lane: a sublayer call pays one if it has one. -/
def hStep : (mixSpec X Z S M').Port → ℕ
  | .inr ⟨_, c⟩ => if 0 < hLanes c then 1 else 0
  | .inl _ => 0

theorem schedPort_count_h (b : Bool) :
    ∑ t : Fin 6, (if schedPort b t = SpongePort.h then 1 else 0) = 2 := by
  cases b <;> decide

theorem schedPort_one_ne_h (b : Bool) : schedPort b 1 ≠ SpongePort.h := by cases b <;> decide

theorem schedPort_four_ne_h (b : Bool) : schedPort b 4 ≠ SpongePort.h := by cases b <;> decide

/-- Each lane reads `h` in exactly two of the six sublayers. -/
theorem sum_hCount_sched (d : Fin m → Bool) :
    ∑ t : Fin 6, hCount X Z S M' (.inr ⟨m, sched d t⟩) = 2 * m := by
  simp only [hCount, hLanes, Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ j : Fin m, ∑ t : Fin 6, (if sched d t j = SpongePort.h then 1 else 0)
      = ∑ _j : Fin m, 2 := Finset.sum_congr rfl fun j _ ↦ schedPort_count_h (d j)
    _ = 2 * m := by simp [mul_comm]

/-- At most four of the six sublayers have an `h` lane: sublayers `1` and `4` call `k'` only. -/
theorem sum_hStep_sched_le (d : Fin m → Bool) :
    ∑ t : Fin 6, hStep X Z S M' (.inr ⟨m, sched d t⟩) ≤ 4 := by
  have hz : ∀ t : Fin 6, (t = 1 ∨ t = 4) → hStep X Z S M' (.inr ⟨m, sched d t⟩) = 0 := by
    intro t ht
    have h0 : hLanes (sched d t) = 0 := by
      simp only [hLanes, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      rcases ht with rfl | rfl
      · exact schedPort_one_ne_h (d j)
      · exact schedPort_four_ne_h (d j)
    simp [hStep, h0]
  have h1 : ∀ t : Fin 6, hStep X Z S M' (.inr ⟨m, sched d t⟩) ≤ 1 := fun t ↦ by
    simp only [hStep]; split_ifs <;> omega
  rw [Fin.sum_univ_six, hz 1 (by decide), hz 4 (by decide)]
  have := h1 0; have := h1 2; have := h1 3; have := h1 5
  omega

/-- The lanes of a block in a class `g` of ports: lane `j` is in `g` in as many sublayers as its
direction puts there. -/
theorem sum_mixSlotsOn_sched (g : SpongePort → Bool) (d : Fin m → Bool) :
    ∑ t : Fin 6, mixSlotsOn X Z S M' g (.inr ⟨m, sched d t⟩) =
      ∑ j : Fin m, ∑ t : Fin 6, (if g (schedPort (d j) t) = true then 1 else 0 : ℕ) := by
  show ∑ t : Fin 6, (Finset.univ.filter fun j : Fin m ↦ g (schedPort (d j) t) = true).card = _
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- If every direction puts at most `c` of the six sublayers in `g`, a block of width `m` has at most
`m * c` lanes in `g`. -/
theorem sum_mixSlotsOn_sched_le (g : SpongePort → Bool) {c : ℕ}
    (hc : ∀ b, ∑ t : Fin 6, (if g (schedPort b t) = true then 1 else 0 : ℕ) ≤ c) (d : Fin m → Bool) :
    ∑ t : Fin 6, mixSlotsOn X Z S M' g (.inr ⟨m, sched d t⟩) ≤ m * c := by
  rw [sum_mixSlotsOn_sched]
  calc ∑ j : Fin m, ∑ t : Fin 6, (if g (schedPort (d j) t) = true then 1 else 0 : ℕ)
      ≤ ∑ _j : Fin m, c := Finset.sum_le_sum fun j _ ↦ hc (d j)
    _ = m * c := by simp

/-- Each lane reads `k` in exactly two of the six sublayers. -/
theorem schedPort_count_k (b : Bool) :
    ∑ t : Fin 6, (if (schedPort b t == SpongePort.k) = true then 1 else 0 : ℕ) = 2 := by
  cases b <;> decide

/-- Each lane reads `h` or `k'` in exactly four of the six sublayers. -/
theorem schedPort_count_not_k (b : Bool) :
    ∑ t : Fin 6, (if (!(schedPort b t == SpongePort.k)) = true then 1 else 0 : ℕ) = 4 := by
  cases b <;> decide

end HReads


/-! ## Basis-map semantics of `layerCore` -/

def laneRound {T : Type}
    (rd : (i : SpongePort) → T → Addr X Z i → _root_.leanXMSS.QuantumGame.Parallel.Qrpm.Round.Resp X Z i)
    (p : SpongePort) (t : T) : Equiv.Perm (X × Z) :=
  (view X Z p).trans ((oracleEquiv (rd p t)).trans (view X Z p).symm)

def rdH {T : Type}
    (rd : (i : SpongePort) → T → Addr X Z i → _root_.leanXMSS.QuantumGame.Parallel.Qrpm.Round.Resp X Z i)
    (t : T) : Z → X := rd .h t

def rdK {T : Type}
    (rd : (i : SpongePort) → T → Addr X Z i → _root_.leanXMSS.QuantumGame.Parallel.Qrpm.Round.Resp X Z i)
    (t : T) : X → Z := rd .k t

def rdK' {T : Type}
    (rd : (i : SpongePort) → T → Addr X Z i → _root_.leanXMSS.QuantumGame.Parallel.Qrpm.Round.Resp X Z i)
    (t : T) : X → Z := rd .k' t

def phiOf {T : Type}
    (rd : (i : SpongePort) → T → Addr X Z i → _root_.leanXMSS.QuantumGame.Parallel.Qrpm.Round.Resp X Z i)
    (π : Equiv.Perm (X × Z)) (t : T) : Equiv.Perm (X × Z) :=
  spongePerm (rdH rd t, rdK rd t, rdK' rd t) π

def onScr {Y T : Type} (e : T → Fin m → Equiv.Perm (X × Z)) :
    ((Fin m → X × Z) × Y) × T → ((Fin m → X × Z) × Y) × T :=
  fun q ↦ ((fun j ↦ e q.2 j (q.1.1 j), q.1.2), q.2)

def portOfBool : Bool → PermutationPort
  | false => .forward
  | true => .inverse

section Lane

variable {T : Type}
  (rd : (i : SpongePort) → T → Addr X Z i → _root_.leanXMSS.QuantumGame.Parallel.Qrpm.Round.Resp X Z i)
  (π : Equiv.Perm (X × Z)) (t : T)

def chain₁ (b : Bool) (s : X × Z) : X × Z :=
  gate X Z π b 3 (laneRound rd (schedPort b 2) t (gate X Z π b 2 (laneRound rd (schedPort b 1) t
    (gate X Z π b 1 (laneRound rd (schedPort b 0) t (gate X Z π b 0 s))))))

def chain₂ (b : Bool) (s : X × Z) : X × Z :=
  gate X Z π b 7 (laneRound rd (schedPort b 5) t (gate X Z π b 6 (laneRound rd (schedPort b 4) t
    (gate X Z π b 5 (laneRound rd (schedPort b 3) t (gate X Z π b 4 s))))))

private theorem negRate_rateRound_negRate (h : Z → X) (s : X × Z) :
    negRate X Z (rateRound h (negRate X Z s)) = (rateRound h)⁻¹ s := by
  rw [rateRound_inv_apply]
  simp [negRate, sub_eq_add_neg, add_comm]

private theorem negCap_capacityRound_negCap (k : X → Z) (s : X × Z) :
    negCap X Z (capacityRound k (negCap X Z s)) = (capacityRound k)⁻¹ s := by
  rw [capacityRound_inv_apply]
  simp [negCap, sub_eq_add_neg, add_comm]

theorem chain₁_eq (b : Bool) (s : X × Z) :
    chain₁ rd π t b s = portPerm (phiOf rd π t) (portOfBool b) s := by
  cases b
  · rfl
  · change negCap X Z (capacityRound (rdK rd t) (negCap X Z (π⁻¹ (negCap X Z
      (capacityRound (rdK' rd t) (negCap X Z (negRate X Z (rateRound (rdH rd t) (negRate X Z s))))))))) = _
    rw [negRate_rateRound_negRate, negCap_capacityRound_negCap, negCap_capacityRound_negCap]
    rfl

theorem chain₂_eq (b : Bool) (s : X × Z) :
    chain₂ rd π t b s = portPerm (phiOf rd π t) (flipPort (portOfBool b)) s := by
  cases b
  · change negCap X Z (capacityRound (rdK rd t) (negCap X Z (π⁻¹ (negCap X Z
      (capacityRound (rdK' rd t) (negCap X Z (negRate X Z (rateRound (rdH rd t) (negRate X Z s))))))))) = _
    rw [negRate_rateRound_negRate, negCap_capacityRound_negCap, negCap_capacityRound_negCap]
    rfl
  · rfl

theorem lane_restore (b : Bool) (s : X × Z) : chain₂ rd π t b (chain₁ rd π t b s) = s := by
  rw [chain₁_eq, chain₂_eq]
  exact portPerm_flipPort_apply _ _ s

theorem addE_chain₁ (b : Bool) (r : rpmReg (X × Z) b) :
    addE b (chain₁ rd π t b (inOf b r).1) r = rpmAct (phiOf rd π t) b r := by
  rw [chain₁_eq]
  cases b <;> rfl

theorem inOf_rpmAct (φ : Equiv.Perm (X × Z)) (b : Bool) (r : rpmReg (X × Z) b) :
    (inOf b (rpmAct φ b r)).1 = (inOf b r).1 := by
  cases b <;> rfl

end Lane

section Run

private theorem runsAs_relabel {sp : QuantumOracleSpec.{0, 0}} (Q : QuantumRuntime sp) {A B : QReg}
    (e : A ≃ B) : RunsAs Q (QComp.act (SubInstrument.relabel e)) (Prod.map e id) := by
  rw [RunsAs, QuantumRuntime.run₂_act, SubInstrument.frame_relabel, SubInstrument.bind_pure,
    SubInstrument.branch_relabel]
  rfl

private theorem runsAs_bind' {sp : QuantumOracleSpec.{0, 0}} {Q : QuantumRuntime sp}
    {A B C : QReg} {x : QComp sp A B Unit} {y : QComp sp B C Unit}
    {f : A × Q.D → B × Q.D} {g : B × Q.D → C × Q.D}
    (hx : RunsAs Q x f) (hy : RunsAs Q y g) :
    RunsAs Q (x.bind fun _ ↦ y) (g ∘ f) :=
  hx.bind hy

private theorem branch_run₂_query_unit {sp : QuantumOracleSpec.{0, 0}} (Q : QuantumRuntime sp)
    (i : sp.Port) (E : QReg) {A : QReg} (ℓ : A ≃ sp.In i × E) (r : sp.Result i) :
    (Q.run₂ .instruments (QuantumComp₂.query (L := LocalSig.instruments.{0}) (spec := sp) i E ℓ)).branch r =
      (Q.queryStep i E ℓ).branch r := by
  rw [QuantumRuntime.run₂_query, SubInstrument.bind_pure]

variable (Q : QuantumRuntime (mixSpec X Z S M'))
  (rd : (i : SpongePort) → Q.D → Addr X Z i → _root_.leanXMSS.QuantumGame.Parallel.Qrpm.Round.Resp X Z i)
  (hQ : ∀ c, (Q.step (.inr ⟨m, c⟩)).branch () =
    MatrixMap.conj (basisMatrix (tableOracleEquiv (layerRead rd c))))

private theorem runsAs_layerQuery (c : Fin m → SpongePort)
    (g : (mixSpec X Z S M').In (.inr ⟨m, c⟩) × Q.D → (mixSpec X Z S M').In (.inr ⟨m, c⟩) × Q.D)
    (hg : (Q.step (.inr ⟨m, c⟩)).branch () = MatrixMap.conj (basisMatrix g)) (E : QReg) {A : QReg}
    (ℓ : A ≃ (mixSpec X Z S M').In (.inr ⟨m, c⟩) × E) :
    RunsAs Q (QuantumComp₂.query (L := LocalSig.instruments.{0}) (spec := mixSpec X Z S M')
      (.inr ⟨m, c⟩) E ℓ)
      (QuantumRuntime.queryEquivOut ((mixSpec X Z S M').In (.inr ⟨m, c⟩)) Q.D E ∘ Prod.map g id ∘
        QuantumRuntime.queryEquivIn ℓ Q.D) := by
  unfold RunsAs
  exact (branch_run₂_query_unit Q (.inr ⟨m, c⟩) E ℓ ()).trans (branch_queryStep_of_basis Q g hg E ℓ)

include hQ in
/-- **The 6-sublayer block implements the parallel permutation layer**, controlled by `Q.D`. -/
theorem runsAs_layerCore (π : Equiv.Perm (X × Z)) (d : Fin m → Bool) :
    RunsAs Q (layerCore S M' π d) fun q ↦ (act m (rpmAct (phiOf rd π q.2)) d q.1, q.2) := by
  have hg (g : Fin 8) : RunsAs Q (gateStage S M' π d g) (onScr fun _ j ↦ gate X Z π (d j) g) :=
    (runsAs_relabel Q _).congr fun _ ↦ rfl
  have ha : RunsAs Q (addStage S M' d)
      fun q ↦ ((q.1.1, fun j ↦ addE (d j) (q.1.1 j) (q.1.2 j)), q.2) :=
    (runsAs_relabel Q _).congr fun _ ↦ rfl
  have hv (c : Fin m → SpongePort) :
      RunsAs Q (vecCall S M' d c) (onScr fun t j ↦ laneRound rd (c j) t) :=
    (runsAs_bind' (runsAs_layerQuery Q c _ (hQ c) _ _) (runsAs_relabel Q _)).congr fun _ ↦ rfl
  have hb := runsAs_bind' (runsAs_isoGate (R := Q) (A := QReg.of (reg m (rpmReg (X × Z)) d))
    (B := Work X Z d) (copyAll (X := X) (Z := Z) d) (copyAll_injective d))
    (runsAs_bind' (hg 0) (runsAs_bind' (hv (sched d 0)) (runsAs_bind' (hg 1)
    (runsAs_bind' (hv (sched d 1)) (runsAs_bind' (hg 2) (runsAs_bind' (hv (sched d 2))
    (runsAs_bind' (hg 3) (runsAs_bind' ha (runsAs_bind' (hg 4)
    (runsAs_bind' (hv (sched d 3)) (runsAs_bind' (hg 5) (runsAs_bind' (hv (sched d 4))
    (runsAs_bind' (hg 6) (runsAs_bind' (hv (sched d 5)) (hg 7)))))))))))))))
  refine hb.bind_coGate _ _ _ fun q ↦ ?_
  obtain ⟨x, t⟩ := q
  refine Prod.ext (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)) rfl
  · change chain₂ rd π t (d j) (chain₁ rd π t (d j) (inOf (d j) (x j)).1) =
      (inOf (d j) (rpmAct (phiOf rd π t) (d j) (x j))).1
    rw [lane_restore, inOf_rpmAct]
  · exact addE_chain₁ rd π t (d j) (x j)

end Run

end leanXMSS.QuantumGame.Xmss.Schedule

namespace leanXMSS.QuantumGame.Xmss.Schedule

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime QuantumBridge
open leanXMSS.QuantumGame leanXMSS.QuantumGame.Parallel
open leanXMSS.QuantumGame.Parallel.Qrpm.Round

/-! ## Compiling an `Rpm` adversary onto `mixSpec` at Keccak sizes -/

section Compile

variable {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']
  {n : ℕ}

/-- Substitute `layerBlock π d` for each `.direct ⟨m, d⟩` call and `signBlock u r` for each `.sign u r`
call in a program over `spec Rpm n`. -/
noncomputable def compileMixAux (π : Equiv.Perm (X × Z))
    (signBlock : Fin n → Req → QComp (mixSpec X Z S M') U U QuantumGame.Resp)
    {Y : QReg → Type} :
    {C : QReg} → IFreeM (Cmds (spec Rpm n)) Y C → IFreeM (Cmds (mixSpec X Z S M')) Y C
  | _, .pure l => IFreeM.pure l
  | _, .liftBind (.prim o) next =>
      IFreeM.liftBind (.prim o) fun b ↦ compileMixAux π signBlock (next b)
  | _, .liftBind (.query (.direct ⟨m, d⟩) E ℓ) next =>
      QuantumComp.bind (layerBlock S M' π d E ℓ) fun _ l ↦ by
        obtain ⟨hEq, _⟩ := l
        subst hEq
        exact compileMixAux π signBlock (next ⟨()⟩)
  | _, .liftBind (.query (.sign u r) E ℓ) next =>
      QuantumComp.bind (frameBlock (signBlock u r) E ℓ) fun _ l ↦ by
        obtain ⟨hEq, ans⟩ := l
        subst hEq
        exact compileMixAux π signBlock (next ⟨ans⟩)

/-- Compile a `QComp (spec Rpm n) U U α` into `QComp (mixSpec X Z S M') U U α`. -/
noncomputable def compileMix (π : Equiv.Perm (X × Z))
    (signBlock : Fin n → Req → QComp (mixSpec X Z S M') U U QuantumGame.Resp)
    {α : Type} (x : QComp (spec Rpm n) U U α) : QComp (mixSpec X Z S M') U U α :=
  compileMixAux (S := S) (M' := M') π signBlock x

/-- The charge of a compiled program, with the budget of a block bounded by the charges of its six
sublayers summed (`layerBlock_charge_sched`). -/
theorem isChargeBound_compileMixAux_sched (π : Equiv.Perm (X × Z))
    (signBlock : Fin n → Req → QComp (mixSpec X Z S M') U U QuantumGame.Resp)
    (κ : (mixSpec X Z S M').Port → ℕ) (cost : ℕ → ℕ) {c_d c_s : ℕ}
    (hd : ∀ m (d : Fin m → Bool), ∑ t : Fin 6, κ (.inr ⟨m, sched d t⟩) ≤ cost m * c_d)
    (hs : ∀ u r, IFreeM.IsChargeBound (signBlock u r) (portCharge κ) c_s)
    {Y : QReg → Type} :
    ∀ {C : QReg} (x : IFreeM (Cmds (spec Rpm n)) Y C) (q s : ℕ),
      IFreeM.IsChargeBound x (charge (workPort fun i : Batch ↦ cost i.1)) q →
      IFreeM.IsChargeBound x (charge signPort) s →
      IFreeM.IsChargeBound (compileMixAux (S := S) (M' := M') π signBlock x) (portCharge κ)
        (q * c_d + s * c_s)
  | _, .pure _, _, _, _, _ => IFreeM.isChargeBound_pure _ _
  | _, .liftBind (.prim ⟨Ω, nextO, ins⟩) next, q, s, hq, hs_b => by
      have hq' := (IFreeM.isChargeBound_liftBind_iff (P := Cmds (spec Rpm n))
        (c := charge (workPort fun i : Batch ↦ cost i.1)) (.prim ⟨Ω, nextO, ins⟩) next q).1 hq
      have hs' := (IFreeM.isChargeBound_liftBind_iff (P := Cmds (spec Rpm n))
        (c := charge signPort) (.prim ⟨Ω, nextO, ins⟩) next s).1 hs_b
      refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun b ↦ ?_⟩
      simpa [portCharge, Cmds, QuantumComp.toIPFunctor, QuantumComp.Cmd.next] using
        isChargeBound_compileMixAux_sched π signBlock κ cost hd hs (next b) q s (hq'.2 b) (hs'.2 b)
  | _, .liftBind (.query (.direct ⟨m, d⟩) E ℓ) next, q, s, hq, hs_b => by
      have hq' := (IFreeM.isChargeBound_liftBind_iff (P := Cmds (spec Rpm n))
        (c := charge (workPort fun i : Batch ↦ cost i.1)) (.query (.direct ⟨m, d⟩) E ℓ) next q).1 hq
      have hs' := (IFreeM.isChargeBound_liftBind_iff (P := Cmds (spec Rpm n))
        (c := charge signPort) (.query (.direct ⟨m, d⟩) E ℓ) next s).1 hs_b
      simp only [charge, workPort, signPort] at hq' hs'
      have hq1 : cost m ≤ q := hq'.1
      have hblk := layerBlock_charge_sched (S := S) (M' := M') κ π d E ℓ
      have hcont := isChargeBound_compileMixAux_sched π signBlock κ cost hd hs (next ⟨()⟩) (q - cost m) s
        (hq'.2 ⟨()⟩) (by simpa using hs'.2 ⟨()⟩)
      have hle : ∑ t : Fin 6, κ (.inr ⟨m, sched d t⟩) + ((q - cost m) * c_d + s * c_s) ≤
          q * c_d + s * c_s := by
        have hqeq : q = (q - cost m) + cost m := (Nat.sub_add_cancel hq1).symm
        have := hd m d
        conv_rhs => rw [hqeq]
        rw [Nat.add_mul]
        omega
      exact (IFreeM.isChargeBound_bind hblk fun _ l ↦ by
        rcases l with ⟨hEq, _⟩; subst hEq; exact hcont).mono hle
  | _, .liftBind (.query (.sign u r) E ℓ) next, q, s, hq, hs_b => by
      have hq' := (IFreeM.isChargeBound_liftBind_iff (P := Cmds (spec Rpm n))
        (c := charge (workPort fun i : Batch ↦ cost i.1)) (.query (.sign u r) E ℓ) next q).1 hq
      have hs' := (IFreeM.isChargeBound_liftBind_iff (P := Cmds (spec Rpm n))
        (c := charge signPort) (.query (.sign u r) E ℓ) next s).1 hs_b
      simp only [charge, workPort, signPort] at hq' hs'
      have hs1 : 1 ≤ s := hs'.1
      have hblk := isChargeBound_frameBlock κ (hs u r) E ℓ
      have hcont (ans : QuantumGame.Resp) :=
        isChargeBound_compileMixAux_sched π signBlock κ cost hd hs (next ⟨ans⟩) q (s - 1)
          (by simpa using hq'.2 ⟨ans⟩) (hs'.2 ⟨ans⟩)
      have hle : c_s + (q * c_d + (s - 1) * c_s) ≤ q * c_d + s * c_s := by
        have hseq : s = (s - 1) + 1 := (Nat.sub_add_cancel hs1).symm
        conv_rhs => rw [hseq]
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact (IFreeM.isChargeBound_bind hblk fun _ l ↦ by
        rcases l with ⟨hEq, ans⟩; subst hEq; exact hcont ans).mono hle

theorem isChargeBound_compileMixAux (π : Equiv.Perm (X × Z))
    (signBlock : Fin n → Req → QComp (mixSpec X Z S M') U U QuantumGame.Resp)
    (κ : (mixSpec X Z S M').Port → ℕ) (cost : ℕ → ℕ) {c_d c_s : ℕ}
    (hd : ∀ m c, κ (.inr ⟨m, c⟩) ≤ cost m * c_d)
    (hs : ∀ u r, IFreeM.IsChargeBound (signBlock u r) (portCharge κ) c_s)
    {Y : QReg → Type} {C : QReg} (x : IFreeM (Cmds (spec Rpm n)) Y C) (q s : ℕ)
    (hq : IFreeM.IsChargeBound x (charge (workPort fun i : Batch ↦ cost i.1)) q)
    (hs_b : IFreeM.IsChargeBound x (charge signPort) s) :
    IFreeM.IsChargeBound (compileMixAux (S := S) (M' := M') π signBlock x) (portCharge κ)
      (q * (6 * c_d) + s * c_s) :=
  isChargeBound_compileMixAux_sched π signBlock κ cost (c_d := 6 * c_d)
    (fun m d ↦ (Finset.sum_le_sum fun t _ ↦ hd m (sched d t)).trans (by simp [mul_left_comm]))
    hs x q s hq hs_b

/-- If `signBlock` uses only classical ports (`mixCls = true`), `compileMix` makes at most `6 * q`
sublayer calls (`mixClock`). -/
theorem isChargeBound_compileMix_clock (π : Equiv.Perm (X × Z))
    (signBlock : Fin n → Req → QComp (mixSpec X Z S M') U U QuantumGame.Resp)
    (hs : ∀ u r, IFreeM.IsChargeBound (signBlock u r) (portCharge (mixClock X Z S M')) 0)
    {α : Type} {x : QComp (spec Rpm n) U U α} {q s : ℕ}
    (hq : IFreeM.IsChargeBound x (charge directPort) q)
    (hs_b : IFreeM.IsChargeBound x (charge signPort) s) :
    IFreeM.IsChargeBound (compileMix (S := S) (M' := M') π signBlock x)
      (portCharge (mixClock X Z S M')) (6 * q) := by
  have h := isChargeBound_compileMixAux (S := S) (M' := M') π signBlock (mixClock X Z S M')
    (fun _ ↦ 1) (c_d := 1) (c_s := 0) (fun _ c ↦ by simp [mixClock, mixCls]) hs x q s hq hs_b
  simpa [compileMix, mul_comm] using h

/-- Each slot of the original program contributes one lane to each of six sublayers. -/
theorem isChargeBound_compileMix_slots (π : Equiv.Perm (X × Z))
    (signBlock : Fin n → Req → QComp (mixSpec X Z S M') U U QuantumGame.Resp)
    (hs : ∀ u r, IFreeM.IsChargeBound (signBlock u r) (portCharge (mixSlots X Z S M')) 0)
    {α : Type} {x : QComp (spec Rpm n) U U α} {w s : ℕ}
    (hw : IFreeM.IsChargeBound x (charge slotPort) w)
    (hs_b : IFreeM.IsChargeBound x (charge signPort) s) :
    IFreeM.IsChargeBound (compileMix (S := S) (M' := M') π signBlock x)
      (portCharge (mixSlots X Z S M')) (6 * w) := by
  have h := isChargeBound_compileMixAux π signBlock (mixSlots X Z S M') id
    (c_d := 1) (c_s := 0) (fun m c ↦ by simp [mixSlots]) hs x w s hw hs_b
  simpa [compileMix, mul_comm] using h

/-- Each slot of the original program contributes a lane in the class `g` to at most `c` of its six
sublayers. -/
theorem isChargeBound_compileMix_slotsOn (g : SpongePort → Bool) {c : ℕ}
    (hc : ∀ b, ∑ t : Fin 6, (if g (schedPort b t) = true then 1 else 0 : ℕ) ≤ c)
    (π : Equiv.Perm (X × Z))
    (signBlock : Fin n → Req → QComp (mixSpec X Z S M') U U QuantumGame.Resp)
    (hs : ∀ u r, IFreeM.IsChargeBound (signBlock u r) (portCharge (mixSlotsOn X Z S M' g)) 0)
    {α : Type} {x : QComp (spec Rpm n) U U α} {w s : ℕ}
    (hw : IFreeM.IsChargeBound x (charge slotPort) w)
    (hs_b : IFreeM.IsChargeBound x (charge signPort) s) :
    IFreeM.IsChargeBound (compileMix (S := S) (M' := M') π signBlock x)
      (portCharge (mixSlotsOn X Z S M' g)) (w * c) := by
  have h := isChargeBound_compileMixAux_sched π signBlock (mixSlotsOn X Z S M' g) id
    (c_d := c) (c_s := 0) (fun m d ↦ sum_mixSlotsOn_sched_le g hc d) hs x w s hw hs_b
  simpa [compileMix] using h

end Compile

end leanXMSS.QuantumGame.Xmss.Schedule
