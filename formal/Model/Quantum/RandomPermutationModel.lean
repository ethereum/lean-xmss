module

public import Model.SignatureScheme
public import VCVio.Quantum.Oracle.ClassicalCalls
public import VCVio.Quantum.Oracle.Model
public import Mathlib.Data.Fintype.BigOperators

/-!
# The random permutation model with quantum queries

The scheme and the adversary share one uniform permutation `π` of the 1,600-bit Keccak state.
A forward query maps `(x, y)` to `(x, y XOR π x)`; an inverse query uses `π⁻¹` instead.
A round acts on all `width` slots at once, even when their inputs coincide or are entangled
with one another or with the adversary's private workspace. Honest scheme algorithms query the
same permutation classically and draw any needed coins uniformly.

## External dependencies

Beyond `Model/SignatureScheme.lean`, this module depends on:
- **VCVio**: `QReg`, `QComp`, `QuantumComp₂`, `QuantumOracleSpec`, `QuantumRuntime`,
  `SubInstrument`, `SubState.basis`, `QuantumRuntime.evalDist₂`, `QComp.act`, `QComp.coinImpl`,
  `OracleComp`, `ProbComp`, and `simulateQ`.
- **Mathlib**: `MeasurableSpace`, `Equiv.Perm`, `Fintype.card`, `ENNReal`, and finite-type/equiv
  combinators.
-/

@[expose] public section

open _root_.Quantum OracleComp
open scoped ENNReal

namespace leanXMSS.Model.Quantum

/-! ## One coherent oracle for both directions -/

/-- A slot holds the direction bit, the input and the register to XOR the answer into. -/
abbrev Slot := Bool × KeccakState × KeccakState

/-- Apply `σ` for `false` and `σ⁻¹` for `true` without measuring either the direction or the input.
XOR the answer into the response register lane by lane. The same permutation serves every slot,
with no intervening computation. -/
def permutationOracle (width : ℕ) (σ : Equiv.Perm KeccakState) : Equiv.Perm (Fin width → Slot) :=
  let query : Slot → Slot := fun (inverse, x, y) ↦
    let answer := if inverse then σ.symm x else σ x
    (inverse, x, y.zipWith (· ^^^ ·) answer)
  have twice : Function.Involutive query := by
    rintro ⟨inverse, x, y⟩
    refine Prod.ext rfl (Prod.ext rfl ?_)
    apply Vector.ext
    intro i hi
    simp [query, UInt64.xor_assoc]
  Equiv.piCongrRight fun _ ↦ twice.toPerm query

/-! ## Quantum and classical permutation oracles -/

/-- A register carrying no quantum information. -/
abbrev UnitRegister := QReg.of Unit

/-- A quantum computation with a classical result and no external quantum input or output. -/
abbrev QuantumOracleComp (spec : QuantumOracleSpec.{0, 0}) (α : Type) :=
  QComp spec UnitRegister UnitRegister α

/-- One call updates all `width` slots in place, returning no classical information. -/
abbrev QuantumPermutationOracles (width : ℕ) : QuantumOracleSpec.{0, 0} where
  Port := Unit
  In _ := QReg.of (Fin width → Slot)
  Out _ := QReg.of (Fin width → Slot)
  Result _ := Unit

/-- An oracle with a classical query and a classical answer. -/
abbrev classicalOracle (Query Answer : Type) : QuantumOracleSpec.{0, 0} where
  Port := Query
  In _ := UnitRegister
  Out _ := UnitRegister
  Result _ := Answer

/-- The caller selects one of the two interfaces for each call. -/
@[reducible] scoped instance : Add QuantumOracleSpec.{0, 0} where
  add left right :=
    { Port := left.Port ⊕ right.Port
      In := Sum.elim left.In right.In
      Out := Sum.elim left.Out right.Out
      Result := Sum.elim left.Result right.Result }

/-- Classical access to `π` and `π⁻¹`, used by the honest scheme algorithms. -/
abbrev ClassicalPermutationOracle : QuantumOracleSpec.{0, 0} :=
  classicalOracle (PermutationQuery KeccakState) KeccakState

/-- The random permutation oracles of a game: `width` parallel coherent slots for the adversary
together with classical permutation queries for the honest algorithms. -/
abbrev QuantumRandomPermutationOracles (width : ℕ) : QuantumOracleSpec.{0, 0} :=
  QuantumPermutationOracles width + ClassicalPermutationOracle

/-- Query the classical permutation port without disturbing the held quantum register `B`. -/
noncomputable def callClassical {width : ℕ} {B : QReg} (q : PermutationQuery KeccakState) :
    QComp (QuantumRandomPermutationOracles width) B B KeccakState :=
  (QuantumComp₂.query (L := LocalSig.instruments) (spec := QuantumRandomPermutationOracles width)
      (Sum.inr q) B (Equiv.punitProd B).symm).bind fun answer ↦
    (QComp.act (SubInstrument.relabel (Equiv.punitProd B))).bind fun _ ↦
      QuantumComp₂.pure answer

/-- Run a classical probabilistic sampler inside a quantum program, leaving `B` untouched. -/
noncomputable def runProb {spec : QuantumOracleSpec.{0, 0}} {B : QReg} {α : Type}
    (sampler : ProbComp α) : QComp spec B B α :=
  simulateQ (QComp.coinImpl spec B) sampler

/-- Run a classical algorithm over `RandomPermutationOracles` inside a quantum program: coins are
drawn uniformly and permutation calls query the classical permutation port, leaving `B` untouched. -/
noncomputable def runClassical {width : ℕ} {B : QReg} {α : Type}
    (algorithm : OracleComp RandomPermutationOracles α) :
    QComp (QuantumRandomPermutationOracles width) B B α :=
  simulateQ
    (QComp.coinImpl (QuantumRandomPermutationOracles width) B +
      (fun q ↦ callClassical (width := width) (B := B) q))
    algorithm

/-- Answer both the `width`-slot coherent permutation oracle and the classical permutation oracle
using the same permutation `σ`, without disturbing the adversary's private workspace. -/
noncomputable def permutationRuntime (width : ℕ) (σ : Equiv.Perm KeccakState) :
    QuantumRuntime (QuantumRandomPermutationOracles width) where
  D := UnitRegister
  init := SubState.basis ()
  step
    | .inl _ => (SubInstrument.relabel (permutationOracle width σ)).frame Unit
    | .inr (.forward x) => (SubInstrument.pure (σ x) : SubInstrument Unit Unit KeccakState).frame Unit
    | .inr (.inverse y) => (SubInstrument.pure (σ.symm y) : SubInstrument Unit Unit KeccakState).frame Unit

/-- Evaluate a quantum game over a uniform random permutation `σ` of `KeccakState`, returning
the probability of the event `E`. -/
noncomputable def runWithRandomPermutation {α : Type} (width : ℕ)
    (game : QuantumOracleComp (QuantumRandomPermutationOracles width) α) (E : Set α) : ℝ≥0∞ :=
  letI : MeasurableSpace α := ⊤
  (Fintype.card (Equiv.Perm KeccakState) : ℝ≥0∞)⁻¹ *
    ∑ σ : Equiv.Perm KeccakState,
      (permutationRuntime width σ).evalDist₂ .instruments game (SubState.basis ()) E

end leanXMSS.Model.Quantum
