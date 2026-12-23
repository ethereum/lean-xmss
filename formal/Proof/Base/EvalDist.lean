module

public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.QueryTracking.WriterCost
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.EvalDist.Sum
public import VCVio.EvalDist.Monad.UniformTable
public import VCVio.OracleComp.QueryTracking.ExpectedQueryCount
public import VCVio.OracleComp.ProbComp
public import VCVio.OracleComp.QueryTracking.QueryBound
public import VCVio.OracleComp.QueryTracking.RandomOracle.DeferredSampling
public import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.OracleComp.Constructions.SampleableType
public import Proof.Transfer.LoopWalk
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.ENNReal.Operations
public import VCVio.ProgramLogic.Relational.Basic
public import Mathlib.Data.BitVec
public import VCVio.OracleComp.QueryTracking.Unpredictability
public import VCVio.OracleComp.QueryTracking.SubSpec

section

@[expose] public section

/-! Elaboration aids for equality in distribution (`=ᵈ`). -/

universe v

/-- Elaborate both sides of `=ᵈ` against a common type, as `=` does, so a side whose monad is
only known from the other (a `do` block or `pure` in a `calc` step) elaborates. -/
macro_rules | `($a =ᵈ $b) => `(binrel% EvalDistEq $a $b)

/-- Syntactically equal computations are equal in distribution. -/
theorem EvalDistEq.of_eq {m : Type → Type v} [Monad m] [EvalDistSemantics m] {α : Type}
    {mx my : m α} (h : mx = my) : mx =ᵈ my :=
  h ▸ EvalDistEq.rfl

/-- Every uniform sampler of a type is equal in distribution to every other. -/
theorem SampleableType.uniformSample_evalDistEq_of_inst {A : Type} (i₁ i₂ : SampleableType A) :
    (@uniformSample A i₁) =ᵈ (@uniformSample A i₂) :=
  EvalDistEq.of_forall_prEvent_eq fun p => SampleableType.prEvent_uniformSample_inst_irrel i₁ i₂ p

/-- Overwriting one cell of a uniform table with an independent uniform value leaves the table
uniform, before any continuation. -/
theorem evalDistEq_uniformSample_bind_update {D R α : Type} [Finite D] [DecidableEq D] [Finite R]
    [Nonempty R] [SampleableType R] [SampleableType (D → R)] (t : D) (f : (D → R) → ProbComp α) :
    ($ᵗ R >>= fun u => $ᵗ (D → R) >>= fun g => f (Function.update g t u)) =ᵈ
      ($ᵗ (D → R) >>= f) := by
  refine evalDistEq_iff_evalDist_eq.mpr ?_
  let : MeasurableSpace R := ⊤
  let : MeasurableSpace α := ⊤
  exact evalDist_bind_bind_update ($ᵗ R) ($ᵗ (D → R)) SampleableType.evalDist_uniformSample
    SampleableType.evalDist_uniformSample t f

/-- Restricting a uniform table along an injection gives a uniform table. -/
theorem evalDistEq_uniformSample_map_comp_injective {A B R : Type} [Finite A] [Finite B]
    [Finite R] [Nonempty R] [SampleableType (A → R)] [SampleableType (B → R)]
    {e : A → B} (he : Function.Injective e) :
    ((fun g : B → R => g ∘ e) <$> ($ᵗ (B → R))) =ᵈ ($ᵗ (A → R)) :=
  let : MeasurableSpace R := ⊤
  EvalDistEq.of_evalDist_eq (evalDist_map_table_comp_injective ($ᵗ (A → R)) ($ᵗ (B → R))
    SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample he)

end
