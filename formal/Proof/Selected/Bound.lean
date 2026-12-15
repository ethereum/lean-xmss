module

public import Proof.Selected.Program

section

@[expose] public section

/-!
# The first lane at `q + 2`

The selected coupled program is the eager experiment of the selected program
(`evalDist_selectedCoupledProjection_eq_eagerExperiment`), so the structural bound of the first-lane
oracle simulation bounds its hits (`selectedCoupledEnforcedHit_probability_le`). With the coupling
and the hit argument of `Proof/Selected/Program.lean`, the first lane costs the adversary's own hash
calls plus two (`selectedFirstLane_probability_le`): one for the forgery's digest, one for the
selected probe.
-/

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace leanXMSS.Security.Selected

open CappedChain

/-! ## The eager experiment -/

/-- The selected program in the first-lane world: key generation, then the selected execution. -/
noncomputable def selectedProgram (adversary : Adversary) :
    OracleComp GlobalFirstLaneWorld GlobalExactTracedResult := do
  let keyResult ← FirstLaneOracleSimulation.liftProbComp globalHighDirectKeygen
  let execution ← (selectedDetailedExecution adversary keyResult.1 keyResult.2).run
    (GlobalHighDirectTracedState.initial (globalFilteredCausalKeygenState keyResult.1))
  pure (keyResult, execution)

/-- The selected coupled program after the public parameter and the table. -/
noncomputable def selectedCoupledContinuation (adversary : Adversary)
    (parameter : PublicParameter) (base : GlobalChainValueIndex → Digest) :
    ProbComp GlobalFirstLaneExactPublicEagerResult := do
  let keyResult ← globalHighDirectKeygenAfterParameter parameter
  let execution ← (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl base)
    ((selectedDetailedExecution adversary keyResult.1 keyResult.2).run
      (GlobalHighDirectTracedState.initial (globalFilteredCausalKeygenState keyResult.1)))).run
  pure (base, ((keyResult, execution.1), execution.2))

theorem selectedCoupledProgram_projection_eq_parameterFirst (adversary : Adversary) :
    globalFirstLaneExactCoupledProjection <$> selectedCoupledProgram adversary = (do
      let parameter ← Concrete.samplePublicParameter
      let base ← independentGlobalChainValueTable
      selectedCoupledContinuation adversary parameter base) := by
  unfold selectedCoupledProgram
  rw [coupledGlobalChainKeygenWithBaseHighFull_eq_direct]
  simp [globalFirstLaneExactCoupledProjection, selectedCoupledContinuation, bind_assoc]

theorem selectedCoupledContinuation_eq_eagerAfterBase (adversary : Adversary)
    (base : GlobalChainValueIndex → Digest) :
    (do
      let parameter ← Concrete.samplePublicParameter
      selectedCoupledContinuation adversary parameter base) = (do
      let result ← (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl base)
        (selectedProgram adversary)).run
      pure (base, result)) := by
  unfold selectedCoupledContinuation selectedProgram globalHighDirectKeygen
  simpa only [bind_assoc] using
    (firstLane_eagerTrace_liftProbComp_then_bind base
      (do
        let parameter ← Concrete.samplePublicParameter
        globalHighDirectKeygenAfterParameter parameter)
      (fun keyResult =>
        (selectedDetailedExecution adversary keyResult.1 keyResult.2).run
          (GlobalHighDirectTracedState.initial (globalFilteredCausalKeygenState keyResult.1))))

theorem evalDist_selectedCoupledProjection_eq_eagerExperiment (adversary : Adversary) :
    (globalFirstLaneExactCoupledProjection <$> selectedCoupledProgram adversary) =ᵈ
      (FirstLaneOracleSimulation.eagerExperiment (selectedProgram adversary)) := by
  rw [selectedCoupledProgram_projection_eq_parameterFirst]
  calc
    (do
        let parameter ← Concrete.samplePublicParameter
        let base ← independentGlobalChainValueTable
        selectedCoupledContinuation adversary parameter base) =ᵈ
      (do
        let base ← independentGlobalChainValueTable
        let parameter ← Concrete.samplePublicParameter
        selectedCoupledContinuation adversary parameter base) :=
          OracleComp.EvalDistEq.bind_bind_swap
            Concrete.samplePublicParameter independentGlobalChainValueTable _
    _ =ᵈ (do
        let base ← independentGlobalChainValueTable
        let result ← (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl base)
          (selectedProgram adversary)).run
        pure (base, result) : ProbComp _) :=
      EvalDistEq.bind_right _ fun base => .of_eq
        (selectedCoupledContinuation_eq_eagerAfterBase adversary base)
    _ = (FirstLaneOracleSimulation.eagerExperiment (selectedProgram adversary)) := by
      unfold FirstLaneOracleSimulation.eagerExperiment independentGlobalChainValueTable
        RevealProbeOracleSimulation.eagerTableSample
      rfl

/-- **The structural bound for the selected program**: it hits within `fuel` hazards with
probability at most `fuel / 2^digestBits`. -/
theorem selectedCoupledEnforcedHit_probability_le (fuel : Nat) (adversary : Adversary) :
    Pr{let x ← selectedCoupledProgram adversary}[SelectedCoupledEnforcedHit fuel x] ≤
      (fuel : ENNReal) / ((2 ^ digestBits : Nat) : ENNReal) := by
  calc
    _ = Pr{let x ← (globalFirstLaneExactCoupledProjection <$>
          selectedCoupledProgram adversary)}[FirstLaneOracleSimulation.CombinedHit x.1
            (FirstLaneOracleSimulation.enforceHazardTrace fuel x.2.2)] := by
      rw [prEvent_map]
      rfl
    _ = Pr{let x ← (FirstLaneOracleSimulation.eagerExperiment
          (selectedProgram adversary))}[FirstLaneOracleSimulation.CombinedHit x.1
            (FirstLaneOracleSimulation.enforceHazardTrace fuel x.2.2)] :=
      probEvent_eq_of_evalDist_eq _ (evalDist_selectedCoupledProjection_eq_eagerExperiment adversary)
    _ = Pr{let x ← (FirstLaneOracleSimulation.enforceEagerResult fuel <$>
          FirstLaneOracleSimulation.eagerExperiment
            (selectedProgram adversary))}[FirstLaneOracleSimulation.ExperimentHit x] := by
      rw [prEvent_map]
      rfl
    _ = Pr{let x ← (FirstLaneOracleSimulation.eagerExperiment
          (FirstLaneOracleSimulation.enforceHazardBound fuel
            (selectedProgram adversary)))}[FirstLaneOracleSimulation.ExperimentHit x] := by
      rw [FirstLaneOracleSimulation.eagerExperiment_enforceHazardBound_eq_map]
    _ = Pr{let hit ← (FirstLaneOracleSimulation.structuralExperiment
          (some EncodingMonitor.State.empty) AdaptiveRevealMonitor.State.empty fuel
          (FirstLaneOracleSimulation.enforceHazardBound fuel
            (selectedProgram adversary)))}[hit = true] :=
      FirstLaneOracleSimulation.combinedHit_probability_eq_structuralExperiment fuel
        (FirstLaneOracleSimulation.enforceHazardBound fuel (selectedProgram adversary))
        (FirstLaneOracleSimulation.enforceHazardBound_isHazardQueryBoundP fuel
          (selectedProgram adversary))
    _ ≤ _ := FirstLaneOracleSimulation.structuralExperiment_empty_true_probability_le fuel
      (FirstLaneOracleSimulation.enforceHazardBound fuel (selectedProgram adversary))

/-! ## The bound -/

/-- **The first lane at `q + 2`**: an encoding event that is not a cached selection, or a guessed
chain value, has probability at most `(q + 2) / 2^digestBits` against an adversary making at most
`q` hash calls of its own. -/
theorem selectedFirstLane_probability_le (q : Nat) (adversary : Adversary)
    (hown : OwnHashBound adversary q) :
    Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[SelectedFirstLaneEvent x] ≤
      ((q + 2 : Nat) : ENNReal) / ((2 ^ digestBits : Nat) : ENNReal) := by
  rw [selectedFirstLane_probability_eq_source]
  calc
    _ ≤ Pr{let x ← selectedCoupledProgram adversary}[SelectedCoupledEnforcedHit (q + 2) x] := by
      apply prEvent_le_of_relTriple
        (relTriple_with_support
          (relTriple_selectedProgram_boundedHit q (q + 2) adversary hown le_rfl))
      intro left right hrelation hevent
      exact sourceSelectedFirstLane_implies_enforcedHit (q + 2) (q + 2) adversary left right
        hrelation.2.1 hrelation.1 le_rfl hevent
    _ ≤ _ := selectedCoupledEnforcedHit_probability_le (q + 2) adversary

end leanXMSS.Security.Selected
end

end
