module

public import Proof.Causal.State
import all PolyFun.PFunctor.Handler.Instrumentation

section

@[expose] public section

/-!
# Uniform queries of the causal simulation leave no trace

Run eagerly from a table (`RevealProbeOracleSimulation.eagerTraceImpl`), a uniform query of the
causal simulation (`globalCausalUniformImpl`) is a plain uniform sample: it keeps the causal state
and logs no action (`simulate_eagerTrace_globalCausalUniformImpl`).
-/

open OracleComp OracleSpec

namespace leanXMSS.Security.CappedChain

theorem simulate_eagerTrace_globalCausalUniformImpl
    (table : GlobalChainValueIndex → Digest) (n : Nat)
    (state : GlobalCausalHashState) :
    (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl table)
      ((globalCausalUniformImpl n).run state)).run =
      (fun output => ((output, state),
        ([] : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex))) <$>
          (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := by
  unfold globalCausalUniformImpl
  rw [OracleComp.liftM_run_StateT, simulateQ_bind]
  simp [RevealProbeOracleSimulation.uniformQuery,
    RevealProbeOracleSimulation.eagerTraceImpl,
    RevealProbeOracleSimulation.eagerImpl,
    RevealProbeOracleSimulation.traceFragment,
    WriterT.run_tell,
    map_eq_bind_pure_comp]

end leanXMSS.Security.CappedChain
end

end
