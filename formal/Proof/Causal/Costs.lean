module

public import Proof.Chains.ReturnedList
import all PolyFun.PFunctor.Handler.Instrumentation

section

@[expose] public section

/-!
# Hash costs of the adversary's and the verifier's queries

`directHashActionCost` charges one per adversary hash query and nothing for a uniform or signing
query: the number of hash inputs the query adds to the action trace
(`attackerActionFragment_hashInputs_length`). The first lane's hazard counts use it
(`Proof/FirstLane/Transport.lean`, `Proof/FirstLane/Bound.lean`); the verifier's queries are charged
by their inputs (`firstLaneHazardCost`, `Proof/FirstLane/Experiment.lean`).
-/

open OracleComp OracleSpec

namespace leanXMSS.Security.CappedChain

def directHashActionCost :
    (OracleWorld + SigningSpec).Domain → Nat
  | .inl (.inr _) => 1
  | _ => 0

@[simp]
theorem attackerActionFragment_hashInputs_length
    (input : (OracleWorld + SigningSpec).Domain)
    (output : (OracleWorld + SigningSpec).Range input) :
    (attackerActionFragment input output).hashInputs.length =
      directHashActionCost input := by
  rcases input with (uniformOrHash | request)
  · rcases uniformOrHash with n | hashInput <;> rfl
  · rfl

end leanXMSS.Security.CappedChain
end

end
