module

public import Proof.Scheme.Lazy
import all Init.Data.Sum.Basic

section

@[expose] public section

/-!
# One attempt of the bounded signer

Under the lazy random oracle, `attempts + 1` signing attempts run one `Concrete.signAttempt`, then
`Concrete.signBoundedAttemptsContinuation`, which keeps a signature found and otherwise runs the
remaining attempts (`Concrete.signBoundedAttempts_run_succ_eq`). `Proof/Keygen/Signing.lean` and
`Proof/Causal/Setup.lean` use this unfolding to couple the signer.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security

noncomputable def Concrete.signBoundedAttemptsContinuation
    (attempts trial : Nat) (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (base : Randomness) (result : Option Signature × QueryCache HashSpec) :
    ProbComp (Option Signature × QueryCache HashSpec) :=
  match result.1 with
  | some signature => pure (some signature, result.2)
  | none => (simulateQ romImpl
      (Concrete.signBoundedAttempts secretKey leafIndex message base attempts trial)).run result.2

attribute [irreducible] Concrete.signBoundedAttemptsContinuation

theorem Concrete.signBoundedAttempts_run_succ_eq
    (attempts trial : Nat) (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (base : Randomness) (cache : QueryCache HashSpec) :
    (simulateQ romImpl
      (Concrete.signBoundedAttempts secretKey leafIndex message base (attempts + 1) trial)).run cache =
      ((simulateQ randomOracle
          (Concrete.signAttempt secretKey leafIndex message (base + BitVec.ofNat randomnessBits trial) :
            OracleComp HashSpec (Option Signature))).run cache >>=
          Concrete.signBoundedAttemptsContinuation attempts (trial + 1) secretKey leafIndex
            message base) := by
  rw [Concrete.signBoundedAttempts_succ_eq, simulateQ_bind, StateT.run_bind]
  have hroute :
      simulateQ romImpl
          (liftM (Concrete.signAttempt secretKey leafIndex message (base + BitVec.ofNat randomnessBits trial) :
            OracleComp HashSpec (Option Signature))) =
        simulateQ randomOracle
          (Concrete.signAttempt secretKey leafIndex message (base + BitVec.ofNat randomnessBits trial) :
            OracleComp HashSpec (Option Signature)) := by
    change simulateQ (unifFwdImpl HashSpec + randomOracle)
        (liftM (Concrete.signAttempt secretKey leafIndex message (base + BitVec.ofNat randomnessBits trial) :
          OracleComp HashSpec (Option Signature))) = _
    exact QueryImpl.simulateQ_add_liftM_right (unifFwdImpl HashSpec)
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
      (Concrete.signAttempt secretKey leafIndex message (base + BitVec.ofNat randomnessBits trial) :
        OracleComp HashSpec (Option Signature))
  rw [hroute]
  apply bind_congr
  intro result
  rcases result with ⟨result, resultCache⟩
  cases result <;> simp [Concrete.signBoundedAttemptsContinuation]

end leanXMSS.Security
end

end
