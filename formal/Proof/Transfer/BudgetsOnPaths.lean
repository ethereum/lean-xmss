module

public import Proof.Transfer.QueryCost
public import Model.Correctness

@[expose] public section

/-!
# Correctness and the signing bound with bounds on every path, a proof device

`Model.Correct` and `Model.SignsWithin` count the adversary's calls of `π` and `π⁻¹` inside their
games and bound the probability of a failure within the budget. The proofs bound the adversary's
calls on every path of its computation instead, in games without counts (`CorrectOnPaths`,
`SignsWithinOnPaths`). `Proof/Transfer/BudgetsInEvent.lean` derives the notions of the model from
these.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanXMSS.Transfer

open Model

variable {Seed PublicKey SecretKey Index Message Signature : Type}

/-- The correctness game without counts: it returns whether it accepts. -/
def plainCorrectnessGame (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (adversary : OracleComp RandomPermutationOracles (Seed × Index × Message)) :
    OracleComp RandomPermutationOracles Bool := do
  let (seed, index, message) ← adversary
  let (publicKey, secretKey) ← scheme.generateKeys seed
  let response ← scheme.sign secretKey index message
  match response with
  | some signature => scheme.verify publicKey message signature
  | none => pure false

/-- Correctness up to `failure` against adversaries that make at most `q` calls of `π` and `π⁻¹` on
every path. -/
def CorrectOnPaths (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (failure : ℕ → ℝ≥0∞) : Prop :=
  ∀ (q : ℕ) (adversary : OracleComp RandomPermutationOracles (Seed × Index × Message)),
    QueryCostAtMost adversary permutationCallCost q →
      Pr{let accepted ← runWithRandomPermutation (plainCorrectnessGame scheme adversary)}[
        accepted = false] ≤ failure q

/-- The signing-cost game without the adversary's count: it returns whether no leaf index was
requested twice, the last request included, the answer, and the signer's calls of `π` for the last
request. -/
noncomputable def plainSigningCostGame [DecidableEq Index]
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Index × Message →ₒ Option Signature))
        (Index × Message)) :
    OracleComp RandomPermutationOracles (Bool × Option Signature × ℕ) := do
  let seed ← liftM scheme.sampleSeed
  let (publicKey, secretKey) ← scheme.generateKeys seed
  let ((index, message), log) ←
    (simulateQ (signingOracles scheme secretKey) (adversary publicKey)).run []
  let (answer, calls) ← withQueryCost permutationCallCost (scheme.sign secretKey index message)
  let requests : QueryLog (Index × Message →ₒ Option Signature) :=
    log ++ [⟨(index, message), answer⟩]
  return (decide ((requests.map fun entry ↦ entry.1.1).Nodup), answer, calls)

/-- The signing bound against adversaries that make at most `q` calls of `π` and `π⁻¹` on every
path. -/
def SignsWithinOnPaths [DecidableEq Index]
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (calls : ℕ) (failure : ℕ → ℝ≥0∞) : Prop :=
  ∀ q : ℕ, ∀ adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Index × Message →ₒ Option Signature))
        (Index × Message),
    (∀ publicKey, QueryCostAtMost (adversary publicKey) ownCalls q) →
      Pr{let out ← runWithRandomPermutation (plainSigningCostGame scheme adversary)}[
        out.1 = true ∧ (out.2.1 = none ∨ calls < out.2.2)] ≤ failure q

end leanXMSS.Transfer

end
