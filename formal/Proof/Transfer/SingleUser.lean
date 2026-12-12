module

public import Model.SufCma

/-!
# Strong unforgeability with one key, a proof device

The SUF-CMA game of `Model/SufCma.lean` with one key and a signing oracle that takes an index and a
message alone. The single-user proofs establish security in this game; `Proof/Transfer/OneUser.lean`
carries it to the statement's game with `numUsers = 1`, and `Proof/Transfer/Users.lean` lifts it to
many users by guessing the user of the forgery.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanXMSS.Model.SingleUser

variable {Seed PublicKey SecretKey Index Message Signature : Type}

/-- The adversary's oracles in the one-key game, with the transcript of the signing oracle and the
counts as state. -/
noncomputable def countedOracles
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (secretKey : SecretKey) :
    QueryImpl (RandomPermutationOracles + SigningOracle Index Message Signature)
      (StateT (QueryLog (SigningOracle Index Message Signature) × QueryCounts)
        (OracleComp RandomPermutationOracles))
  | .inl t => do
      modify fun state ↦ (state.1, state.2 + QueryCounts.single .direct (permutationCallCost t))
      liftM (RandomPermutationOracles.query t)
  | .inr request => do
      let (answer, calls) ←
        liftM (withQueryCost permutationCallCost (scheme.sign secretKey request.1 request.2))
      modify fun state ↦ (state.1 ++ [⟨request, answer⟩],
        state.2 + QueryCounts.single .sign 1 + QueryCounts.single .signer calls)
      return answer

/-- The one-key game: key generation, then the adversary with `countedOracles`, then the
verification of its forgery. -/
noncomputable def forgeryGame [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + SigningOracle Index Message Signature)
        (Index × Message × Signature)) :
      OracleComp RandomPermutationOracles (Bool × QueryCounts) := do
  let seed ← liftM scheme.sampleSeed
  let ((publicKey, secretKey), keygenCalls) ←
    withQueryCost permutationCallCost (scheme.generateKeys seed)
  let ((index, message, signature), log, counts) ←
    (simulateQ (countedOracles scheme secretKey) (adversary publicKey)).run ([], 0)
  let (verified, verifierCalls) ←
    withQueryCost permutationCallCost (scheme.verify publicKey index message signature)
  return (verified && decide (NoIndexReused log) &&
      decide (¬∃ entry ∈ log, entry.1 = (index, message) ∧ entry.2 = some signature),
    counts + QueryCounts.single .keygen keygenCalls + QueryCounts.single .verifier verifierCalls)

/-- The probability that the adversary wins the one-key game with work at most `q` in the counting
mode `mode`. -/
noncomputable def advantage [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (mode : Finset QueryKind) (q : ℕ)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + SigningOracle Index Message Signature)
        (Index × Message × Signature)) :
    ℝ≥0∞ :=
  Pr{let result ← runWithRandomPermutation (forgeryGame scheme adversary)}[
    result.1 = true ∧ (∑ kind ∈ mode, result.2 kind) ≤ q]

/-- `securityBits` bits of one-key SUF-CMA security in the counting mode `mode`. -/
def StronglyUnforgeable [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (mode : Finset QueryKind) (securityBits : ℕ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ adversary : PublicKey →
      OracleComp (RandomPermutationOracles + SigningOracle Index Message Signature)
        (Index × Message × Signature),
    advantage scheme mode q adversary ≤ (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ securityBits

end leanXMSS.Model.SingleUser

end
