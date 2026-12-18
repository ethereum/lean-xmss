module

public import Model.Costs

/-!
# Correctness of a signature scheme

A scheme is correct in the random permutation model when no adversary finds a seed, an index and a
message for which signing fails under the keys of that seed: the signer returns no signature, or the
verifier rejects the signature it returns. The adversary chooses the seed, the index and the message
after its calls of `π` and `π⁻¹`. The game counts these calls, and correctness bounds the probability
that signing fails with at most `q` of them.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanXMSS.Model

variable {Seed PublicKey SecretKey Index Message Signature : Type}

/-- The correctness game: the adversary queries coins, `π` and `π⁻¹` and chooses a seed, an index
and a message; then key generation from that seed, the signer on that message at that index, and
the verifier on the message and the signature. The game rejects when the signer returns no
signature. It returns whether it accepts and the number of calls of `π` and `π⁻¹` made by the
adversary. -/
noncomputable def correctnessGame
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (adversary : OracleComp RandomPermutationOracles (Seed × Index × Message)) :
    OracleComp RandomPermutationOracles (Bool × ℕ) := do
  -- the adversary, its calls of `π` and `π⁻¹` counted (a coin costs nothing)
  let ((seed, index, message), calls) ← withQueryCost permutationCallCost adversary
  let (publicKey, secretKey) ← scheme.generateKeys seed
  let response ← scheme.sign secretKey index message
  match response with
  | some signature => return (← scheme.verify publicKey message signature, calls)
  | none => return (false, calls)

/-- Correctness up to `failure`: for every adversary and every `q`, the probability that the
correctness game, run against the lazily sampled random permutation, rejects with at most `q` calls
of `π` and `π⁻¹` by the adversary is at most `failure q`. The calls of key generation, of the signer
and of the verifier are not charged to `q`. The adversary may exceed `q` in some runs, but those runs
are not part of the event whose probability is bounded. -/
def Correct (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (failure : ℕ → ℝ≥0∞) : Prop :=
  ∀ (q : ℕ) (adversary : OracleComp RandomPermutationOracles (Seed × Index × Message)),
    Pr{let ⟨accepted, adversaryCalls⟩ ← runWithRandomPermutation (correctnessGame scheme adversary)}[
      accepted = false ∧ adversaryCalls ≤ q] ≤ failure q

end leanXMSS.Model

end
