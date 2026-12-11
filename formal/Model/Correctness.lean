module

public import Model.SignatureScheme

/-!
# Correctness of a signature scheme

A scheme is correct in the random permutation model when no adversary finds a seed, an index and a
message for which signing fails under the keys of that seed: the signer returns no signature, or the
verifier rejects the signature it returns. The adversary chooses the seed, the index and the message
after its calls of `π` and `π⁻¹`.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanXMSS.Model

variable {Seed PublicKey SecretKey Index Message Signature : Type}

/-- The correctness game: the adversary queries coins, `π` and `π⁻¹` and chooses a seed, an index
and a message; then key generation from that seed, the signer on that message at that index, and
the verifier on that index, that message and the signature. The game rejects when the signer returns
no signature. -/
def correctnessGame (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (adversary : OracleComp RandomPermutationOracles (Seed × Index × Message)) :
    OracleComp RandomPermutationOracles Bool := do
  let (seed, index, message) ← adversary
  let (publicKey, secretKey) ← scheme.generateKeys seed
  let response ← scheme.sign secretKey index message
  match response with
  | some signature => scheme.verify publicKey index message signature
  | none => pure false

/-- Correctness up to `failure` on valid indices `valid`: against every adversary that itself makes
at most `q` calls of `π` and `π⁻¹` on every path and outputs an index satisfying `valid`, the
correctness game run against the lazily sampled random permutation rejects with probability at most
`failure q`. The calls of key generation, of the signer and of the verifier are not charged to `q`. -/
def Correct (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (valid : Index → Prop) (failure : ℕ → ℝ≥0∞) : Prop :=
  ∀ (q : ℕ) (adversary : OracleComp RandomPermutationOracles (Seed × Index × Message)),
    QueryCostAtMost adversary permutationCallCost q →
    (∀ out ∈ support adversary, valid out.2.1) →
      Pr{let accepted ← runWithRandomPermutation (correctnessGame scheme adversary)}[
        accepted = false] ≤ failure q

end leanXMSS.Model

end
