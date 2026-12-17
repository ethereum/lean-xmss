module

public import Model.SignatureScheme

/-!
# The costs of the honest parties

The work of the honest parties, in calls of `π`. The worst case of key generation and of one
verification, with probability one over the random permutation (`CostsAtMost`). A signature within a
number of calls, at a leaf index and for a message chosen by an adversary that sees the public key
and earlier signatures, except with a small probability (`SignsWithin`); the game counts the
adversary's calls, and the bound is on runs within the budget.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanXMSS.Model

/-- A computation with the total cost of the queries it makes, a query `t` costing `cost t`. -/
noncomputable def withQueryCost {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} (cost : ι → ℕ)
    (oa : OracleComp spec α) : OracleComp spec (α × ℕ) :=
  OracleComp.construct (fun a ↦ pure (a, 0))
    (fun t _ next ↦ do
      let u ← liftM (spec.query t)
      let r ← next u
      pure (r.1, cost t + r.2)) oa

variable {Seed PublicKey SecretKey Index Message Signature : Type}

/-- The fixed costs of the honest parties: with probability one over the random permutation, key
generation from any seed makes at most `keygenCalls` calls of `π`, and a verification of any message
and signature at most `verifyCalls`. -/
structure CostsAtMost
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (keygenCalls verifyCalls : ℕ) : Prop where
  keygen : ∀ seed : Seed,
    Pr{let ⟨_keys, calls⟩ ← runWithRandomPermutation
        (withQueryCost permutationCallCost (scheme.generateKeys seed))}[keygenCalls < calls] = 0
  verify : ∀ (publicKey : PublicKey) (message : Message) (signature : Signature),
    Pr{let ⟨_accepted, calls⟩ ← runWithRandomPermutation
        (withQueryCost permutationCallCost (scheme.verify publicKey message signature))}[
      verifyCalls < calls] = 0

/-- The adversary's own calls of `π` and `π⁻¹`, one each; coins and signing requests cost nothing here. -/
def ownCalls : RandomPermutationOracles.Domain ⊕ (Index × Message) → ℕ
  | .inl t => permutationCallCost t
  | .inr _ => 0

/-- The adversary's oracles in the signing-cost game, with the transcript of the signing oracle as
state: a coin or a call of `π` or `π⁻¹` is passed on; a signing request is answered by the signer at
the requested index, and the request and the answer are added to the transcript. -/
noncomputable def signingOracles
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (secretKey : SecretKey) :
    QueryImpl (RandomPermutationOracles + (Index × Message →ₒ Option Signature))
      (StateT (QueryLog (Index × Message →ₒ Option Signature))
        (OracleComp RandomPermutationOracles))
  | .inl t => liftM (RandomPermutationOracles.query t)
  | .inr request => do
      let answer ← liftM (scheme.sign secretKey request.1 request.2)
      modify fun log ↦ log ++ [⟨request, answer⟩]
      return answer

/-- Key generation from a uniform seed; the adversary, on the public key, with `π`, `π⁻¹` and the
signing oracle, outputs a leaf index and a message; the signer signs that message at that index.
Returns whether no leaf index was requested twice, the last request included, the answer, the
number of calls of `π` the signer makes for the last request, and the number of the adversary's own
calls of `π` and `π⁻¹`. -/
noncomputable def signingCostGame [DecidableEq Index]
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Index × Message →ₒ Option Signature))
        (Index × Message)) :
    OracleComp RandomPermutationOracles (Bool × Option Signature × ℕ × ℕ) := do
  let seed ← liftM scheme.sampleSeed
  let (publicKey, secretKey) ← scheme.generateKeys seed
  -- the adversary, its own calls of `π` and `π⁻¹` counted
  let (((index, message), adversaryCalls), log) ←
    (simulateQ (signingOracles scheme secretKey) (withQueryCost ownCalls (adversary publicKey))).run []
  let (answer, calls) ← withQueryCost permutationCallCost (scheme.sign secretKey index message)
  let requests : QueryLog (Index × Message →ₒ Option Signature) :=
    log ++ [⟨(index, message), answer⟩]
  return (decide ((requests.map fun entry ↦ entry.1.1).Nodup), answer, calls, adversaryCalls)

/-- Signing within `calls` calls of `π`, at a leaf index and for a message an adversary chooses: for
every adversary and every `q`, the probability that the adversary, on the public key, asks for
signatures at leaf indices of its choice and then outputs a leaf index and a message, no leaf index
requested twice, the last one included, and that the signer of that message at that index returns
no signature or makes more than `calls` calls of `π`, with at most `q` calls of `π` and `π⁻¹` by the
adversary, is at most `failure q`, the key coming from a uniform seed (`signingCostGame`). The
adversary may exceed `q` in some runs, but those runs are not part of the event whose probability is
bounded. -/
def SignsWithin [DecidableEq Index]
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (calls : ℕ) (failure : ℕ → ℝ≥0∞) : Prop :=
  ∀ q : ℕ, ∀ adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Index × Message →ₒ Option Signature))
        (Index × Message),
    Pr{let ⟨fresh, answer, signerCalls, adversaryCalls⟩ ←
        runWithRandomPermutation (signingCostGame scheme adversary)}[
      fresh = true ∧ (answer = none ∨ calls < signerCalls) ∧ adversaryCalls ≤ q] ≤ failure q

end leanXMSS.Model

end
