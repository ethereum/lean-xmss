module

public import Model.SignatureScheme

/-!
# The costs of the honest parties

The work of the honest parties, in calls of `π`. The worst case of key generation (as a function of
the range) and of one verification, with probability one over the random permutation (`CostsAtMost`).
A signature within a number of calls, for a range chosen adaptively before key generation and a leaf
index in that range and message chosen after seeing the public key and earlier signatures, except
with a small probability (`SignsWithin`).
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

variable {Seed Range PublicKey SecretKey Index Message Signature : Type}

/-- The fixed costs of the honest parties: with probability one over the random permutation, key
generation from any seed and range makes at most `keygenCalls range` calls of `π`, and a
verification of any index, message and signature at most `verifyCalls`. -/
structure CostsAtMost
    (scheme : SignatureScheme Seed Range PublicKey SecretKey Index Message Signature)
    (keygenCalls : Range → ℕ) (verifyCalls : ℕ) : Prop where
  keygen : ∀ (seed : Seed) (range : Range),
    Pr{let out ← runWithRandomPermutation
        (withQueryCost permutationCallCost (scheme.generateKeys seed range))}[
      keygenCalls range < out.2] = 0
  verify : ∀ (publicKey : PublicKey) (index : Index) (message : Message) (signature : Signature),
    Pr{let out ← runWithRandomPermutation
        (withQueryCost permutationCallCost (scheme.verify publicKey index message signature))}[
      verifyCalls < out.2] = 0

/-- The adversary's own calls of `π` and `π⁻¹`, one each; coins and signing requests cost nothing here. -/
def ownCalls : RandomPermutationOracles.Domain ⊕ (Index × Message) → ℕ
  | .inl t => permutationCallCost t
  | .inr _ => 0

/-- A two-phase adversary in the signing-cost game: first queries coins, `π` and `π⁻¹` to choose a
range (and continuation), then receives the public key and queries coins, `π`, `π⁻¹` and the
signing oracle to output a leaf index and a message. -/
abbrev SigningCostAdversary (Range PublicKey Index Message Signature : Type) :=
  OracleComp RandomPermutationOracles
    (Range × (PublicKey →
      OracleComp (RandomPermutationOracles + SigningOracle Index Message Signature)
        (Index × Message)))

/-- Total calls of `π` and `π⁻¹` across both phases of a two-phase adversary are at most `q` on
every path (coins and signing requests cost nothing). -/
def TwoPhaseQueryCostAtMost {Out : Type}
    (adversary : OracleComp RandomPermutationOracles
      (Range × (PublicKey →
        OracleComp (RandomPermutationOracles + SigningOracle Index Message Signature) Out)))
    (q : ℕ) : Prop :=
  OracleComp.construct
    (fun out rem ↦ ∀ publicKey, QueryCostAtMost (out.2 publicKey) ownCalls rem)
    (fun t _ next rem ↦ permutationCallCost t ≤ rem ∧ ∀ u, next u (rem - permutationCallCost t))
    adversary q

/-- The adversary's oracles in the signing-cost game, with the transcript of the signing oracle as
state: a coin or a call of `π` or `π⁻¹` is passed on; a signing request is answered by the signer at
the requested index, and the request and the answer are added to the transcript. -/
noncomputable def signingOracles
    (scheme : SignatureScheme Seed Range PublicKey SecretKey Index Message Signature)
    (secretKey : SecretKey) :
    QueryImpl (RandomPermutationOracles + SigningOracle Index Message Signature)
      (StateT (QueryLog (SigningOracle Index Message Signature)) (OracleComp RandomPermutationOracles))
  | .inl t => liftM (RandomPermutationOracles.query t)
  | .inr request => do
      let answer ← liftM (scheme.sign secretKey request.1 request.2)
      modify fun log ↦ log ++ [⟨request, answer⟩]
      return answer

/-- Adaptive range choice, then key generation from a uniform seed for that range; the adversary's
continuation, on the public key, with `π`, `π⁻¹` and the signing oracle, outputs a leaf index and a
message; the signer signs that message at that index. Returns whether no leaf index was requested
twice, the last request included, the answer, and the signer's calls of `π` for the last request. -/
noncomputable def signingCostGame [DecidableEq Index]
    (scheme : SignatureScheme Seed Range PublicKey SecretKey Index Message Signature)
    (adversary : SigningCostAdversary Range PublicKey Index Message Signature) :
    OracleComp RandomPermutationOracles (Bool × Option Signature × ℕ) := do
  let (range, cont) ← adversary
  let seed ← liftM scheme.sampleSeed
  let (publicKey, secretKey) ← scheme.generateKeys seed range
  let ((index, message), log) ←
    (simulateQ (signingOracles scheme secretKey) (cont publicKey)).run []
  let (answer, calls) ← withQueryCost permutationCallCost (scheme.sign secretKey index message)
  return (decide (NoIndexReused (log ++ [⟨(index, message), answer⟩])), answer, calls)

/-- Signing within `calls` calls of `π`, for a range and an active leaf index in that range and
message an adversary chooses: every two-phase adversary making at most `q` calls of `π` and `π⁻¹`
in total on every path, choosing a range, asking for signatures at leaf indices of its choice and
then outputting a leaf index in that range (`scheme.inRange`) and a message, no leaf index
requested twice, the last one included, makes the signer of that message at that index return no
signature or make more than `calls` calls of `π` with probability at most `failure q`, the key
coming from a uniform seed (`signingCostGame`). -/
def SignsWithin [DecidableEq Index]
    (scheme : SignatureScheme Seed Range PublicKey SecretKey Index Message Signature)
    (calls : ℕ) (failure : ℕ → ℝ≥0∞) : Prop :=
  ∀ q : ℕ, ∀ adversary : SigningCostAdversary Range PublicKey Index Message Signature,
    TwoPhaseQueryCostAtMost adversary q →
    (∀ pair ∈ support (m := OracleComp RandomPermutationOracles) adversary, ∀ publicKey,
      ∀ out ∈ support (pair.2 publicKey), scheme.inRange pair.1 out.1) →
      Pr{let out ← runWithRandomPermutation (signingCostGame scheme adversary)}[
        out.1 = true ∧ (out.2.1 = none ∨ calls < out.2.2)] ≤ failure q

end leanXMSS.Model

end
