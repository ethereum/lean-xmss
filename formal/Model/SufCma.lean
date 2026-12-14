module

public import Model.Costs

/-!
# Strong unforgeability (SUF-CMA)

The SUF-CMA game of a stateful signature scheme in the random permutation model, with one key and
adaptive range choice. The adversary first queries coins, `π` and `π⁻¹` to choose a range; the game
then samples a fresh seed and generates keys for that range; the adversary receives the public key,
queries coins, `π`, `π⁻¹` and the signing oracle at indices of its choice, and outputs a forgery
(at any index, active or pruned). A run that requests one index twice is a loss, as the signer's
caller must never reuse an index. The game returns whether the adversary wins and a count for each
kind of work of the run (`QueryKind`). A counting mode is a set of kinds: the work of a run in that
mode is the sum of its counts of these kinds. Security in a mode bounds the probability that an
adversary wins by its work in that mode.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanXMSS.Model

/-- The kinds of work that the game counts. -/
inductive QueryKind where
  /-- `q_S`: the adversary's signing requests. -/
  | sign
  /-- `q_H`: the adversary's own calls of `π` and `π⁻¹` (both before and after key generation). -/
  | direct
  /-- `q_Gen`: the calls of `π` of key generation. -/
  | keygen
  /-- `q_Sign`: the calls of `π` of the signer, over all signing requests. -/
  | signer
  /-- `q_Verify`: the calls of `π` of the verification of the adversary's output. -/
  | verifier
deriving DecidableEq

/-- A count for each kind of work. -/
abbrev QueryCounts := QueryKind → ℕ

/-- The count `n` for `kind`, and zero for the other kinds. -/
def QueryCounts.single (kind : QueryKind) (n : ℕ) : QueryCounts := Pi.single kind n

variable {Seed Range PublicKey SecretKey Index Message Signature : Type}

/-- A two-phase adversary in the SUF-CMA game: first queries coins, `π` and `π⁻¹` to choose a range
(and continuation), then receives the public key and queries coins, `π`, `π⁻¹` and the signing
oracle to output a claimed forgery `(index, message, signature)`. -/
abbrev ForgeryAdversary (Range PublicKey Index Message Signature : Type) :=
  OracleComp RandomPermutationOracles
    (Range × (PublicKey →
      OracleComp (RandomPermutationOracles + SigningOracle Index Message Signature)
        (Index × Message × Signature)))

/-- The adversary's oracles in the second phase of the game, with the transcript of the signing
oracle and the counts as state. A coin or a call of `π` or `π⁻¹` is passed on, a call counted as
`direct`. A signing request is counted as `sign` and answered by the signer at the requested index,
whose calls of `π` are counted as `signer`; the request and the answer are added to the transcript. -/
noncomputable def countedOracles
    (scheme : SignatureScheme Seed Range PublicKey SecretKey Index Message Signature)
    (secretKey : SecretKey) :
    QueryImpl (RandomPermutationOracles + SigningOracle Index Message Signature)
      (StateT (QueryLog (SigningOracle Index Message Signature) × QueryCounts)
        (OracleComp RandomPermutationOracles))
  -- a coin, or a call of `π` or `π⁻¹`
  | .inl t => do
      -- count the call as `direct` (a coin costs nothing)
      modify fun state ↦ (state.1, state.2 + QueryCounts.single .direct (permutationCallCost t))
      -- pass the query on
      liftM (RandomPermutationOracles.query t)
  -- a signing request
  | .inr request => do
      -- sign the message at the index, counting the signer's calls of `π`
      let (answer, calls) ←
        liftM (withQueryCost permutationCallCost (scheme.sign secretKey request.1 request.2))
      -- add the request and the answer to the transcript; count one `sign` and the signer's calls
      modify fun state ↦ (state.1 ++ [⟨request, answer⟩],
        state.2 + QueryCounts.single .sign 1 + QueryCounts.single .signer calls)
      -- answer the adversary
      return answer

/-- The game: phase 1 of the adversary chooses the range (its calls of `π` and `π⁻¹` counted as
`direct`), then key generation from a fresh seed for that range, then phase 2 of the adversary with
`countedOracles`, which returns an index, a message and a signature, then their verification. It
returns whether the adversary wins (the verifier accepts, no index was requested twice, and the
signing oracle never answered that index and message with that signature) and the counts of the run. -/
noncomputable def forgeryGame [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed Range PublicKey SecretKey Index Message Signature)
    (adversary : ForgeryAdversary Range PublicKey Index Message Signature) :
      OracleComp RandomPermutationOracles (Bool × QueryCounts) := do
  -- phase 1: adversary queries coins, `π` and `π⁻¹` and chooses the range and continuation
  let ((range, cont), preCalls) ← withQueryCost permutationCallCost adversary
  -- sample the seed
  let seed ← liftM scheme.sampleSeed
  -- generate the keys for the chosen range, counting key generation's calls of `π`
  let ((publicKey, secretKey), keygenCalls) ←
    withQueryCost permutationCallCost (scheme.generateKeys seed range)
  -- phase 2: run the adversary on the public key, with access to coins, `π`, `π⁻¹` and the signing
  -- oracle, starting from an empty transcript and the phase-1 `direct` calls
  let ((index, message, signature), log, counts) ←
    (simulateQ (countedOracles scheme secretKey) (cont publicKey)).run
      ([], QueryCounts.single .direct preCalls)
  -- verify the forgery, counting the verifier's calls of `π`
  let (verified, verifierCalls) ←
    withQueryCost permutationCallCost (scheme.verify publicKey index message signature)
  -- the adversary wins if the forgery verifies, it requested no index twice, and the signing oracle
  -- never answered its index and message with its signature; the counts of the run are those of the
  -- adversary's two phases, of key generation and of the verification
  return (verified && decide (NoIndexReused log) &&
      decide (¬∃ entry ∈ log, entry.1 = (index, message) ∧ entry.2 = some signature),
    counts + QueryCounts.single .keygen keygenCalls + QueryCounts.single .verifier verifierCalls)

/-- The probability that the adversary wins the game, over the seed, the adversary's coins and the
random permutation. -/
noncomputable def advantage [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed Range PublicKey SecretKey Index Message Signature)
    (adversary : ForgeryAdversary Range PublicKey Index Message Signature) :
    ℝ≥0∞ :=
  Pr{let result ← runWithRandomPermutation (forgeryGame scheme adversary)}[result.1 = true]

/-- The work of the game with this adversary in the counting mode `mode` (the sum of the counts of
the kinds in `mode`) is at most `q`, with probability one. -/
def HasQueryBound [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed Range PublicKey SecretKey Index Message Signature)
    (mode : Finset QueryKind)
    (adversary : ForgeryAdversary Range PublicKey Index Message Signature)
    (q : ℕ) : Prop :=
  Pr{let result ← runWithRandomPermutation (forgeryGame scheme adversary)}[
    (∑ kind ∈ mode, result.2 kind) ≤ q] = 1

/-- `securityBits` bits of SUF-CMA security in the counting mode `mode`: every two-phase adversary
whose work in `mode` is at most `q ≥ 1` wins with probability at most `q · 2^-securityBits`. Work of
a kind outside `mode` is not charged to `q`. The adversary may adaptively choose any key range after
querying `π` and `π⁻¹`, request as many signatures as it likes at indices of its choice, and output
a forgery at any index (active or pruned); a run that requests one index twice is a loss, so a
winning run requests at most one signature per index. -/
def StronglyUnforgeable [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed Range PublicKey SecretKey Index Message Signature)
    (mode : Finset QueryKind) (securityBits : ℕ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ adversary : ForgeryAdversary Range PublicKey Index Message Signature,
    HasQueryBound scheme mode adversary q →
      advantage scheme adversary ≤ (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ securityBits

end leanXMSS.Model

end
