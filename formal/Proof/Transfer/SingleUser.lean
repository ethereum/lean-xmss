module

public import Model.SufCma

/-!
# Strong unforgeability with one key, a proof device

The SUF-CMA game of `Model/SufCma.lean` with one key and a signing oracle that takes an index and a
message alone. The proofs establish security in this game; `Proof/Transfer/OneUser.lean` carries it
to the statement's game with `numUsers = 1`. This was the statement's game before the statement had
several users, and its definitions keep their names, in the namespace `leanXMSS.Model.SingleUser`.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanXMSS.Model.SingleUser

/-- The signing oracle of one key: a request is an index and a message, answered by a signature or
nothing. -/
abbrev SigningOracle (Index Message Signature : Type) := (Index × Message) →ₒ Option Signature

variable {Seed PublicKey SecretKey Index Message Signature : Type}

/-- No two requests of the transcript are at one index. -/
abbrev NoIndexReused [DecidableEq Index] (log : QueryLog (SigningOracle Index Message Signature)) :
    Prop :=
  (log.map fun entry ↦ entry.1.1).Nodup

/-- The adversary's oracles in the game, with the transcript of the signing oracle and the counts as
state. A coin or a call of `π` or `π⁻¹` is passed on, a call counted as `direct`. A signing request
is counted as `signingRequests` and answered by the signer at the requested index, whose calls of `π` are
counted as `signer`; the request and the answer are added to the transcript. -/
noncomputable def countedOracles
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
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
      -- add the request and the answer to the transcript; count one `signingRequests` and the signer's calls
      modify fun state ↦ (state.1 ++ [⟨request, answer⟩],
        state.2 + QueryCounts.single .signingRequests 1 + QueryCounts.single .signer calls)
      -- answer the adversary
      return answer

/-- The game: key generation, then the adversary with `countedOracles`, which returns a message and
a signature, then their verification. It returns whether the adversary wins (the verifier accepts,
no index was requested twice, and the signing oracle never answered that message with that
signature) and the counts of the run; the one key is the key of the forgery, so `targetSigningRequests` counts
all signing requests. -/
noncomputable def forgeryGame [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + SigningOracle Index Message Signature)
        (Message × Signature)) :
      OracleComp RandomPermutationOracles (Bool × QueryCounts) := do
  -- sample the seed
  let seed ← liftM scheme.sampleSeed
  -- generate the keys, counting key generation's calls of `π`
  let ((publicKey, secretKey), keygenCalls) ←
    withQueryCost permutationCallCost (scheme.generateKeys seed)
  -- run the adversary on the public key, with access to coins, `π`, `π⁻¹` and the signing oracle,
  -- starting from an empty transcript and zero counts; it returns its forgery, and the oracles
  -- leave the signing transcript and the counts `signingRequests`, `direct` and `signer`
  let ((message, signature), log, counts) ←
    (simulateQ (countedOracles scheme secretKey) (adversary publicKey)).run ([], 0)
  -- verify the forgery, counting the verifier's calls of `π`
  let (verified, verifierCalls) ←
    withQueryCost permutationCallCost (scheme.verify publicKey message signature)
  -- the adversary wins if the forgery verifies, it requested no index twice, and the signing oracle
  -- never answered its message with its signature; the counts of the run are those of the
  -- adversary's phase, of key generation, of the signing requests (the entries of the transcript)
  -- and of the verification
  return (verified && decide (NoIndexReused log) &&
      decide (¬∃ entry ∈ log, entry.1.2 = message ∧ entry.2 = some signature),
    counts + QueryCounts.single .keygen keygenCalls + QueryCounts.single .targetSigningRequests log.length +
      QueryCounts.single .verifier verifierCalls)

/-- The probability that the adversary wins the game with work at most `q` in the counting mode
`mode` (the sum of the counts of the kinds in `mode`), over the seed, the adversary's coins and the
random permutation. -/
noncomputable def advantage [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (mode : Finset QueryKind) (q : ℕ)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + SigningOracle Index Message Signature)
        (Message × Signature)) :
    ℝ≥0∞ :=
  Pr{let result ← runWithRandomPermutation (forgeryGame scheme adversary)}[
    result.1 = true ∧ (∑ kind ∈ mode, result.2 kind) ≤ q]

/-- `securityBits` bits of SUF-CMA security in the counting mode `mode`: for every adversary and
every `q ≥ 1`, the probability that the adversary wins with work at most `q` in `mode` is at most
`q · 2^-securityBits`. Work of a kind outside `mode` is not charged to `q`. The adversary may
request as many signatures as it likes, at indices of its choice; a run that requests one index
twice is a loss, so a winning run requests at most one signature per index. -/
def StronglyUnforgeable [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (mode : Finset QueryKind) (securityBits : ℕ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ adversary : PublicKey →
      OracleComp (RandomPermutationOracles + SigningOracle Index Message Signature)
        (Message × Signature),
    advantage scheme mode q adversary ≤ (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ securityBits

end leanXMSS.Model.SingleUser

end
