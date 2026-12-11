module

public import Model.Costs

/-!
# Strong unforgeability (SUF-CMA)

The SUF-CMA game of a stateful signature scheme in the random permutation model, with one key. The
adversary chooses the index of each signing request; a run that requests one index twice is a loss,
as the signer's caller must never reuse an index. The game returns whether the adversary wins and a
count for each kind of work of the run (`QueryKind`). A counting mode is a set of kinds: the work of
a run in that mode is the sum of its counts of these kinds. Security in a mode bounds the probability
that an adversary wins by its work in that mode.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanXMSS.Model

/-- The kinds of work that the game counts. -/
inductive QueryKind where
  /-- `q_S`: the adversary's signing requests. -/
  | sign
  /-- `q_H`: the adversary's own calls of `π` and `π⁻¹`. -/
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

variable {Seed PublicKey SecretKey Index Message Signature : Type}

/-- The adversary's oracles in the game, with the transcript of the signing oracle and the counts as
state. A coin or a call of `π` or `π⁻¹` is passed on, a call counted as `direct`. A signing request
is counted as `sign` and answered by the signer at the requested index, whose calls of `π` are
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
      -- add the request and the answer to the transcript; count one `sign` and the signer's calls
      modify fun state ↦ (state.1 ++ [⟨request, answer⟩],
        state.2 + QueryCounts.single .sign 1 + QueryCounts.single .signer calls)
      -- answer the adversary
      return answer

/-- The game: key generation, then the adversary with `countedOracles`, which returns an index, a
message and a signature, then their verification. It returns whether the adversary wins (the
verifier accepts, no index was requested twice, and the signing oracle never answered that index and
message with that signature) and the counts of the run. -/
noncomputable def forgeryGame [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + SigningOracle Index Message Signature)
        (Index × Message × Signature)) :
      OracleComp RandomPermutationOracles (Bool × QueryCounts) := do
  -- sample the seed
  let seed ← liftM scheme.sampleSeed
  -- generate the keys, counting key generation's calls of `π`
  let ((publicKey, secretKey), keygenCalls) ←
    withQueryCost permutationCallCost (scheme.generateKeys seed)
  -- run the adversary on the public key, with access to coins, `π`, `π⁻¹` and the signing oracle,
  -- starting from an empty transcript and zero counts; it returns its forgery, and the oracles
  -- leave the signing transcript and the counts `sign`, `direct` and `signer`
  let ((index, message, signature), log, counts) ←
    (simulateQ (countedOracles scheme secretKey) (adversary publicKey)).run ([], 0)
  -- verify the forgery, counting the verifier's calls of `π`
  let (verified, verifierCalls) ←
    withQueryCost permutationCallCost (scheme.verify publicKey index message signature)
  -- the adversary wins if the forgery verifies, it requested no index twice, and the signing oracle
  -- never answered its index and message with its signature; the counts of the run are those of the
  -- adversary's phase, of key generation and of the verification
  return (verified && decide (NoIndexReused log) &&
      decide (¬∃ entry ∈ log, entry.1 = (index, message) ∧ entry.2 = some signature),
    counts + QueryCounts.single .keygen keygenCalls + QueryCounts.single .verifier verifierCalls)

/-- The probability that the adversary wins the game, over the seed, the adversary's coins and the
random permutation. -/
noncomputable def advantage [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + SigningOracle Index Message Signature)
        (Index × Message × Signature)) :
    ℝ≥0∞ :=
  Pr{let result ← runWithRandomPermutation (forgeryGame scheme adversary)}[result.1 = true]

/-- The work of the game with this adversary in the counting mode `mode` (the sum of the counts of
the kinds in `mode`) is at most `q`, with probability one. -/
def HasQueryBound [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (mode : Finset QueryKind)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + SigningOracle Index Message Signature)
        (Index × Message × Signature))
    (q : ℕ) : Prop :=
  Pr{let result ← runWithRandomPermutation (forgeryGame scheme adversary)}[
    (∑ kind ∈ mode, result.2 kind) ≤ q] = 1

/-- `securityBits` bits of SUF-CMA security in the counting mode `mode`: every adversary whose work
in `mode` is at most `q ≥ 1` wins with probability at most `q · 2^-securityBits`. Work of a kind
outside `mode` is not charged to `q`. The adversary may request as many signatures as it likes, at
indices of its choice; a run that requests one index twice is a loss, so a winning run requests at
most one signature per index. -/
def StronglyUnforgeable [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (mode : Finset QueryKind) (securityBits : ℕ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ adversary : PublicKey →
      OracleComp (RandomPermutationOracles + SigningOracle Index Message Signature)
        (Index × Message × Signature),
    HasQueryBound scheme mode adversary q →
      advantage scheme adversary ≤ (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ securityBits

end leanXMSS.Model

end
