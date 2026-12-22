module

public import Model.Costs
public import Model.Quantum.RandomPermutationModel

/-!
# Strong unforgeability (SUF-CMA) against a quantum adversary

The SUF-CMA game of a stateful signature scheme in the quantum random permutation model (QRPM),
with `numUsers` users, each with a key generated from its own seed, the seeds sampled
independently; security bounds the adversary for every number of users from `1` to `maxUsers`.

The adversary gets every public key, makes parallel coherent XOR superposition queries to the
shared random permutation `π` and its inverse `π⁻¹` (`width` slots per round, choosing direction
coherently in each slot), and makes classical signing requests for any user at a leaf index of its
choice. It wins if it returns a user, a message, and a verifying signature such that no leaf index
was requested twice for that user and the signing oracle never returned this signature for that
user and message on the same run.

The game records the win, the depth and the work of the run.
- Depth counts the adversary's rounds of permutation queries.
- Work sums the counts of the kinds in `countingMode`. The `direct` count is `width` times the depth.
- The signing log gives both the total number of requests and the number for the user of the forgery.
  Each count contributes to work only when selected in `countingMode`.

## External dependencies

Beyond `Model/Quantum/RandomPermutationModel.lean` and `Model/Costs.lean`, this module depends on:
- **VCVio**: `QuantumOracleSpec`, `QReg`, `QComp`, `QComp.act`, `QComp.pi`, `SubInstrument.relabel`.
- **Mathlib**: `ENNReal`, `Finset`, `Finset.sum`.
-/

@[expose] public section

open _root_.Quantum
open scoped ENNReal

namespace leanXMSS.Model.Quantum

/-- The kinds of work that the quantum game counts. The game returns depth separately. -/
inductive QueryKind where
  /-- All classical signing requests across all users, including repeats and failures. -/
  | signingRequests
  /-- Classical signing requests for the user of the forgery only. -/
  | targetSigningRequests
  /-- The adversary's queries of `π` and `π⁻¹`: `width` slots in each of its rounds. -/
  | direct
  /-- The calls of `π` of key generation, for all users. -/
  | keygen
  /-- The calls of `π` made by all signers across all signing requests. -/
  | signer
  /-- The calls of `π` of the verification of the adversary's output. -/
  | verifier
deriving DecidableEq

/-- A count for each kind of work. -/
abbrev QueryCounts := QueryKind → ℕ

/-- The work of a run in the counting mode `countingMode`: the sum of its counts of the kinds in
`countingMode`. -/
def QueryCounts.work (counts : QueryCounts) (countingMode : Finset QueryKind) : ℕ :=
  ∑ kind ∈ countingMode, counts kind

variable {Seed PublicKey SecretKey Index Message Signature : Type}

/-- The signing oracle of the game: a user, a leaf index, and a message, answered classically by a
signature under the key of that user at that index, or by `none` if the signer gives up. -/
abbrev SigningOracle (numUsers : ℕ) (Index Message Signature : Type) : QuantumOracleSpec.{0, 0} :=
  classicalOracle (Fin numUsers × Index × Message) (Option Signature)

/-- An adversary against `numUsers` users: from their public keys, a quantum computation that
queries `π` and `π⁻¹` (`width` slots in parallel per round, choosing forward or inverse coherently)
and the classical signing oracle, and returns a user, a message, and a signature. -/
abbrev Adversary (numUsers width : ℕ) (PublicKey Index Message Signature : Type) :=
  (Fin numUsers → PublicKey) →
    QuantumOracleComp
      (QuantumPermutationOracles width + SigningOracle numUsers Index Message Signature)
      (Fin numUsers × Message × Signature)

/-- What a run of the game returns. -/
structure GameResult where
  /-- Whether the forgery verifies under the chosen user's public key, no index was requested twice
  for that user, and the signature is fresh. -/
  won : Bool
  /-- The number of rounds of parallel permutation queries by the adversary. -/
  depth : ℕ
  /-- The work of the run by kind. -/
  counts : QueryCounts

/-- Every signing request and its answer, in order, including repeats and failed requests. -/
abbrev SigningLog (numUsers : ℕ) (Index Message Signature : Type) :=
  List ((Fin numUsers × Index × Message) × Option Signature)

/-- No two signing requests for `user` in the log are at the same leaf index. -/
abbrev NoTargetIndexReused [DecidableEq Index] {numUsers : ℕ} (user : Fin numUsers)
    (log : SigningLog numUsers Index Message Signature) : Prop :=
  ((log.filter fun entry ↦ entry.1.1 = user).map fun entry ↦ entry.1.2.1).Nodup

/-- The quantum counterpart of running the adversary with `countedOracles` in `Model/SufCma.lean`.
Each signing request is logged, and the signer's calls of `π` are counted. The held register can
change type at each step, so `go` carries the signing log, the depth and the signer's calls through
the program explicitly. -/
noncomputable def runAdversary {numUsers width : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (secretKeys : Fin numUsers → SecretKey)
    (program : QuantumOracleComp
      (QuantumPermutationOracles width + SigningOracle numUsers Index Message Signature)
      (Fin numUsers × Message × Signature)) :
    QuantumOracleComp (QuantumRandomPermutationOracles width)
      ((Fin numUsers × Message × Signature) × SigningLog numUsers Index Message Signature × ℕ × ℕ) :=
  go program [] 0 0
where
  go : {A : QReg} →
      QComp (QuantumPermutationOracles width + SigningOracle numUsers Index Message Signature)
        A UnitRegister (Fin numUsers × Message × Signature) →
      SigningLog numUsers Index Message Signature → ℕ → ℕ →
      QComp (QuantumRandomPermutationOracles width) A UnitRegister
        ((Fin numUsers × Message × Signature) × SigningLog numUsers Index Message Signature × ℕ × ℕ)
    -- Return the forgery with the final log, depth and signer's calls.
    | _, .pure forgery, log, depth, signerCalls => .pure (forgery, log, depth, signerCalls)
    -- Local operations leave the log, depth and signer's calls unchanged.
    | _, .liftBind (.prim op) next, log, depth, signerCalls =>
        .liftBind (.prim op) fun resp ↦ go (next resp) log depth signerCalls
    -- Forward all `width` slots together as one round: the depth grows by one.
    | _, .liftBind (.query (.inl port) E ℓ) next, log, depth, signerCalls =>
        .liftBind (.query (.inl port) E ℓ) fun resp ↦ go (next resp) log (depth + 1) signerCalls
    -- Sign under the requested user's key at the requested index. Count the signer's
    -- calls to `π` and log the answer even when it is `none`.
    | _, .liftBind (.query (.inr req) _ ℓ) next, log, depth, signerCalls =>
        (runClassical (withQueryCost permutationCallCost
          (scheme.sign (secretKeys req.1) req.2.1 req.2.2))).bind fun signed ↦
          -- The signer leaves the register untouched. Relabel it without measuring it
          -- to give `next` the signing port's unit register paired with the workspace.
          (QComp.act (SubInstrument.relabel ℓ)).bind fun _ ↦
            go (next ⟨signed.1⟩) (log ++ [(req, signed.1)]) depth (signerCalls + signed.2)

/-- The game: for each user, sample a seed and generate a key pair, run the adversary on all public
keys with `runAdversary`, and verify the returned forgery under the chosen user's public key, all
over the same random permutation. A run that requested one leaf index twice for the forged user is
a loss; a new signature on a previously signed message still counts as a forgery. -/
noncomputable def forgeryGame [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    {numUsers : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (width : ℕ) (adversary : Adversary numUsers width PublicKey Index Message Signature) :
    QuantumOracleComp (QuantumRandomPermutationOracles width) GameResult := do
  -- Sample an independent seed and generate the key pair for each user, counting key generation's
  -- calls of `π`.
  let keys ← QComp.pi fun _ : Fin numUsers ↦ do
    let seed ← runProb scheme.sampleSeed
    runClassical (withQueryCost permutationCallCost (scheme.generateKeys seed))
  let publicKeys := fun user ↦ (keys user).1.1
  let secretKeys := fun user ↦ (keys user).1.2
  -- Run the adversary on all public keys, recording signing requests, the depth and the signer's
  -- calls of `π`.
  let ((user, message, signature), log, depth, signerCalls) ←
    runAdversary scheme secretKeys (adversary publicKeys)
  -- Verify the forgery under the chosen user's public key, counting the verifier's calls of `π`.
  let (verified, verifierCalls) ←
    runClassical (withQueryCost permutationCallCost
      (scheme.verify (publicKeys user) message signature))
  return {
    won := verified && decide (NoTargetIndexReused user log) &&
      decide (¬∃ entry ∈ log, entry.1.1 = user ∧ entry.1.2.2 = message ∧ entry.2 = some signature)
    depth := depth
    counts := fun kind ↦ match kind with
      | .direct => width * depth
      | .signingRequests => log.length
      | .targetSigningRequests => log.countP fun entry ↦ entry.1.1 = user
      | .keygen => ∑ user, (keys user).2
      | .signer => signerCalls
      | .verifier => verifierCalls }

/-- The advantage in the quantum random permutation model (QRPM).

The probability, over a uniform random permutation and independent user seeds, that the adversary
wins within both limits.
- Depth is at most `depth`.
- Work in `countingMode` is at most `q`.
-/
noncomputable def advantage [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    {numUsers : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (width depth : ℕ) (countingMode : Finset QueryKind) (q : ℕ)
    (adversary : Adversary numUsers width PublicKey Index Message Signature) : ℝ≥0∞ :=
  runWithRandomPermutation width (forgeryGame scheme width adversary)
    {r | r.won = true ∧ r.depth ≤ depth ∧ r.counts.work countingMode ≤ q}

/-- Strong unforgeability in the quantum random permutation model (QRPM).

For every number of users from `1` to `maxUsers` and every adversary making `width` parallel
superposition permutation queries per round, the adversary's `advantage` at depth at most
`depth` and work at most `q` in `countingMode` is at most `bound`.

With `maxUsers = 0` there is no number of users to bound, and every scheme satisfies the
definition. -/
def StronglyUnforgeable [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (maxUsers width depth : ℕ) (countingMode : Finset QueryKind)
    (q : ℕ) (bound : ℝ≥0∞) : Prop :=
  ∀ numUsers : ℕ, 1 ≤ numUsers → numUsers ≤ maxUsers →
  ∀ adversary : Adversary numUsers width PublicKey Index Message Signature,
    advantage scheme width depth countingMode q adversary ≤ bound

end leanXMSS.Model.Quantum
