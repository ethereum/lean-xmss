module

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

The game returns whether the adversary wins and a count for each kind of work of the run
(`QueryKind`). A counting mode is a set of kinds: the work of a run in that mode is the sum of its
counts of these kinds. Security in a mode bounds for every adversary the probability that it wins
with work at most `q` in that mode.

## External dependencies

Beyond `Model/Quantum/RandomPermutationModel.lean`, this module depends on:
- **VCVio**: `QuantumOracleSpec`, `QReg`, `QComp`, `QComp.act`, `QComp.pi`, `SubInstrument.relabel`.
- **Mathlib**: `ENNReal`, `Finset`, `Finset.sum`.
-/

@[expose] public section

open _root_.Quantum
open scoped ENNReal

namespace leanXMSS.Model.Quantum

/-- The kinds of work that the quantum game counts. -/
inductive QueryKind where
  /-- All classical signing requests across all users, including repeats and failures. -/
  | signingRequests
  /-- The adversary's quantum permutation rounds (each round evaluates `width` slots in parallel). -/
  | direct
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
  /-- The work of the run, for each kind; `signingRequests` is summed over all users. -/
  counts : QueryCounts

/-- Every signing request and its answer, in order, including repeats and failed requests. -/
abbrev SigningLog (numUsers : ℕ) (Index Message Signature : Type) :=
  List ((Fin numUsers × Index × Message) × Option Signature)

/-- No two signing requests for `user` in the log are at the same leaf index. -/
abbrev NoTargetIndexReused [DecidableEq Index] {numUsers : ℕ} (user : Fin numUsers)
    (log : SigningLog numUsers Index Message Signature) : Prop :=
  ((log.filter fun entry ↦ entry.1.1 = user).map fun entry ↦ entry.1.2.1).Nodup

/-- The quantum counterpart of running the adversary with `countedOracles` in `Model/SufCma.lean`.
The held register can change type at each step, so `go` carries the signing log and permutation
round count through the program explicitly. -/
noncomputable def runAdversary {numUsers width : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (secretKeys : Fin numUsers → SecretKey)
    (program : QuantumOracleComp
      (QuantumPermutationOracles width + SigningOracle numUsers Index Message Signature)
      (Fin numUsers × Message × Signature)) :
    QuantumOracleComp (QuantumRandomPermutationOracles width)
      ((Fin numUsers × Message × Signature) × SigningLog numUsers Index Message Signature × ℕ) :=
  go program [] 0
where
  go : {A : QReg} →
      QComp (QuantumPermutationOracles width + SigningOracle numUsers Index Message Signature)
        A UnitRegister (Fin numUsers × Message × Signature) →
      SigningLog numUsers Index Message Signature → ℕ →
      QComp (QuantumRandomPermutationOracles width) A UnitRegister
        ((Fin numUsers × Message × Signature) × SigningLog numUsers Index Message Signature × ℕ)
    -- Return the forgery with the final log and round count.
    | _, .pure forgery, log, rounds => .pure (forgery, log, rounds)
    -- Local operations leave the log and round count unchanged.
    | _, .liftBind (.prim op) next, log, rounds =>
        .liftBind (.prim op) fun resp ↦ go (next resp) log rounds
    -- Forward all `width` slots together and count one `direct` round.
    | _, .liftBind (.query (.inl port) E ℓ) next, log, rounds =>
        .liftBind (.query (.inl port) E ℓ) fun resp ↦ go (next resp) log (rounds + 1)
    -- Sign under the requested user's key at the requested index and log the answer even if `none`.
    | _, .liftBind (.query (.inr req) _ ℓ) next, log, rounds =>
        (runClassical (scheme.sign (secretKeys req.1) req.2.1 req.2.2)).bind fun answer ↦
          -- The signer leaves the register untouched. Relabel it without measuring it
          -- to give `next` the signing port's unit register paired with the workspace.
          (QComp.act (SubInstrument.relabel ℓ)).bind fun _ ↦
            go (next ⟨answer⟩) (log ++ [(req, answer)]) rounds

/-- The game: for each user, sample a seed and generate a key pair, run the adversary on all public
keys with `runAdversary`, and verify the returned forgery under the chosen user's public key, all
over the same random permutation. A run that requested one leaf index twice for the forged user is
a loss; a new signature on a previously signed message still counts as a forgery. -/
noncomputable def forgeryGame [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    {numUsers : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (width : ℕ) (adversary : Adversary numUsers width PublicKey Index Message Signature) :
    QuantumOracleComp (QuantumRandomPermutationOracles width) GameResult := do
  -- Sample an independent seed and generate the key pair for each user.
  let keys ← QComp.pi fun _ : Fin numUsers ↦ do
    let seed ← runProb scheme.sampleSeed
    runClassical (scheme.generateKeys seed)
  let publicKeys := fun user ↦ (keys user).1
  let secretKeys := fun user ↦ (keys user).2
  -- Run the adversary on all public keys, recording signing requests and permutation rounds.
  let ((user, message, signature), log, rounds) ←
    runAdversary scheme secretKeys (adversary publicKeys)
  -- Verify the forgery under the chosen user's public key.
  let verified ← runClassical (scheme.verify (publicKeys user) message signature)
  return {
    won := verified && decide (NoTargetIndexReused user log) &&
      decide (¬∃ entry ∈ log, entry.1.1 = user ∧ entry.1.2.2 = message ∧ entry.2 = some signature)
    counts := fun kind ↦ match kind with
      | .direct => rounds
      | .signingRequests => log.length }

/-- The probability that the adversary wins the game with work at most `q` in the counting mode
`countingMode`, over a uniform random permutation and independent user seeds. -/
noncomputable def advantage [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    {numUsers : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (width : ℕ) (countingMode : Finset QueryKind) (q : ℕ)
    (adversary : Adversary numUsers width PublicKey Index Message Signature) : ℝ≥0∞ :=
  runWithRandomPermutation width (forgeryGame scheme width adversary)
    {r | r.won = true ∧ r.counts.work countingMode ≤ q}

/-- Strong unforgeability for up to `maxUsers` users in the counting mode `countingMode`: for every
number of users from `1` to `maxUsers` and every adversary making `width` parallel coherent
permutation queries per round, the probability that the adversary wins with work at most `q` in
`countingMode` is at most `bound`. Work of a kind outside `countingMode` is not charged to `q`. With
`maxUsers = 0` there is no number of users to bound, and every scheme satisfies the definition. -/
def StronglyUnforgeable [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (maxUsers width : ℕ) (countingMode : Finset QueryKind)
    (q : ℕ) (bound : ℝ≥0∞) : Prop :=
  ∀ numUsers : ℕ, 1 ≤ numUsers → numUsers ≤ maxUsers →
  ∀ adversary : Adversary numUsers width PublicKey Index Message Signature,
    advantage scheme width countingMode q adversary ≤ bound

end leanXMSS.Model.Quantum
