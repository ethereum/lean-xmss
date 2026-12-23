module

public import Model.Costs
public import Model.Quantum.RandomPermutationModel

/-!
# Strong unforgeability (SUF-CMA) against a quantum adversary

The SUF-CMA game of a stateful signature scheme in the quantum random permutation model (QRPM),
with `numUsers` users, each with a key generated from its own seed, the seeds sampled
independently; security bounds the adversary for every number of users from `1` to `maxUsers`.

The adversary gets every public key and can interleave two kinds of calls.
- Each parallel round queries `π` and `π⁻¹` on any number of slots. The adversary chooses the
  width classically for each round, using earlier outcomes. The direction in each slot can be
  in superposition.
- Each signing request names a user, a leaf index and a message, all classical.

A win requires a verifying signature, no repeated leaf index for the user of the forgery, and
a signature never returned for that user and message on this run.

The game records depth (the number of rounds) and every kind of work. The counting mode selects
which counts add up to work. The advantage also limits signing requests for the user of the
forgery and the total across all users, independently of the counting mode.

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
  /-- The adversary's queries of `π` and `π⁻¹`: one per slot, summed over all rounds. -/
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
queries `π` and `π⁻¹` (choosing the width of each round adaptively and each direction coherently)
and the classical signing oracle, and returns a user, a message, and a signature. -/
abbrev Adversary (numUsers : ℕ) (PublicKey Index Message Signature : Type) :=
  (Fin numUsers → PublicKey) →
    QuantumOracleComp
      (QuantumPermutationOracles + SigningOracle numUsers Index Message Signature)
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
change type at each step, so `go` carries the signing log, the depth, the total number of slots
queried over all rounds and the signer's calls through the program explicitly. -/
noncomputable def runAdversary {numUsers : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (secretKeys : Fin numUsers → SecretKey)
    (program : QuantumOracleComp
      (QuantumPermutationOracles + SigningOracle numUsers Index Message Signature)
      (Fin numUsers × Message × Signature)) :
    QuantumOracleComp QuantumRandomPermutationOracles
      ((Fin numUsers × Message × Signature) × SigningLog numUsers Index Message Signature × ℕ × ℕ × ℕ) :=
  go program [] 0 0 0
where
  go : {A : QReg} →
      QComp (QuantumPermutationOracles + SigningOracle numUsers Index Message Signature)
        A UnitRegister (Fin numUsers × Message × Signature) →
      SigningLog numUsers Index Message Signature → ℕ → ℕ → ℕ →
      QComp QuantumRandomPermutationOracles A UnitRegister
        ((Fin numUsers × Message × Signature) × SigningLog numUsers Index Message Signature × ℕ × ℕ × ℕ)
    -- Return the forgery with the final log, depth, total number of slots and signer's calls.
    | _, .pure forgery, log, depth, totalSlots, signerCalls =>
        .pure (forgery, log, depth, totalSlots, signerCalls)
    -- Local operations leave the log, depth, total number of slots and signer's calls unchanged.
    | _, .liftBind (.prim op) next, log, depth, totalSlots, signerCalls =>
        .liftBind (.prim op) fun resp ↦ go (next resp) log depth totalSlots signerCalls
    -- Forward a round of `width` slots: the depth grows by one and `totalSlots` by `width`.
    | _, .liftBind (.query (.inl width) E ℓ) next, log, depth, totalSlots, signerCalls =>
        .liftBind (.query (.inl width) E ℓ) fun resp ↦
          go (next resp) log (depth + 1) (totalSlots + width) signerCalls
    -- Sign under the requested user's key at the requested leaf, counting the signer's calls of `π`, and log the answer
    -- even when it is `none`.
    | _, .liftBind (.query (.inr req) _ ℓ) next, log, depth, totalSlots, signerCalls =>
        (runClassical (withQueryCost permutationCallCost
          (scheme.sign (secretKeys req.1) req.2.1 req.2.2))).bind fun signed ↦
          -- The signer leaves the register untouched. Relabel it without measuring it
          -- to give `next` the signing port's unit register paired with the workspace.
          (QComp.act (SubInstrument.relabel ℓ)).bind fun _ ↦
            go (next ⟨signed.1⟩) (log ++ [(req, signed.1)]) depth totalSlots
              (signerCalls + signed.2)

/-- The game: for each user, sample a seed and generate a key pair, run the adversary on all public
keys with `runAdversary`, and verify the returned forgery under the chosen user's public key, all
over the same random permutation. A run that requested one leaf index twice for the forged user is
a loss; a new signature on a previously signed message still counts as a forgery. -/
noncomputable def forgeryGame [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    {numUsers : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (adversary : Adversary numUsers PublicKey Index Message Signature) :
    QuantumOracleComp QuantumRandomPermutationOracles GameResult := do
  -- Sample an independent seed and generate the key pair for each user, counting key generation's
  -- calls of `π`.
  let keys ← QComp.pi fun _ : Fin numUsers ↦ do
    let seed ← runProb scheme.sampleSeed
    runClassical (withQueryCost permutationCallCost (scheme.generateKeys seed))
  let publicKeys := fun user ↦ (keys user).1.1
  let secretKeys := fun user ↦ (keys user).1.2
  -- Run the adversary on all public keys, recording signing requests, depth, total slots
  -- and the signer's calls of `π`.
  let ((user, message, signature), log, depth, totalSlots, signerCalls) ←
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
      | .direct => totalSlots
      | .signingRequests => log.length
      | .targetSigningRequests => log.countP fun entry ↦ entry.1.1 = user
      | .keygen => ∑ user, (keys user).2
      | .signer => signerCalls
      | .verifier => verifierCalls }

/-- The advantage in the quantum random permutation model (QRPM).

The probability, over a uniform random permutation and independent user seeds, that the adversary
wins the game within these limits.
- Depth at most `depth`.
- Work at most `q` in the counting mode `countingMode`. Work of a kind outside `countingMode` is
  not charged to `q`.
- At most `maxSignings` signing requests for the user of the forgery alone.
- At most `maxTotalSignings` signing requests across all users.
-/
noncomputable def advantage [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature] {numUsers : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (depth maxSignings maxTotalSignings : ℕ) (countingMode : Finset QueryKind) (q : ℕ)
    (adversary : Adversary numUsers PublicKey Index Message Signature) : ℝ≥0∞ :=
  runWithRandomPermutation (forgeryGame scheme adversary)
    {r | r.won = true ∧ r.depth ≤ depth ∧ r.counts.work countingMode ≤ q ∧
      r.counts .targetSigningRequests ≤ maxSignings ∧
      r.counts .signingRequests ≤ maxTotalSignings}

/-- Strong unforgeability in the quantum random permutation model (QRPM).

For every number of users from `1` to `maxUsers` and every adversary, the adversary's `advantage`
with the limits `depth`, `maxSignings`, `maxTotalSignings` and `q` (in `countingMode`) is at most
`bound`.

With `maxUsers = 0` there is no number of users to bound, and every scheme satisfies the
definition. -/
def StronglyUnforgeable [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)
    (maxUsers depth maxSignings maxTotalSignings : ℕ) (countingMode : Finset QueryKind)
    (q : ℕ) (bound : ℝ≥0∞) : Prop :=
  ∀ numUsers : ℕ, 1 ≤ numUsers → numUsers ≤ maxUsers →
  ∀ adversary : Adversary numUsers PublicKey Index Message Signature,
    advantage scheme depth maxSignings maxTotalSignings countingMode q adversary ≤ bound

end leanXMSS.Model.Quantum
