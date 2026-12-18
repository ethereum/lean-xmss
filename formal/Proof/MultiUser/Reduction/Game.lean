module

public import Proof.MultiUser.Unified.Oracle
public import Proof.MultiUser.Infrastructure.Program
public import Proof.MultiUser.Product
public import Proof.Generic.WithHash

@[expose] public section

/-!
# The multi-user game of `N` leanXMSS keys, with the secret keys behind two queries

A leanXMSS signature needs the secret key twice:

1. `askBase u e m`: the base randomizer `R0 = randomizerOf (H(SK.prf || P || M || BE_32(e)))`;
2. `askTail u e w`: once `otsScan` finds `(r, w)` using only the public key `(P, root)`, the
   chain values at positions `w i` and the Merkle authentication path of leaf `e`.

`play qH A pk` plays the `N`-user game with hash budget `qH` (counting the adversary's own hash
calls and those of the final verification together; beyond `qH`, hash calls return `default` and
set `over := true`). Exact repeat signing requests `(u, req)` are memoized, while any leaf-index
reuse for a user `u` marks `u` in `g.reused`.

`realImpl sk` answers `KeySpec N` with the real secret keys through `uHash`, and
`seededGame qH A seeds` generates the `N` key pairs from `seeds` and runs `play`.
-/

open OracleComp OracleSpec

namespace leanXMSS.MultiUser.Core

open leanXMSS.HashSig leanXMSS.Generic leanXMSS.Generic.Verification
  leanXMSS.Generic.KeyGenerationAndSigning leanXMSS.HashSig.OverPermutation

/-- The tail of a leanXMSS signature: chain values and Merkle authentication path. -/
abbrev SigTail := (ChainIndex → Digest) × (Fin logLifetime → Digest)

/-- The queries to the `N` secret keys: the base randomizer `R0` of `(u, e, m)`, and the
signature tail `(chainValues, authenticationPath)` of `(u, e, w)`. -/
abbrev KeySpec (N : ℕ) :=
  ((Fin N × LeafIndex × Message) →ₒ Randomizer) + ((Fin N × LeafIndex × Encoding) →ₒ SigTail)

/-- The unified-oracle world with the queries to the secret keys. -/
abbrev GameSpec (N : ℕ) := UWorld + KeySpec N

/-- The signing oracle of `N` users. -/
abbrev SignSpec (N : ℕ) := (Fin N × SigningRequest) →ₒ Option Signature

/-- An adversary against `N` users in the unified-oracle world. -/
abbrev Main (N : ℕ) :=
  (Fin N → PublicKey) → OracleComp (UWorld + SignSpec N) (Fin N × Forgery)

/-! ## Factoring `signWithHash` into `randomizerBase`, `otsScan`, and `signTail` -/

section Factor

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m] [HasQuery XofCallSpec m]

/-- Scan `base + trial, base + trial + 1, ...` for the first valid codeword, using only the public
key `(parameter, root)`. -/
def otsScan (parameter : PublicParameter) (root : Digest) (key : LeafIndex) (message : Message)
    (base : Randomizer) : ℕ → ℕ → m (Option (Randomizer × Encoding))
  | 0, _ => pure none
  | attempts + 1, trial => do
    let randomizer := base + BitVec.ofNat digestBits trial
    let digest ← messageDigestWithHash parameter root key message randomizer
    match Codeword.decode digest with
    | some w => pure (some (randomizer, w))
    | none => otsScan parameter root key message base attempts (trial + 1)

/-- The secret-key tail of a signature at leaf `key` for codeword `w`: chain values and path. -/
def signTail [Pruning] (sk : SecretKey) (key : LeafIndex) (w : Encoding) : m SigTail := do
  let secrets ← otsSecretsWithHash sk.parameter key sk.seed
  let values ← sequenceFin fun chainIdx =>
    chainWalkWithHash sk.parameter key chainIdx 0 (w chainIdx).val (secrets chainIdx)
  let path ← treePathWithHash sk.parameter sk.seed key
  return (values, path)

theorem otsSignFromWithHash_eq_scan [LawfulMonad m] (parameter : PublicParameter) (root : Digest)
    (key : LeafIndex) (seed : MasterSeed) (message : Message) (base : Randomizer) :
    ∀ attempts trial,
      otsSignFromWithHash (m := m) parameter root key seed message base attempts trial = (do
        let some (r, w) ← otsScan parameter root key message base attempts trial | return none
        let secrets ← otsSecretsWithHash parameter key seed
        let values ← sequenceFin fun chainIdx =>
          chainWalkWithHash parameter key chainIdx 0 (w chainIdx).val (secrets chainIdx)
        return some (r, values))
  | 0, _ => by simp [otsSignFromWithHash, otsScan]
  | attempts + 1, trial => by
    simp only [otsSignFromWithHash, otsScan, bind_assoc]
    refine bind_congr fun digest => ?_
    cases Codeword.decode digest with
    | none => exact otsSignFromWithHash_eq_scan parameter root key seed message base attempts (trial + 1)
    | some w => simp

/-- **The signer, factored.** Nothing from leaf index `2^b` on; below, `R0`, the public-key scan
`otsScan`, then `signTail`. -/
theorem signWithHash_eq_tail [Pruning] [LawfulMonad m] (sk : SecretKey) (key : LeafIndex)
    (message : Message) :
    signWithHash (m := m) sk key message =
      if 2 ^ keptHeight ≤ key.val then pure none else (do
      let base ← randomizerBaseWithHash sk.prfKey sk.parameter message key
      let some (r, w) ← otsScan sk.parameter sk.root key message base randomizerAttemptLimit 0
        | return none
      let tail ← signTail sk key w
      return some ⟨key, r, tail.1, tail.2⟩) := by
  unfold signWithHash
  split
  · rfl
  unfold otsSignWithHash signTail
  simp only [bind_assoc]
  refine bind_congr fun base => ?_
  rw [otsSignFromWithHash_eq_scan]
  simp only [bind_assoc]
  refine bind_congr fun found => ?_
  rcases found with _ | ⟨r, w⟩
  · simp
  · simp [bind_assoc]

end Factor

/-! ## The game -/

variable [Pruning] {N : ℕ}

/-- Ask the key oracle for the base randomizer `R0` of `(u, e, m)`. -/
def askBase (u : Fin N) (e : LeafIndex) (m : Message) : OracleComp (GameSpec N) Randomizer :=
  liftM ((GameSpec N).query (.inr (.inl (u, e, m))))

/-- Ask the key oracle for the signature tail of `(u, e, w)`. -/
def askTail (u : Fin N) (e : LeafIndex) (w : Encoding) : OracleComp (GameSpec N) SigTail :=
  liftM ((GameSpec N).query (.inr (.inr (u, e, w))))

/-- Lift a unified-oracle computation into `GameSpec N`. -/
def liftWorld {α : Type} (x : OracleComp UWorld α) : OracleComp (GameSpec N) α :=
  simulateQ (fun t => liftM ((GameSpec N).query (.inl t))) x

theorem simulateQ_liftWorld {α : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl (GameSpec N) m) (x : OracleComp UWorld α) :
    simulateQ impl (liftWorld x) = simulateQ (fun t => impl (.inl t)) x := by
  unfold liftWorld
  rw [simulateQ_comp]
  exact congrArg (fun h => simulateQ h x) (funext fun t => simulateQ_spec_query _ _)

/-- Sign `(e, m)` for user `u` under public key `pk` via `askBase`, `otsScan`, and `askTail`; nothing
from leaf index `2^b` on. -/
def signVia (pk : PublicKey) (u : Fin N) (e : LeafIndex) (m : Message) :
    OracleComp (GameSpec N) (Option (Signature × Encoding)) :=
  if 2 ^ keptHeight ≤ e.val then pure none else do
  let base ← askBase u e m
  let some (r, w) ← liftWorld (simulateQ uHash
      (otsScan (m := OracleComp SchemeHashSpec) pk.parameter pk.root e m base
        randomizerAttemptLimit 0))
    | return none
  let tail ← askTail u e w
  return some (⟨e, r, tail.1, tail.2⟩, w)

/-- State kept by `play`:
* `signed` — distinct signing requests answered so far with their answers;
* `reused` — users for which a leaf index was requested more than once;
* `opened` — `(u, e, w)` for each signature returned;
* `hashes` — count of adversary + verifier hash calls;
* `over` — whether the hash budget `qH` was exceeded. -/
structure GameState (N : ℕ) where
  signed : List ((Fin N × SigningRequest) × Option Signature) := []
  reused : List (Fin N) := []
  opened : List (Fin N × LeafIndex × Encoding) := []
  hashes : ℕ := 0
  over : Bool := false

/-- The memoized answer to a signing request, if already answered. -/
def GameState.answer (g : GameState N) (req : Fin N × SigningRequest) : Option (Option Signature) :=
  (g.signed.find? fun entry => decide (entry.1 = req)).map Prod.snd

/-- Whether user `u` has already been asked to sign at leaf index `e`. -/
def GameState.leafUsed (g : GameState N) (u : Fin N) (e : LeafIndex) : Bool :=
  g.signed.any fun entry => decide (entry.1.1 = u ∧ entry.1.2.leafIndex = e)

/-- The adversary's and verifier's unified-oracle queries, capped at `qH` hash calls. -/
def worldHandler (qH : ℕ) : QueryImpl UWorld (StateT (GameState N) (OracleComp (GameSpec N)))
  | .inl n => StateT.lift (liftM ((GameSpec N).query (.inl (.inl n))))
  | .inr x => StateT.mk fun g =>
    if g.hashes < qH then
      (fun y => (y, { g with hashes := g.hashes + 1 })) <$>
        (liftM ((GameSpec N).query (.inl (.inr x))) : OracleComp (GameSpec N) Rng)
    else pure (default, { g with over := true })

/-- Signing oracle handler: memoizes exact repeat requests `(u, req)`, marks `u` in `reused`
whenever leaf index `req.leafIndex` was already used for `u`, and delegates fresh requests to
`signVia`. -/
def signHandler (pk : Fin N → PublicKey) :
    QueryImpl (SignSpec N) (StateT (GameState N) (OracleComp (GameSpec N))) :=
  fun request => StateT.mk fun g =>
    let reused' := if g.leafUsed request.1 request.2.leafIndex then request.1 :: g.reused else g.reused
    match g.answer request with
    | some answer => pure (answer, { g with reused := reused' })
    | none =>
      (fun found => (found.map Prod.fst, { g with
          signed := g.signed ++ [(request, found.map Prod.fst)],
          reused := reused',
          opened := g.opened ++ (found.map fun s => (request.1, request.2.leafIndex, s.2)).toList })) <$>
        signVia (pk request.1) request.1 request.2.leafIndex request.2.message

/-- Verification of a forgery under a public key. -/
def verifyProg (pk : PublicKey) (f : Forgery) : OracleComp SchemeHashSpec Bool :=
  verifyWithHash (m := OracleComp SchemeHashSpec) pk f.message f.signature

/-- What `play` returns: the forgery, whether it verifies, and the final game state. -/
abbrev Outcome (N : ℕ) := ((Fin N × Forgery) × Bool) × GameState N

/-- The game of `N` keys with hash budget `qH`: run `A` on `pk`, then verify its forgery. -/
def play (qH : ℕ) (A : Main N) (pk : Fin N → PublicKey) : OracleComp (GameSpec N) (Outcome N) :=
  (do
    let forgery ← simulateQ (worldHandler (N := N) qH + signHandler pk) (A pk)
    let verified ← simulateQ (worldHandler (N := N) qH)
      (simulateQ uHash (verifyProg (pk forgery.1) forgery.2))
    return (forgery, verified) : StateT (GameState N) (OracleComp (GameSpec N)) _).run {}

/-- The game is won: the forgery verifies, the hash budget was not exceeded, the forgery's user
never reused a leaf index, and the signer never returned this forgery's signature for its message
at its signature's leaf index. -/
def Won (out : Outcome N) : Prop :=
  out.1.2 = true ∧ out.2.over = false ∧ out.1.1.1 ∉ out.2.reused ∧
    ¬∃ e ∈ out.2.signed,
      e.1 = (out.1.1.1, ⟨out.1.1.2.signature.leafIndex, out.1.1.2.message⟩) ∧
      e.2 = some out.1.1.2.signature

instance (out : Outcome N) : Decidable (Won out) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ ¬∃ e ∈ out.2.signed, _ ∧ _))

/-! ## The real secret-key implementation and `seededGame` -/

/-- Answer `GameSpec N` with the real secret keys `sk` through `uHash`. -/
def realImpl (sk : Fin N → SecretKey) : QueryImpl (GameSpec N) (OracleComp UWorld)
  | .inl t => liftM (UWorld.query t)
  | .inr (.inl (u, e, m)) =>
    simulateQ uHash
      (randomizerBaseWithHash (m := OracleComp SchemeHashSpec) (sk u).prfKey (sk u).parameter m e)
  | .inr (.inr (u, e, w)) =>
    simulateQ uHash (signTail (m := OracleComp SchemeHashSpec) (sk u) e w)

theorem simulateQ_realImpl_liftWorld {α : Type} (sk : Fin N → SecretKey)
    (x : OracleComp UWorld α) : simulateQ (realImpl sk) (liftWorld x) = x := by
  rw [simulateQ_liftWorld]
  have h : (fun t => realImpl sk (.inl t)) = QueryImpl.id' UWorld :=
    funext fun t => (QueryImpl.id'_apply t).symm
  rw [h]
  exact simulateQ_id' x

/-- The real game from `seeds`: generate the `N` key pairs, then run `play` under `realImpl`. -/
def seededGame (qH : ℕ) (A : Main N) (seeds : Fin N → MasterSeed) :
    OracleComp UWorld (Outcome N) := do
  let keys ← Fin.mOfFn N fun u =>
    simulateQ uHash (keygenFromSeedWithHash (m := OracleComp SchemeHashSpec) (seeds u))
  simulateQ (realImpl fun u => (keys u).2) (play qH A fun u => (keys u).1)

end leanXMSS.MultiUser.Core

end
