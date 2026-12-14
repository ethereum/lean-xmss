module

public import Proof.Pruned.Range
public import Proof.Generic.OverPermutation
public import Proof.Transfer.StatementGame
public import Proof.Rpm.Cost

@[expose] public section

/-!
# Pruned leanXMSS in the proofs' form

The pruned scheme for any leaf range `r : Spec.LeafRange`, both over a permutation `π`
(`keygenRange`, `signRange`, `sufCmaScheme`, `xmssScheme`) and over the two hash oracles
(`keygenRangeWithHash`, `signRangeWithHash`, `schemeWithHash`). Verification is unchanged
(`Generic.Verification.verify` / `verifyWithHash`).

Simulating `schemeWithHash r` over the sponges of `π` equals `sufCmaScheme r` (`scheme_eq`), and
its worst-case permutation call counts are bounded by the full scheme's `keygenCost`, `signCost`,
and `verifyCost` (`sufCmaScheme_generateKeys_cost`, `sufCmaScheme_sign_cost`,
`sufCmaScheme_verify_cost`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Pruned

open leanXMSS.Model leanXMSS.HashSig leanXMSS.HashSig.OverPermutation
open leanXMSS.Generic leanXMSS.Generic.Verification leanXMSS.Generic.KeyGenerationAndSigning
open leanXMSS.Transfer (SchemeWithTwoHashes twoHashOverPermutation isWeightBound_pure
  isWeightBound_map isWeightBound_query)
open leanXMSS.Transfer.SufCma
open leanXMSS.Spec (LeafRange)

attribute [local irreducible] sequenceFin

/-! ## Hash inputs for a leaf range -/

/-- `"leanXMSS" || 0^2 || BE_32(r.first) || BE_32(r.last)`, the 18 bytes in `keysInputRange r`. -/
def keysTagRange (r : LeafRange) : HashInput :=
  [0x6c, 0x65, 0x61, 0x6e, 0x58, 0x4d, 0x53, 0x53, 0, 0] ++
    bigEndianBytes 4 (BitVec.ofNat 32 r.first) ++
    bigEndianBytes 4 (BitVec.ofNat 32 r.last)

theorem length_keysTagRange (r : LeafRange) : (keysTagRange r).length = 18 := by
  simp [keysTagRange, bigEndianBytes]

/-- `keysTagRange r || A_keys || S`, the 72-byte SHAKE256 input of key generation for range `r`. -/
def keysInputRange (r : LeafRange) (seed : MasterSeed) : HashInput :=
  keysTagRange r ++ addressBytes (addressFields 9 0 0 0) ++ littleEndianBytes 32 seed

theorem length_keysInputRange (r : LeafRange) (seed : MasterSeed) :
    (keysInputRange r seed).length = 72 := by
  simp [keysInputRange, length_keysTagRange, addressBytes, bigEndianBytes, littleEndianBytes]

/-- `P || A_surrogate(0, level, node) || S`, the 72-byte SHAKE256 input of surrogate `(level, node)`. -/
def surrogateInput (parameter : PublicParameter) (level node : ℕ) (seed : MasterSeed) : HashInput :=
  thInput parameter (addressFields 8 0 level node) (littleEndianBytes 32 seed)

theorem length_surrogateInput (parameter : PublicParameter) (level node : ℕ) (seed : MasterSeed) :
    (surrogateInput parameter level node seed).length = 72 := by
  simp [surrogateInput, thInput, hasherInput, addressBytes, bigEndianBytes, littleEndianBytes]

/-! ## Pruned algorithms over a permutation `π` -/

section OverPerm

variable {m : Type → Type} [Monad m] (pi : KeccakState → m KeccakState)

/-- `P || SK.prf = SHAKE256(keysTagRange r || A_keys || S)` read to 50 bytes. -/
def deriveKeysRange (r : LeafRange) (seed : MasterSeed) : m (PublicParameter × PrfKey) := do
  let keys ← xofHash pi (keysInputRange r seed) .keys
  return (keyParameter keys, keyPrf keys)

/-- Surrogate node `(level, node)`: the first 18 bytes of `SHAKE256(P || A_surrogate(0, level, node) || S)`. -/
def surrogateNode (parameter : PublicParameter) (level node : ℕ) (seed : MasterSeed) : m Digest := do
  let output ← xofHash pi (surrogateInput parameter level node seed) .surrogate
  return secretOf 0 output

/-- Node `node` at level `level` of the pruned tree for leaf range `r`: active nodes recurse to
active leaves (`leafHash ∘ oneTimePublicKey`), while inactive nodes return their surrogate. -/
def treeNodeRange (r : LeafRange) (parameter : PublicParameter) (seed : MasterSeed) :
    ℕ → ℕ → m Digest
  | 0, node =>
      if ActiveNode r 0 node then do
        let key : LeafIndex := ⟨node % lifetime, Nat.mod_lt _ (by decide)⟩
        leafHash pi parameter key (← oneTimePublicKey pi parameter key seed)
      else surrogateNode pi parameter 0 node seed
  | level + 1, node =>
      if ActiveNode r (level + 1) node then do
        let left ← treeNodeRange r parameter seed level (2 * node)
        let right ← treeNodeRange r parameter seed level (2 * node + 1)
        tweakableHash pi parameter (.node (level + 1) node) (nodePayload left right)
      else surrogateNode pi parameter (level + 1) node seed

/-- The authentication path of leaf `key` in the pruned tree for range `r`. -/
def treePathRange (r : LeafRange) (parameter : PublicParameter) (seed : MasterSeed)
    (key : LeafIndex) : m (Fin logLifetime → Digest) :=
  sequenceFin fun level ↦
    treeNodeRange pi r parameter seed level.val (Nat.xor (key.val / 2 ^ level.val) 1)

/-- Key generation for leaf range `r`. -/
def keygenRange (r : LeafRange) (seed : MasterSeed) : m (PublicKey × Generic.SecretKey) := do
  let (parameter, prfKey) ← deriveKeysRange pi r seed
  let root ← treeNodeRange pi r parameter seed logLifetime 0
  return (⟨root, parameter⟩, ⟨seed, parameter, prfKey, root⟩)

/-- Signing for leaf range `r` at an active leaf index. -/
def signRange (r : LeafRange) (secretKey : Generic.SecretKey) (index : LeafIndex)
    (message : Message) : m (Option Generic.Signature) := do
  let some (randomizer, values) ← otsSign pi secretKey.parameter secretKey.prfKey secretKey.root
      index secretKey.seed message
    | return none
  let path ← treePathRange pi r secretKey.parameter secretKey.seed index
  return some ⟨randomizer, values, path⟩

end OverPerm

/-! ## Pruned algorithms over the two hash oracles -/

section WithHash

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m] [HasQuery XofCallSpec m]

def deriveKeysRangeWithHash (r : LeafRange) (seed : MasterSeed) : m (PublicParameter × PrfKey) := do
  let keys ← xofWithHash (keysInputRange r seed) .keys
  return (keyParameter keys, keyPrf keys)

def surrogateNodeWithHash (parameter : PublicParameter) (level node : ℕ) (seed : MasterSeed) :
    m Digest := do
  let output ← xofWithHash (surrogateInput parameter level node seed) .surrogate
  return secretOf 0 output

def treeNodeRangeWithHash (r : LeafRange) (parameter : PublicParameter) (seed : MasterSeed) :
    ℕ → ℕ → m Digest
  | 0, node =>
      if ActiveNode r 0 node then do
        let key : LeafIndex := ⟨node % lifetime, Nat.mod_lt _ (by decide)⟩
        leafHashWithHash parameter key (← oneTimePublicKeyWithHash parameter key seed)
      else surrogateNodeWithHash parameter 0 node seed
  | level + 1, node =>
      if ActiveNode r (level + 1) node then do
        let left ← treeNodeRangeWithHash r parameter seed level (2 * node)
        let right ← treeNodeRangeWithHash r parameter seed level (2 * node + 1)
        tweakableHashWithHash parameter (.node (level + 1) node) (nodePayload left right)
      else surrogateNodeWithHash parameter (level + 1) node seed

def treePathRangeWithHash (r : LeafRange) (parameter : PublicParameter) (seed : MasterSeed)
    (key : LeafIndex) : m (Fin logLifetime → Digest) :=
  sequenceFin fun level ↦
    treeNodeRangeWithHash r parameter seed level.val (Nat.xor (key.val / 2 ^ level.val) 1)

def keygenRangeWithHash (r : LeafRange) (seed : MasterSeed) : m (PublicKey × Generic.SecretKey) := do
  let (parameter, prfKey) ← deriveKeysRangeWithHash r seed
  let root ← treeNodeRangeWithHash r parameter seed logLifetime 0
  return (⟨root, parameter⟩, ⟨seed, parameter, prfKey, root⟩)

def signRangeWithHash (r : LeafRange) (secretKey : Generic.SecretKey) (index : LeafIndex)
    (message : Message) : m (Option Generic.Signature) := do
  let some (randomizer, values) ← otsSignWithHash secretKey.parameter secretKey.prfKey
      secretKey.root index secretKey.seed message
    | return none
  let path ← treePathRangeWithHash r secretKey.parameter secretKey.seed index
  return some ⟨randomizer, values, path⟩

end WithHash

/-! ## The pruned scheme in both models -/

/-- A signing request restricted to the active leaves of range `r`. -/
structure ActiveSigningRequest (r : LeafRange) where
  leafIndex : ActiveLeafIndex r
  message : Message
deriving DecidableEq

/-- The pruned scheme over the two hash oracles. -/
noncomputable def schemeWithHash (r : LeafRange) :
    SchemeWithTwoHashes HashOutput XofOutput XofRead MasterSeed PublicKey Generic.SecretKey
      (ActiveSigningRequest r) (Option Generic.Signature) Generic.Forgery where
  sample := sampleMasterSeed
  keygen seed := keygenRangeWithHash (m := OracleComp SchemeHashSpec) r seed
  sign sk req := signRangeWithHash (m := OracleComp SchemeHashSpec) r sk req.leafIndex.val req.message
  verify pk f := verifyWithHash (m := OracleComp SchemeHashSpec) pk f.leafIndex f.message f.signature
  win log f :=
    decide ((log.map (fun e ↦ e.1.leafIndex)).Nodup ∧
      ¬∃ entry ∈ log,
        entry.1.leafIndex.val = f.leafIndex ∧ entry.1.message = f.message ∧
          entry.2 = some f.signature)

/-- The pruned scheme over `π`, in the internal SUF-CMA game form. -/
noncomputable def sufCmaScheme (r : LeafRange) :
    leanXMSS.Transfer.SufCma.Scheme MasterSeed PublicKey Generic.SecretKey (ActiveSigningRequest r)
      (Option Generic.Signature) Generic.Forgery where
  sampleSeed := sampleMasterSeed
  generateKeys := keygenRange queryPermutation r
  sign sk req := signRange queryPermutation r sk req.leafIndex.val req.message
  verify pk f := verify queryPermutation pk f.leafIndex f.message f.signature
  winningCondition log f :=
    decide ((log.map (fun e ↦ e.1.leafIndex)).Nodup ∧
      ¬∃ entry ∈ log,
        entry.1.leafIndex.val = f.leafIndex ∧ entry.1.message = f.message ∧
          entry.2 = some f.signature)

/-- The pruned scheme over `π`, as a `Model.SignatureScheme` taking the active leaf range `r` at
key generation: signing is active on `ActiveLeaf r` and returns `none` outside it, while
verification accepts any leaf index. -/
noncomputable def xmssScheme :
    SignatureScheme MasterSeed LeafRange PublicKey (LeafRange × Generic.SecretKey)
      LeafIndex Message Generic.Signature where
  sampleSeed := sampleMasterSeed
  inRange r e := ActiveLeaf r e
  generateKeys s r := (fun p ↦ (p.1, (r, p.2))) <$> keygenRange queryPermutation r s
  sign sk e m := if ActiveLeaf sk.1 e then signRange queryPermutation sk.1 sk.2 e m else pure none
  verify pk e m sig := verify queryPermutation pk e m sig

/-! ## Equivalence over `π` -/

noncomputable abbrev permImpl :=
  twoHashOverPermutation keccakReading XofRead.bytes (fun _ ↦ xofReading)

theorem simulateQ_deriveKeysRange (r : LeafRange) (seed : MasterSeed) :
    simulateQ permImpl (deriveKeysRangeWithHash (m := OracleComp SchemeHashSpec) r seed) =
      deriveKeysRange queryPermutation r seed := by
  simp only [deriveKeysRangeWithHash, deriveKeysRange, simulateQ_bind, simulateQ_pure,
    KeyGenerationAndSigning.simulateQ_xofWithHash]

theorem simulateQ_surrogateNode (parameter : PublicParameter) (level node : ℕ) (seed : MasterSeed) :
    simulateQ permImpl (surrogateNodeWithHash (m := OracleComp SchemeHashSpec) parameter level node seed) =
      surrogateNode queryPermutation parameter level node seed := by
  simp only [surrogateNodeWithHash, surrogateNode, simulateQ_bind, simulateQ_pure,
    KeyGenerationAndSigning.simulateQ_xofWithHash]

theorem simulateQ_treeNodeRange (r : LeafRange) (parameter : PublicParameter) (seed : MasterSeed) :
    ∀ level node,
      simulateQ permImpl (treeNodeRangeWithHash (m := OracleComp SchemeHashSpec) r parameter seed level node) =
        treeNodeRange queryPermutation r parameter seed level node
  | 0, node => by
      simp only [treeNodeRangeWithHash, treeNodeRange]
      split_ifs
      · simp only [simulateQ_bind, KeyGenerationAndSigning.simulateQ_oneTimePublicKeyWithHash,
          Verification.simulateQ_leafHashWithHash]
      · exact simulateQ_surrogateNode parameter 0 node seed
  | level + 1, node => by
      simp only [treeNodeRangeWithHash, treeNodeRange]
      split_ifs
      · simp only [simulateQ_bind, simulateQ_treeNodeRange r parameter seed level,
          Verification.simulateQ_tweakableHashWithHash]
      · exact simulateQ_surrogateNode parameter (level + 1) node seed

theorem simulateQ_treePathRange (r : LeafRange) (parameter : PublicParameter) (seed : MasterSeed)
    (key : LeafIndex) :
    simulateQ permImpl (treePathRangeWithHash (m := OracleComp SchemeHashSpec) r parameter seed key) =
      treePathRange queryPermutation r parameter seed key := by
  rw [treePathRangeWithHash, treePathRange, simulateQ_sequenceFin]
  exact congrArg sequenceFin (funext fun l ↦ simulateQ_treeNodeRange r parameter seed l.val _)

theorem simulateQ_keygenRange (r : LeafRange) (seed : MasterSeed) :
    simulateQ permImpl (keygenRangeWithHash (m := OracleComp SchemeHashSpec) r seed) =
      keygenRange queryPermutation r seed := by
  simp only [keygenRangeWithHash, keygenRange, simulateQ_bind, simulateQ_pure,
    simulateQ_deriveKeysRange, simulateQ_treeNodeRange]

theorem simulateQ_signRange (r : LeafRange) (sk : Generic.SecretKey) (idx : LeafIndex)
    (m : Message) :
    simulateQ permImpl (signRangeWithHash (m := OracleComp SchemeHashSpec) r sk idx m) =
      signRange queryPermutation r sk idx m := by
  simp only [signRangeWithHash, signRange, simulateQ_bind,
    KeyGenerationAndSigning.simulateQ_otsSignWithHash]
  congr 1
  funext opt
  cases opt with
  | none => simp
  | some rv => simp only [simulateQ_bind, simulateQ_pure, simulateQ_treePathRange]

/-- Simulating `schemeWithHash r` over the sponges of `π` equals `sufCmaScheme r`. -/
theorem scheme_eq (r : LeafRange) :
    (schemeWithHash r).overPermutation keccakReading xofReadingOf.len xofReadingOf.rd =
      sufCmaScheme r := by
  unfold SchemeWithTwoHashes.overPermutation schemeWithHash sufCmaScheme
  congr 1
  · funext seed; exact simulateQ_keygenRange r seed
  · funext sk req; exact simulateQ_signRange r sk req.leafIndex.val req.message
  · funext pk f; exact Verification.simulateQ_verifyWithHash pk f.leafIndex f.message f.signature

theorem advantageAtMost_of_overPermutation (r : LeafRange) {N : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : AdvantageAtMost
      ((schemeWithHash r).overPermutation keccakReading xofReadingOf.len xofReadingOf.rd) N bound) :
    AdvantageAtMost (sufCmaScheme r) N bound :=
  scheme_eq r ▸ h

/-- Translate a full-index adversary's queries into active-range queries, answering inactive
signing requests locally with `none`. -/
def filterActiveImpl (r : LeafRange) :
    QueryImpl (RandomPermutationOracles + SigningOracle LeafIndex Message Generic.Signature)
      (OracleComp (RandomPermutationOracles + (ActiveSigningRequest r →ₒ Option Generic.Signature)))
  | .inl t => liftM ((RandomPermutationOracles +
      (ActiveSigningRequest r →ₒ Option Generic.Signature)).query (.inl t))
  | .inr req =>
      if h : ActiveLeaf r req.1 then
        liftM ((RandomPermutationOracles +
          (ActiveSigningRequest r →ₒ Option Generic.Signature)).query (.inr ⟨⟨req.1, h⟩, req.2⟩))
      else pure none

/-- Filter a full-index signing transcript to its active-range entries. -/
def filterActiveLog (r : LeafRange) :
    QueryLog (SigningOracle LeafIndex Message Generic.Signature) →
      QueryLog (ActiveSigningRequest r →ₒ Option Generic.Signature)
  | [] => []
  | ⟨req, ans⟩ :: rest =>
      if h : ActiveLeaf r req.1 then ⟨⟨⟨req.1, h⟩, req.2⟩, ans⟩ :: filterActiveLog r rest
      else filterActiveLog r rest

private theorem phase_filterActive (r : LeafRange) (sk : Generic.SecretKey) {α : Type}
    (oa : OracleComp (RandomPermutationOracles + SigningOracle LeafIndex Message Generic.Signature) α) :
    phase ((sufCmaScheme r).sign sk) (simulateQ (filterActiveImpl r) oa) =
      (fun z ↦ (z.1, filterActiveLog r z.2)) <$>
        phase (fun req ↦ xmssScheme.sign (r, sk) req.1 req.2) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [phase_pure, filterActiveLog]
  | query_bind t k ih =>
      rcases t with t | req
      · have hR : simulateQ (filterActiveImpl r)
            (liftM ((RandomPermutationOracles +
              SigningOracle LeafIndex Message Generic.Signature).query (.inl t)) >>= k) =
            liftM ((RandomPermutationOracles +
              (ActiveSigningRequest r →ₒ Option Generic.Signature)).query (.inl t)) >>= fun u ↦
              simulateQ (filterActiveImpl r) (k u) := by
          rw [simulateQ_bind, simulateQ_spec_query]; rfl
        rw [hR, phase_query_bind_inl, phase_query_bind_inl, map_bind]
        exact bind_congr fun u ↦ ih u
      · rw [simulateQ_bind, simulateQ_spec_query]
        change phase ((sufCmaScheme r).sign sk)
          ((if h : ActiveLeaf r req.1 then
              liftM ((RandomPermutationOracles +
                (ActiveSigningRequest r →ₒ Option Generic.Signature)).query (.inr ⟨⟨req.1, h⟩, req.2⟩))
            else pure none) >>= fun u ↦ simulateQ (filterActiveImpl r) (k u)) = _
        rw [phase_query_bind_inr]
        dsimp only [xmssScheme]
        split_ifs with hact
        · rw [phase_query_bind_inr, map_bind]
          refine bind_congr fun u ↦ ?_
          rw [ih u, Functor.map_map, Functor.map_map]
          congr 1; funext z
          simp [filterActiveLog, hact]
        · rw [pure_bind, pure_bind, Functor.map_map, ih none]
          congr 1; funext z
          simp [filterActiveLog, hact]

private theorem filterActiveLog_sublist (r : LeafRange)
    (L : QueryLog (SigningOracle LeafIndex Message Generic.Signature)) :
    ((filterActiveLog r L).map fun e ↦ e.1.leafIndex.val).Sublist (L.map fun e ↦ e.1.1) := by
  induction L with
  | nil => simp [filterActiveLog]
  | cons hd tl ih =>
      obtain ⟨req, ans⟩ := hd
      simp only [filterActiveLog, List.map_cons]
      split_ifs with hact
      · exact ih.cons_cons _
      · exact ih.cons _

private theorem mem_of_mem_filterActiveLog (r : LeafRange)
    {L : QueryLog (SigningOracle LeafIndex Message Generic.Signature)}
    {e : (_ : ActiveSigningRequest r) × Option Generic.Signature}
    (he : e ∈ filterActiveLog r L) :
    ⟨(e.1.leafIndex.val, e.1.message), e.2⟩ ∈ L := by
  induction L with
  | nil => simp [filterActiveLog] at he
  | cons hd tl ih =>
      obtain ⟨req, ans⟩ := hd
      simp only [filterActiveLog] at he
      split_ifs at he with hact
      · rcases List.mem_cons.mp he with rfl | htl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih htl)
      · exact List.mem_cons_of_mem _ (ih he)

private theorem filterActiveLog_win (r : LeafRange)
    (L : QueryLog (SigningOracle LeafIndex Message Generic.Signature))
    (f : LeafIndex × Message × Generic.Signature)
    (h : (xmssScheme.toSufCma r).winningCondition L f = true) :
    (sufCmaScheme r).winningCondition (filterActiveLog r L) ⟨f.1, f.2.1, f.2.2⟩ = true := by
  simp only [SignatureScheme.toSufCma, NoIndexReused, decide_eq_true_eq] at h
  simp only [sufCmaScheme, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · have hnodup : ((filterActiveLog r L).map fun e ↦ e.1.leafIndex.val).Nodup :=
      h.1.sublist (filterActiveLog_sublist r L)
    rw [show ((filterActiveLog r L).map fun e ↦ e.1.leafIndex.val) =
        ((filterActiveLog r L).map fun e ↦ e.1.leafIndex).map Subtype.val by
      rw [List.map_map]; rfl] at hnodup
    exact List.Nodup.of_map Subtype.val hnodup
  · rintro ⟨entry, hentry, hidx, hmsg, hsig⟩
    have hmem := mem_of_mem_filterActiveLog r hentry
    exact h.2 ⟨_, hmem, Prod.ext hidx hmsg, hsig⟩

/-- A bound on `sufCmaScheme r` is a bound on `xmssScheme.toSufCma r` (over all `2^32` leaf
indices, both active and pruned). -/
theorem advantageAtMost_xmssScheme (r : LeafRange) {N : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : AdvantageAtMost (sufCmaScheme r) N bound) :
    AdvantageAtMost (xmssScheme.toSufCma r) N bound := by
  intro q adversary hq hn
  let liftAdv : PublicKey →
      OracleComp (RandomPermutationOracles + (ActiveSigningRequest r →ₒ Option Generic.Signature))
        Generic.Forgery :=
    fun pk ↦ (fun f ↦ ⟨f.1, f.2.1, f.2.2⟩) <$> simulateQ (filterActiveImpl r) (adversary pk)
  have hle : Pr{let b ← runWithRandomPermutation (forgeryGame (xmssScheme.toSufCma r) adversary)}[b = true] ≤
      Pr{let b ← runWithRandomPermutation (forgeryGame (sufCmaScheme r) liftAdv)}[b = true] := by
    refine prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦ ?_
    rw [forgeryGame_eq, forgeryGame_eq]
    simp only [simulateQ_bind]
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun seed ↦ ?_
    simp only [SignatureScheme.toSufCma, xmssScheme, sufCmaScheme, simulateQ_map, bind_map_left]
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun keys ↦ ?_
    dsimp only [liftAdv]
    have hfilt := phase_filterActive r keys.2 (adversary keys.1)
    dsimp only [sufCmaScheme, xmssScheme] at hfilt
    rw [phase_map, hfilt, Functor.map_map, simulateQ_map, bind_map_left]
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun z ↦ ?_
    simp only [simulateQ_pure, prEvent_bind_eq_tsum]
    refine tsum_le_tsum fun v ↦ mul_le_mul' le_rfl ?_
    simp only [prEvent_pure, Bool.and_eq_true]
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 ⟨filterActiveLog_win r z.2 z.1 h1.1, h1.2⟩).elim
    · exact zero_le
    · exact le_rfl
  refine hle.trans (h q liftAdv ?_ ?_)
  · intro pk
    refine isWeightBound_map _ (queryCostAtMost_simulateQ _ _ _ (fun t ↦ ?_) (hq pk))
    rcases t with t | req
    · exact isWeightBound_query _ _
    · dsimp only [filterActiveImpl, adversaryPermutationCost]
      split_ifs
      · exact isWeightBound_query _ _
      · exact isWeightBound_pure _ _ 0
  · intro pk
    refine isWeightBound_map _ (queryCostAtMost_simulateQ _ _ _ (fun t ↦ ?_) (hn pk))
    rcases t with t | req
    · exact isWeightBound_query _ _
    · dsimp only [filterActiveImpl, signingRequestCost]
      split_ifs
      · exact isWeightBound_query _ _
      · exact (isWeightBound_pure _ _ 0).mono (Nat.zero_le _)

/-! ## Worst-case permutation call costs -/

open Generic.Cost Generic.Cost.Verification Generic.Cost.KeyGenerationAndSigning

theorem deriveKeysRange_cost (r : LeafRange) (seed : MasterSeed) :
    QueryCostAtMost (deriveKeysRange queryPermutation r seed) permutationCallCost 10 :=
  ((xofHash_cost (keysInputRange r seed) .keys (by rw [length_keysInputRange]; decide)).bind
    fun _ ↦ isWeightBound_pure _ _ 0).mono (by omega)

theorem surrogateNode_cost (parameter : PublicParameter) (level node : ℕ) (seed : MasterSeed) :
    QueryCostAtMost (surrogateNode queryPermutation parameter level node seed) permutationCallCost 10 :=
  ((xofHash_cost (surrogateInput parameter level node seed) .surrogate
    (by rw [length_surrogateInput]; decide)).bind fun _ ↦ isWeightBound_pure _ _ 0).mono (by omega)

theorem treeNodeRange_cost (r : LeafRange) (parameter : PublicParameter) (seed : MasterSeed) :
    ∀ level node,
      QueryCostAtMost (treeNodeRange queryPermutation r parameter seed level node)
        permutationCallCost (2 ^ level * (oneTimePublicKeyCost + thCost) + (2 ^ level - 1) * thCost)
  | 0, node => by
      simp only [treeNodeRange]
      split_ifs
      · refine ((oneTimePublicKey_cost parameter _ seed).bind fun ends ↦
          leafHash_cost parameter _ ends).mono ?_
        omega
      · refine (surrogateNode_cost parameter 0 node seed).mono ?_
        simp [oneTimePublicKeyCost, otsSecretsCost, thCost]
  | level + 1, node => by
      simp only [treeNodeRange]
      split_ifs
      · refine ((treeNodeRange_cost r parameter seed level (2 * node)).bind fun _ ↦
          (treeNodeRange_cost r parameter seed level (2 * node + 1)).bind fun _ ↦
            th_cost parameter _ _ (by simp [nodePayload, littleEndianBytes])).mono ?_
        have hp : 1 ≤ 2 ^ level := Nat.one_le_two_pow
        rw [pow_succ]
        have e1 : (2 ^ level * 2 - 1) * thCost = (2 ^ level - 1) * thCost + (2 ^ level - 1) * thCost + thCost := by
          rw [← Nat.add_mul, ← Nat.succ_mul]
          congr 1
          omega
        rw [e1]
        ring_nf
        omega
      · refine (surrogateNode_cost parameter (level + 1) node seed).mono ?_
        have hp : 1 ≤ 2 ^ (level + 1) := Nat.one_le_two_pow
        have h10 : 10 ≤ oneTimePublicKeyCost + thCost := by
          simp [oneTimePublicKeyCost, otsSecretsCost, thCost]
        have : 10 ≤ 2 ^ (level + 1) * (oneTimePublicKeyCost + thCost) :=
          h10.trans (Nat.le_mul_of_pos_left _ hp)
        omega

theorem treePathRange_cost (r : LeafRange) (parameter : PublicParameter) (seed : MasterSeed)
    (key : LeafIndex) :
    QueryCostAtMost (treePathRange queryPermutation r parameter seed key) permutationCallCost
      treePathCost := by
  unfold treePathRange treePathCost
  refine sequenceFin_cost treeNodeCost _ (fun level ↦ ?_)
  refine (treeNodeRange_cost r parameter seed level.val _).mono ?_
  have hle : 2 ^ level.val ≤ 2 ^ logLifetime := Nat.pow_le_pow_right (by decide) level.isLt.le
  unfold treeNodeCost
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hle)
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hle 1))

theorem keygenRange_cost (r : LeafRange) (seed : MasterSeed) :
    QueryCostAtMost (keygenRange queryPermutation r seed) permutationCallCost keygenCost := by
  unfold keygenRange keygenCost treeNodeCost
  refine ((deriveKeysRange_cost r seed).bind fun kp ↦
    (treeNodeRange_cost r kp.1 seed logLifetime 0).bind fun _ ↦
      isWeightBound_pure _ _ 0).mono ?_
  omega

theorem signRange_cost (r : LeafRange) (sk : Generic.SecretKey) (idx : LeafIndex) (m : Message) :
    QueryCostAtMost (signRange queryPermutation r sk idx m) permutationCallCost signCost := by
  unfold signRange signCost
  refine ((otsSign_cost sk.parameter sk.prfKey sk.root idx sk.seed m).bind (b := treePathCost)
    fun opt ↦ ?_).mono (by omega)
  cases opt with
  | none => exact (isWeightBound_pure _ _ 0).mono (Nat.zero_le _)
  | some _ =>
      exact ((treePathRange_cost r sk.parameter sk.seed idx).bind fun _ ↦
        isWeightBound_pure _ _ 0).mono (by omega)

theorem sufCmaScheme_generateKeys_cost (r : LeafRange) (seed : MasterSeed) :
    QueryCostAtMost ((sufCmaScheme r).generateKeys seed) permutationCallCost keygenCost :=
  keygenRange_cost r seed

theorem sufCmaScheme_sign_cost (r : LeafRange) (sk : Generic.SecretKey)
    (req : ActiveSigningRequest r) :
    QueryCostAtMost ((sufCmaScheme r).sign sk req) permutationCallCost signCost :=
  signRange_cost r sk req.leafIndex.val req.message

theorem sufCmaScheme_verify_cost (r : LeafRange) (pk : PublicKey) (f : Generic.Forgery) :
    QueryCostAtMost ((sufCmaScheme r).verify pk f) permutationCallCost verifyCost :=
  verify_cost pk f.leafIndex f.message f.signature

end leanXMSS.Pruned
