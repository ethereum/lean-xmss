module

public import Proof.Transfer.CostCombinators
public import Proof.Generic.Definitions

@[expose] public section

/-!
# leanXMSS's worst-case permutation calls

Bounds on every path (`QueryCostAtMost`, in calls of `π`) of the proofs' leanXMSS over `π`:
key generation (`keygenFromSeed_cost`), the signer of one request, its randomizer grinding at the
cap of `2^32` trials included (`sign_cost`), and the verifier (`verify_cost`). Every tweakable hash
hashes at most `42 + 1600` bytes, so makes at most `13` calls (`th_cost`); a SHAKE256 call of the
scheme makes at most `12`. The bounds are crude, and only enter the sponges' term `Q² / 2^509` of
the transfer to the random-permutation model (`leanXMSS.Transfer.advantageAtMost_of_romBoundAdv`).
The exact costs of `Scheme/Spec.lean` are `Proof/Spec/Costs.lean`'s.
-/

open OracleComp OracleSpec
open leanXMSS.HashSig leanXMSS.HashSig.OverPermutation

namespace leanXMSS.Generic.Cost

open leanXMSS.Model leanXMSS.Transfer

-- Elaborating a combinator's bound at a literal size otherwise unfolds the combinator.
attribute [local irreducible] sequenceFin walkChain foldPath buildTree

open leanXMSS.Generic

/-! ## The combinators -/

section Combinators

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → ℕ}

theorem sequenceFin_cost {α : Type} (b : ℕ) :
    ∀ {n : ℕ} (c : Fin n → OracleComp spec α), (∀ i, QueryCostAtMost (c i) w b) →
      QueryCostAtMost (leanXMSS.HashSig.OverPermutation.sequenceFin c) w (n * b)
  | 0, c, _ => by
    simp only [leanXMSS.HashSig.OverPermutation.sequenceFin]
    exact isWeightBound_pure _ _ _
  | n + 1, c, h => by
    simp only [leanXMSS.HashSig.OverPermutation.sequenceFin]
    refine ((h 0).bind fun _ ↦ (sequenceFin_cost b (fun i : Fin n ↦ c i.succ)
      (fun i ↦ h i.succ)).bind fun _ ↦ isWeightBound_pure _ w 0).mono ?_
    rw [Nat.succ_mul]
    omega

theorem walkChain_cost {S : ℕ} (step : Fin S → leanXMSS.HashSig.Digest → OracleComp spec leanXMSS.HashSig.Digest)
    (b : ℕ) (h : ∀ t v, QueryCostAtMost (step t v) w b) :
    ∀ start steps v, QueryCostAtMost (leanXMSS.HashSig.OverPermutation.walkChain step start steps v) w (steps * b)
  | _, 0, v => by
    simp only [leanXMSS.HashSig.OverPermutation.walkChain]
    exact isWeightBound_pure _ _ _
  | start, steps + 1, v => by
    simp only [leanXMSS.HashSig.OverPermutation.walkChain]
    refine ((walkChain_cost step b h start steps v).bind fun prev ↦ ?_).mono
      (Q := steps * b + b) (by rw [Nat.succ_mul])
    split
    · exact h _ _
    · exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)

theorem foldPath_cost (node : ℕ → ℕ → leanXMSS.HashSig.HashInput → OracleComp spec leanXMSS.HashSig.Digest)
    (b : ℕ) (h : ∀ l j left right, QueryCostAtMost (node l j (leanXMSS.HashSig.OverPermutation.nodePayload left right)) w b)
    (leafIndex : ℕ) (sibling : ℕ → leanXMSS.HashSig.Digest) :
    ∀ levels v, QueryCostAtMost (leanXMSS.HashSig.OverPermutation.foldPath node leafIndex sibling levels v) w (levels * b)
  | 0, v => by
    simp only [leanXMSS.HashSig.OverPermutation.foldPath]
    exact isWeightBound_pure _ _ _
  | l + 1, v => by
    simp only [leanXMSS.HashSig.OverPermutation.foldPath]
    refine ((foldPath_cost node b h leafIndex sibling l v).bind fun _ ↦ ?_).mono
      (by rw [Nat.succ_mul])
    split
    · exact h _ _ _ _
    · exact h _ _ _ _

theorem buildTree_cost (kept : ℕ) (surrogate : ℕ → OracleComp spec leanXMSS.HashSig.Digest)
    (leaf : ℕ → OracleComp spec leanXMSS.HashSig.Digest)
    (node : ℕ → ℕ → leanXMSS.HashSig.HashInput → OracleComp spec leanXMSS.HashSig.Digest) (a b : ℕ)
    (hs : ∀ l, QueryCostAtMost (surrogate l) w a) (hl : ∀ i, QueryCostAtMost (leaf i) w a)
    (hn : ∀ l j left right, QueryCostAtMost (node l j (leanXMSS.HashSig.OverPermutation.nodePayload left right)) w b) :
    ∀ l j, QueryCostAtMost (leanXMSS.HashSig.OverPermutation.buildTree kept surrogate leaf node l j) w
      (2 ^ l * a + (2 ^ l - 1) * b)
  | 0, j => by
    simp only [leanXMSS.HashSig.OverPermutation.buildTree]
    split
    · simpa using hs 0
    · simpa using hl j
  | l + 1, j => by
    simp only [leanXMSS.HashSig.OverPermutation.buildTree]
    split
    · refine (hs (l + 1)).mono ?_
      have hp : 1 ≤ 2 ^ (l + 1) := Nat.one_le_two_pow
      nlinarith
    refine ((buildTree_cost kept surrogate leaf node a b hs hl hn l (2 * j)).bind fun _ ↦
      (buildTree_cost kept surrogate leaf node a b hs hl hn l (2 * j + 1)).bind fun _ ↦
        hn l j _ _).mono ?_
    have hp : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    rw [pow_succ]
    have e1 : (2 ^ l * 2 - 1) * b = (2 ^ l - 1) * b + (2 ^ l - 1) * b + b := by
      rw [← Nat.add_mul, ← Nat.succ_mul]
      congr 1
      omega
    rw [e1]
    ring_nf
    omega

end Combinators

/-! ## The two hashes -/

/-- **The hash `H` of `n` bytes makes `⌊n / 136⌋ + 1` permutation calls.** -/
theorem keccakHash_cost (d : HashInput) :
    QueryCostAtMost (keccakHash queryPermutation d) permutationCallCost (d.length / 136 + 1) :=
  isWeightBound_map _ (keccak256With_cost d)

/-- The hash of at most `136 · k + 135` bytes makes at most `k + 1` permutation calls. -/
theorem keccakHash_cost_le (d : HashInput) {k : ℕ} (h : d.length < 136 * (k + 1)) :
    QueryCostAtMost (keccakHash queryPermutation d) permutationCallCost (k + 1) :=
  (keccakHash_cost d).mono (by
    have : d.length / 136 < k + 1 := Nat.div_lt_of_lt_mul (by omega)
    omega)

/-- SHAKE256 of at most `135` bytes, read to at most `1600` bytes, makes at most `12` calls. -/
theorem xofHash_cost (d : HashInput) (read : XofRead) (h : d.length < 136) :
    QueryCostAtMost (xofHash queryPermutation d read) permutationCallCost 12 :=
  (isWeightBound_map _ (shake256With_cost d read.bytes)).mono (by
    have h1 : d.length / 136 = 0 := Nat.div_eq_of_lt h
    have h2 : (read.bytes - 1) / 136 ≤ 11 := by cases read <;> simp [XofRead.bytes, xofBytes]
    omega)

/-- The permutation calls of a tweakable hash, at most: `⌊(42 + 1600) / 136⌋ + 1`. -/
def thCost : ℕ := 13

theorem thInput_length (parameter : PublicParameter) (fields : AddressFields) (payload : HashInput) :
    (thInput parameter fields payload).length = 42 + payload.length := by
  simp [thInput, hasherInput, addressBytes, littleEndianBytes, bigEndianBytes]
  omega

theorem flatMap_bytes_length : ∀ l : List (BitVec (8 * 20)),
    (l.flatMap (littleEndianBytes 20)).length = 20 * l.length
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, List.length_append, flatMap_bytes_length l, List.length_cons]
    simp [littleEndianBytes]
    ring

theorem digestsPayload_length {n : ℕ} (d : Fin n → Digest) : (digestsPayload d).length = 20 * n := by
  show (List.flatMap (littleEndianBytes 20) (List.ofFn (d : Fin n → BitVec (8 * 20)))).length = 20 * n
  rw [flatMap_bytes_length]
  exact congrArg (20 * ·) List.length_ofFn

theorem th_cost (parameter : PublicParameter) (fields : AddressFields) (payload : HashInput)
    (h : payload.length ≤ 1600) :
    QueryCostAtMost (th queryPermutation parameter fields payload) permutationCallCost thCost := by
  unfold th
  exact ((keccakHash_cost_le _ (k := 12) (by rw [thInput_length]; omega)).bind fun _ ↦
    isWeightBound_pure _ _ 0).mono (by simp [thCost])

/-! ## The verifier -/

namespace Verification

open leanXMSS.Generic.Verification

theorem chainWalk_cost (parameter : PublicParameter) (key : LeafIndex) (chainIndex : ChainIndex)
    (start steps : ℕ) (v : Digest) :
    QueryCostAtMost (chainWalk queryPermutation parameter key chainIndex start steps v)
      permutationCallCost (steps * thCost) :=
  walkChain_cost _ thCost (fun _ _ ↦ th_cost _ _ _ (by simp [littleEndianBytes])) start steps v

theorem recoverChain_cost (parameter : PublicParameter) (key : LeafIndex) (chainIndex : ChainIndex)
    (digit : WinternitzDigit) (v : Digest) :
    QueryCostAtMost (recoverChain queryPermutation parameter key chainIndex digit v)
      permutationCallCost (3 * thCost) :=
  (chainWalk_cost _ _ _ _ _ _).mono (Nat.mul_le_mul_right _ (by simp [chainLength, winternitzBits]))

theorem leafHash_cost (parameter : PublicParameter) (key : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    QueryCostAtMost (leafHash queryPermutation parameter key endpoints) permutationCallCost
      thCost :=
  th_cost _ _ _ (by rw [digestsPayload_length]; simp [chainCount])

theorem messageDigest_cost (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (randomizer : Randomizer) :
    QueryCostAtMost (messageDigest queryPermutation parameter root key message randomizer)
      permutationCallCost 1 := by
  unfold messageDigest
  exact ((keccakHash_cost_le _ (k := 0) (by
    simp [digestInput, littleEndianBytes, bigEndianBytes, frame, context])).bind fun _ ↦
      isWeightBound_pure _ _ 0).mono le_rfl

/-- The calls of a one-time leaf's recovery. -/
def otsLeafCost : ℕ := 1 + chainCount * (3 * thCost) + thCost

theorem otsLeaf_cost (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (randomizer : Randomizer) (values : ChainIndex → Digest) :
    QueryCostAtMost (otsLeaf queryPermutation parameter root key message randomizer values)
      permutationCallCost otsLeafCost := by
  unfold otsLeaf
  refine ((messageDigest_cost parameter root key message randomizer).bind fun digest ↦ ?_).mono
    (Q := 1 + (chainCount * (3 * thCost) + thCost)) (by simp [otsLeafCost]; omega)
  split
  · exact ((sequenceFin_cost _ _ fun i ↦ recoverChain_cost _ _ _ _ _).bind fun endpoints ↦
      (leafHash_cost _ _ _).bind fun _ ↦ isWeightBound_pure _ _ 0).mono (by simp)
  · exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)

theorem treeFold_cost (parameter : PublicParameter) (key : LeafIndex)
    (path : Fin logLifetime → Digest) (levels : ℕ) (v : Digest) :
    QueryCostAtMost (treeFold queryPermutation parameter key path levels v)
      permutationCallCost (levels * thCost) :=
  foldPath_cost _ thCost (fun _ _ _ _ ↦ th_cost _ _ _ (by simp [nodePayload, littleEndianBytes]))
    _ _ levels v

/-- The verifier's calls. -/
def verifyCost : ℕ := otsLeafCost + logLifetime * thCost

theorem verify_cost (publicKey : PublicKey) (message : Message) (signature : Signature) :
    QueryCostAtMost (verify queryPermutation publicKey message signature) permutationCallCost
      verifyCost := by
  unfold verify
  refine ((otsLeaf_cost _ _ _ _ _ _).bind fun leaf ↦ ?_).mono
    (Q := otsLeafCost + logLifetime * thCost) le_rfl
  cases leaf with
  | none => exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)
  | some _ =>
    exact (QueryCostAtMost.bind (treeFold_cost _ _ _ _ _) fun _ ↦ isWeightBound_pure _ _ 0).mono
      (by simp)

end Verification

/-! ## Key generation and the signer -/

namespace KeyGenerationAndSigning

open leanXMSS.Generic.Verification leanXMSS.Generic.KeyGenerationAndSigning

variable [Pruning]

/-- The calls of a one-time key's secrets: one SHAKE256 call. -/
def otsSecretsCost : ℕ := 12

omit [Pruning] in
theorem otsSecrets_cost (parameter : PublicParameter) (key : LeafIndex) (seed : MasterSeed) :
    QueryCostAtMost (otsSecrets queryPermutation parameter key seed) permutationCallCost
      otsSecretsCost := by
  unfold otsSecrets
  exact ((xofHash_cost _ _ (by
    simp [secretsInput, thInput, hasherInput, addressBytes, littleEndianBytes, bigEndianBytes])).bind
      fun _ ↦ isWeightBound_pure _ _ 0).mono le_rfl

/-- The calls of a one-time public key. -/
def oneTimePublicKeyCost : ℕ := otsSecretsCost + chainCount * (3 * thCost)

omit [Pruning] in
theorem oneTimePublicKey_cost (parameter : PublicParameter) (key : LeafIndex) (seed : MasterSeed) :
    QueryCostAtMost (oneTimePublicKey queryPermutation parameter key seed)
      permutationCallCost oneTimePublicKeyCost := by
  unfold oneTimePublicKey
  exact (otsSecrets_cost _ _ _).bind fun _ ↦ sequenceFin_cost _ _ fun _ ↦
    (Verification.chainWalk_cost _ _ _ _ _ _).mono
      (Nat.mul_le_mul_right _ (by simp [chainLength, winternitzBits]))

/-- The calls of opening a one-time key once its digest is found. -/
def openCost : ℕ := otsSecretsCost + chainCount * (3 * thCost)

omit [Pruning] in
theorem otsSignFrom_cost (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (seed : MasterSeed) (message : Message) (randomizerBase : Randomizer) :
    ∀ attempts trial, QueryCostAtMost
      (otsSignFrom queryPermutation parameter root key seed message randomizerBase attempts trial)
      permutationCallCost (attempts + openCost)
  | 0, _ => by
    simp only [otsSignFrom]
    exact isWeightBound_pure _ _ _
  | attempts + 1, trial => by
    simp only [otsSignFrom]
    refine ((Verification.messageDigest_cost parameter root key message _).bind
      fun digest ↦ ?_).mono (Q := 1 + (attempts + openCost)) (by omega)
    split
    next encoding _ =>
      refine (QueryCostAtMost.bind (otsSecrets_cost _ _ _) fun _ ↦
        QueryCostAtMost.bind (sequenceFin_cost (3 * thCost) _ fun i ↦ ?_) fun _ ↦
          isWeightBound_pure _ _ 0).mono (by simp [openCost])
      · refine (Verification.chainWalk_cost _ _ _ _ _ _).mono (Nat.mul_le_mul_right _ ?_)
        have := (encoding i).isLt
        simp only [chainLength, winternitzBits] at this
        omega
    · exact otsSignFrom_cost parameter root key seed message randomizerBase attempts (trial + 1)

/-- The calls of a one-time signature: the randomizer base, the grinding at its cap, the opening. -/
def otsSignCost : ℕ := 1 + (randomizerAttemptLimit + openCost)

omit [Pruning] in
theorem otsSign_cost (parameter : PublicParameter) (prfKey : PrfKey) (root : Digest)
    (key : LeafIndex) (seed : MasterSeed) (message : Message) :
    QueryCostAtMost (otsSign queryPermutation parameter prfKey root key seed message)
      permutationCallCost otsSignCost := by
  unfold otsSign randomizerBaseOf
  exact (QueryCostAtMost.bind ((keccakHash_cost_le _ (k := 0) (by
    simp [randomizerInput, littleEndianBytes, bigEndianBytes, frame, context])).bind fun _ ↦
      isWeightBound_pure _ _ 0) fun _ ↦ otsSignFrom_cost _ _ _ _ _ _ _ _).mono le_rfl

/-- The calls of a tree node at level `32` or below, crudely. -/
def treeNodeCost : ℕ := 2 ^ logLifetime * (oneTimePublicKeyCost + thCost) +
  (2 ^ logLifetime - 1) * thCost

theorem treeNode_cost (parameter : PublicParameter) (seed : MasterSeed)
    (level index : ℕ) (hl : level ≤ logLifetime) :
    QueryCostAtMost (treeNode queryPermutation parameter seed level index)
      permutationCallCost treeNodeCost := by
  unfold treeNode
  refine (buildTree_cost _ _ _ _ (oneTimePublicKeyCost + thCost) thCost
    (fun _ ↦ ((xofHash_cost _ _ (by
      simp [surrogateInput, thInput, hasherInput, addressBytes, littleEndianBytes,
        bigEndianBytes])).bind fun _ ↦ isWeightBound_pure _ _ 0).mono (by
          simp [oneTimePublicKeyCost, otsSecretsCost, thCost]))
    (fun _ ↦ (oneTimePublicKey_cost _ _ _).bind fun _ ↦ Verification.leafHash_cost _ _ _)
    (fun _ _ _ _ ↦ th_cost _ _ _ (by simp [nodePayload, littleEndianBytes])) level index).mono ?_
  have hp : 2 ^ level ≤ 2 ^ logLifetime := Nat.pow_le_pow_right (by norm_num) hl
  unfold treeNodeCost
  gcongr

/-- The calls of an authentication path. -/
def treePathCost : ℕ := logLifetime * treeNodeCost

theorem treePath_cost (parameter : PublicParameter) (seed : MasterSeed) (key : LeafIndex) :
    QueryCostAtMost (treePath queryPermutation parameter seed key) permutationCallCost
      treePathCost :=
  sequenceFin_cost _ _ fun level ↦ treeNode_cost _ _ _ _ level.isLt.le

/-- Key generation's calls: the keys, then the tree. -/
def keygenCost : ℕ := 12 + treeNodeCost

theorem keygenFromSeed_cost (s : MasterSeed) :
    QueryCostAtMost (keygenFromSeed queryPermutation s) permutationCallCost keygenCost := by
  unfold keygenFromSeed deriveKeys
  simp only [bind_assoc, pure_bind]
  exact (QueryCostAtMost.bind (xofHash_cost _ _ (by
    simp [keysInput, keysTag, addressBytes, littleEndianBytes, bigEndianBytes])) fun _ ↦
    QueryCostAtMost.bind (treeNode_cost _ _ _ _ le_rfl) fun _ ↦ isWeightBound_pure _ _ 0).mono
      (by simp [keygenCost])

/-- A signing request's calls. -/
def signCost : ℕ := otsSignCost + treePathCost

theorem sign_cost (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message) :
    QueryCostAtMost (sign queryPermutation secretKey leafIndex message) permutationCallCost
      signCost := by
  unfold sign
  split
  · exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)
  refine ((otsSign_cost _ _ _ _ _ _).bind fun o ↦ ?_).mono (Q := otsSignCost + treePathCost) le_rfl
  rcases o with _ | ⟨_, _⟩
  · exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)
  · exact (QueryCostAtMost.bind (treePath_cost _ _ _) fun _ ↦ isWeightBound_pure _ _ 0).mono
      (by simp)

end KeyGenerationAndSigning

open KeyGenerationAndSigning Verification

variable [Pruning]

/-- The proofs' key generation (`leanXMSS.Generic.RandomPermutationModel.sufCmaScheme`). -/
theorem sufCmaScheme_generateKeys_cost (seed : MasterSeed) :
    QueryCostAtMost (RandomPermutationModel.sufCmaScheme.generateKeys seed) permutationCallCost
      keygenCost :=
  keygenFromSeed_cost seed

/-- The proofs' signer, on one request. -/
theorem sufCmaScheme_sign_cost (secretKey : SecretKey) (request : SigningRequest) :
    QueryCostAtMost (RandomPermutationModel.sufCmaScheme.sign secretKey request)
      permutationCallCost signCost :=
  sign_cost _ _ _

/-- The proofs' verifier. -/
theorem sufCmaScheme_verify_cost (publicKey : PublicKey) (forgery : Forgery) :
    QueryCostAtMost (RandomPermutationModel.sufCmaScheme.verify publicKey forgery)
      permutationCallCost verifyCost :=
  verify_cost _ _ _

end leanXMSS.Generic.Cost
