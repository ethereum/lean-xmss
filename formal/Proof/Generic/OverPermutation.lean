module

public import Proof.Transfer.AdvBudget
public import Proof.Generic.WithHash

@[expose] public section

/-!
# The hash-query scheme over `π`

leanXMSS over `π` (`Proof/Generic/Definitions.lean`) is the hash-query scheme `schemeWithHash`
(`Proof/Generic/WithHash.lean`) with Keccak-256 answered by the sponge over `π`, its digest read as a
little-endian number (`keccakReading`), and SHAKE256 by the sponge over `π` read to the call's length,
read so too (`xofReading`): `RandomPermutationModel.scheme_eq`. How SHAKE256 is read in the two models,
over `π` and as a random oracle whose answer a call cuts to its length (`xofPrefix`), is
`xofReadingOf`, which the two-hash transfer takes.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanXMSS.Generic

open leanXMSS.HashSig

open leanXMSS.Model leanXMSS.Transfer.SufCma
open leanXMSS.Transfer (SchemeWithTwoHashes twoHashOverPermutation XofReading DigestBytes
  digestBytesEquivBitVec digestBytesEquivBitVec_apply uInt8EquivFin foldr_bytes_eq_sum
  keccak256OverPermutation shake256OverPermutation)

/-! ## The readings -/

/-- How a Keccak-256 digest is read: as a little-endian number. -/
def keccakReading : DigestBytes ≃ HashOutput := digestBytesEquivBitVec

/-- `n` bytes as a little-endian number of `8 n` bits: byte `i` is bits `8 i … 8 i + 7`. -/
def bytesEquivBitVec (n : ℕ) : Vector UInt8 n ≃ BitVec (8 * n) :=
  (arrayVectorEquivFin UInt8 n).trans <|
    (Equiv.arrowCongr (Equiv.refl _) uInt8EquivFin).trans <|
      finFunctionFinEquiv.trans <|
        (finCongr (show 256 ^ n = 2 ^ (8 * n) by rw [pow_mul]; norm_num)).trans
          ⟨BitVec.ofFin, BitVec.toFin, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem foldr_bytes_lt : ∀ l : List UInt8,
    l.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 < 256 ^ l.length
  | [] => by simp
  | b :: l => by
    have ih := foldr_bytes_lt l
    have hb := b.toNat_lt
    simp only [List.foldr_cons, List.length_cons, pow_succ]
    omega

theorem foldr_bytes_take : ∀ (l : List UInt8) (L : ℕ),
    (l.take L).foldr (fun b acc ↦ b.toNat + 256 * acc) 0 =
      l.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 % 256 ^ L
  | [], L => by simp
  | b :: l, 0 => by simp [Nat.mod_one]
  | b :: l, L + 1 => by
    have hb := b.toNat_lt
    simp only [List.take_succ_cons, List.foldr_cons, foldr_bytes_take l L, pow_succ]
    rw [Nat.mul_comm (256 ^ L) 256, Nat.mod_mul]
    have h1 : (b.toNat + 256 * List.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 l) % 256 = b.toNat := by
      omega
    have h2 : (b.toNat + 256 * List.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 l) / 256 =
        List.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 l := by
      omega
    rw [h1, h2]

theorem bytesEquivBitVec_toNat (n : ℕ) (d : Vector UInt8 n) :
    (bytesEquivBitVec n d).toNat = d.toList.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 := by
  have hval : (bytesEquivBitVec n d).toNat =
      ∑ i : Fin n, (d[(i : ℕ)]).toNat * 256 ^ (i : ℕ) := by
    change ((finFunctionFinEquiv
      (fun i : Fin n ↦ uInt8EquivFin (d[(i : ℕ)])) : Fin (256 ^ n)) : ℕ) = _
    rw [finFunctionFinEquiv_apply]
    rfl
  have hsum : ∑ i : Fin n, (d[(i : ℕ)]).toNat * 256 ^ (i : ℕ) =
      ∑ i ∈ Finset.range d.toList.length, (d.toList.getD i 0).toNat * 256 ^ i := by
    rw [Vector.length_toList,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ (d.toList.getD i 0).toNat * 256 ^ i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [List.getD_eq_getElem?_getD]
  rw [hval, hsum, foldr_bytes_eq_sum]

theorem xofPrefix_toNat (read : XofRead) (output : XofOutput) :
    (xofPrefix read output).toNat = output.toNat % 2 ^ (8 * read.bytes) := by
  rw [xofPrefix, BitVec.toNat_ofNat]
  refine Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) ?_)
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 8 read.bytes_le)

/-- How SHAKE256 is read in the two models: over the permutation as a little-endian number
(`xofReading`), with the random oracle as the prefix that a call reads of its answer (`xofPrefix`).
The two agree. -/
noncomputable def xofReadingOf : XofReading XofOutput XofRead 136 12 xofBytes where
  e₂ := bytesEquivBitVec xofBytes
  len := XofRead.bytes
  cut := xofPrefix
  rd := fun _ ↦ xofReading
  len_le := XofRead.bytes_le
  le_blocks := by decide
  rate_pos := by decide
  long_pos := by decide
  cut_eq := fun read w ↦ by
    apply BitVec.eq_of_toNat_eq
    have hpow : (256 : ℕ) ^ read.bytes = 2 ^ (8 * read.bytes) := by rw [pow_mul]; norm_num
    have hle : (256 : ℕ) ^ read.bytes ≤ 2 ^ (8 * xofBytes) := by
      rw [hpow]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 8 read.bytes_le)
    rw [xofPrefix_toNat]
    refine Eq.trans (congrArg (· % 2 ^ (8 * read.bytes))
      (bytesEquivBitVec_toNat xofBytes w)) ?_
    rw [xofReading, BitVec.toNat_ofNat, foldr_bytes_take, ← hpow]
    exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hle)).symm

/-! ## The combinators commute with a simulation -/

section Combinators

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
  (impl : QueryImpl spec (OracleComp spec'))

open Verification leanXMSS.HashSig.OverPermutation

theorem simulateQ_sequenceFin {α : Type} :
    ∀ {n : ℕ} (c : Fin n → OracleComp spec α),
      simulateQ impl (sequenceFin c) = sequenceFin fun i ↦ simulateQ impl (c i)
  | 0, c => by simp [sequenceFin]
  | n + 1, c => by
    simp only [sequenceFin, simulateQ_bind, simulateQ_pure]
    congr 1; funext head; rw [simulateQ_sequenceFin]

theorem simulateQ_walkChain {top : ℕ} (step : Fin top → Digest → OracleComp spec Digest) :
    ∀ (start steps : ℕ) (value : Digest),
      simulateQ impl (walkChain step start steps value) =
        walkChain (fun t v ↦ simulateQ impl (step t v)) start steps value
  | _, 0, _ => by simp [walkChain]
  | start, steps + 1, value => by
    simp only [walkChain, simulateQ_bind, simulateQ_walkChain]
    congr 1; funext previous; split <;> simp

theorem simulateQ_foldPath (node : ℕ → ℕ → HashInput → OracleComp spec Digest) (idx : ℕ)
    (path : ℕ → Digest) :
    ∀ (levels : ℕ) (value : Digest),
      simulateQ impl (foldPath node idx path levels value) =
        foldPath (fun l i x ↦ simulateQ impl (node l i x)) idx path levels value
  | 0, _ => by simp [foldPath]
  | l + 1, value => by
    simp only [foldPath, simulateQ_bind, simulateQ_foldPath]

theorem simulateQ_buildTree (kept : ℕ) (surrogate : ℕ → OracleComp spec Digest)
    (leaf : ℕ → OracleComp spec Digest)
    (node : ℕ → ℕ → HashInput → OracleComp spec Digest) :
    ∀ (level index : ℕ),
      simulateQ impl (buildTree kept surrogate leaf node level index) =
        buildTree kept (fun l ↦ simulateQ impl (surrogate l)) (fun i ↦ simulateQ impl (leaf i))
          (fun l i x ↦ simulateQ impl (node l i x)) level index
  | 0, _ => by simp only [buildTree]; split <;> rfl
  | l + 1, index => by
    simp only [buildTree]
    split
    · rfl
    · simp only [simulateQ_bind, simulateQ_buildTree]

end Combinators

/-! ## leanXMSS's algorithms -/

/-- The two hashes over `π`, read as leanXMSS reads them. -/
local notation "σ" => twoHashOverPermutation keccakReading XofRead.bytes (fun _ ↦ xofReading)

-- The elaborator would otherwise evaluate the digit sum of `Codeword.Valid` when it reduces a
-- `match` on a decoded digest.
attribute [local irreducible] Codeword.decode

namespace Verification

open leanXMSS.HashSig.OverPermutation

theorem simulateQ_oracleHashWithHash (input : HashInput) :
    simulateQ σ (oracleHashWithHash (m := OracleComp SchemeHashSpec) input) =
      keccakHash queryPermutation input := by
  change simulateQ σ (liftM (SchemeHashSpec.query (.inl input))) = _
  rw [simulateQ_spec_query]
  simp only [twoHashOverPermutation, keccak256OverPermutation, keccakHash, Functor.map_map,
    keccakReading]
  refine congrArg (· <$> leanXMSS.Keccak.keccak256With queryPermutation input)
    (funext fun digest ↦ ?_)
  simp only [digestBytesEquivBitVec_apply, leanXMSS.Keccak.Digest256.toBytes,
    Vector.toList]

theorem simulateQ_thWithHash (parameter : PublicParameter) (fields : AddressFields)
    (payload : HashInput) :
    simulateQ σ (thWithHash (m := OracleComp SchemeHashSpec) parameter fields payload) =
      th queryPermutation parameter fields payload := by
  simp only [thWithHash, th, simulateQ_bind, simulateQ_pure, simulateQ_oracleHashWithHash]

theorem simulateQ_tweakableHashWithHash (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    simulateQ σ (tweakableHashWithHash (m := OracleComp SchemeHashSpec) parameter domain payload) =
      tweakableHash queryPermutation parameter domain payload :=
  simulateQ_thWithHash _ _ _

theorem simulateQ_chainWalkWithHash (parameter : PublicParameter) (key : LeafIndex)
    (chainIdx : ChainIndex) (start steps : ℕ) (value : Digest) :
    simulateQ σ (chainWalkWithHash (m := OracleComp SchemeHashSpec) parameter key chainIdx start
      steps value) = chainWalk queryPermutation parameter key chainIdx start steps value := by
  simp only [chainWalkWithHash, chainWalk, simulateQ_walkChain, simulateQ_tweakableHashWithHash]

theorem simulateQ_recoverChainWithHash (parameter : PublicParameter) (key : LeafIndex)
    (chainIdx : ChainIndex) (digit : WinternitzDigit) (value : Digest) :
    simulateQ σ (recoverChainWithHash (m := OracleComp SchemeHashSpec) parameter key chainIdx digit
      value) = recoverChain queryPermutation parameter key chainIdx digit value :=
  simulateQ_chainWalkWithHash _ _ _ _ _ _

theorem simulateQ_leafHashWithHash (parameter : PublicParameter) (key : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    simulateQ σ (leafHashWithHash (m := OracleComp SchemeHashSpec) parameter key endpoints) =
      leafHash queryPermutation parameter key endpoints :=
  simulateQ_tweakableHashWithHash _ _ _

theorem simulateQ_messageDigestWithHash (parameter : PublicParameter) (root : Digest)
    (key : LeafIndex) (message : Message) (randomizer : Randomizer) :
    simulateQ σ (messageDigestWithHash (m := OracleComp SchemeHashSpec) parameter root key message
      randomizer) = messageDigest queryPermutation parameter root key message randomizer := by
  simp only [messageDigestWithHash, messageDigest, simulateQ_bind, simulateQ_pure,
    simulateQ_oracleHashWithHash]

theorem simulateQ_otsLeafWithHash (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (randomizer : Randomizer) (values : ChainIndex → Digest) :
    simulateQ σ (otsLeafWithHash (m := OracleComp SchemeHashSpec) parameter root key message
      randomizer values) = otsLeaf queryPermutation parameter root key message randomizer values := by
  simp only [otsLeafWithHash, otsLeaf, simulateQ_bind, simulateQ_messageDigestWithHash]
  congr 1; funext digest
  rcases Codeword.decode digest with _ | encoding
  · simp
  · simp only [simulateQ_bind, simulateQ_sequenceFin, simulateQ_recoverChainWithHash,
      simulateQ_leafHashWithHash, simulateQ_pure]

theorem simulateQ_treeFoldWithHash (parameter : PublicParameter) (key : LeafIndex)
    (path : Fin logLifetime → Digest) (levels : ℕ) (value : Digest) :
    simulateQ σ (treeFoldWithHash (m := OracleComp SchemeHashSpec) parameter key path levels
      value) = treeFold queryPermutation parameter key path levels value := by
  simp only [treeFoldWithHash, treeFold, simulateQ_foldPath, simulateQ_tweakableHashWithHash]

theorem simulateQ_verifyWithHash (publicKey : PublicKey) (message : Message)
    (signature : Signature) :
    simulateQ σ (verifyWithHash (m := OracleComp SchemeHashSpec) publicKey message signature) =
      verify queryPermutation publicKey message signature := by
  simp only [verifyWithHash, verify, simulateQ_bind, simulateQ_otsLeafWithHash]
  congr 1; funext leaf
  rcases leaf with _ | leaf
  · simp
  · simp only [simulateQ_bind, simulateQ_treeFoldWithHash, simulateQ_pure]

end Verification

namespace KeyGenerationAndSigning

open Verification leanXMSS.HashSig.OverPermutation

variable [Pruning]

theorem simulateQ_xofWithHash (input : HashInput) (read : XofRead) :
    simulateQ σ (xofWithHash (m := OracleComp SchemeHashSpec) input read) =
      xofHash queryPermutation input read := by
  change simulateQ σ (liftM (SchemeHashSpec.query (.inr (input, read)))) = _
  rw [simulateQ_spec_query]
  rfl

theorem simulateQ_deriveKeysWithHash (seed : MasterSeed) :
    simulateQ σ (deriveKeysWithHash (m := OracleComp SchemeHashSpec) seed) =
      deriveKeys queryPermutation seed := by
  simp only [deriveKeysWithHash, deriveKeys, simulateQ_bind, simulateQ_pure, simulateQ_xofWithHash]

theorem simulateQ_otsSecretsWithHash (parameter : PublicParameter) (key : LeafIndex)
    (seed : MasterSeed) :
    simulateQ σ (otsSecretsWithHash (m := OracleComp SchemeHashSpec) parameter key seed) =
      otsSecrets queryPermutation parameter key seed := by
  simp only [otsSecretsWithHash, otsSecrets, simulateQ_bind, simulateQ_pure, simulateQ_xofWithHash]

theorem simulateQ_oneTimePublicKeyWithHash (parameter : PublicParameter) (key : LeafIndex)
    (seed : MasterSeed) :
    simulateQ σ (oneTimePublicKeyWithHash (m := OracleComp SchemeHashSpec) parameter key seed) =
      oneTimePublicKey queryPermutation parameter key seed := by
  simp only [oneTimePublicKeyWithHash, oneTimePublicKey, simulateQ_bind, simulateQ_sequenceFin,
    simulateQ_otsSecretsWithHash, simulateQ_chainWalkWithHash]

theorem simulateQ_otsSignFromWithHash (parameter : PublicParameter) (root : Digest)
    (key : LeafIndex) (seed : MasterSeed) (message : Message) (base : Randomizer) :
    ∀ attempts trial : ℕ,
      simulateQ σ (otsSignFromWithHash (m := OracleComp SchemeHashSpec) parameter root key seed
        message base attempts trial) =
        otsSignFrom queryPermutation parameter root key seed message base attempts trial
  | 0, _ => by simp [otsSignFromWithHash, otsSignFrom]
  | attempts + 1, trial => by
    simp only [otsSignFromWithHash, otsSignFrom, simulateQ_bind, simulateQ_messageDigestWithHash]
    congr 1; funext digest
    rcases Codeword.decode digest with _ | encoding
    · exact simulateQ_otsSignFromWithHash parameter root key seed message base attempts _
    · simp only [simulateQ_bind, simulateQ_pure, simulateQ_otsSecretsWithHash,
        simulateQ_sequenceFin, simulateQ_chainWalkWithHash]

theorem simulateQ_otsSignWithHash (parameter : PublicParameter) (prfKey : PrfKey) (root : Digest)
    (key : LeafIndex) (seed : MasterSeed) (message : Message) :
    simulateQ σ (otsSignWithHash (m := OracleComp SchemeHashSpec) parameter prfKey root key seed
      message) = otsSign queryPermutation parameter prfKey root key seed message := by
  simp only [otsSignWithHash, otsSign, randomizerBaseWithHash, randomizerBaseOf, simulateQ_bind,
    simulateQ_oracleHashWithHash, simulateQ_otsSignFromWithHash, bind_assoc,
    pure_bind]

theorem simulateQ_surrogateWithHash (parameter : PublicParameter) (seed : MasterSeed)
    (level : ℕ) :
    simulateQ σ (surrogateWithHash (m := OracleComp SchemeHashSpec) parameter seed level) =
      surrogate queryPermutation parameter seed level := by
  simp only [surrogateWithHash, surrogate, simulateQ_bind, simulateQ_pure, simulateQ_xofWithHash]

theorem simulateQ_treeNodeWithHash (parameter : PublicParameter) (seed : MasterSeed)
    (level index : ℕ) :
    simulateQ σ (treeNodeWithHash (m := OracleComp SchemeHashSpec) parameter seed level index) =
      treeNode queryPermutation parameter seed level index := by
  simp only [treeNodeWithHash, treeNode, simulateQ_buildTree, simulateQ_bind,
    simulateQ_oneTimePublicKeyWithHash, simulateQ_leafHashWithHash,
    simulateQ_tweakableHashWithHash, simulateQ_surrogateWithHash]

theorem simulateQ_treePathWithHash (parameter : PublicParameter) (seed : MasterSeed)
    (key : LeafIndex) :
    simulateQ σ (treePathWithHash (m := OracleComp SchemeHashSpec) parameter seed key) =
      treePath queryPermutation parameter seed key := by
  simp only [treePathWithHash, treePath, simulateQ_sequenceFin, simulateQ_treeNodeWithHash]

theorem simulateQ_keygenFromSeedWithHash (seed : MasterSeed) :
    simulateQ σ (keygenFromSeedWithHash (m := OracleComp SchemeHashSpec) seed) =
      keygenFromSeed queryPermutation seed := by
  simp only [keygenFromSeedWithHash, keygenFromSeed, simulateQ_bind, simulateQ_pure,
    simulateQ_deriveKeysWithHash, simulateQ_treeNodeWithHash]

theorem simulateQ_signWithHash (secretKey : SecretKey) (index : LeafIndex) (message : Message) :
    simulateQ σ (signWithHash (m := OracleComp SchemeHashSpec) secretKey index message) =
      sign queryPermutation secretKey index message := by
  simp only [signWithHash, sign]
  split
  · simp
  simp only [simulateQ_bind, simulateQ_otsSignWithHash]
  congr 1; funext signed
  rcases signed with _ | ⟨randomizer, values⟩
  · simp
  · simp only [simulateQ_bind, simulateQ_pure, simulateQ_treePathWithHash]

end KeyGenerationAndSigning

namespace RandomPermutationModel

variable [Pruning]

/-- **The statement's leanXMSS is the hash-query scheme over `π`.** -/
theorem scheme_eq :
    sufCmaScheme =
      schemeWithHash.overPermutation keccakReading xofReadingOf.len xofReadingOf.rd := by
  simp only [sufCmaScheme, schemeWithHash, SchemeWithTwoHashes.overPermutation]
  congr 1
  · funext seed
    exact (KeyGenerationAndSigning.simulateQ_keygenFromSeedWithHash seed).symm
  · funext secretKey request
    exact (KeyGenerationAndSigning.simulateQ_signWithHash _ _ _).symm
  · funext publicKey forgery
    exact (Verification.simulateQ_verifyWithHash _ _ _).symm

/-- **leanXMSS in the random-permutation model, from the hash-query scheme over `π`.** -/
theorem advantageAtMost_of_overPermutation {bound : ℕ → ℝ≥0∞}
    (h : AdvantageAtMost
      (schemeWithHash.overPermutation keccakReading xofReadingOf.len xofReadingOf.rd) lifetime
      bound) :
    AdvantageAtMost sufCmaScheme lifetime bound := by
  rw [scheme_eq]
  exact h

end RandomPermutationModel

end leanXMSS.Generic

end
