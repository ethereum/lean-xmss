module

public import Proof.SecondLane.FreshTarget
import all Init.Data.Sum.Basic

section

@[expose] public section

/-!
# Hash inputs determine their domain and payload

The byte layout of a tweakable hash input is injective: equal inputs under one parameter have the
same domain (`domain_eq_of_tweakableHashInput_eq`, through the address fields `hashDomainFields`)
and the same payload (`payload_eq_of_tweakableHashInput_eq`), and the leaf and node payloads are
injective. The digest's input is injective in its leaf index, message and randomizer
(`encodingInput_eq_iff`).
-/

open OracleSpec

namespace leanXMSS.Security

def hashDomainTag : HashDomain → Nat
  | .chain .. => 0
  | .leaf .. => 1
  | .merkle .. => 2

/-- The key pair and the two words of a domain, as naturals. -/
def hashDomainNats : HashDomain → Nat × Nat × Nat
  | .chain leafIndex chain step => (leafIndex, chain, step)
  | .leaf leafIndex => (leafIndex, 0, 0)
  | .merkle level node => (0, level.val + 1, node)

@[simp]
theorem length_bytesLE (byteCount : Nat) (value : BitVec (8 * byteCount)) :
    (bytesLE byteCount value).length = byteCount := by
  simp [bytesLE]

@[simp]
theorem length_bytesBE (byteCount : Nat) (value : BitVec (8 * byteCount)) :
    (bytesBE byteCount value).length = byteCount := by
  simp [bytesBE]

@[simp]
theorem length_bytesLE_digest (value : Digest) : (bytesLE 20 value).length = 20 :=
  length_bytesLE 20 value

@[simp]
theorem length_bytesLE_parameter (value : PublicParameter) : (bytesLE 20 value).length = 20 :=
  length_bytesLE 20 value

@[simp]
theorem length_bytesBE_randomness (value : Randomness) : (bytesBE 20 value).length = 20 :=
  length_bytesBE 20 value

@[simp]
theorem length_bytesLE_message (value : Message) : (bytesLE 40 value).length = 40 :=
  length_bytesLE 40 value

@[simp]
theorem length_bytesBE_leafIndex (value : Nat) : (bytesBE 4 (BitVec.ofNat 32 value)).length = 4 :=
  length_bytesBE 4 _

@[simp]
theorem length_valueBytes (value : Digest) : (Concrete.valueBytes value).length = 20 :=
  length_bytesLE 20 value

@[simp]
theorem length_keccakTag : keccakTag.length = 1 := rfl

theorem bytesLE_injective (byteCount : Nat) : Function.Injective (bytesLE byteCount) := by
  intro left right heq
  have hbytes :
      (fun index : Fin byteCount => UInt8.ofBitVec (left.extractLsb' (8 * index.val) 8)) =
        (fun index : Fin byteCount => UInt8.ofBitVec (right.extractLsb' (8 * index.val) 8)) :=
    List.ofFn_injective heq
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  let byte : Fin byteCount := ⟨bit / 8, by omega⟩
  have hbyte := congrFun hbytes byte
  have hbyteBits := congrArg UInt8.toBitVec hbyte
  have hlocal := congrArg (fun value => value.getLsbD (bit % 8)) hbyteBits
  have hmod : bit % 8 < 8 := Nat.mod_lt bit (by omega)
  have hposition : 8 * (bit / 8) + bit % 8 = bit := by
    omega
  simpa [byte, BitVec.getLsbD_extractLsb', hmod, hposition] using hlocal

theorem bytesBE_eq_reverse (byteCount : Nat) (value : BitVec (8 * byteCount)) :
    bytesBE byteCount value = (bytesLE byteCount value).reverse := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [bytesBE, bytesLE, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]

theorem bytesBE_injective (byteCount : Nat) : Function.Injective (bytesBE byteCount) := by
  intro left right heq
  rw [bytesBE_eq_reverse, bytesBE_eq_reverse] at heq
  exact bytesLE_injective byteCount (List.reverse_injective heq)

@[simp]
theorem length_fieldBytes (fields : TweakFields) : (fieldBytes fields).length = 22 := by
  simp [fieldBytes]

theorem fieldBytes_injective' {t1 t2 : TweakFields} (h : fieldBytes t1 = fieldBytes t2) :
    t1 = t2 := by
  obtain ⟨type1, key1, a1, b1⟩ := t1
  obtain ⟨type2, key2, a2, b2⟩ := t2
  simp only [fieldBytes, List.append_assoc] at h
  obtain ⟨-, h⟩ := List.append_inj h (by simp)
  obtain ⟨-, h⟩ := List.append_inj h (by simp)
  obtain ⟨htype, h⟩ := List.append_inj h (by simp)
  obtain ⟨hkey, h⟩ := List.append_inj h (by simp)
  obtain ⟨ha, hb⟩ := List.append_inj h (by simp)
  simp only [bytesBE_injective 1 htype, bytesBE_injective 4 hkey, bytesBE_injective 4 ha,
    bytesBE_injective 4 hb]

theorem fieldBytes_injective : Function.Injective fieldBytes :=
  fun _ _ h => fieldBytes_injective' h

theorem ofNat_eq_of_lt {w left right : Nat}
    (hleft : left < 2 ^ w) (hright : right < 2 ^ w)
    (heq : BitVec.ofNat w left = BitVec.ofNat w right) : left = right := by
  have := congrArg BitVec.toNat heq
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hleft,
    Nat.mod_eq_of_lt hright] at this

theorem hashDomainTag_lt (domain : HashDomain) : hashDomainTag domain < 2 ^ 8 := by
  cases domain <;> norm_num [hashDomainTag]

theorem hashDomainFields_eq (domain : HashDomain) :
    hashDomainFields domain = tweakFields (hashDomainTag domain) (hashDomainNats domain).1
      (hashDomainNats domain).2.1 (hashDomainNats domain).2.2 := by
  cases domain <;> rfl

theorem hashDomainNats_lt (domain : HashDomain) :
    (hashDomainNats domain).1 < 2 ^ 32 ∧ (hashDomainNats domain).2.1 < 2 ^ 32 ∧
      (hashDomainNats domain).2.2 < 2 ^ 32 := by
  cases domain with
  | chain leafIndex chain step =>
      have := leafIndex.isLt; have := chain.isLt; have := step.isLt
      simp only [lifetime, treeHeight, chainLength, winternitzBits, numChains] at *
      simp [hashDomainNats]; omega
  | leaf leafIndex => have := leafIndex.isLt; simp only [lifetime, treeHeight] at *; simp [hashDomainNats]; omega
  | merkle level node =>
      have := level.isLt; have := node.isLt
      simp only [lifetime, treeHeight] at *; simp [hashDomainNats]; omega

/-- The address fixes the domain. -/
theorem domain_eq_of_hashDomainFields_eq {left right : HashDomain}
    (heq : hashDomainFields left = hashDomainFields right) : left = right := by
  rw [hashDomainFields_eq, hashDomainFields_eq] at heq
  have htype := ofNat_eq_of_lt (hashDomainTag_lt left) (hashDomainTag_lt right)
    (congrArg TweakFields.type heq)
  obtain ⟨hl1, hl2, hl3⟩ := hashDomainNats_lt left
  obtain ⟨hr1, hr2, hr3⟩ := hashDomainNats_lt right
  have h1 := ofNat_eq_of_lt hl1 hr1 (congrArg TweakFields.keyPair heq)
  have h2 := ofNat_eq_of_lt hl2 hr2 (congrArg TweakFields.word2 heq)
  have h3 := ofNat_eq_of_lt hl3 hr3 (congrArg TweakFields.word3 heq)
  cases left <;> cases right <;>
    simp only [hashDomainTag, hashDomainNats, reduceCtorEq] at htype h1 h2 h3 ⊢ <;>
    (congr 1 <;> apply Fin.ext <;> omega)

theorem tweakableHashInput_append (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    tweakableHashInput parameter domain payload =
      (keccakTag ++ bytesLE 20 parameter ++ tweakBytes domain) ++ payload := rfl

theorem domain_eq_of_tweakableHashInput_eq (parameter : PublicParameter)
    {leftDomain rightDomain : HashDomain} {leftMessage rightMessage : HashInput}
    (heq : tweakableHashInput parameter leftDomain leftMessage =
      tweakableHashInput parameter rightDomain rightMessage) :
    leftDomain = rightDomain := by
  rw [tweakableHashInput_append, tweakableHashInput_append] at heq
  have hprefix := (List.append_inj heq (by simp [tweakBytes])).1
  exact domain_eq_of_hashDomainFields_eq
    (fieldBytes_injective (List.append_right_injective (keccakTag ++ bytesLE 20 parameter) hprefix))

theorem payload_eq_of_tweakableHashInput_eq (parameter : PublicParameter)
    (domain : HashDomain) {left right : HashInput}
    (heq : tweakableHashInput parameter domain left =
      tweakableHashInput parameter domain right) :
    left = right := by
  rw [tweakableHashInput_append, tweakableHashInput_append] at heq
  exact List.append_right_injective _ heq

theorem length_tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    (tweakableHashInput parameter domain payload).length = 43 + payload.length := by
  simp only [tweakableHashInput, tweakBytes, List.length_append, length_keccakTag,
    length_bytesLE_parameter, length_fieldBytes]

theorem length_encodingFrame : Concrete.encodingFrame.length = 20 := rfl

@[simp]
theorem length_leafPayload (endpoints : ChainIndex → Digest) :
    (Concrete.leafPayload endpoints).length = 1600 := by
  have h : ∀ l : List Digest, (l.flatMap Concrete.valueBytes).length = 20 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons head tail ih =>
        rw [List.flatMap_cons, List.length_append, ih, length_valueBytes, List.length_cons]
        ring
  rw [Concrete.leafPayload, h, List.length_ofFn]
  rfl

@[simp]
theorem length_nodePayload (left right : Digest) :
    (Concrete.nodePayload left right).length = 40 := by
  simp only [Concrete.nodePayload, List.length_append, length_valueBytes]

theorem length_encodingHashInput (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex)
    (message : Message) (randomness : Randomness) :
    (Concrete.encodingHashInput parameter root leafIndex message randomness).length = 125 := by
  simp only [Concrete.encodingHashInput, List.length_append, length_keccakTag,
    length_bytesBE_randomness, length_bytesLE_parameter, length_bytesLE_digest, length_encodingFrame,
    length_bytesLE_message, length_bytesBE_leafIndex]

/-- An encoding input is no tweakable input whose payload is not `82` bytes long: the two have
`125` and `43 + payload.length` bytes. The honest payloads have `20`, `40` and `1600` bytes. -/
theorem encodingHashInput_ne_tweakableHashInput (parameter : PublicParameter) (root : Digest)
    (leafIndex : LeafIndex) (message : Message) (randomness : Randomness)
    (parameter' : PublicParameter) (domain : HashDomain) (payload : HashInput)
    (hpayload : payload.length ≠ 82) :
    Concrete.encodingHashInput parameter root leafIndex message randomness ≠
      tweakableHashInput parameter' domain payload := by
  intro heq
  have h := congrArg List.length heq
  rw [length_encodingHashInput, length_tweakableHashInput] at h
  omega

namespace Concrete

theorem digestBytes_injective : Function.Injective digestBytes :=
  bytesLE_injective 20

theorem messageBytes_injective : Function.Injective messageBytes :=
  bytesLE_injective 40

theorem randomnessBytes_injective : Function.Injective randomnessBytes :=
  bytesBE_injective 20

theorem flatMap_injective_of_eq_length {α β : Type}
    (encode : α → List β) (hinjective : Function.Injective encode)
    (encodedLength : Nat) (hlength : ∀ value, (encode value).length = encodedLength)
    {left right : List α} (hsameLength : left.length = right.length)
    (heq : left.flatMap encode = right.flatMap encode) : left = right := by
  induction left generalizing right with
  | nil =>
      cases right with
      | nil => rfl
      | cons => simp at hsameLength
  | cons head tail ih =>
      cases right with
      | nil => simp at hsameLength
      | cons rightHead rightTail =>
          simp only [List.flatMap_cons] at heq
          obtain ⟨hhead, htail⟩ := List.append_inj heq (by simp [hlength])
          congr
          · exact hinjective hhead
          · apply ih
            · simpa using Nat.succ.inj hsameLength
            · exact htail

theorem encodingHashInput_injective (parameter : PublicParameter) (root : Digest)
    {leftLeafIndex rightLeafIndex : LeafIndex} {leftMessage rightMessage : Message}
    {leftRandomness rightRandomness : Randomness}
    (heq : encodingHashInput parameter root leftLeafIndex leftMessage leftRandomness =
      encodingHashInput parameter root rightLeafIndex rightMessage rightRandomness) :
    leftLeafIndex = rightLeafIndex ∧ leftMessage = rightMessage ∧
      leftRandomness = rightRandomness := by
  simp only [encodingHashInput, List.append_assoc] at heq
  obtain ⟨-, heq⟩ := List.append_inj heq rfl
  obtain ⟨hR, heq⟩ := List.append_inj heq
    ((length_bytesBE_randomness _).trans (length_bytesBE_randomness _).symm)
  obtain ⟨-, heq⟩ := List.append_inj heq rfl
  obtain ⟨-, heq⟩ := List.append_inj heq
    ((length_bytesLE_digest _).trans (length_bytesLE_digest _).symm)
  obtain ⟨-, heq⟩ := List.append_inj heq rfl
  obtain ⟨hM, he⟩ := List.append_inj heq
    ((length_bytesLE_message _).trans (length_bytesLE_message _).symm)
  refine ⟨Fin.ext ?_, bytesLE_injective 40 hM, bytesBE_injective 20 hR⟩
  have h := congrArg BitVec.toNat (bytesBE_injective 4 he)
  have hl := leftLeafIndex.isLt
  have hr := rightLeafIndex.isLt
  simp only [lifetime, treeHeight] at hl hr
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr] at h
  exact h

theorem leafPayload_injective : Function.Injective leafPayload := by
  intro left right heq
  apply List.ofFn_injective
  exact flatMap_injective_of_eq_length valueBytes digestBytes_injective 20
    (fun value => length_valueBytes value) (by simp) heq

theorem nodePayload_injective :
    Function.Injective fun input : Digest × Digest => nodePayload input.1 input.2 := by
  rintro ⟨leftFirst, leftSecond⟩ ⟨rightFirst, rightSecond⟩ heq
  obtain ⟨hfirst, hsecond⟩ := List.append_inj heq
    ((length_valueBytes leftFirst).trans (length_valueBytes rightFirst).symm)
  exact Prod.ext (digestBytes_injective hfirst) (digestBytes_injective hsecond)


namespace CacheView

theorem digestAt_eq_of_cache_eq_some {cache : QueryCache HashSpec} {input : HashInput}
    {output : HashOutput} (hcache : cache input = some output) :
    digestAt cache input = truncateHash output := by
  simp [digestAt, hcache]

theorem encodingInput_cached_of_decode_some
    (cache : QueryCache HashSpec) (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex)
    (message : Message) (randomness : Randomness) (encoding : Encoding)
    (hdecode : TargetSum.decodeDigest
      (encodingHash cache parameter root leafIndex (message, randomness)) = some encoding) :
    ∃ output, cache (encodingInput parameter root leafIndex (message, randomness)) = some output := by
  cases hcache : cache (encodingInput parameter root leafIndex (message, randomness)) with
  | some output => exact ⟨output, rfl⟩
  | none =>
      rw [encodingHash, digestAt, hcache, TargetSum.decodeDigest_zero_eq_none] at hdecode
      contradiction

@[simp]
theorem chainStep_eq (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (leafIndex : LeafIndex) (chain : ChainIndex) (position : Nat) (value : Digest)
    (hposition : position < chainLength - 1) :
    chainStep cache parameter leafIndex chain position value =
      digestAt cache (chainInput parameter leafIndex chain ⟨position, hposition⟩ value) := by
  simp [chainStep, hposition]

@[simp]
theorem nodeHash_eq (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (leafIndex : LeafIndex) (level : Nat) (left right : Digest)
    (hlevel : level < treeHeight) :
    nodeHash cache parameter leafIndex level left right =
      digestAt cache (nodeInput parameter leafIndex ⟨level, hlevel⟩ left right) := by
  simp [nodeHash, hlevel]

theorem encodingInput_injective (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex) :
    Function.Injective (encodingInput parameter root leafIndex) := by
  rintro ⟨lm, lr⟩ ⟨rm, rr⟩ heq
  obtain ⟨-, hm, hr⟩ := Concrete.encodingHashInput_injective parameter root heq
  exact Prod.ext hm hr

/-- Serialized encoding inputs are separated by leaf index as well as by message and randomness. -/
theorem encodingInput_eq_iff (parameter : PublicParameter) (root : Digest)
    (leftLeafIndex rightLeafIndex : LeafIndex) (left right : Message × Randomness) :
    encodingInput parameter root leftLeafIndex left =
        encodingInput parameter root rightLeafIndex right ↔
      leftLeafIndex = rightLeafIndex ∧ left = right := by
  constructor
  · intro heq
    obtain ⟨he, hm, hr⟩ := Concrete.encodingHashInput_injective parameter root heq
    exact ⟨he, Prod.ext hm hr⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem leafIndex_eq_of_encodingInput_eq (parameter : PublicParameter) (root : Digest)
    {leftLeafIndex rightLeafIndex : LeafIndex} {left right : Message × Randomness}
    (heq : encodingInput parameter root leftLeafIndex left =
      encodingInput parameter root rightLeafIndex right) :
    leftLeafIndex = rightLeafIndex :=
  (encodingInput_eq_iff parameter root leftLeafIndex rightLeafIndex left right).mp heq |>.1

theorem encodingInput_ne_chainInput (parameter : PublicParameter) (root : Digest)
    (leafIndex : LeafIndex) (input : Message × Randomness) (parameter' : PublicParameter)
    (leafIndex' : LeafIndex) (chain : ChainIndex) (position : ChainStep) (value : Digest) :
    encodingInput parameter root leafIndex input ≠
      chainInput parameter' leafIndex' chain position value :=
  encodingHashInput_ne_tweakableHashInput _ _ _ _ _ _ _ _ (by
    rw [Concrete.digestBytes, length_valueBytes]; omega)

theorem encodingInput_ne_leafInput (parameter : PublicParameter) (root : Digest)
    (leafIndex : LeafIndex) (input : Message × Randomness) (parameter' : PublicParameter)
    (leafIndex' : LeafIndex) (endpoints : ChainIndex → Digest) :
    encodingInput parameter root leafIndex input ≠ leafInput parameter' leafIndex' endpoints :=
  encodingHashInput_ne_tweakableHashInput _ _ _ _ _ _ _ _ (by
    rw [length_leafPayload]; omega)

theorem encodingInput_ne_merkleInput (parameter : PublicParameter) (root : Digest)
    (leafIndex : LeafIndex) (input : Message × Randomness) (parameter' : PublicParameter)
    (level : MerkleLevel) (node : MerkleNode) (left right : Digest) :
    encodingInput parameter root leafIndex input ≠ merkleInput parameter' level node left right :=
  encodingHashInput_ne_tweakableHashInput _ _ _ _ _ _ _ _ (by
    rw [length_nodePayload]; omega)

theorem chainInput_injective (parameter : PublicParameter) (leafIndex : LeafIndex)
    (chain : ChainIndex) (position : ChainStep) :
    Function.Injective (chainInput parameter leafIndex chain position) := by
  intro left right heq
  apply Concrete.digestBytes_injective
  exact payload_eq_of_tweakableHashInput_eq parameter (.chain leafIndex chain position) heq

theorem leafInput_injective (parameter : PublicParameter) (leafIndex : LeafIndex) :
    Function.Injective (leafInput parameter leafIndex) := by
  intro left right heq
  apply Concrete.leafPayload_injective
  exact payload_eq_of_tweakableHashInput_eq parameter (.leaf leafIndex) heq

end CacheView

end Concrete

end leanXMSS.Security
end

end
