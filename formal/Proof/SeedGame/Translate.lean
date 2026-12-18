module

public import Proof.Rom.Game
public import Proof.Generic.OverPermutation
public import Proof.Generic.SequenceFin

set_option linter.constructorNameAsVariable false

section

@[expose] public section

/-!
# The real scheme in the model's terms

`leanXMSS.Generic` and the model hash the same bytes, the model's inputs tagged. Each hash call,
decoding step and verification routine of `leanXMSS.Generic`, its hashes answered by the model's
oracle (`tagHash`), equals the model's, with the leaf index of a signature moved to the request.
-/

open OracleComp OracleSpec

attribute [local instance] leanXMSS.Generic.fullTree

namespace leanXMSS.Security.Bridge

open leanXMSS.Generic (SchemeHashSpec)

set_option backward.isDefEq.respectTransparency false

/-! ## Hash inputs -/

/-- A model hash domain as the statement's. -/
def toGenericDomain : HashDomain → leanXMSS.Generic.HashDomain
  | .chain leafIndex chain step => .chain leafIndex chain step
  | .leaf leafIndex => .leaf leafIndex
  | .merkle level node => .node (level.val + 1) node.val

theorem tweakable_input (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    tweakableHashInput parameter domain payload =
      keccakTag ++ leanXMSS.Generic.thInput parameter
        (leanXMSS.Generic.hashDomainFields (toGenericDomain domain)) payload := by
  cases domain <;>
    simp only [tweakableHashInput, leanXMSS.Generic.thInput, leanXMSS.HashSig.hasherInput,
      List.append_assoc] <;> rfl

theorem encoding_input (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex)
    (message : Message) (randomness : Randomness) :
    Concrete.encodingHashInput parameter root leafIndex message randomness =
      keccakTag ++ leanXMSS.Generic.digestInput randomness parameter root message leafIndex := by
  simp only [Concrete.encodingHashInput, leanXMSS.Generic.digestInput, List.append_assoc]
  rfl

theorem truncate_keccakAnswer (output : HashOutput) :
    leanXMSS.HashSig.truncateHash (keccakAnswer output) = truncateHash output := by
  show (output.extractLsb' 0 256).extractLsb' 0 160 = output.extractLsb' 0 160
  ext i hi
  simp [BitVec.getElem_extractLsb']

/-! ## Hashing routines -/

theorem tag_oracleHash (x : HashInput) :
    simulateQ tagHash (leanXMSS.Generic.Verification.oracleHashWithHash
        (m := OracleComp SchemeHashSpec) x) =
      keccakAnswer <$> (Concrete.oracleHash (keccakTag ++ x) : OracleComp HashSpec HashOutput) := by
  change simulateQ tagHash (liftM (SchemeHashSpec.query (.inl x))) = _
  rw [simulateQ_spec_query]
  rfl

theorem tag_xof (y : HashInput) (read : leanXMSS.HashSig.XofRead) :
    simulateQ tagHash (leanXMSS.Generic.KeyGenerationAndSigning.xofWithHash
        (m := OracleComp SchemeHashSpec) y read) =
      (fun output => leanXMSS.HashSig.xofPrefix read (xofAnswer output)) <$>
        (Concrete.oracleHash (xofTag ++ y) : OracleComp HashSpec HashOutput) := by
  change simulateQ tagHash (liftM (SchemeHashSpec.query (.inr (y, read)))) = _
  rw [simulateQ_spec_query]
  rfl

theorem tag_th (parameter : PublicParameter) (fields : leanXMSS.Generic.AddressFields)
    (payload : HashInput) :
    simulateQ tagHash (leanXMSS.Generic.Verification.thWithHash (m := OracleComp SchemeHashSpec)
        parameter fields payload) =
      truncateHash <$> (Concrete.oracleHash
        (keccakTag ++ leanXMSS.Generic.thInput parameter fields payload) :
          OracleComp HashSpec HashOutput) := by
  simp only [leanXMSS.Generic.Verification.thWithHash, simulateQ_bind, simulateQ_pure,
    tag_oracleHash, truncate_keccakAnswer, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
    pure_bind]

theorem tag_tweakableHash (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    simulateQ tagHash (leanXMSS.Generic.Verification.tweakableHashWithHash
        (m := OracleComp SchemeHashSpec) parameter (toGenericDomain domain) payload) =
      (Concrete.tweakableHash parameter domain payload : OracleComp HashSpec Digest) := by
  rw [leanXMSS.Generic.Verification.tweakableHashWithHash, tag_th, Concrete.tweakableHash,
    tweakable_input, map_eq_bind_pure_comp]
  rfl

theorem tag_chainWalk (parameter : PublicParameter) (key : LeafIndex) (chain : ChainIndex)
    (start steps : Nat) (value : Digest) :
    simulateQ tagHash (leanXMSS.Generic.Verification.chainWalkWithHash
        (m := OracleComp SchemeHashSpec) parameter key chain start steps value) =
      (Concrete.chainWalk parameter key chain start steps value : OracleComp HashSpec Digest) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      rw [leanXMSS.Generic.Verification.chainWalk_eq_succ, simulateQ_bind, ih, Concrete.chainWalk]
      refine bind_congr fun previous => ?_
      by_cases h : start + steps < chainLength - 1
      · rw [dite_eq_left (show start + steps < leanXMSS.HashSig.chainLength - 1 from h),
          dite_eq_left h]
        exact tag_tweakableHash parameter (.chain key chain ⟨start + steps, h⟩) _
      · rw [dite_eq_right (show ¬start + steps < leanXMSS.HashSig.chainLength - 1 from h),
          dite_eq_right h, simulateQ_pure]

theorem tag_recoverChain (parameter : PublicParameter) (key : LeafIndex) (chain : ChainIndex)
    (digit : Digit) (value : Digest) :
    simulateQ tagHash (leanXMSS.Generic.Verification.recoverChainWithHash
        (m := OracleComp SchemeHashSpec) parameter key chain digit value) =
      (Concrete.recoverChain parameter key chain digit value : OracleComp HashSpec Digest) :=
  tag_chainWalk parameter key chain _ _ value

theorem tag_leafHash (parameter : PublicParameter) (key : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    simulateQ tagHash (leanXMSS.Generic.Verification.leafHashWithHash
        (m := OracleComp SchemeHashSpec) parameter key endpoints) =
      (Concrete.leafHash parameter key endpoints : OracleComp HashSpec Digest) :=
  tag_tweakableHash parameter (.leaf key) _

theorem tag_messageDigest (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (randomness : Randomness) :
    simulateQ tagHash (leanXMSS.Generic.Verification.messageDigestWithHash
        (m := OracleComp SchemeHashSpec) parameter root key message randomness) =
      (Concrete.encodingHash parameter root key message randomness : OracleComp HashSpec Digest) := by
  simp only [leanXMSS.Generic.Verification.messageDigestWithHash, simulateQ_bind, simulateQ_pure,
    tag_oracleHash, truncate_keccakAnswer, Concrete.encodingHash, encoding_input,
    map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

theorem tag_nodeHash (parameter : PublicParameter) (level : MerkleLevel) (node : MerkleNode)
    (left right : Digest) :
    simulateQ tagHash (leanXMSS.Generic.Verification.tweakableHashWithHash
        (m := OracleComp SchemeHashSpec) parameter (.node (level.val + 1) node.val)
        (leanXMSS.HashSig.OverPermutation.nodePayload left right)) =
      (Concrete.nodeHash parameter level node left right : OracleComp HashSpec Digest) :=
  tag_tweakableHash parameter (.merkle level node) _

/-! ## The codeword -/

theorem encoding_eq (digest : Digest) :
    (leanXMSS.HashSig.digestDigits digest : leanXMSS.Generic.Encoding) =
      TargetSum.digestEncoding digest := rfl

theorem valid_iff (digest : Digest) :
    leanXMSS.Generic.Codeword.Valid digest ↔ TargetSum.Valid (TargetSum.digestEncoding digest) := by
  unfold leanXMSS.Generic.Codeword.Valid TargetSum.Valid leanXMSS.HashSig.digitSum TargetSum.sum
  exact Iff.rfl

theorem decode_eq (digest : Digest) :
    leanXMSS.Generic.Codeword.decode digest = TargetSum.decodeDigest digest := by
  unfold leanXMSS.Generic.Codeword.decode TargetSum.decodeDigest
  by_cases h : TargetSum.Valid (TargetSum.digestEncoding digest)
  · rw [ite_eq_left ((valid_iff digest).2 h), ite_eq_left h, encoding_eq]
  · rw [ite_eq_right (mt (valid_iff digest).1 h), ite_eq_right h]

/-! ## Verification -/

theorem sequenceFin_eq {m : Type → Type} [Monad m] {α : Type} {n : Nat} (c : Fin n → m α) :
    leanXMSS.HashSig.OverPermutation.sequenceFin c = Concrete.sequenceFin c := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [leanXMSS.Transfer.sequenceFin_succ, Concrete.sequenceFin, ih]

theorem tag_sequenceFin {α : Type} {n : Nat} (c : Fin n → OracleComp SchemeHashSpec α) :
    simulateQ tagHash (leanXMSS.HashSig.OverPermutation.sequenceFin c) =
      Concrete.sequenceFin fun i => simulateQ tagHash (c i) := by
  rw [leanXMSS.Generic.simulateQ_sequenceFin, sequenceFin_eq]

theorem tag_treeFold (parameter : PublicParameter) (key : LeafIndex) (signature : Signature)
    (leaf : Digest) (levels : Nat) (hlevels : levels ≤ treeHeight) :
    simulateQ tagHash (leanXMSS.Generic.Verification.treeFoldWithHash
        (m := OracleComp SchemeHashSpec) parameter key signature.authPath levels leaf) =
      (Concrete.authenticationRoot parameter key signature levels leaf :
        OracleComp HashSpec Digest) := by
  induction levels with
  | zero => rfl
  | succ levels ih =>
      have h : levels < treeHeight := by omega
      rw [leanXMSS.Generic.Verification.treeFold_eq_succ, simulateQ_bind, ih (by omega),
        Concrete.authenticationRoot]
      refine bind_congr fun current => ?_
      simp only [Concrete.authenticationNodeHash, Concrete.signaturePath, dite_eq_left h,
        dite_eq_left (show levels < leanXMSS.Generic.logLifetime from h)]
      by_cases hb : key.val.testBit levels
      · simp only [hb, ite_true]
        exact tag_nodeHash parameter ⟨levels, h⟩ (Concrete.nodeIndex key levels) _ _
      · simp only [hb, Bool.false_eq_true, ite_false]
        exact tag_nodeHash parameter ⟨levels, h⟩ (Concrete.nodeIndex key levels) _ _

/-- A model signature at a leaf index as the real scheme's. -/
def toRealSig (index : LeafIndex) (signature : Signature) : leanXMSS.Generic.Signature :=
  ⟨index, signature.randomness, signature.chainValue, signature.authPath⟩

/-- A real signature as the model's, its leaf index dropped. -/
def toModelSig (signature : leanXMSS.Generic.Signature) : Signature where
  randomness := signature.randomizer
  chainValue := signature.chainValues
  authPath := signature.authenticationPath

def toRealPk (publicKey : PublicKey) : leanXMSS.HashSig.PublicKey :=
  ⟨publicKey.root, publicKey.parameter⟩

def toModelPk (publicKey : leanXMSS.HashSig.PublicKey) : PublicKey :=
  ⟨publicKey.root, publicKey.parameter⟩

@[simp] theorem toRealSig_leafIndex (index : LeafIndex) (signature : Signature) :
    (toRealSig index signature).leafIndex = index := rfl

@[simp] theorem toModelSig_toRealSig (index : LeafIndex) (signature : Signature) :
    toModelSig (toRealSig index signature) = signature := rfl

@[simp] theorem toRealSig_toModelSig (signature : leanXMSS.Generic.Signature) :
    toRealSig signature.leafIndex (toModelSig signature) = signature := rfl

theorem tag_verify (publicKey : PublicKey) (index : LeafIndex) (message : Message)
    (signature : Signature) :
    simulateQ tagHash (leanXMSS.Generic.Verification.verifyWithHash
        (m := OracleComp SchemeHashSpec) (toRealPk publicKey) message (toRealSig index signature)) =
      (Concrete.verify publicKey index message signature : OracleComp HashSpec Bool) := by
  unfold leanXMSS.Generic.Verification.verifyWithHash Concrete.verify Concrete.verifyAfterLeaf
    leanXMSS.Generic.Verification.otsLeafWithHash
  simp only [toRealSig, toRealPk, bind_assoc, simulateQ_bind, tag_messageDigest]
  refine bind_congr fun digest => ?_
  rw [decode_eq]
  cases TargetSum.decodeDigest digest with
  | none => simp
  | some encoding =>
      simp only [bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, tag_sequenceFin,
        tag_recoverChain, tag_leafHash, Concrete.recoverEndpoints]
      refine bind_congr fun endpoints => bind_congr fun leaf => ?_
      rw [tag_treeFold publicKey.parameter index signature leaf leanXMSS.Generic.logLifetime le_rfl]
      rfl

theorem tag_verify_real (publicKey : leanXMSS.HashSig.PublicKey) (message : Message)
    (signature : leanXMSS.Generic.Signature) :
    simulateQ tagHash (leanXMSS.Generic.Verification.verifyWithHash
        (m := OracleComp SchemeHashSpec) publicKey message signature) =
      (Concrete.verify (toModelPk publicKey) signature.leafIndex message (toModelSig signature) :
        OracleComp HashSpec Bool) := by
  conv_lhs => rw [← toRealSig_toModelSig signature]
  exact tag_verify (toModelPk publicKey) signature.leafIndex message (toModelSig signature)

end leanXMSS.Security.Bridge
end

end
