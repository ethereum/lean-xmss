module

public import Proof.Own.SecondLane

section

@[expose] public section

/-!
# Verification after its digest

Verification is its digest query followed by `verifyAfterDigest` (`verify_eq_bind`), which makes
only chain queries at the verified leaf index, one leaf query and Merkle queries
(`allQueriesSatisfy_verifyAfterDigest`). On one chain it makes at most `chainLength - 1` queries,
so at most `(chainLength - 1) + (1 + treeHeight)` queries at that chain's inputs, leaf inputs or
Merkle inputs (`verifyAfterDigest_selectedInput_bound`), and verification makes one encoding query
(`verifyCont_encoding_bound`).
-/

open OracleComp OracleSpec

namespace leanXMSS.Security.Selected

local notation "HC" => OracleComp HashSpec

/-! ## The inputs verification queries after its digest -/

/-- A chain step input of `chain` at `leafIndex`. -/
def IsChainInputAt (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (input : HashInput) : Prop :=
  ∃ step value, input = Concrete.CacheView.chainInput parameter leafIndex chain step value

/-- A leaf input. -/
def IsLeafInput (parameter : PublicParameter) (input : HashInput) : Prop :=
  ∃ leafIndex endpoints, input = Concrete.CacheView.leafInput parameter leafIndex endpoints

/-- A Merkle node input. -/
def IsMerkleInput (parameter : PublicParameter) (input : HashInput) : Prop :=
  ∃ level node left right, input = Concrete.CacheView.merkleInput parameter level node left right

/-- A chain step input of `chain` at `leafIndex`, a leaf input or a Merkle input. -/
def IsSelectedInput (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (input : HashInput) : Prop :=
  IsChainInputAt parameter leafIndex chain input ∨ IsLeafInput parameter input ∨
    IsMerkleInput parameter input

/-- A chain step input at `leafIndex`, a leaf input or a Merkle input. -/
def IsVerifierInput (parameter : PublicParameter) (leafIndex : LeafIndex) (input : HashInput) :
    Prop :=
  (∃ chain, IsChainInputAt parameter leafIndex chain input) ∨ IsLeafInput parameter input ∨
    IsMerkleInput parameter input

noncomputable instance (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex) :
    DecidablePred (IsSelectedInput parameter leafIndex chain) :=
  Classical.decPred _

theorem chainInput_ne_of_chain_ne {parameter : PublicParameter} {leafIndex leafIndex' : LeafIndex}
    {chain chain' : ChainIndex} {step step' : ChainStep} {value value' : Digest}
    (hne : chain ≠ chain') :
    Concrete.CacheView.chainInput parameter leafIndex chain step value ≠
      Concrete.CacheView.chainInput parameter leafIndex' chain' step' value' := fun h => by
  have hdomain := domain_eq_of_tweakableHashInput_eq parameter h
  simp only [HashDomain.chain.injEq] at hdomain
  exact hne hdomain.2.1

theorem chainInput_ne_leafInput {parameter : PublicParameter} {leafIndex leafIndex' : LeafIndex}
    {chain : ChainIndex} {step : ChainStep} {value : Digest} {endpoints : ChainIndex → Digest} :
    Concrete.CacheView.chainInput parameter leafIndex chain step value ≠
      Concrete.CacheView.leafInput parameter leafIndex' endpoints := fun h => by
  cases domain_eq_of_tweakableHashInput_eq parameter h

theorem chainInput_ne_merkleInput {parameter : PublicParameter} {leafIndex : LeafIndex}
    {chain : ChainIndex} {step : ChainStep} {value : Digest} {level : MerkleLevel}
    {node : MerkleNode} {left right : Digest} :
    Concrete.CacheView.chainInput parameter leafIndex chain step value ≠
      Concrete.CacheView.merkleInput parameter level node left right := fun h => by
  cases domain_eq_of_tweakableHashInput_eq parameter h

/-- A chain input of another chain is not a selected input. -/
theorem not_isSelectedInput_of_chain_ne {parameter : PublicParameter} {leafIndex : LeafIndex}
    {chain other : ChainIndex} (hne : other ≠ chain) {input : HashInput}
    (hinput : IsChainInputAt parameter leafIndex other input) :
    ¬IsSelectedInput parameter leafIndex chain input := by
  obtain ⟨step, value, rfl⟩ := hinput
  rintro (⟨step', value', h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩)
  · exact chainInput_ne_of_chain_ne hne h
  · exact chainInput_ne_leafInput h
  · exact chainInput_ne_merkleInput h

/-! ## Every query of verification after its digest -/

theorem allQueriesSatisfy_tweakableHash (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) {P : HashInput → Prop} (h : P (tweakableHashInput parameter domain payload)) :
    AllQueriesSatisfy (Concrete.tweakableHash parameter domain payload : HC Digest) P := by
  unfold Concrete.tweakableHash Concrete.oracleHash
  rw [HasQuery.instOfMonadLift_query]
  exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 h) fun _ =>
    allQueriesSatisfy_pure _ _

theorem allQueriesSatisfy_chainWalk (parameter : PublicParameter) (leafIndex : LeafIndex)
    (chain : ChainIndex) :
    ∀ (position steps : Nat) (value : Digest),
      AllQueriesSatisfy (Concrete.chainWalk parameter leafIndex chain position steps value : HC Digest)
        (IsChainInputAt parameter leafIndex chain)
  | _, 0, _ => allQueriesSatisfy_pure _ _
  | position, steps + 1, value => by
      rw [Concrete.chainWalk]
      refine allQueriesSatisfy_bind (allQueriesSatisfy_chainWalk parameter leafIndex chain position steps
        value) fun previous => ?_
      split
      · exact allQueriesSatisfy_tweakableHash _ _ _ ⟨_, previous, rfl⟩
      · exact allQueriesSatisfy_pure _ _

theorem allQueriesSatisfy_authenticationRoot (parameter : PublicParameter) (leafIndex : LeafIndex)
    (signature : Signature) :
    ∀ (levels : Nat) (leaf : Digest),
      AllQueriesSatisfy
        (Concrete.authenticationRoot parameter leafIndex signature levels leaf : HC Digest)
        (IsMerkleInput parameter)
  | 0, _ => allQueriesSatisfy_pure _ _
  | levels + 1, leaf => by
      rw [Concrete.authenticationRoot]
      refine allQueriesSatisfy_bind (allQueriesSatisfy_authenticationRoot parameter leafIndex signature
        levels leaf) fun current => ?_
      unfold Concrete.authenticationNodeHash Concrete.nodeHash
      split
      · split
        · exact allQueriesSatisfy_tweakableHash _ _ _ ⟨_, _, _, _, rfl⟩
        · exact allQueriesSatisfy_tweakableHash _ _ _ ⟨_, _, _, _, rfl⟩
      · exact allQueriesSatisfy_pure _ _

theorem allQueriesSatisfy_sequenceFin {α : Type} {P : HashInput → Prop} :
    ∀ {n : Nat} (computation : Fin n → HC α), (∀ index, AllQueriesSatisfy (computation index) P) →
      AllQueriesSatisfy (Concrete.sequenceFin computation) P
  | 0, _, _ => allQueriesSatisfy_pure _ _
  | n + 1, computation, h => by
      rw [Concrete.sequenceFin]
      exact allQueriesSatisfy_bind (h 0) fun _ => allQueriesSatisfy_bind
        (allQueriesSatisfy_sequenceFin (fun index : Fin n => computation index.succ) fun _ => h _)
        fun _ => allQueriesSatisfy_pure _ _

/-! ## Counting queries -/

/-- A total query bound bounds the queries at any predicate. -/
theorem isQueryBoundP_of_total {α : Type} {computation : HC α} {n : Nat} (P : HashInput → Prop)
    [DecidablePred P] (h : IsTotalQueryBound computation n) : IsQueryBoundP computation P n :=
  IsQueryBoundP.of_imp (p' := fun _ => True) (fun _ _ => trivial)
    ((isQueryBound_congr (fun _ _ => by simp) (fun _ _ => by simp)).mp h)

/-- A computation querying only `Q`-inputs makes no query at a predicate disjoint from `Q`. -/
theorem isQueryBoundP_zero_of_allQueriesSatisfy {α : Type} {computation : HC α}
    {P Q : HashInput → Prop} [DecidablePred P] (h : AllQueriesSatisfy computation Q)
    (hdisj : ∀ input, Q input → ¬P input) : IsQueryBoundP computation P 0 := by
  let _ : DecidablePred Q := Classical.decPred Q
  exact IsQueryBoundP.of_imp (p' := fun input => ¬Q input) (fun input hP hQ => hdisj input hQ hP)
    ((isQueryBoundP_zero_iff computation Q).2 h)

/-- Computations in index order, each within its own bound, are within the sum of the bounds. -/
theorem isQueryBoundP_sequenceFin_sum {α : Type} {P : HashInput → Prop} [DecidablePred P] :
    ∀ {n : Nat} (computation : Fin n → HC α) (b : Fin n → Nat),
      (∀ index, IsQueryBoundP (computation index) P (b index)) →
      IsQueryBoundP (Concrete.sequenceFin computation) P (∑ index, b index)
  | 0, _, _, _ => isQueryBoundP_pure _ _ _
  | n + 1, computation, b, h => by
      rw [Concrete.sequenceFin, Fin.sum_univ_succ]
      have hrest := isQueryBoundP_sequenceFin_sum (fun index : Fin n => computation index.succ)
        (fun index => b index.succ) fun index => h _
      refine (isQueryBoundP_bind (h 0) fun _ _ =>
        (isQueryBoundP_bind hrest fun _ _ => isQueryBoundP_pure _ _ 0)).mono ?_
      omega

/-! ## Verification after its digest -/

/-- Verification once its digest is known: decode, recover the endpoints, hash the leaf and fold
the path. -/
noncomputable def verifyAfterDigest (publicKey : PublicKey) (leafIndex : LeafIndex)
    (signature : Signature) (digest : Digest) : HC Bool :=
  match TargetSum.decodeDigest digest with
  | some encoding => do
      let endpoints ← Concrete.recoverEndpoints publicKey.parameter leafIndex encoding signature
      let leaf ← Concrete.leafHash publicKey.parameter leafIndex endpoints
      Concrete.verifyAfterLeaf publicKey leafIndex signature leaf
  | _ => pure false

theorem verify_eq_bind (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message)
    (signature : Signature) :
    (Concrete.verify publicKey leafIndex message signature : HC Bool) =
      Concrete.encodingHash publicKey.parameter publicKey.root leafIndex message signature.randomness >>=
        verifyAfterDigest publicKey leafIndex signature := by
  unfold Concrete.verify verifyAfterDigest
  rfl

theorem allQueriesSatisfy_verifyAfterDigest (publicKey : PublicKey) (leafIndex : LeafIndex)
    (signature : Signature) (digest : Digest) :
    AllQueriesSatisfy (verifyAfterDigest publicKey leafIndex signature digest)
      (IsVerifierInput publicKey.parameter leafIndex) := by
  unfold verifyAfterDigest
  split
  · refine allQueriesSatisfy_bind ?_ fun endpoints => allQueriesSatisfy_bind ?_ fun leaf => ?_
    · exact allQueriesSatisfy_sequenceFin _ fun chain =>
        (allQueriesSatisfy_chainWalk _ _ chain _ _ _).mono fun _ h => Or.inl ⟨chain, h⟩
    · unfold Concrete.leafHash
      exact allQueriesSatisfy_tweakableHash _ _ _ (Or.inr (Or.inl ⟨_, _, rfl⟩))
    · unfold Concrete.verifyAfterLeaf
      exact allQueriesSatisfy_bind ((allQueriesSatisfy_authenticationRoot _ _ _ _ _).mono
        fun _ h => Or.inr (Or.inr h)) fun _ => allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_pure _ _

/- The tree's height and the chain count, unfolded to literals, unroll the verifier under `whnf`. -/
attribute [local irreducible] treeHeight numChains in
/-- **Verification after its digest makes at most `(chainLength - 1) + (1 + treeHeight)` queries at
one chain's inputs, leaf inputs or Merkle inputs.** -/
theorem verifyAfterDigest_selectedInput_bound (publicKey : PublicKey) (leafIndex : LeafIndex)
    (signature : Signature) (digest : Digest) (chain : ChainIndex) :
    IsQueryBoundP (verifyAfterDigest publicKey leafIndex signature digest)
      (IsSelectedInput publicKey.parameter leafIndex chain) ((chainLength - 1) + (1 + treeHeight)) := by
  unfold verifyAfterDigest
  split
  · rename_i encoding _
    have hchains : IsQueryBoundP
        (Concrete.recoverEndpoints publicKey.parameter leafIndex encoding signature : HC _)
        (IsSelectedInput publicKey.parameter leafIndex chain) (chainLength - 1) := by
      have h := isQueryBoundP_sequenceFin_sum (P := IsSelectedInput publicKey.parameter leafIndex chain)
        (fun other => Concrete.recoverChain publicKey.parameter leafIndex other (encoding other)
          (signature.chainValue other))
        (fun other => if other = chain then chainLength - 1 else 0) fun other => by
          by_cases hother : other = chain
          · rw [ite_eq_left hother]
            exact (isQueryBoundP_of_total _ (total_chainWalk _ _ _ _ _ _)).mono (Nat.sub_le _ _)
          · rw [ite_eq_right hother]
            exact isQueryBoundP_zero_of_allQueriesSatisfy (allQueriesSatisfy_chainWalk _ _ _ _ _ _)
              fun _ hinput => not_isSelectedInput_of_chain_ne hother hinput
      rw [Finset.sum_ite_eq' Finset.univ chain, ite_eq_left (Finset.mem_univ _)] at h
      exact h
    refine isQueryBoundP_bind hchains fun endpoints _ => ?_
    refine isQueryBoundP_bind (n := 1) ?_ fun leaf _ => ?_
    · unfold Concrete.leafHash
      exact isQueryBoundP_of_total _ (total_tweakableHash _ _ _)
    · unfold Concrete.verifyAfterLeaf
      exact (isQueryBoundP_bind (isQueryBoundP_of_total _ (total_authenticationRoot_tree _ _ _ _))
        fun _ _ => isQueryBoundP_pure _ _ 0)
  · exact isQueryBoundP_pure _ _ _

/-! ## In the game's world -/

/-- `verifyAfterDigest` in the game's world, with the forgery. -/
theorem verifyCont_eq_bind (publicKey : PublicKey) (forgery : Forgery) :
    verifyCont publicKey forgery =
      liftM (Concrete.encodingHash publicKey.parameter publicKey.root forgery.leafIndex forgery.message
          forgery.signature.randomness : HC Digest) >>= fun digest =>
        liftM (verifyAfterDigest publicKey forgery.leafIndex forgery.signature digest) >>= fun verified =>
          pure (forgery, verified) := by
  unfold verifyCont
  change liftM (Concrete.verify publicKey forgery.leafIndex forgery.message forgery.signature : HC Bool) >>=
    _ = _
  rw [verify_eq_bind, liftM_bind, bind_assoc]

/-- **Verification makes one encoding query.** -/
theorem verifyCont_encoding_bound (parameter : PublicParameter) (root : Digest)
    (publicKey : PublicKey) (forgery : Forgery) :
    IsQueryBoundP (verifyCont publicKey forgery)
      (CappedEncodingMonitor.IsEncodingHashQuery parameter root) 1 := by
  rw [verifyCont_eq_bind]
  have hdigest : IsQueryBoundP (Concrete.encodingHash publicKey.parameter publicKey.root forgery.leafIndex
      forgery.message forgery.signature.randomness : HC Digest)
      (fun input => CappedEncodingMonitor.IsEncodingHashQuery parameter root (.inr input)) 1 :=
    isQueryBoundP_of_total _ (total_encodingHash _ _ _ _ _)
  have hrest : ∀ digest,
      IsQueryBoundP (verifyAfterDigest publicKey forgery.leafIndex forgery.signature digest)
      (fun input => CappedEncodingMonitor.IsEncodingHashQuery parameter root (.inr input)) 0 := by
    intro digest
    refine isQueryBoundP_zero_of_allQueriesSatisfy (allQueriesSatisfy_verifyAfterDigest _ _ _ _)
      fun input hinput henc => ?_
    change (encodingInputLeafIndex? parameter root input).isSome at henc
    obtain ⟨leafIndex, hleafIndex⟩ := Option.isSome_iff_exists.1 henc
    obtain ⟨payload, rfl⟩ :=
      exists_encodingInput_of_encodingInputLeafIndex?_eq_some parameter root input leafIndex hleafIndex
    rcases hinput with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩
    · exact Concrete.CacheView.encodingInput_ne_chainInput _ _ _ _ _ _ _ _ _ h
    · exact Concrete.CacheView.encodingInput_ne_leafInput _ _ _ _ _ _ _ h
    · exact Concrete.CacheView.encodingInput_ne_merkleInput _ _ _ _ _ _ _ _ _ h
  refine isQueryBoundP_bind (m := 0)
    (IsQueryBoundP.liftComp_subSpec (q := CappedEncodingMonitor.IsEncodingHashQuery parameter root)
      (fun _ => Iff.rfl) hdigest) fun digest _ => ?_
  exact isQueryBoundP_bind_zero _ _
    (IsQueryBoundP.liftComp_subSpec (q := CappedEncodingMonitor.IsEncodingHashQuery parameter root)
      (fun _ => Iff.rfl) (hrest digest)) fun _ => isQueryBoundP_pure _ _ _

end leanXMSS.Security.Selected
end

end
