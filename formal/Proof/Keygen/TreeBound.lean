module

public import Proof.FirstLane.Coupling
public import Proof.Base.QueryBound
public import Proof.Classification.ForgeryCases
public import Init.Data.Vector.OfFn

section

@[expose] public section

open OracleComp OracleSpec

namespace leanXMSS.Security

def TreeCovers (levels : Nat) (node : MerkleNode) (leafIndex : LeafIndex) : Prop :=
  node.val * 2 ^ levels ≤ leafIndex.val ∧ leafIndex.val < (node.val + 1) * 2 ^ levels

def TreeSubtreeValid (levels : Nat) (node : MerkleNode) : Prop :=
  (node.val + 1) * 2 ^ levels ≤ lifetime

instance (levels : Nat) (node : MerkleNode) (leafIndex : LeafIndex) :
    Decidable (TreeCovers levels node leafIndex) := by
  unfold TreeCovers
  infer_instance

theorem childNode_val_of_subtreeValid_succ (levels : Nat) (node : MerkleNode)
    (right : Bool) (hvalid : TreeSubtreeValid (levels + 1) node) :
    (Concrete.childNode node right).val = 2 * node.val + if right then 1 else 0 := by
  rw [Concrete.childNode, Concrete.merkleNodeOfNat]
  apply Nat.mod_eq_of_lt
  unfold TreeSubtreeValid at hvalid
  rw [pow_succ] at hvalid
  have hpow : 0 < 2 ^ levels := pow_pos (by omega) _
  split <;> nlinarith

theorem childNode_subtreeValid (levels : Nat) (node : MerkleNode)
    (right : Bool) (hvalid : TreeSubtreeValid (levels + 1) node) :
    TreeSubtreeValid levels (Concrete.childNode node right) := by
  unfold TreeSubtreeValid
  rw [childNode_val_of_subtreeValid_succ levels node right hvalid]
  unfold TreeSubtreeValid at hvalid
  rw [pow_succ] at hvalid
  have hpow : 0 < 2 ^ levels := pow_pos (by omega) _
  split <;> nlinarith

theorem treeCovers_children_sum (levels : Nat) (node : MerkleNode) (leafIndex : LeafIndex)
    (hvalid : TreeSubtreeValid (levels + 1) node) :
    (if TreeCovers levels (Concrete.childNode node false) leafIndex then 1 else 0) +
        (if TreeCovers levels (Concrete.childNode node true) leafIndex then 1 else 0) =
      if TreeCovers (levels + 1) node leafIndex then 1 else 0 := by
  by_cases hleft : TreeCovers levels (Concrete.childNode node false) leafIndex
  <;> by_cases hright : TreeCovers levels (Concrete.childNode node true) leafIndex
  <;> by_cases hparent : TreeCovers (levels + 1) node leafIndex
  <;> simp only [hleft, hright, hparent, ↓reduceIte]
  all_goals
    unfold TreeCovers at hleft hright hparent
    simp only [childNode_val_of_subtreeValid_succ levels node false hvalid,
      childNode_val_of_subtreeValid_succ levels node true hvalid,
      Bool.false_eq_true, ↓reduceIte] at hleft hright
    rw [pow_succ] at hparent
    have hpow : 0 < 2 ^ levels := pow_pos (by omega) _
    ring_nf at hleft hright hparent
    omega

theorem Concrete.treeNode_queryBound_leafAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (targetLeafIndex : LeafIndex) (levels : Nat) (node : MerkleNode)
    (hlevels : levels ≤ treeHeight) (hvalid : TreeSubtreeValid levels node) :
    (Concrete.treeNode parameter secret levels node :
      OracleComp HashSpec Digest).IsQueryBoundP
        (AtHashAddress parameter (.leaf targetLeafIndex))
        (if TreeCovers levels node targetLeafIndex then 1 else 0) := by
  induction levels generalizing node with
  | zero =>
      rw [Concrete.treeNode_zero_eq]
      by_cases hcover : TreeCovers 0 node targetLeafIndex
      · have heq : node = targetLeafIndex := by
          apply Fin.ext
          unfold TreeCovers at hcover
          simp only [pow_zero, mul_one] at hcover
          omega
        subst targetLeafIndex
        simpa [hcover] using
          Concrete.leafAt_queryBound_leafAddress parameter secret node node
      · have hne : node ≠ targetLeafIndex := by
          intro heq
          subst targetLeafIndex
          apply hcover
          unfold TreeCovers
          simp
        simpa [hcover] using
          Concrete.leafAt_queryBound_zero_at_other_leaf parameter secret node
            targetLeafIndex hne
  | succ levels ih =>
      have hlevel : levels < treeHeight := Nat.lt_of_succ_le hlevels
      have hleftValid := childNode_subtreeValid levels node false hvalid
      have hrightValid := childNode_subtreeValid levels node true hvalid
      have hleft := ih (Concrete.childNode node false)
        (Nat.le_of_succ_le hlevels) hleftValid
      have hright := ih (Concrete.childNode node true)
        (Nat.le_of_succ_le hlevels) hrightValid
      rw [Concrete.treeNode_succ_eq]
      have hcontinuation (left : Digest) :
          (do
            let right ← Concrete.treeNode parameter secret levels
              (Concrete.childNode node true)
            Concrete.nodeHash parameter ⟨levels, hlevel⟩ node left right :
            OracleComp HashSpec Digest).IsQueryBoundP
              (AtHashAddress parameter (.leaf targetLeafIndex))
              (if TreeCovers levels (Concrete.childNode node true) targetLeafIndex then 1 else 0) := by
        refine OracleComp.isQueryBoundP_bind (m := 0) hright ?_
        intro right _
        exact Concrete.tweakableHash_queryBound_atOtherAddress parameter
          (.leaf targetLeafIndex) (.merkle ⟨levels, hlevel⟩ node)
          (Concrete.nodePayload left right) (by simp)
      have hall := OracleComp.isQueryBoundP_bind hleft
        (fun left _ => hcontinuation left)
      simpa only [hlevel, ↓reduceDIte, Nat.add_zero,
        treeCovers_children_sum levels node targetLeafIndex hvalid] using hall

/-! ### Queries outside the tree's domains

The tree queries only chain, leaf and Merkle domains, so key generation's honest computation makes
no query a predicate rejecting those domains accepts. -/

/-- A predicate rejecting every tweakable input whose payload is not `90` bytes long, as the
tree's payloads are not (`20`, `40` and `1600` bytes). -/
def RejectsTree (parameter : PublicParameter) (p : HashInput → Prop) : Prop :=
  ∀ domain payload, payload.length ≠ 90 → ¬ p (tweakableHashInput parameter domain payload)

theorem Concrete.tweakableHash_queryBound_zero_of_not
    (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput)
    (p : HashInput → Prop) [DecidablePred p]
    (hnot : ¬ p (tweakableHashInput parameter domain payload)) :
    (Concrete.tweakableHash parameter domain payload : OracleComp HashSpec Digest).IsQueryBoundP p 0 := by
  simp [Concrete.tweakableHash, Concrete.oracleHash, hnot]

section HonestKeygenParts

variable (parameter : PublicParameter) (p : HashInput → Prop) [DecidablePred p]

theorem Concrete.chainWalk_queryBound_zero_of_rejectsTree
    (htree : RejectsTree parameter p)
    (leafIndex : LeafIndex) (chain : ChainIndex) (position steps : Nat) (value : Digest) :
    (Concrete.chainWalk parameter leafIndex chain position steps value :
      OracleComp HashSpec Digest).IsQueryBoundP p 0 := by
  induction steps with
  | zero => simp [Concrete.chainWalk]
  | succ steps ih =>
      rw [Concrete.chainWalk]
      refine OracleComp.isQueryBoundP_bind (m := 0) ih ?_
      intro previous _
      split
      · exact Concrete.tweakableHash_queryBound_zero_of_not parameter _ _ p
          (htree _ _ (by rw [length_valueBytes]; omega))
      · simp

theorem Concrete.treeNode_queryBound_zero_of_rejectsTree
    (htree : RejectsTree parameter p)
    (secret : LeafIndex → ChainIndex → Digest) (levels : Nat) (node : MerkleNode) :
    (Concrete.treeNode parameter secret levels node :
      OracleComp HashSpec Digest).IsQueryBoundP p 0 := by
  induction levels generalizing node with
  | zero =>
      rw [Concrete.treeNode_zero_eq, Concrete.leafAt]
      refine OracleComp.isQueryBoundP_bind (m := 0)
        (Concrete.sequenceFin_queryBound_zero _ p fun chain =>
          Concrete.chainWalk_queryBound_zero_of_rejectsTree parameter p htree _ _ _ _ _) ?_
      intro endpoints _
      exact Concrete.tweakableHash_queryBound_zero_of_not parameter _ _ p
        (htree _ _ (by rw [length_leafPayload]; omega))
  | succ levels ih =>
      rw [Concrete.treeNode_succ_eq]
      refine OracleComp.isQueryBoundP_bind (m := 0) (ih _) ?_
      intro left _
      refine OracleComp.isQueryBoundP_bind (m := 0) (ih _) ?_
      intro right _
      split
      · exact Concrete.tweakableHash_queryBound_zero_of_not parameter _ _ p
          (htree _ _ (by rw [length_nodePayload]; omega))
      · simp

/-- Key generation's honest computation makes no query rejected by the tree's domains. -/
theorem Concrete.honestKeygen_queryBound_zero (htree : RejectsTree parameter p)
    (secret : LeafIndex → ChainIndex → Digest) :
    (Concrete.honestKeygen parameter secret : OracleComp HashSpec _).IsQueryBoundP p 0 :=
  Concrete.treeNode_queryBound_zero_of_rejectsTree parameter p htree secret _ _

end HonestKeygenParts

theorem treeCovers_rootNode (leafIndex : LeafIndex) :
    TreeCovers treeHeight Concrete.rootNode leafIndex := by
  have hleaf := leafIndex.isLt
  simp only [TreeCovers, Concrete.rootNode, treeHeight, lifetime] at hleaf ⊢
  omega

theorem treeSubtreeValid_rootNode : TreeSubtreeValid treeHeight Concrete.rootNode := by
  simp only [TreeSubtreeValid, Concrete.rootNode, treeHeight, lifetime]
  omega

/-- The honest computation of key generation queries each leaf address at most once. -/
theorem Concrete.rootTree_queryBound_leafAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (targetLeafIndex : LeafIndex) :
    (Concrete.honestKeygen parameter secret :
      OracleComp HashSpec _).IsQueryBoundP
        (AtHashAddress parameter (.leaf targetLeafIndex)) 1 := by
  unfold Concrete.honestKeygen
  simpa [treeCovers_rootNode] using
    Concrete.treeNode_queryBound_leafAddress parameter secret targetLeafIndex treeHeight
      Concrete.rootNode le_rfl treeSubtreeValid_rootNode

/-- A supported execution of key generation's honest computation from an empty cache contains at most one input at each leaf address. -/
theorem Concrete.CacheReplay.rootTree_cache_unique_leafAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (result : Digest) (cache : QueryCache HashSpec)
    (hmem : (result, cache) ∈ support
      ((simulateQ randomOracle
        (Concrete.honestKeygen parameter secret :
          OracleComp HashSpec _)).run ∅))
    (targetLeafIndex : LeafIndex) (left right : HashInput)
    (leftOutput rightOutput : HashOutput)
    (hleftP : AtHashAddress parameter (.leaf targetLeafIndex) left)
    (hrightP : AtHashAddress parameter (.leaf targetLeafIndex) right)
    (hleft : cache left = some leftOutput)
    (hright : cache right = some rightOutput) :
    left = right :=
  Concrete.CacheReplay.cache_unique_of_query_bound_one
    (Concrete.honestKeygen parameter secret :
      OracleComp HashSpec _)
    (AtHashAddress parameter (.leaf targetLeafIndex)) ∅ cache result
    (Concrete.rootTree_queryBound_leafAddress parameter secret targetLeafIndex)
    (by simp) hmem left right leftOutput rightOutput hleftP hrightP hleft hright

theorem Concrete.treeNode_queryBound_chainAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (targetLeafIndex : LeafIndex) (targetChain : ChainIndex) (targetStep : ChainStep)
    (levels : Nat) (node : MerkleNode)
    (hlevels : levels ≤ treeHeight) (hvalid : TreeSubtreeValid levels node) :
    (Concrete.treeNode parameter secret levels node :
      OracleComp HashSpec Digest).IsQueryBoundP
        (AtHashAddress parameter (.chain targetLeafIndex targetChain targetStep))
        (if TreeCovers levels node targetLeafIndex then 1 else 0) := by
  induction levels generalizing node with
  | zero =>
      rw [Concrete.treeNode_zero_eq]
      by_cases hcover : TreeCovers 0 node targetLeafIndex
      · have heq : node = targetLeafIndex := by
          apply Fin.ext
          unfold TreeCovers at hcover
          simp only [pow_zero, mul_one] at hcover
          omega
        subst targetLeafIndex
        simpa [hcover] using
          Concrete.leafAt_queryBound_chainAddress parameter secret node node
            targetChain targetStep
      · have hne : node ≠ targetLeafIndex := by
          intro heq
          subst targetLeafIndex
          apply hcover
          unfold TreeCovers
          simp
        simpa [hcover] using
          Concrete.leafAt_queryBound_zero_chainAddress_at_other_leafIndex parameter secret node
            targetLeafIndex targetChain targetStep hne
  | succ levels ih =>
      have hlevel : levels < treeHeight := Nat.lt_of_succ_le hlevels
      have hleftValid := childNode_subtreeValid levels node false hvalid
      have hrightValid := childNode_subtreeValid levels node true hvalid
      have hleft := ih (Concrete.childNode node false)
        (Nat.le_of_succ_le hlevels) hleftValid
      have hright := ih (Concrete.childNode node true)
        (Nat.le_of_succ_le hlevels) hrightValid
      rw [Concrete.treeNode_succ_eq]
      have hcontinuation (left : Digest) :
          (do
            let right ← Concrete.treeNode parameter secret levels
              (Concrete.childNode node true)
            Concrete.nodeHash parameter ⟨levels, hlevel⟩ node left right :
            OracleComp HashSpec Digest).IsQueryBoundP
              (AtHashAddress parameter (.chain targetLeafIndex targetChain targetStep))
              (if TreeCovers levels (Concrete.childNode node true) targetLeafIndex then 1 else 0) := by
        refine OracleComp.isQueryBoundP_bind (m := 0) hright ?_
        intro right _
        exact Concrete.tweakableHash_queryBound_atOtherAddress parameter
          (.chain targetLeafIndex targetChain targetStep) (.merkle ⟨levels, hlevel⟩ node)
          (Concrete.nodePayload left right) (by simp)
      have hall := OracleComp.isQueryBoundP_bind hleft
        (fun left _ => hcontinuation left)
      simpa only [hlevel, ↓reduceDIte, Nat.add_zero,
        treeCovers_children_sum levels node targetLeafIndex hvalid] using hall

/-- The honest computation of key generation queries each chain-step address at most once. -/
theorem Concrete.rootTree_queryBound_chainAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (targetLeafIndex : LeafIndex) (targetChain : ChainIndex) (targetStep : ChainStep) :
    (Concrete.honestKeygen parameter secret :
      OracleComp HashSpec _).IsQueryBoundP
        (AtHashAddress parameter (.chain targetLeafIndex targetChain targetStep)) 1 := by
  unfold Concrete.honestKeygen
  simpa [treeCovers_rootNode] using
    Concrete.treeNode_queryBound_chainAddress parameter secret targetLeafIndex targetChain
      targetStep treeHeight Concrete.rootNode le_rfl treeSubtreeValid_rootNode

/-- A supported execution of key generation's honest computation from an empty cache contains at most one input at each chain-step address. -/
theorem Concrete.CacheReplay.rootTree_cache_unique_chainAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (result : Digest) (cache : QueryCache HashSpec)
    (hmem : (result, cache) ∈ support
      ((simulateQ randomOracle
        (Concrete.honestKeygen parameter secret :
          OracleComp HashSpec _)).run ∅))
    (targetLeafIndex : LeafIndex) (targetChain : ChainIndex) (targetStep : ChainStep)
    (left right : HashInput) (leftOutput rightOutput : HashOutput)
    (hleftP : AtHashAddress parameter (.chain targetLeafIndex targetChain targetStep) left)
    (hrightP : AtHashAddress parameter (.chain targetLeafIndex targetChain targetStep) right)
    (hleft : cache left = some leftOutput)
    (hright : cache right = some rightOutput) :
    left = right :=
  Concrete.CacheReplay.cache_unique_of_query_bound_one
    (Concrete.honestKeygen parameter secret :
      OracleComp HashSpec _)
    (AtHashAddress parameter (.chain targetLeafIndex targetChain targetStep)) ∅ cache result
    (Concrete.rootTree_queryBound_chainAddress parameter secret targetLeafIndex
      targetChain targetStep)
    (by simp) hmem left right leftOutput rightOutput hleftP hrightP hleft hright
end leanXMSS.Security
end

end
