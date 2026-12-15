module

public import Proof.Keygen.Signing

section

@[expose] public section

/-!
# One target for the structural inputs

`keygenStructuralTargetInput` composes the chain, leaf and Merkle targets: it sends a chain step,
leaf or Merkle input to the honest input key generation cached at its address
(`keygenStructuralTargetInput_chainInput`, `keygenStructuralTargetInput_leafInput`,
`keygenStructuralTargetInput_merkleInput`), and fixes every other input. An adaptive fresh
collision against one target is one against any target that agrees with it on the inputs it moves
(`adaptiveFreshDigestCollisionWith_of_target_eq`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security

noncomputable def keygenStructuralTargetInput
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (input : HashInput) : HashInput :=
  CappedMerkle.keygenMerkleTargetInput secretKey cache
    (CappedLeaf.keygenLeafTargetInput secretKey cache
      (keygenChainTargetInput secretKey cache input))

theorem keygenChainTargetInput_leafInput_eq_self
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (endpoints : ChainIndex → Digest) :
    keygenChainTargetInput secretKey cache
      (Concrete.CacheView.leafInput secretKey.parameter leafIndex endpoints) =
    Concrete.CacheView.leafInput secretKey.parameter leafIndex endpoints := by
  unfold keygenChainTargetInput
  split
  · rename_i h
    obtain ⟨value, hinput⟩ := h.choose_spec
    have hdomain := domain_eq_of_tweakableHashInput_eq secretKey.parameter
      hinput
    cases hdomain
  · rfl

theorem keygenChainTargetInput_merkleInput_eq_self
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (level : MerkleLevel) (node : MerkleNode) (left right : Digest) :
    keygenChainTargetInput secretKey cache
      (Concrete.CacheView.merkleInput secretKey.parameter level node left right) =
    Concrete.CacheView.merkleInput secretKey.parameter level node left right := by
  unfold keygenChainTargetInput
  split
  · rename_i h
    obtain ⟨value, hinput⟩ := h.choose_spec
    have hdomain := domain_eq_of_tweakableHashInput_eq secretKey.parameter
      hinput
    cases hdomain
  · rfl

theorem CappedLeaf.keygenLeafTargetInput_chainInput_eq_self
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep)
    (value : Digest) :
    CappedLeaf.keygenLeafTargetInput secretKey cache
      (Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step value) =
    Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step value := by
  unfold CappedLeaf.keygenLeafTargetInput
  split
  · rename_i h
    obtain ⟨endpoints, hinput⟩ := h.choose_spec
    have hdomain := domain_eq_of_tweakableHashInput_eq secretKey.parameter
      hinput
    cases hdomain
  · rfl

theorem CappedLeaf.keygenLeafTargetInput_merkleInput_eq_self
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (level : MerkleLevel) (node : MerkleNode) (left right : Digest) :
    CappedLeaf.keygenLeafTargetInput secretKey cache
      (Concrete.CacheView.merkleInput secretKey.parameter level node left right) =
    Concrete.CacheView.merkleInput secretKey.parameter level node left right := by
  unfold CappedLeaf.keygenLeafTargetInput
  split
  · rename_i h
    obtain ⟨endpoints, hinput⟩ := h.choose_spec
    have hdomain := domain_eq_of_tweakableHashInput_eq secretKey.parameter
      hinput
    cases hdomain
  · rfl

theorem CappedMerkle.keygenMerkleTargetInput_chainInput_eq_self
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep)
    (value : Digest) :
    CappedMerkle.keygenMerkleTargetInput secretKey cache
      (Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step value) =
    Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step value := by
  unfold CappedMerkle.keygenMerkleTargetInput
  split
  · rename_i h
    obtain ⟨left, right, hinput⟩ := h.choose_spec
    have hdomain := domain_eq_of_tweakableHashInput_eq secretKey.parameter
      hinput
    cases hdomain
  · rfl

theorem CappedMerkle.keygenMerkleTargetInput_leafInput_eq_self
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (endpoints : ChainIndex → Digest) :
    CappedMerkle.keygenMerkleTargetInput secretKey cache
      (Concrete.CacheView.leafInput secretKey.parameter leafIndex endpoints) =
    Concrete.CacheView.leafInput secretKey.parameter leafIndex endpoints := by
  unfold CappedMerkle.keygenMerkleTargetInput
  split
  · rename_i h
    obtain ⟨left, right, hinput⟩ := h.choose_spec
    have hdomain := domain_eq_of_tweakableHashInput_eq secretKey.parameter
      hinput
    cases hdomain
  · rfl

@[simp]
theorem keygenStructuralTargetInput_chainInput
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep)
    (value : Digest) :
    keygenStructuralTargetInput secretKey cache
      (Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step value) =
    keygenChainTargetInput secretKey cache
      (Concrete.CacheView.chainInput secretKey.parameter leafIndex chain step value) := by
  unfold keygenStructuralTargetInput
  rw [keygenChainTargetInput_chainInput,
    CappedLeaf.keygenLeafTargetInput_chainInput_eq_self,
    CappedMerkle.keygenMerkleTargetInput_chainInput_eq_self]

@[simp]
theorem keygenStructuralTargetInput_leafInput
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (endpoints : ChainIndex → Digest) :
    keygenStructuralTargetInput secretKey cache
      (Concrete.CacheView.leafInput secretKey.parameter leafIndex endpoints) =
    CappedLeaf.keygenLeafTargetInput secretKey cache
      (Concrete.CacheView.leafInput secretKey.parameter leafIndex endpoints) := by
  unfold keygenStructuralTargetInput
  rw [keygenChainTargetInput_leafInput_eq_self,
    CappedLeaf.keygenLeafTargetInput_leafInput,
    CappedMerkle.keygenMerkleTargetInput_leafInput_eq_self]

@[simp]
theorem keygenStructuralTargetInput_merkleInput
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (level : MerkleLevel) (node : MerkleNode) (left right : Digest) :
    keygenStructuralTargetInput secretKey cache
      (Concrete.CacheView.merkleInput secretKey.parameter level node left right) =
    CappedMerkle.keygenMerkleTargetInput secretKey cache
      (Concrete.CacheView.merkleInput secretKey.parameter level node left right) := by
  unfold keygenStructuralTargetInput
  rw [keygenChainTargetInput_merkleInput_eq_self,
    CappedLeaf.keygenLeafTargetInput_merkleInput_eq_self,
    CappedMerkle.keygenMerkleTargetInput_merkleInput]

theorem leafInput_exists_of_keygenLeafTargetInput_ne
    (secretKey : SecretKey) (cache : QueryCache HashSpec) (input : HashInput)
    (hne : CappedLeaf.keygenLeafTargetInput secretKey cache input ≠ input) :
    ∃ leafIndex endpoints,
      input = Concrete.CacheView.leafInput secretKey.parameter leafIndex endpoints := by
  unfold CappedLeaf.keygenLeafTargetInput at hne
  split at hne
  · assumption
  · exact (hne rfl).elim

theorem merkleInput_exists_of_keygenMerkleTargetInput_ne
    (secretKey : SecretKey) (cache : QueryCache HashSpec) (input : HashInput)
    (hne : CappedMerkle.keygenMerkleTargetInput secretKey cache input ≠ input) :
    ∃ address : MerkleLevel × MerkleNode, ∃ left right,
      input = Concrete.CacheView.merkleInput secretKey.parameter address.1
        address.2 left right := by
  unfold CappedMerkle.keygenMerkleTargetInput at hne
  split at hne
  · assumption
  · exact (hne rfl).elim

theorem adaptiveFreshDigestCollisionWith_of_target_eq
    (initialCache finalCache : QueryCache HashSpec)
    (sourceTarget target : HashInput → HashInput)
    (heq : ∀ input, sourceTarget input ≠ input →
      target input = sourceTarget input)
    (hcollision : Rom.AdaptiveFreshDigestCollisionWith initialCache finalCache
      sourceTarget) :
    Rom.AdaptiveFreshDigestCollisionWith initialCache finalCache target := by
  obtain ⟨input, output, targetOutput, hfinal, hfresh, htarget, hdigest⟩ :=
    hcollision
  have hne : sourceTarget input ≠ input := by
    intro hsame
    rw [hsame, hfresh] at htarget
    contradiction
  refine ⟨input, output, targetOutput, hfinal, hfresh, ?_, ?_⟩
  · rw [heq input hne]
    exact htarget
  · rw [heq input hne]
    exact hdigest

end leanXMSS.Security
end

end
