module

public import Proof.SecondLane.Structural

section

@[expose] public section

/-!
# Encoding inputs are never moved

`keygenStructuralTargetInput` fixes every encoding input (`keygenStructuralTargetInput_encodingInput`),
so an encoding hash query is never a moved query (`encodingHashQuery_structuralQuery_disjoint`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security

theorem keygenChainTargetInput_encodingInput_eq_self
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (payload : Message × Randomness) :
    keygenChainTargetInput secretKey cache
      (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root leafIndex payload) =
    Concrete.CacheView.encodingInput secretKey.parameter secretKey.root leafIndex payload := by
  unfold keygenChainTargetInput
  split
  · rename_i h
    obtain ⟨value, hinput⟩ := h.choose_spec
    exact absurd hinput (Concrete.CacheView.encodingInput_ne_chainInput _ _ _ _ _ _ _ _ _)
  · rfl

theorem CappedLeaf.keygenLeafTargetInput_encodingInput_eq_self
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (payload : Message × Randomness) :
    CappedLeaf.keygenLeafTargetInput secretKey cache
      (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root leafIndex payload) =
    Concrete.CacheView.encodingInput secretKey.parameter secretKey.root leafIndex payload := by
  unfold CappedLeaf.keygenLeafTargetInput
  split
  · rename_i h
    obtain ⟨endpoints, hinput⟩ := h.choose_spec
    exact absurd hinput (Concrete.CacheView.encodingInput_ne_leafInput _ _ _ _ _ _ _)
  · rfl

theorem CappedMerkle.keygenMerkleTargetInput_encodingInput_eq_self
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (payload : Message × Randomness) :
    CappedMerkle.keygenMerkleTargetInput secretKey cache
      (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root leafIndex payload) =
    Concrete.CacheView.encodingInput secretKey.parameter secretKey.root leafIndex payload := by
  unfold CappedMerkle.keygenMerkleTargetInput
  split
  · rename_i h
    obtain ⟨left, right, hinput⟩ := h.choose_spec
    exact absurd hinput (Concrete.CacheView.encodingInput_ne_merkleInput _ _ _ _ _ _ _ _ _)
  · rfl

@[simp]
theorem keygenStructuralTargetInput_encodingInput
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (payload : Message × Randomness) :
    keygenStructuralTargetInput secretKey cache
      (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root leafIndex payload) =
    Concrete.CacheView.encodingInput secretKey.parameter secretKey.root leafIndex payload := by
  unfold keygenStructuralTargetInput
  rw [keygenChainTargetInput_encodingInput_eq_self,
    CappedLeaf.keygenLeafTargetInput_encodingInput_eq_self,
    CappedMerkle.keygenMerkleTargetInput_encodingInput_eq_self]

theorem encodingHashQuery_structuralQuery_disjoint
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (input : OracleWorld.Domain) :
    ¬(CappedEncodingMonitor.IsEncodingHashQuery secretKey.parameter secretKey.root input ∧
      Rom.IsRelevantHashQuery (fun hashInput =>
        keygenStructuralTargetInput secretKey cache hashInput ≠ hashInput) input) := by
  cases input with
  | inl index => simp [CappedEncodingMonitor.IsEncodingHashQuery]
  | inr hashInput =>
      intro hboth
      rcases hboth with ⟨hencoding, hstructural⟩
      change (encodingInputLeafIndex? secretKey.parameter secretKey.root hashInput).isSome at hencoding
      change keygenStructuralTargetInput secretKey cache hashInput ≠ hashInput at hstructural
      cases hleafIndex : encodingInputLeafIndex? secretKey.parameter secretKey.root hashInput with
      | none => simp [hleafIndex] at hencoding
      | some leafIndex =>
          obtain ⟨payload, hpayload⟩ :=
            exists_encodingInput_of_encodingInputLeafIndex?_eq_some
              secretKey.parameter secretKey.root hashInput leafIndex hleafIndex
          rw [← hpayload] at hstructural
          exact hstructural
            (keygenStructuralTargetInput_encodingInput secretKey cache leafIndex payload)

end leanXMSS.Security
end

end
