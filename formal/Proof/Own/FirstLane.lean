module

public import Proof.FirstLane.Bound

section

@[expose] public section

/-!
# The Merkle path charges the first lane nothing

The first lane charges digest inputs and the chain and leaf inputs a probe can reach
(`FirstLaneHazardInput`), never a Merkle node input (`not_firstLaneHazardInput_merkle`), so recomputing the root from a leaf along an
authentication path makes no charged query (`authenticationRoot_hazardBound`).
-/

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace leanXMSS.Security.CappedChain

/-- A Merkle node input is never one the first lane charges. -/
theorem not_firstLaneHazardInput_merkle (parameter : PublicParameter) (root : Digest) (level : MerkleLevel)
    (node : MerkleNode) (payload : HashInput) (hpayload : payload.length ≠ 82) :
    ¬FirstLaneHazardInput parameter root (tweakableHashInput parameter (.merkle level node) payload) := by
  rintro (hencoding | hchain | hleaf)
  · obtain ⟨leafIndex, hleafIndex⟩ := Option.isSome_iff_exists.mp hencoding
    obtain ⟨input, hinput⟩ :=
      exists_encodingInput_of_encodingInputLeafIndex?_eq_some _ _ _ _ hleafIndex
    exact encodingHashInput_ne_tweakableHashInput _ _ _ _ _ _ _ _ hpayload hinput
  · obtain ⟨probe, hprobe⟩ := Option.isSome_iff_exists.mp hchain
    unfold globalChainInputProbe? at hprobe
    split at hprobe
    · rename_i h
      have := domain_eq_of_tweakableHashInput_eq parameter h.choose_spec
      simp [ChainKey.chainDomain] at this
    · cases hprobe
  · obtain ⟨data, hdata⟩ := Option.isSome_iff_exists.mp hleaf
    have h := (globalLeafInputData?_eq_some_iff parameter _ data).mp hdata
    have := domain_eq_of_tweakableHashInput_eq parameter h
    simp [ChainKey.leafDomain] at this

local notation "HC" => OracleComp HashSpec

attribute [local irreducible] treeHeight in
theorem authenticationRoot_hazardBound (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex)
    (signature : Signature) :
    ∀ (levels : Nat) (leaf : Digest),
      IsQueryBoundP (Concrete.authenticationRoot parameter leafIndex signature levels leaf : HC Digest)
        (FirstLaneHazardInput parameter root) 0
  | 0, _ => isQueryBoundP_pure _ _ _
  | levels + 1, leaf => by
      rw [Concrete.authenticationRoot.eq_2]
      refine isQueryBoundP_bind (n := 0) (m := 0)
        (authenticationRoot_hazardBound parameter root leafIndex signature levels leaf)
          fun current _ => ?_
      unfold Concrete.authenticationNodeHash
      split
      · have hnode : ∀ (level : MerkleLevel) (node : MerkleNode) (left right : Digest),
            IsQueryBoundP (Concrete.nodeHash parameter level node left right : HC Digest)
              (FirstLaneHazardInput parameter root) 0 := by
          intro level node left right
          unfold Concrete.nodeHash Concrete.tweakableHash
          rw [Concrete.oracleHash, HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff]
          have hnot := not_firstLaneHazardInput_merkle parameter root level node
            (Concrete.nodePayload left right) (by simp)
          refine ⟨Or.inl hnot, fun _ => ?_⟩
          rw [ite_eq_right hnot]
          simp
        split
        · exact hnode _ _ _ _
        · exact hnode _ _ _ _
      · exact isQueryBoundP_pure _ _ _

end leanXMSS.Security.CappedChain
end

end
