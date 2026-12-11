module

public import Proof.FirstLane.Bound

section

@[expose] public section

/-!
# The first lane at the adversary's own budget

`Proof/FirstLane/Bound.lean`'s coupling charges only the adversary's direct hash queries
(`directHashActionCost`) and the final verification's queries the first lane can charge. Its budget
here is the adversary's own hash queries plus the verification's charge (`verifierHazardCalls`: the
digest, the chain steps and the leaf, never the Merkle nodes), so the first lane's bound counts no
call of the signer.
-/

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace leanXMSS.Security.CappedChain

/-! ## The verifier's charge in the first lane -/

/-- The first lane's charge on the verifier: its digest, its chains' remaining
`verificationChainHashes = 69` steps and its leaf; its Merkle nodes are never hazards. -/
def verifierHazardCalls : Nat := 1 + (verificationChainHashes + 1)

theorem verifierHazardCalls_eq : verifierHazardCalls = 71 := by
  simp [verifierHazardCalls, verificationChainHashes, numChains, chainLength, winternitzBits,
    targetSum]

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

/- The tree's height and the chain count, unfolded to literals, unroll the verifier under `whnf`. -/
attribute [local irreducible] treeHeight numChains in
/-- **The verifier's charge in the first lane**: at most `verifierHazardCalls` of its hash queries
are inputs the first lane can charge. -/
theorem verify_firstLaneHazardBound (publicKey : PublicKey) (leafIndex : LeafIndex)
    (message : Message) (signature : Signature) :
    IsQueryBoundP (Concrete.scheme.verify publicKey leafIndex message signature)
      (OnHash (FirstLaneHazardInput publicKey.parameter publicKey.root)) verifierHazardCalls := by
  have hhc : IsQueryBoundP (Concrete.verify publicKey leafIndex message signature : HC Bool)
      (FirstLaneHazardInput publicKey.parameter publicKey.root) verifierHazardCalls := by
    unfold Concrete.verify
    refine isQueryBoundP_bind (n := 1) (m := verificationChainHashes + 1)
      (total_encodingHash _ _ _ _ _).isQueryBoundP
      (fun digest _ => ?_)
    split
    · rename_i encoding hdecode
      have hvalid := (TargetSum.decodeDigest_eq_some_iff.mp hdecode).2
      have hchains : IsTotalQueryBound
          (Concrete.recoverEndpoints publicKey.parameter leafIndex encoding signature : HC _)
          verificationChainHashes := by
        rw [← TargetSum.verificationWork_eq encoding hvalid]
        exact total_sequenceFin_sum _ _ fun chain => total_chainWalk _ _ _ _ _ _
      refine isQueryBoundP_bind (n := verificationChainHashes) (m := 1) (hchains.isQueryBoundP)
        (fun _ _ => ?_)
      refine isQueryBoundP_bind (n := 1) (m := 0)
        (by unfold Concrete.leafHash; exact (total_tweakableHash _ _ _).isQueryBoundP)
        (fun _ _ => ?_)
      unfold Concrete.verifyAfterLeaf
      exact isQueryBoundP_bind (n := 0) (m := 0)
        (authenticationRoot_hazardBound _ _ _ _ _ _) fun _ _ => isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _
  exact IsQueryBoundP.liftComp_subSpec (fun _ => Iff.rfl) hhc


/-- One adversary query spends its cost from the own budget. -/
theorem ownBudget_step (input : (OracleWorld + SigningSpec).Domain)
    (next : (OracleWorld + SigningSpec).Range input → OracleComp (OracleWorld + SigningSpec) Forgery)
    (remaining : Nat)
    (h : verifierHazardCalls ≤ remaining ∧
      IsQueryBoundP (liftM ((OracleWorld + SigningSpec).query input) >>= next) IsAdvHashAction
        (remaining - verifierHazardCalls))
    (answer : (OracleWorld + SigningSpec).Range input) :
    directHashActionCost input ≤ remaining ∧
      (verifierHazardCalls ≤ remaining - directHashActionCost input ∧
        IsQueryBoundP (next answer) IsAdvHashAction
          (remaining - directHashActionCost input - verifierHazardCalls)) := by
  obtain ⟨hV, hq⟩ := h
  rw [isQueryBoundP_query_bind_iff] at hq
  obtain ⟨hcan, hnext⟩ := hq
  have hn := hnext answer
  rcases input with (n | hashInput) | request
  · simp only [directHashActionCost, IsAdvHashAction, Nat.sub_zero] at hn ⊢
    exact ⟨Nat.zero_le _, hV, by simpa using hn⟩
  · simp only [directHashActionCost, IsAdvHashAction] at hn hcan ⊢
    simp at hn hcan
    refine ⟨by omega, by omega, ?_⟩
    rwa [Nat.sub_right_comm]
  · simp only [directHashActionCost, IsAdvHashAction, Nat.sub_zero] at hn ⊢
    exact ⟨Nat.zero_le _, hV, by simpa using hn⟩

end leanXMSS.Security.CappedChain
end

end
