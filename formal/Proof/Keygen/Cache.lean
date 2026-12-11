module

public import Proof.Keygen.MerkleBound

section

@[expose] public section

/-!
# The cache key generation leaves

The cache of the lazy key generation `Concrete.keygen` is one that `Concrete.honestKeygen` leaves
from an empty cache (`Concrete.keygen_support_rootTree`). Hence it holds at most one input per
leaf, chain and Merkle address (`Concrete.keygen_cache_unique_leafAddress`,
`Concrete.keygen_cache_unique_chainAddress`, `Concrete.keygen_cache_unique_merkleAddress`) and no
encoding input (`Concrete.keygen_cache_none_encodingInput`).
-/

open OracleComp OracleSpec

namespace leanXMSS.Security

theorem Concrete.keygen_support_rootTree
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅)) :
    ∃ (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
      (result : Digest),
      keyResult.1 = (⟨result, parameter⟩,
        SecretKey.withoutPrecomputation parameter result secret) ∧
      (result, keyResult.2) ∈ support
        ((simulateQ randomOracle
          (Concrete.honestKeygen parameter secret :
            OracleComp HashSpec _)).run ∅) := by
  unfold Concrete.keygen at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨parameter, parameterCache⟩, hparameter, hmem⟩ := hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨secret, secretCache⟩, hsecret, hmem⟩ := hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨result, resultCache⟩, hresult, hout⟩ := hmem
  simp only [simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hout
  cases hout
  have h1 : parameterCache = ∅ :=
    xmssRom_lift_probComp_cache_eq Concrete.samplePublicParameter ∅ (parameter, parameterCache) hparameter
  have h2 : secretCache = parameterCache :=
    xmssRom_lift_probComp_cache_eq Concrete.sampleSecret parameterCache (secret, secretCache) hsecret
  let honest : OracleComp HashSpec (Digest) :=
    Concrete.honestKeygen parameter secret
  have hroute :
      simulateQ romImpl (liftM honest) =
        simulateQ (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp)) honest := by
    simp only [romImpl]
    exact QueryImpl.simulateQ_add_liftM_right (unifFwdImpl HashSpec)
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp)) honest
  rw [hroute, h2, h1] at hresult
  exact ⟨parameter, secret, result, rfl, hresult⟩

/-- Key generation's honest computation queries no input of an encoding input's `125` bytes. -/
theorem Concrete.honestKeygen_queryBound_zero_encodingLength
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest) :
    (Concrete.honestKeygen parameter secret :
      OracleComp HashSpec _).IsQueryBoundP (fun input => input.length = 125) 0 :=
  Concrete.honestKeygen_queryBound_zero parameter _
    (fun domain payload hne hlength => hne (by
      rw [length_tweakableHashInput] at hlength
      omega)) secret

theorem Concrete.keygen_cache_unique_leafAddress
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (targetLeafIndex : LeafIndex) (left right : HashInput)
    (leftOutput rightOutput : HashOutput)
    (hleftP : AtHashAddress keyResult.1.2.parameter (.leaf targetLeafIndex) left)
    (hrightP : AtHashAddress keyResult.1.2.parameter (.leaf targetLeafIndex) right)
    (hleft : keyResult.2 left = some leftOutput)
    (hright : keyResult.2 right = some rightOutput) :
    left = right := by
  obtain ⟨parameter, secret, root, hkey, hroot⟩ :=
    Concrete.keygen_support_rootTree keyResult hmem
  rw [hkey] at hleftP hrightP
  exact Concrete.CacheReplay.rootTree_cache_unique_leafAddress parameter secret root
    keyResult.2 hroot targetLeafIndex left right leftOutput rightOutput
    hleftP hrightP hleft hright

theorem Concrete.keygen_cache_unique_chainAddress
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (targetLeafIndex : LeafIndex) (targetChain : ChainIndex) (targetStep : ChainStep)
    (left right : HashInput) (leftOutput rightOutput : HashOutput)
    (hleftP : AtHashAddress keyResult.1.2.parameter
      (.chain targetLeafIndex targetChain targetStep) left)
    (hrightP : AtHashAddress keyResult.1.2.parameter
      (.chain targetLeafIndex targetChain targetStep) right)
    (hleft : keyResult.2 left = some leftOutput)
    (hright : keyResult.2 right = some rightOutput) :
    left = right := by
  obtain ⟨parameter, secret, root, hkey, hroot⟩ :=
    Concrete.keygen_support_rootTree keyResult hmem
  rw [hkey] at hleftP hrightP
  exact Concrete.CacheReplay.rootTree_cache_unique_chainAddress parameter secret root
    keyResult.2 hroot targetLeafIndex targetChain targetStep left right leftOutput rightOutput
    hleftP hrightP hleft hright

theorem Concrete.keygen_cache_unique_merkleAddress
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (targetLevel : MerkleLevel) (targetNode : MerkleNode)
    (left right : HashInput) (leftOutput rightOutput : HashOutput)
    (hleftP : AtHashAddress keyResult.1.2.parameter
      (.merkle targetLevel targetNode) left)
    (hrightP : AtHashAddress keyResult.1.2.parameter
      (.merkle targetLevel targetNode) right)
    (hleft : keyResult.2 left = some leftOutput)
    (hright : keyResult.2 right = some rightOutput) :
    left = right := by
  obtain ⟨parameter, secret, root, hkey, hroot⟩ :=
    Concrete.keygen_support_rootTree keyResult hmem
  rw [hkey] at hleftP hrightP
  exact Concrete.CacheReplay.rootTree_cache_unique_merkleAddress parameter secret root
    keyResult.2 hroot targetLevel targetNode left right leftOutput rightOutput
    hleftP hrightP hleft hright

/-- Key generation evaluates only chain, leaf, and Merkle domains, whose inputs are not `125` bytes
long, so its cache contains no encoding input. -/
theorem Concrete.keygen_cache_none_encodingInput
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (targetParameter : PublicParameter) (targetRoot : Digest)
    (targetLeafIndex : LeafIndex) (targetInput : Message × Randomness) :
    keyResult.2
      (Concrete.CacheView.encodingInput targetParameter targetRoot targetLeafIndex targetInput) =
        none := by
  obtain ⟨parameter, secret, root, hkey, hroot⟩ :=
    Concrete.keygen_support_rootTree keyResult hmem
  apply Concrete.CacheReplay.cache_none_of_zero_query_bound
    (Concrete.honestKeygen parameter secret :
      OracleComp HashSpec _)
    (Concrete.CacheView.encodingInput targetParameter targetRoot targetLeafIndex targetInput)
    ∅ keyResult.2 root
  · exact (Concrete.honestKeygen_queryBound_zero_encodingLength parameter secret).of_imp (by
        intro input hinput
        subst input
        rw [Concrete.CacheView.encodingInput]
        exact length_encodingHashInput _ _ _ _ _)
  · simp
  · exact hroot

end leanXMSS.Security
end

end
