module

public import Proof.Selected.Events
public import Proof.Selected.VerifyCount

section

@[expose] public section

/-!
# The selected structural collisions as fresh collisions

After key generation the game is the adversary's phase and verification's digest query
(`adversaryThenDigest`), then the rest of verification (`verifyAfterDigestOutcome`)
(`detailedGameAfterKeygen_eq_bind`). After this prefix the digest is cached
(`adversaryThenDigest_encodingInput_cached`), so the forgery's first dishonest chain in the final
cache is already its first dishonest chain after the prefix (`isSelectedChain_prefix_of_final`).

`selectedTargetInput` is key generation's structural target on the selected chains' inputs at one
leaf index, the leaf inputs and the Merkle inputs, and fixes every other input. A selected
structural collision is a fresh collision against the prefix's selected target
(`selectedStructuralCollision_orientation`); a fresh collision splits at the prefix's cache
(`adaptiveFreshDigestCollisionWith_split`), and one already in the prefix is a fresh collision
against key generation's structural target
(`adaptiveFreshDigestCollisionWith_structural_of_selected`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security.Selected

/-! ## The split -/

/-- The adversary's phase after key generation, with its signing log, then verification's digest
query. -/
noncomputable def adversaryThenDigest (adversary : Adversary) (publicKey : PublicKey)
    (secretKey : SecretKey) : OracleComp OracleWorld ((Forgery × QueryLog SigningSpec) × Digest) := do
  let result ← (simulateQ (forwardOracles + signingOracle Concrete.scheme secretKey)
    (adversary.main publicKey)).run
  let digest ← liftM (Concrete.encodingHash publicKey.parameter publicKey.root result.1.leafIndex
    result.1.message result.1.signature.randomness : OracleComp HashSpec Digest)
  pure (result, digest)

/-- The rest of the game after the digest: the rest of verification, then the outcome. -/
noncomputable def verifyAfterDigestOutcome (publicKey : PublicKey) (secretKey : SecretKey)
    (prefixResult : (Forgery × QueryLog SigningSpec) × Digest) : OracleComp OracleWorld GameOutcome := do
  let verified ← liftM (verifyAfterDigest publicKey prefixResult.1.1.leafIndex
    prefixResult.1.1.signature prefixResult.2)
  pure ⟨publicKey, secretKey, prefixResult.1.1, prefixResult.1.2, verified⟩

theorem detailedGameAfterKeygen_eq_bind (adversary : Adversary) (publicKey : PublicKey)
    (secretKey : SecretKey) :
    detailedGameAfterKeygen Concrete.scheme adversary publicKey secretKey =
      adversaryThenDigest adversary publicKey secretKey >>=
        verifyAfterDigestOutcome publicKey secretKey := by
  unfold detailedGameAfterKeygen adversaryThenDigest verifyAfterDigestOutcome
  simp only [bind_assoc, pure_bind]
  congr 1

/-- The outcome a prefix result determines, with the verdict left open. -/
def prefixOutcome (publicKey : PublicKey) (secretKey : SecretKey)
    (prefixResult : (Forgery × QueryLog SigningSpec) × Digest) : GameOutcome :=
  ⟨publicKey, secretKey, prefixResult.1.1, prefixResult.1.2, false⟩

theorem verifyAfterDigestOutcome_support (publicKey : PublicKey) (secretKey : SecretKey)
    (prefixResult : (Forgery × QueryLog SigningSpec) × Digest) (cache : QueryCache HashSpec)
    (execution : GameOutcome × QueryCache HashSpec)
    (hmem : execution ∈ support
      ((simulateQ romImpl (verifyAfterDigestOutcome publicKey secretKey prefixResult)).run cache)) :
    execution.1.secretKey = secretKey ∧ execution.1.forgery = prefixResult.1.1 := by
  unfold verifyAfterDigestOutcome at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨_, _, hpure⟩ := hmem
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hpure
  subst hpure
  exact ⟨rfl, rfl⟩

theorem adversaryThenDigest_encodingInput_cached (adversary : Adversary) (publicKey : PublicKey)
    (secretKey : SecretKey) (cache : QueryCache HashSpec)
    (prefixResult : ((Forgery × QueryLog SigningSpec) × Digest) × QueryCache HashSpec)
    (hmem : prefixResult ∈ support
      ((simulateQ romImpl (adversaryThenDigest adversary publicKey secretKey)).run cache)) :
    ∃ output, prefixResult.2 (Concrete.encodingHashInput publicKey.parameter publicKey.root
      prefixResult.1.1.1.leafIndex prefixResult.1.1.1.message
      prefixResult.1.1.1.signature.randomness) = some output := by
  unfold adversaryThenDigest at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨result, _, hmem⟩ := hmem
  unfold Concrete.encodingHash Concrete.oracleHash at hmem
  rw [HasQuery.instOfMonadLift_query, liftM_bind, bind_assoc, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at hmem
  obtain ⟨answer, hanswer, hmem⟩ := hmem
  simp only [liftM_pure, pure_bind, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hmem
  subst hmem
  change answer ∈ support ((simulateQ romImpl (liftM (OracleWorld.query (.inr
    (Concrete.encodingHashInput publicKey.parameter publicKey.root result.1.1.leafIndex
      result.1.1.message result.1.1.signature.randomness))))).run result.2) at hanswer
  rw [simulateQ_spec_query] at hanswer
  exact ⟨_, QueryImpl.withCaching_run_caches uniformSampleImpl _ result.2 answer hanswer⟩

/-! ## Key generation's facts -/

section Keygen

variable (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
  (hkeygen : keyResult ∈ support ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
include hkeygen

theorem keygen_parameter_eq : keyResult.1.1.parameter = keyResult.1.2.parameter :=
  CappedChain.keygen_parameter_eq ((keyResult.1.1, Concrete.erasePrecomputation keyResult.1.2), keyResult.2)
    (Concrete.precomputedKeygen_support_oldKeygen keyResult (by simpa only [Concrete.scheme] using hkeygen))

theorem keygen_root_eq : keyResult.1.1.root = keyResult.1.2.root :=
  CappedChain.keygen_root_eq ((keyResult.1.1, Concrete.erasePrecomputation keyResult.1.2), keyResult.2)
    (Concrete.precomputedKeygen_support_oldKeygen keyResult (by simpa only [Concrete.scheme] using hkeygen))

/-- An honest chain value is key generation's in every larger cache. -/
theorem honestChainValue_eq_keygen (cache : QueryCache HashSpec) (hle : keyResult.2 ≤ cache)
    (outcome : GameOutcome) (hsecret : outcome.secretKey = keyResult.1.2) (chain : ChainIndex)
    (digit : Digit) :
    honestChainValue cache outcome chain digit =
      Wots.walk (Concrete.CacheView.chainStep keyResult.2 keyResult.1.2.parameter
        outcome.forgery.leafIndex chain) 0 digit.val
        (keyResult.1.2.chainStart outcome.forgery.leafIndex chain) := by
  unfold honestChainValue Wots.signChain
  rw [hsecret]
  exact (Concrete.precomputedKeygen_chainWalk_eq_of_cache_le keyResult
    (by simpa only [Concrete.scheme] using hkeygen) cache hle _ chain digit.val
    (Nat.le_pred_of_lt digit.isLt)).symm

end Keygen

/-! ## The selected chain -/

/-- `chain` is the first dishonest chain of the forgery's encoding in `cache`. -/
def IsSelectedChain (cache : QueryCache HashSpec) (outcome : GameOutcome) (chain : ChainIndex) :
    Prop :=
  ∃ encoding, forgedEncoding? cache outcome = some encoding ∧
    IsFirstDishonestChain cache outcome encoding chain

theorem IsFirstDishonestChain.eq {cache : QueryCache HashSpec} {outcome : GameOutcome}
    {encoding : Encoding} {chain other : ChainIndex}
    (hchain : IsFirstDishonestChain cache outcome encoding chain)
    (hother : IsFirstDishonestChain cache outcome encoding other) : chain = other := by
  rcases lt_trichotomy chain other with hlt | heq | hgt
  · exact absurd (hother.2 chain hlt) hchain.1
  · exact heq
  · exact absurd (hchain.2 other hgt) hother.1

theorem IsSelectedChain.eq {cache : QueryCache HashSpec} {outcome : GameOutcome}
    {chain other : ChainIndex} (hchain : IsSelectedChain cache outcome chain)
    (hother : IsSelectedChain cache outcome other) : chain = other := by
  obtain ⟨encoding, hencoding, hfirst⟩ := hchain
  obtain ⟨encoding', hencoding', hfirst'⟩ := hother
  rw [hencoding] at hencoding'
  cases hencoding'
  exact hfirst.eq hfirst'

/-- The first dishonest chain after the prefix is the final one: the digest is cached after the
prefix, and the honest chain values are key generation's. -/
theorem isSelectedChain_prefix_of_final (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (prefixResult : ((Forgery × QueryLog SigningSpec) × Digest) × QueryCache HashSpec)
    (hprefix : prefixResult ∈ support
      ((simulateQ romImpl (adversaryThenDigest adversary keyResult.1.1 keyResult.1.2)).run keyResult.2))
    (execution : GameOutcome × QueryCache HashSpec)
    (hcont : execution ∈ support ((simulateQ romImpl
      (verifyAfterDigestOutcome keyResult.1.1 keyResult.1.2 prefixResult.1)).run prefixResult.2))
    (chain : ChainIndex) (hchain : IsSelectedChain execution.2 execution.1 chain) :
    IsSelectedChain prefixResult.2 (prefixOutcome keyResult.1.1 keyResult.1.2 prefixResult.1) chain := by
  obtain ⟨hsecret, hforgery⟩ := verifyAfterDigestOutcome_support _ _ _ _ _ hcont
  have hle1 := xmssRom_cache_le _ _ _ hprefix
  have hle2 := xmssRom_cache_le _ _ _ hcont
  obtain ⟨output, hcached⟩ :=
    adversaryThenDigest_encodingInput_cached adversary _ _ _ _ hprefix
  rw [keygen_parameter_eq keyResult hkeygen, keygen_root_eq keyResult hkeygen] at hcached
  have hencoding : forgedEncoding? prefixResult.2 (prefixOutcome keyResult.1.1 keyResult.1.2
      prefixResult.1) = forgedEncoding? execution.2 execution.1 := by
    unfold forgedEncoding?
    rw [hsecret, hforgery]
    change TargetSum.decodeDigest (Concrete.CacheView.digestAt prefixResult.2
        (Concrete.encodingHashInput keyResult.1.2.parameter keyResult.1.2.root
          prefixResult.1.1.1.leafIndex prefixResult.1.1.1.message
          prefixResult.1.1.1.signature.randomness)) =
      TargetSum.decodeDigest (Concrete.CacheView.digestAt execution.2
        (Concrete.encodingHashInput keyResult.1.2.parameter keyResult.1.2.root
          prefixResult.1.1.1.leafIndex prefixResult.1.1.1.message
          prefixResult.1.1.1.signature.randomness))
    rw [Concrete.CacheView.digestAt_eq_of_cache_eq_some hcached,
      Concrete.CacheView.digestAt_eq_of_cache_eq_some (hle2 hcached)]
  have hhonest : ∀ chain digit, honestChainValue prefixResult.2
      (prefixOutcome keyResult.1.1 keyResult.1.2 prefixResult.1) chain digit =
      honestChainValue execution.2 execution.1 chain digit := by
    intro chain digit
    rw [honestChainValue_eq_keygen keyResult hkeygen _ hle1 _ rfl,
      honestChainValue_eq_keygen keyResult hkeygen _ (hle1.trans hle2) _ hsecret, hforgery]
    rfl
  have hforgery' : (prefixOutcome keyResult.1.1 keyResult.1.2 prefixResult.1).forgery =
      execution.1.forgery := hforgery.symm
  obtain ⟨encoding, hdecode, hfirst⟩ := hchain
  refine ⟨encoding, hencoding.trans hdecode, ?_, fun earlier hearlier => ?_⟩
  · rw [hhonest, hforgery']
    exact hfirst.1
  · rw [hhonest, hforgery']
    exact hfirst.2 earlier hearlier

/-! ## The selected target -/

open Classical in
/-- Key generation's structural target on the inputs of the `selected` chains at `leafIndex`, the
leaf inputs and the Merkle inputs; every other input is fixed. -/
noncomputable def selectedTargetInput (secretKey : SecretKey) (keyCache : QueryCache HashSpec)
    (leafIndex : LeafIndex) (selected : ChainIndex → Prop) (input : HashInput) : HashInput :=
  if (∃ chain, selected chain ∧ IsChainInputAt secretKey.parameter leafIndex chain input) ∨
      IsLeafInput secretKey.parameter input ∨ IsMerkleInput secretKey.parameter input then
    keygenStructuralTargetInput secretKey keyCache input
  else input

section SelectedTarget

variable {secretKey : SecretKey} {keyCache : QueryCache HashSpec} {leafIndex : LeafIndex}
  {selected : ChainIndex → Prop} {input : HashInput}

theorem selectedTargetInput_of_mem
    (hinput : (∃ chain, selected chain ∧ IsChainInputAt secretKey.parameter leafIndex chain input) ∨
      IsLeafInput secretKey.parameter input ∨ IsMerkleInput secretKey.parameter input) :
    selectedTargetInput secretKey keyCache leafIndex selected input =
      keygenStructuralTargetInput secretKey keyCache input := by
  unfold selectedTargetInput
  rw [ite_eq_left hinput]

theorem mem_of_selectedTargetInput_ne
    (hne : selectedTargetInput secretKey keyCache leafIndex selected input ≠ input) :
    (∃ chain, selected chain ∧ IsChainInputAt secretKey.parameter leafIndex chain input) ∨
      IsLeafInput secretKey.parameter input ∨ IsMerkleInput secretKey.parameter input := by
  by_contra hinput
  unfold selectedTargetInput at hne
  rw [ite_eq_right hinput] at hne
  exact hne rfl

theorem selectedTargetInput_eq_of_ne
    (hne : selectedTargetInput secretKey keyCache leafIndex selected input ≠ input) :
    selectedTargetInput secretKey keyCache leafIndex selected input =
      keygenStructuralTargetInput secretKey keyCache input :=
  selectedTargetInput_of_mem (mem_of_selectedTargetInput_ne hne)

end SelectedTarget

/-- A fresh collision between two caches is a fresh collision between the first and a cache in
between, or between that cache and the last. -/
theorem adaptiveFreshDigestCollisionWith_split
    {initialCache middleCache finalCache : QueryCache HashSpec} {target : HashInput → HashInput}
    (hle : initialCache ≤ middleCache) (hle' : middleCache ≤ finalCache)
    (hcollision : Rom.AdaptiveFreshDigestCollisionWith initialCache finalCache target) :
    Rom.AdaptiveFreshDigestCollisionWith initialCache middleCache target ∨
      Rom.AdaptiveFreshDigestCollisionWith middleCache finalCache target := by
  obtain ⟨input, output, targetOutput, hfinal, hfresh, htarget, hdigest⟩ := hcollision
  cases hmiddle : middleCache input with
  | some middleOutput =>
      left
      have houtput := (hle' hmiddle).symm.trans hfinal
      refine ⟨input, middleOutput, targetOutput, hmiddle, hfresh, htarget, ?_⟩
      rw [Concrete.CacheView.digestAt_eq_of_cache_eq_some hmiddle,
        Concrete.CacheView.digestAt_eq_of_cache_eq_some (hle htarget),
        ← Concrete.CacheView.digestAt_eq_of_cache_eq_some ((hle.trans hle') htarget), ← hdigest,
        Concrete.CacheView.digestAt_eq_of_cache_eq_some hfinal, Option.some.inj houtput]
  | none =>
      exact Or.inr ⟨input, output, targetOutput, hfinal, hmiddle, hle htarget, hdigest⟩

theorem adaptiveFreshDigestCollisionWith_structural_of_selected
    {secretKey : SecretKey} {keyCache cache : QueryCache HashSpec} {leafIndex : LeafIndex}
    {selected : ChainIndex → Prop}
    (hcollision : Rom.AdaptiveFreshDigestCollisionWith keyCache cache
      (selectedTargetInput secretKey keyCache leafIndex selected)) :
    Rom.AdaptiveFreshDigestCollisionWith keyCache cache
      (keygenStructuralTargetInput secretKey keyCache) :=
  adaptiveFreshDigestCollisionWith_of_target_eq _ _ _ _
    (fun _ hne => (selectedTargetInput_eq_of_ne hne).symm) hcollision

theorem adaptiveFreshDigestCollisionWith_selected_of_leaf
    {secretKey : SecretKey} {keyCache cache : QueryCache HashSpec} {leafIndex : LeafIndex}
    {selected : ChainIndex → Prop}
    (hcollision : Rom.AdaptiveFreshDigestCollisionWith keyCache cache
      (CappedLeaf.keygenLeafTargetInput secretKey keyCache)) :
    Rom.AdaptiveFreshDigestCollisionWith keyCache cache
      (selectedTargetInput secretKey keyCache leafIndex selected) := by
  refine adaptiveFreshDigestCollisionWith_of_target_eq _ _ _ _ (fun input hne => ?_) hcollision
  obtain ⟨other, endpoints, rfl⟩ := leafInput_exists_of_keygenLeafTargetInput_ne _ _ _ hne
  rw [selectedTargetInput_of_mem (Or.inr (Or.inl ⟨other, endpoints, rfl⟩)),
    keygenStructuralTargetInput_leafInput]

theorem adaptiveFreshDigestCollisionWith_selected_of_merkle
    {secretKey : SecretKey} {keyCache cache : QueryCache HashSpec} {leafIndex : LeafIndex}
    {selected : ChainIndex → Prop}
    (hcollision : Rom.AdaptiveFreshDigestCollisionWith keyCache cache
      (CappedMerkle.keygenMerkleTargetInput secretKey keyCache)) :
    Rom.AdaptiveFreshDigestCollisionWith keyCache cache
      (selectedTargetInput secretKey keyCache leafIndex selected) := by
  refine adaptiveFreshDigestCollisionWith_of_target_eq _ _ _ _ (fun input hne => ?_) hcollision
  obtain ⟨address, left, right, rfl⟩ := merkleInput_exists_of_keygenMerkleTargetInput_ne _ _ _ hne
  rw [selectedTargetInput_of_mem (Or.inr (Or.inr ⟨address.1, address.2, left, right, rfl⟩)),
    keygenStructuralTargetInput_merkleInput]

/-! ## Orientation -/

/-- A collision on the first dishonest chain of a winning game is a fresh collision against key
generation's chain step on that chain. -/
theorem selectedChainCollision_afterKeygen_orientation (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (execution : GameOutcome × QueryCache HashSpec)
    (hafter : execution ∈ support ((simulateQ romImpl
      (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1 keyResult.1.2)).run keyResult.2))
    (selected : ChainIndex → Prop)
    (hselected : ∀ chain, IsSelectedChain execution.2 execution.1 chain → selected chain)
    (hwon : execution.1.won = true) (hcollision : SelectedChainCollision execution.2 execution.1) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 execution.2
      (selectedTargetInput keyResult.1.2 keyResult.2 execution.1.forgery.leafIndex selected) := by
  have hgame := CappedLeaf.afterKeygen_execution_mem_detailedGame adversary keyResult hkeygen
    execution hafter
  have hsecret := (CappedLeaf.detailedGameAfterKeygen_keys_eq adversary _ _ _ execution hafter).2
  have hle := xmssRom_cache_le _ _ _ hafter
  have hkeygen' : keyResult ∈ support ((simulateQ romImpl Concrete.precomputedKeygen).run ∅) := by
    simpa only [Concrete.scheme] using hkeygen
  have hverified : execution.1.verified = true := ((GameOutcome.won_eq_true_iff _).1 hwon).2.2
  obtain ⟨encoding, hdecode, chain, hfirst, offset, hoffset, hne, hstep⟩ := hcollision
  have hmem := hselected chain ⟨encoding, hdecode, hfirst⟩
  obtain ⟨forgedOutput, hforgedCached⟩ :=
    CappedSuffix.detailed_execution_verified_chain_query_cached_as adversary execution hgame encoding
      hverified hdecode chain offset hoffset
  obtain ⟨⟨publicKey, secretKey, forgery, signingLog, verified⟩, finalCache⟩ := execution
  dsimp only at hsecret hle hforgedCached hne hstep hmem ⊢
  subst hsecret
  set leafIndex := forgery.leafIndex
  set step : ChainStep := ⟨(encoding chain).val + offset, by omega⟩
  set forgedValue := Wots.walk
    (Concrete.CacheView.chainStep finalCache keyResult.1.2.parameter leafIndex chain)
    (encoding chain).val offset (forgery.signature.chainValue chain)
  have hhonest : Wots.walk
      (Concrete.CacheView.chainStep finalCache keyResult.1.2.parameter leafIndex chain)
      (encoding chain).val offset
      (honestChainValue finalCache ⟨publicKey, keyResult.1.2, forgery, signingLog, verified⟩ chain
        (encoding chain)) =
      Wots.walk (Concrete.CacheView.chainStep finalCache keyResult.1.2.parameter leafIndex chain)
        0 step.val (keyResult.1.2.chainStart leafIndex chain) :=
    CappedSuffix.Wots.walk_signChain_eq_honest _ _ _ _
  rw [hhonest] at hne hstep
  have hstable := Concrete.precomputedKeygen_chainWalk_eq_of_cache_le keyResult hkeygen' finalCache hle
    leafIndex chain step.val (Nat.le_of_lt step.isLt)
  obtain ⟨honestOutput, hhonestCached⟩ :=
    Concrete.precomputedKeygen_cache_has_chainInput keyResult hkeygen' leafIndex chain step
  have hforgedInitial := Concrete.precomputedKeygen_cache_chainInput_eq_none_of_ne keyResult hkeygen'
    leafIndex chain step forgedValue fun heq => hne (heq.trans hstable)
  rw [← hstable, Concrete.CacheView.chainStep_eq _ _ _ _ _ _ step.isLt,
    Concrete.CacheView.chainStep_eq _ _ _ _ _ _ step.isLt] at hstep
  have htarget : selectedTargetInput keyResult.1.2 keyResult.2 leafIndex selected
      (Concrete.CacheView.chainInput keyResult.1.2.parameter leafIndex chain step forgedValue) =
      Concrete.CacheView.chainInput keyResult.1.2.parameter leafIndex chain step
        (Wots.walk (Concrete.CacheView.chainStep keyResult.2 keyResult.1.2.parameter leafIndex chain)
          0 step.val (keyResult.1.2.chainStart leafIndex chain)) := by
    rw [selectedTargetInput_of_mem (Or.inl ⟨chain, hmem, step, forgedValue, rfl⟩),
      keygenStructuralTargetInput_chainInput, keygenChainTargetInput_chainInput]
  refine ⟨_, forgedOutput, honestOutput, hforgedCached, hforgedInitial, ?_, ?_⟩
  · rw [htarget]
    exact hhonestCached
  · rw [htarget]
    exact hstep

/-- The selected target of a prefix result: the first dishonest chain after the prefix, at the
forgery's leaf index. -/
noncomputable def prefixSelectedTargetInput (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (prefixResult : ((Forgery × QueryLog SigningSpec) × Digest) × QueryCache HashSpec) :
    HashInput → HashInput :=
  selectedTargetInput keyResult.1.2 keyResult.2 prefixResult.1.1.1.leafIndex
    (IsSelectedChain prefixResult.2 (prefixOutcome keyResult.1.1 keyResult.1.2 prefixResult.1))

/-- **A selected structural collision is a fresh collision against the prefix's selected
target.** -/
theorem selectedStructuralCollision_orientation (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (prefixResult : ((Forgery × QueryLog SigningSpec) × Digest) × QueryCache HashSpec)
    (hprefix : prefixResult ∈ support
      ((simulateQ romImpl (adversaryThenDigest adversary keyResult.1.1 keyResult.1.2)).run keyResult.2))
    (execution : GameOutcome × QueryCache HashSpec)
    (hcont : execution ∈ support ((simulateQ romImpl
      (verifyAfterDigestOutcome keyResult.1.1 keyResult.1.2 prefixResult.1)).run prefixResult.2))
    (hevent : SelectedStructuralCollision execution.2 execution.1) :
    Rom.AdaptiveFreshDigestCollisionWith keyResult.2 execution.2
      (prefixSelectedTargetInput keyResult prefixResult) := by
  have hafter : execution ∈ support ((simulateQ romImpl
      (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1 keyResult.1.2)).run keyResult.2) := by
    rw [detailedGameAfterKeygen_eq_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
    exact ⟨prefixResult, hprefix, hcont⟩
  have hforgery := (verifyAfterDigestOutcome_support _ _ _ _ _ hcont).2
  unfold prefixSelectedTargetInput
  rcases hevent with ⟨hwon, hchain⟩ | hleaf | hmerkle
  · rw [← hforgery]
    exact selectedChainCollision_afterKeygen_orientation adversary keyResult hkeygen execution hafter _
      (isSelectedChain_prefix_of_final adversary keyResult hkeygen prefixResult hprefix execution hcont)
      hwon hchain
  · exact adaptiveFreshDigestCollisionWith_selected_of_leaf
      (CappedLeaf.leaf_event_afterKeygen_orientation adversary keyResult hkeygen execution hafter hleaf.2)
  · exact adaptiveFreshDigestCollisionWith_selected_of_merkle
      (globalMerkle_event_afterKeygen_orientation adversary keyResult hkeygen execution hafter hmerkle.2)

end leanXMSS.Security.Selected
end

end
