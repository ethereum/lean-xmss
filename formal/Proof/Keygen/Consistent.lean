module

public import Proof.Causal.Uniform
import all PolyFun.PFunctor.Handler.Instrumentation

section

@[expose] public section

/-!
# A precomputed key agrees with its key generation cache

`PrecomputedKeyConsistent` says the precomputed signer's output for any leaf index, randomizer and
encoding equals its replay `Concrete.CacheReplay.signWithEncoding` from any cache extending the key
generation cache. Every key of `Concrete.precomputedKeygen` is consistent with its cache
(`Concrete.precomputedKeygen_support_consistent`), whose support corresponds to that of the lazy
`Concrete.keygen` (`Concrete.precomputedKeygen_support_oldKeygen`,
`Concrete.oldKeygen_support_materializedPrecomputedKeygen`). The key generation cache holds no
encoding input and, per chain and step, exactly the input on the honest walk
(`Concrete.precomputedKeygen_cache_has_chainInput`,
`Concrete.precomputedKeygen_cache_chainInput_eq_none_of_ne`).
-/

open OracleComp OracleSpec

namespace leanXMSS.Security

def PrecomputedKeyConsistent (keygenCache : QueryCache HashSpec)
    (secretKey : SecretKey) : Prop :=
  ∀ largerCache, keygenCache ≤ largerCache →
    ∀ leafIndex randomness encoding,
      Concrete.precomputedSignWithEncoding secretKey leafIndex randomness encoding =
        Concrete.CacheReplay.signWithEncoding largerCache secretKey leafIndex randomness encoding

theorem Concrete.precomputedKeygen_support_oldKeygen
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅)) :
    ((keyResult.1.1, Concrete.erasePrecomputation keyResult.1.2), keyResult.2) ∈
      support ((simulateQ romImpl Concrete.keygen).run ∅) := by
  have hmapped : ((Concrete.erasePrecomputedKeyResult keyResult.1, keyResult.2)) ∈
      support ((simulateQ romImpl
        (Concrete.erasePrecomputedKeyResult <$> Concrete.precomputedKeygen)).run ∅) := by
    rw [simulateQ_map, StateT.run_map, support_map]
    exact ⟨keyResult, hmem, rfl⟩
  rw [Concrete.erasePrecomputedKeygen_eq_keygen] at hmapped
  exact hmapped

theorem Concrete.oldKeygen_support_materializedPrecomputedKeygen
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅)) :
    Concrete.materializeCachedKeyResult keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅) := by
  rw [← OracleComp.support_eq_of_evalDistEq
    Concrete.evalDist_materialized_keygen_eq_precomputedKeygen]

  rw [support_map]
  exact ⟨keyResult, hmem, rfl⟩

theorem Concrete.precomputedKeygen_support_secretKey_components
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅)) :
    ∃ parameter root secret,
      keyResult.1.2 = Concrete.precomputedSecretKey parameter root secret keyResult.2 := by
  unfold Concrete.precomputedKeygen at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨parameter, parameterCache⟩, hparameter, hmem⟩ := hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨secret, secretCache⟩, hsecret, hmem⟩ := hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨result, resultCache⟩, hresult, hout⟩ := hmem
  simp only [simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hout
  subst keyResult
  have h1 : parameterCache = ∅ :=
    xmssRom_lift_probComp_cache_eq Concrete.samplePublicParameter ∅ (parameter, parameterCache) hparameter
  have h2 : secretCache = parameterCache :=
    xmssRom_lift_probComp_cache_eq Concrete.sampleSecret parameterCache (secret, secretCache) hsecret
  let honest : OracleComp HashSpec (Digest) :=
    Concrete.honestKeygen parameter secret
  have hroute :
      simulateQ romImpl (liftM honest.withQueryLog) =
        simulateQ (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
          honest.withQueryLog := by
    simp only [romImpl]
    exact QueryImpl.simulateQ_add_liftM_right (unifFwdImpl HashSpec)
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp)) honest.withQueryLog
  rw [hroute, h2, h1] at hresult
  have hcache := hashCacheOfLog_eq_finalCache_of_empty honest (result, resultCache) hresult
  exact ⟨parameter, result.1, secret, by simp only; rw [hcache]⟩

/-- Every chain walk from its start ran inside key generation. -/
theorem Concrete.keygen_runsBelow_chainWalk
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (leafIndex : LeafIndex) (chain : ChainIndex) (steps : Nat) (hsteps : steps ≤ chainLength - 1) :
    Concrete.CacheReplay.RunsBelow
      (Concrete.chainWalk keyResult.1.2.parameter leafIndex chain 0 steps
        (keyResult.1.2.chainStart leafIndex chain) : OracleComp HashSpec Digest) keyResult.2 := by
  obtain ⟨parameter, secret, result, hkey, hresult⟩ :=
    Concrete.keygen_support_rootTree keyResult hmem
  rw [hkey]
  exact Concrete.CacheReplay.honestKeygen_runsBelow_chainWalk hresult leafIndex chain steps hsteps

/-- A chain step's input is cached by every run of the walk through it. -/
theorem Concrete.CacheReplay.RunsBelow.chainInput_cached {parameter : PublicParameter}
    {leafIndex : LeafIndex} {chain : ChainIndex} {value : Digest} {cache : QueryCache HashSpec}
    (step : ChainStep)
    (hrun : Concrete.CacheReplay.RunsBelow
      (Concrete.chainWalk parameter leafIndex chain 0 (step.val + 1) value :
        OracleComp HashSpec Digest) cache) :
    ∃ output, cache
      (Concrete.CacheView.chainInput parameter leafIndex chain step
        (Wots.walk (Concrete.CacheView.chainStep cache parameter leafIndex chain)
          0 step.val value)) = some output := by
  obtain ⟨beforeCache, afterCache, digest, hmem, hafter⟩ := hrun
  rw [Concrete.chainWalk] at hmem
  obtain ⟨previous, middleCache, hprevious, hrest, hmiddleLe⟩ :=
    Concrete.CacheReplay.runsBelow_bind_left hmem
  have hstep : 0 + step.val < chainLength - 1 := by simp
  simp only [hstep, ↓reduceDIte] at hrest
  obtain ⟨output, hcached, _⟩ := Concrete.CacheReplay.tweakableHash_query_cached parameter _ _
    middleCache afterCache digest hrest
  have hwalk := Concrete.CacheReplay.eval_answerFn_largerCache_eq_of_mem_support
    (Concrete.chainWalk parameter leafIndex chain 0 step.val value : OracleComp HashSpec Digest)
    beforeCache middleCache cache previous hprevious (hmiddleLe.trans hafter)
  rw [Concrete.CacheReplay.eval_chainWalk] at hwalk
  refine ⟨output, ?_⟩
  rw [hwalk]
  have hposition : (⟨0 + step.val, hstep⟩ : ChainStep) = step := Fin.ext (by simp)
  rw [hposition] at hcached
  exact hafter hcached

theorem Concrete.precomputedKeygen_support_consistent
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅)) :
    PrecomputedKeyConsistent keyResult.2 keyResult.1.2 := by
  obtain ⟨parameter, root, secret, hsecretKey⟩ :=
    Concrete.precomputedKeygen_support_secretKey_components keyResult hmem
  have hold := Concrete.precomputedKeygen_support_oldKeygen keyResult hmem
  have hstable := keygen_support_treeCacheStable _ hold
  intro largerCache hle leafIndex randomness encoding
  have hchains (chain : ChainIndex) :=
    (Concrete.keygen_runsBelow_chainWalk _ hold leafIndex chain (encoding chain).val
      (Nat.le_pred_of_lt (encoding chain).isLt)).eval_eq largerCache hle
  rw [hsecretKey] at hstable hchains ⊢
  unfold Concrete.precomputedSignWithEncoding Concrete.CacheReplay.signWithEncoding
  congr 1
  · rw [Concrete.CacheReplay.precomputedSignedChainValues_eq]
    funext chain
    have hchain := hchains chain
    rw [Concrete.CacheReplay.eval_chainWalk, Concrete.CacheReplay.eval_chainWalk] at hchain
    exact hchain
  · rw [Concrete.CacheReplay.precomputedAuthenticationPath_eq]
    exact CappedChain.TreeCacheStable.authenticationPath_eq
      (Concrete.precomputedSecretKey parameter root secret keyResult.2) keyResult.2
      hstable largerCache hle leafIndex

theorem Concrete.precomputedKeygen_cache_none_encodingInput
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (targetParameter : PublicParameter) (targetRoot : Digest)
    (targetLeafIndex : LeafIndex) (targetInput : Message × Randomness) :
    keyResult.2
      (Concrete.CacheView.encodingInput targetParameter targetRoot targetLeafIndex targetInput) =
        none := by
  let oldKeyResult : (PublicKey × SecretKey) × QueryCache HashSpec :=
    ((keyResult.1.1, Concrete.erasePrecomputation keyResult.1.2), keyResult.2)
  have hold := Concrete.precomputedKeygen_support_oldKeygen keyResult hmem
  exact Concrete.keygen_cache_none_encodingInput oldKeyResult hold targetParameter targetRoot
    targetLeafIndex targetInput

theorem Concrete.precomputedKeygen_chainWalk_eq_of_cache_le
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache)
    (leafIndex : LeafIndex) (chain : ChainIndex) (steps : Nat)
    (hsteps : steps ≤ chainLength - 1) :
    Wots.walk
        (Concrete.CacheView.chainStep keyResult.2 keyResult.1.2.parameter leafIndex chain)
        0 steps (keyResult.1.2.chainStart leafIndex chain) =
      Wots.walk
        (Concrete.CacheView.chainStep largerCache keyResult.1.2.parameter leafIndex chain)
        0 steps (keyResult.1.2.chainStart leafIndex chain) := by
  have heval := (Concrete.keygen_runsBelow_chainWalk _
    (Concrete.precomputedKeygen_support_oldKeygen keyResult hmem) leafIndex chain steps
    hsteps).eval_eq largerCache hle
  rw [Concrete.CacheReplay.eval_chainWalk, Concrete.CacheReplay.eval_chainWalk] at heval
  exact heval
theorem Concrete.precomputedKeygen_cache_has_chainInput
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep) :
    ∃ output, keyResult.2
      (Concrete.CacheView.chainInput keyResult.1.2.parameter leafIndex chain step
        (Wots.walk
          (Concrete.CacheView.chainStep keyResult.2 keyResult.1.2.parameter leafIndex chain)
          0 step.val (keyResult.1.2.chainStart leafIndex chain))) = some output :=
  (Concrete.keygen_runsBelow_chainWalk _ (Concrete.precomputedKeygen_support_oldKeygen keyResult hmem)
    leafIndex chain (step.val + 1) step.isLt).chainInput_cached step
theorem Concrete.precomputedKeygen_cache_chainInput_eq_none_of_ne
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.precomputedKeygen).run ∅))
    (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep) (value : Digest)
    (hne : value ≠ Wots.walk
      (Concrete.CacheView.chainStep keyResult.2 keyResult.1.2.parameter leafIndex chain)
      0 step.val (keyResult.1.2.chainStart leafIndex chain)) :
    keyResult.2
      (Concrete.CacheView.chainInput keyResult.1.2.parameter leafIndex chain step value) = none := by
  obtain ⟨honestOutput, hhonest⟩ :=
    Concrete.precomputedKeygen_cache_has_chainInput keyResult hmem leafIndex chain step
  cases hcandidate : keyResult.2
      (Concrete.CacheView.chainInput keyResult.1.2.parameter leafIndex chain step value) with
  | none => rfl
  | some candidateOutput =>
      exfalso
      apply hne
      apply Concrete.CacheView.chainInput_injective keyResult.1.2.parameter leafIndex chain step
      exact Concrete.keygen_cache_unique_chainAddress _
        (Concrete.precomputedKeygen_support_oldKeygen keyResult hmem) leafIndex chain step _ _
        candidateOutput honestOutput
        ((atHashAddress_tweakableHashInput_iff keyResult.1.2.parameter _ _ _).2 ⟨rfl, by simp⟩)
        ((atHashAddress_tweakableHashInput_iff keyResult.1.2.parameter _ _ _).2 ⟨rfl, by simp⟩) hcandidate hhonest
end leanXMSS.Security
end

end
