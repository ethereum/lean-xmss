module

public import Proof.Chains.Program

section

@[expose] public section

/-!
# Coupling key generation over two chain tables

Once every chain is cached, key generation's remaining queries are leaves and Merkle
nodes. Two runs from caches holding different chain tables couple with equal outputs:
a leaf query is fresh on both sides or answered alike, and every other query has the same input.
-/

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace leanXMSS.Security

open Concrete.CacheReplay

/-- Every chain prefix ran below the cache. -/
def ChainsWarm (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (cache : QueryCache HashSpec) : Prop :=
  ∀ key chain steps, steps ≤ chainLength - 1 →
    RunsBelow (Concrete.keyChainWalk parameter key chain 0 steps (start key chain) :
      OracleComp HashSpec Digest) cache

theorem ChainsWarm.keyChainWalk_run_eq {parameter : PublicParameter}
    {start : ChainKey → ChainIndex → Digest} {warm cache : QueryCache HashSpec}
    (hwarm : ChainsWarm parameter start warm) (hle : warm ≤ cache)
    (key : ChainKey) (chain : ChainIndex) (steps : Nat) (hsteps : steps ≤ chainLength - 1) :
    (simulateQ randomOracle
      (Concrete.keyChainWalk parameter key chain 0 steps (start key chain) :
        OracleComp HashSpec Digest)).run cache =
      pure (Wots.walk (Concrete.CacheView.keyChainStep warm parameter key chain) 0 steps
        (start key chain), cache) := by
  rw [(hwarm key chain steps hsteps).run_eq cache hle, eval_keyChainWalk]

theorem ChainsWarm.keyOneTimePublicKey_eq {parameter : PublicParameter}
    {start : ChainKey → ChainIndex → Digest} {warm cache : QueryCache HashSpec}
    (hwarm : ChainsWarm parameter start warm) (hle : warm ≤ cache) (key : ChainKey) :
    keyOneTimePublicKey cache parameter start key =
      keyOneTimePublicKey warm parameter start key := by
  funext chain
  have heval := (hwarm key chain (chainLength - 1) le_rfl).eval_eq cache hle
  rw [eval_keyChainWalk, eval_keyChainWalk] at heval
  exact heval.symm

theorem sequenceFin_run_eq_pure
    {α : Type} {n : Nat} (computation : Fin n → OracleComp HashSpec α)
    (cache : QueryCache HashSpec) (values : Fin n → α)
    (hrun : ∀ index,
      (simulateQ randomOracle (computation index)).run cache =
        pure (values index, cache)) :
    (simulateQ randomOracle (Concrete.sequenceFin computation)).run cache =
      pure (values, cache) := by
  induction n with
  | zero =>
      have hvalues : (Fin.elim0 : Fin 0 → α) = values := by
        funext index
        exact Fin.elim0 index
      simp [Concrete.sequenceFin, hvalues]
  | succ n ih =>
      rw [Concrete.sequenceFin, simulateQ_bind, StateT.run_bind, hrun 0]
      simp only [pure_bind]
      rw [simulateQ_bind, StateT.run_bind,
        ih (fun index => computation index.succ)
          (fun index => values index.succ) (fun index => hrun index.succ)]
      simp only [pure_bind, simulateQ_pure, StateT.run_pure]
      congr
      funext index
      exact Fin.cases rfl (fun _ => rfl) index

theorem ChainsWarm.oneTimePublicKey_run_eq {parameter : PublicParameter}
    {start : ChainKey → ChainIndex → Digest} {warm cache : QueryCache HashSpec}
    (hwarm : ChainsWarm parameter start warm) (hle : warm ≤ cache) (leafIndex : LeafIndex) :
    (simulateQ randomOracle
      (Concrete.oneTimePublicKey parameter (fun leafIndex => start leafIndex) leafIndex :
        OracleComp HashSpec (ChainIndex → Digest))).run cache =
      pure (keyOneTimePublicKey warm parameter start leafIndex, cache) := by
  unfold Concrete.oneTimePublicKey
  apply sequenceFin_run_eq_pure
  intro chain
  rw [← Concrete.keyChainWalk_eq_chainWalk]
  exact hwarm.keyChainWalk_run_eq hle leafIndex chain (chainLength - 1) le_rfl

structure GlobalTreeCacheCorrespondence
    (parameter : PublicParameter)
    (leftEndpoints rightEndpoints : ChainKey → ChainIndex → Digest)
    (leftCache rightCache : QueryCache HashSpec) : Prop where
  merkle : HashCachesAgreeOn (MerkleHashInput parameter) leftCache rightCache
  leaves : LeafCacheOutputsCorrespond parameter leftEndpoints rightEndpoints
    leftCache rightCache

theorem GlobalTreeCacheCorrespondence.cacheQuery_retained
    {parameter : PublicParameter}
    {leftEndpoints rightEndpoints : ChainKey → ChainIndex → Digest}
    {leftCache rightCache : QueryCache HashSpec}
    (hrel : GlobalTreeCacheCorrespondence parameter leftEndpoints rightEndpoints
      leftCache rightCache)
    (input : HashInput) (hinput : MerkleHashInput parameter input) (output : HashOutput) :
    GlobalTreeCacheCorrespondence parameter leftEndpoints rightEndpoints
      (leftCache.cacheQuery input output) (rightCache.cacheQuery input output) := by
  constructor
  · exact hrel.merkle.cacheQuery (MerkleHashInput parameter) leftCache rightCache _ output
  · apply hrel.leaves.cacheQuery_distinct
    · intro key
      exact merkleHashInput_ne_keyLeafInput parameter key _ input hinput
    · intro key
      exact merkleHashInput_ne_keyLeafInput parameter key _ input hinput

theorem GlobalTreeCacheCorrespondence.cacheQuery_leafPair
    {parameter : PublicParameter}
    {leftEndpoints rightEndpoints : ChainKey → ChainIndex → Digest}
    {leftCache rightCache : QueryCache HashSpec}
    (hrel : GlobalTreeCacheCorrespondence parameter leftEndpoints rightEndpoints
      leftCache rightCache)
    (key : ChainKey) (output : HashOutput) :
    GlobalTreeCacheCorrespondence parameter leftEndpoints rightEndpoints
      (leftCache.cacheQuery
        (Concrete.CacheView.keyLeafInput parameter key (leftEndpoints key)) output)
      (rightCache.cacheQuery
        (Concrete.CacheView.keyLeafInput parameter key (rightEndpoints key)) output) := by
  constructor
  · apply HashCachesAgreeOn.cacheQuery_distinct
      (MerkleHashInput parameter) leftCache rightCache hrel.merkle
    · intro input hinput
      exact merkleHashInput_ne_keyLeafInput parameter key _ input hinput
    · intro input hinput
      exact merkleHashInput_ne_keyLeafInput parameter key _ input hinput
  · exact hrel.leaves.cacheQuery_pair parameter leftEndpoints rightEndpoints
      leftCache rightCache key output

/-- Two caches extending warm chain caches of two tables, with corresponding trees. -/
def KeygenRunRelation (parameter : PublicParameter)
    (leftStart rightStart : ChainKey → ChainIndex → Digest)
    (leftWarm rightWarm leftCache rightCache : QueryCache HashSpec) : Prop :=
  leftWarm ≤ leftCache ∧ rightWarm ≤ rightCache ∧
    GlobalTreeCacheCorrespondence parameter
      (keyOneTimePublicKey leftWarm parameter leftStart)
      (keyOneTimePublicKey rightWarm parameter rightStart) leftCache rightCache

section Coupling

variable {parameter : PublicParameter} {leftStart rightStart : ChainKey → ChainIndex → Digest}
  {leftWarm rightWarm : QueryCache HashSpec}

/-- Equal outputs and related final caches. -/
def KeygenRunResult (parameter : PublicParameter)
    (leftStart rightStart : ChainKey → ChainIndex → Digest)
    (leftWarm rightWarm : QueryCache HashSpec) {α : Type}
    (left right : α × QueryCache HashSpec) : Prop :=
  left.1 = right.1 ∧
    KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm left.2 right.2

theorem relTriple_randomOracle_retained
    {leftCache rightCache : QueryCache HashSpec}
    (hrel : KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm
      leftCache rightCache)
    (input : HashInput) (hinput : MerkleHashInput parameter input) :
    RelTriple ((randomOracle input).run leftCache) ((randomOracle input).run rightCache)
      (KeygenRunResult parameter leftStart rightStart leftWarm rightWarm) := by
  obtain ⟨hleftLe, hrightLe, hcorr⟩ := hrel
  cases hleft : leftCache input with
  | none =>
      have hright : rightCache input = none := by
        rw [← hcorr.merkle input hinput]
        exact hleft
      rw [randomOracle, QueryImpl.withCaching_run_none _ hleft,
        QueryImpl.withCaching_run_none _ hright,
        map_eq_bind_pure_comp, map_eq_bind_pure_comp]
      apply relTriple_bind (relTriple_refl ($ᵗ HashOutput))
      intro leftOutput rightOutput houtput
      subst rightOutput
      apply relTriple_pure_pure
      exact ⟨rfl, hleftLe.trans (QueryCache.le_cacheQuery _ hleft),
        hrightLe.trans (QueryCache.le_cacheQuery _ hright),
        hcorr.cacheQuery_retained input hinput leftOutput⟩
  | some output =>
      have hright : rightCache input = some output := by
        rw [← hcorr.merkle input hinput]
        exact hleft
      rw [randomOracle, QueryImpl.withCaching_run_some _ hleft,
        QueryImpl.withCaching_run_some _ hright]
      exact relTriple_pure_pure ⟨rfl, hleftLe, hrightLe, hcorr⟩

/-- `relTriple_randomOracle_leafPair` over any endpoints. The proof compares the two queries' result
types, the left and right inputs' `Range`s; over the warm caches' one-time public keys the kernel
would evaluate both inputs to do so. -/
theorem relTriple_randomOracle_leafPair_of
    {leftEndpoints rightEndpoints : ChainKey → ChainIndex → Digest}
    {leftCache rightCache : QueryCache HashSpec} (hleftLe : leftWarm ≤ leftCache)
    (hrightLe : rightWarm ≤ rightCache)
    (hcorr : GlobalTreeCacheCorrespondence parameter leftEndpoints rightEndpoints leftCache
      rightCache) (key : ChainKey) :
    RelTriple
      ((randomOracle (Concrete.CacheView.keyLeafInput parameter key (leftEndpoints key))).run
        leftCache)
      ((randomOracle (Concrete.CacheView.keyLeafInput parameter key (rightEndpoints key))).run
        rightCache)
      (fun left right => left.1 = right.1 ∧ leftWarm ≤ left.2 ∧ rightWarm ≤ right.2 ∧
        GlobalTreeCacheCorrespondence parameter leftEndpoints rightEndpoints left.2 right.2) := by
  have hlookup := hcorr.leaves key
  unfold hashCacheLookup at hlookup
  cases hleft : leftCache (Concrete.CacheView.keyLeafInput parameter key (leftEndpoints key)) with
  | none =>
      have hright : rightCache (Concrete.CacheView.keyLeafInput parameter key
          (rightEndpoints key)) = none := by
        rw [← hlookup]
        exact hleft
      rw [randomOracle, QueryImpl.withCaching_run_none _ hleft,
        QueryImpl.withCaching_run_none _ hright,
        map_eq_bind_pure_comp, map_eq_bind_pure_comp]
      apply relTriple_bind (relTriple_refl ($ᵗ HashOutput))
      intro leftOutput rightOutput houtput
      subst rightOutput
      apply relTriple_pure_pure
      exact ⟨rfl, hleftLe.trans (QueryCache.le_cacheQuery _ hleft),
        hrightLe.trans (QueryCache.le_cacheQuery _ hright),
        hcorr.cacheQuery_leafPair key leftOutput⟩
  | some output =>
      have hright : rightCache (Concrete.CacheView.keyLeafInput parameter key
          (rightEndpoints key)) = some output := by
        rw [← hlookup]
        exact hleft
      rw [randomOracle, QueryImpl.withCaching_run_some _ hleft,
        QueryImpl.withCaching_run_some _ hright]
      exact relTriple_pure_pure ⟨rfl, hleftLe, hrightLe, hcorr⟩

theorem relTriple_randomOracle_leafPair
    {leftCache rightCache : QueryCache HashSpec}
    (hrel : KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm
      leftCache rightCache) (key : ChainKey) :
    RelTriple
      ((randomOracle (Concrete.CacheView.keyLeafInput parameter key
        (keyOneTimePublicKey leftWarm parameter leftStart key))).run leftCache)
      ((randomOracle (Concrete.CacheView.keyLeafInput parameter key
        (keyOneTimePublicKey rightWarm parameter rightStart key))).run rightCache)
      (KeygenRunResult (α := HashOutput) parameter leftStart rightStart leftWarm rightWarm) :=
  relTriple_randomOracle_leafPair_of hrel.1 hrel.2.1 hrel.2.2 key

theorem Concrete.simulateQ_tweakableHash_run (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) (cache : QueryCache HashSpec) :
    (simulateQ randomOracle
      (Concrete.tweakableHash parameter domain payload : OracleComp HashSpec Digest)).run cache =
      (fun result : HashOutput × QueryCache HashSpec => (truncateHash result.1, result.2)) <$>
        (randomOracle (tweakableHashInput parameter domain payload)).run cache := by
  simp only [Concrete.tweakableHash, Concrete.oracleHash,
    HasQuery.instOfMonadLift_query, bind_pure_comp, simulateQ_map, StateT.run_map, simulateQ_spec_query]

theorem relTriple_tweakableHash_retained
    {leftCache rightCache : QueryCache HashSpec}
    (hrel : KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm
      leftCache rightCache)
    (domain : HashDomain) (hdomain : domain.Retained) (payload : HashInput)
    (hpayload : payload.length ≠ 82) :
    RelTriple
      ((simulateQ randomOracle (Concrete.tweakableHash parameter domain payload :
        OracleComp HashSpec Digest)).run leftCache)
      ((simulateQ randomOracle (Concrete.tweakableHash parameter domain payload :
        OracleComp HashSpec Digest)).run rightCache)
      (KeygenRunResult parameter leftStart rightStart leftWarm rightWarm) := by
  rw [Concrete.simulateQ_tweakableHash_run, Concrete.simulateQ_tweakableHash_run]
  change RelTriple
    ((fun result : HashOutput × QueryCache HashSpec => (truncateHash result.1, result.2)) <$>
      (randomOracle (tweakableHashInput parameter domain payload)).run leftCache)
    ((fun result : HashOutput × QueryCache HashSpec => (truncateHash result.1, result.2)) <$>
      (randomOracle (tweakableHashInput parameter domain payload)).run rightCache) _
  apply relTriple_map
  apply relTriple_post_mono (relTriple_randomOracle_retained hrel _
    ⟨domain, hdomain, (atHashAddress_tweakableHashInput_iff parameter _ _ _).2 ⟨rfl, hpayload⟩⟩)
  intro left right hresult
  exact ⟨congrArg truncateHash hresult.1, hresult.2⟩

theorem relTriple_keyLeafHash
    {leftCache rightCache : QueryCache HashSpec}
    (hrel : KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm
      leftCache rightCache) (key : ChainKey) :
    RelTriple
      ((simulateQ randomOracle (Concrete.tweakableHash parameter key.leafDomain
        (Concrete.leafPayload (keyOneTimePublicKey leftWarm parameter leftStart key)) :
          OracleComp HashSpec Digest)).run leftCache)
      ((simulateQ randomOracle (Concrete.tweakableHash parameter key.leafDomain
        (Concrete.leafPayload (keyOneTimePublicKey rightWarm parameter rightStart key)) :
          OracleComp HashSpec Digest)).run rightCache)
      (KeygenRunResult parameter leftStart rightStart leftWarm rightWarm) := by
  rw [Concrete.simulateQ_tweakableHash_run, Concrete.simulateQ_tweakableHash_run]
  change RelTriple
    ((fun result : HashOutput × QueryCache HashSpec => (truncateHash result.1, result.2)) <$>
      (randomOracle (Concrete.CacheView.keyLeafInput parameter key
        (keyOneTimePublicKey leftWarm parameter leftStart key))).run leftCache)
    ((fun result : HashOutput × QueryCache HashSpec => (truncateHash result.1, result.2)) <$>
      (randomOracle (Concrete.CacheView.keyLeafInput parameter key
        (keyOneTimePublicKey rightWarm parameter rightStart key))).run rightCache) _
  apply relTriple_map
  apply relTriple_post_mono (relTriple_randomOracle_leafPair hrel key)
  intro left right hresult
  exact ⟨congrArg truncateHash hresult.1, hresult.2⟩

variable (hleftWarm : ChainsWarm parameter leftStart leftWarm)
  (hrightWarm : ChainsWarm parameter rightStart rightWarm)
include hleftWarm hrightWarm

theorem relTriple_treeNode_run :
    ∀ (levels : Nat) (node : MerkleNode) (leftCache rightCache : QueryCache HashSpec),
      KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm leftCache rightCache →
      RelTriple
        ((simulateQ randomOracle
          (Concrete.treeNode parameter (fun leafIndex => leftStart leafIndex) levels node :
            OracleComp HashSpec Digest)).run leftCache)
        ((simulateQ randomOracle
          (Concrete.treeNode parameter (fun leafIndex => rightStart leafIndex) levels node :
            OracleComp HashSpec Digest)).run rightCache)
        (KeygenRunResult parameter leftStart rightStart leftWarm rightWarm) := by
  intro levels
  induction levels with
  | zero =>
      intro node leftCache rightCache hrel
      rw [Concrete.treeNode_zero_eq, Concrete.treeNode_zero_eq, Concrete.leafAt,
        Concrete.leafAt, simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind,
        hleftWarm.oneTimePublicKey_run_eq hrel.1 node,
        hrightWarm.oneTimePublicKey_run_eq hrel.2.1 node, pure_bind, pure_bind]
      exact relTriple_keyLeafHash hrel node
  | succ levels ih =>
      intro node leftCache rightCache hrel
      rw [Concrete.treeNode_succ_eq, Concrete.treeNode_succ_eq, simulateQ_bind,
        StateT.run_bind, simulateQ_bind, StateT.run_bind]
      apply relTriple_bind (ih _ leftCache rightCache hrel)
      intro leftChild rightChild hchild
      obtain ⟨hchildEq, hchildRel⟩ := hchild
      rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind, hchildEq]
      apply relTriple_bind (ih _ leftChild.2 rightChild.2 hchildRel)
      intro leftOther rightOther hother
      obtain ⟨hotherEq, hotherRel⟩ := hother
      rw [hotherEq]
      split
      · exact relTriple_tweakableHash_retained hotherRel (.merkle _ node) trivial _
          (by simp)
      · exact relTriple_pure_pure ⟨rfl, hotherRel⟩

/-- Key generation from two warm chain caches couples with equal outputs. -/
theorem relTriple_honestKeygenFrom_run
    (leftCache rightCache : QueryCache HashSpec)
    (hrel : KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm
      leftCache rightCache) :
    RelTriple
      ((simulateQ randomOracle (Concrete.honestKeygenFrom parameter leftStart)).run
        leftCache)
      ((simulateQ randomOracle (Concrete.honestKeygenFrom parameter rightStart)).run
        rightCache)
      (KeygenRunResult parameter leftStart rightStart leftWarm rightWarm) := by
  exact relTriple_treeNode_run hleftWarm hrightWarm treeHeight Concrete.rootNode
    leftCache rightCache hrel

end Coupling

end leanXMSS.Security
end

end
