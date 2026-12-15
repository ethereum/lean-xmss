module

public import Proof.Selected.Reveal

section

@[expose] public section

/-!
# The rest of verification on a revealed key

After the digest, verification hashes only inputs of the forgery's key (its chains and its leaf) and
Merkle nodes (`isQueryBoundP_afterDigest_awayHashInput`). Once every coordinate of that key is revealed
the first lane charges none of them: an input of a revealed key never probes
(`globalFirstLaneExactTracedVerifierImpl_hazardBound_of_revealed`). So the rest of verification
couples with no hazard (`relTriple_selectedContinuation_boundedHit`).
-/

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace leanXMSS.Security.Selected

open CappedChain

local notation "HC" => OracleComp HashSpec

/-! ## Inputs of a key -/

/-- A hash input of the key `leafIndex`: not an encoding input, and every chain or leaf input it is
lies on that key. -/
def KeyHashInput (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex)
    (input : HashInput) : Prop :=
  encodingInputLeafIndex? parameter root input = none ∧
    (∀ probe, globalChainInputProbe? parameter input = some probe → probe.1.2.1 = leafIndex) ∧
    ∀ data, globalLeafInputData? parameter input = some data → data.leafIndex = leafIndex

/-- An input the first lane charges that is not an input of the key `leafIndex`. -/
def AwayHashInput (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex)
    (input : HashInput) : Prop :=
  FirstLaneHazardInput parameter root input ∧ ¬KeyHashInput parameter root leafIndex input

noncomputable instance (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex) :
    DecidablePred (AwayHashInput parameter root leafIndex) :=
  Classical.decPred _

open scoped Classical in
/-- The charge of a query once the key `leafIndex` is revealed: one for an input the first lane
charges away from that key, none otherwise. -/
noncomputable def selectedContinuationCost (parameter : PublicParameter) (root : Digest)
    (leafIndex : LeafIndex) : OracleWorld.Domain → Nat
  | .inl _ => 0
  | .inr input => if AwayHashInput parameter root leafIndex input then 1 else 0

theorem encodingInputLeafIndex?_tweakableHashInput (parameter : PublicParameter) (root : Digest)
    (domain : HashDomain) (payload : HashInput) (hpayload : payload.length ≠ 82) :
    encodingInputLeafIndex? parameter root (tweakableHashInput parameter domain payload) =
      none := by
  cases h : encodingInputLeafIndex? parameter root (tweakableHashInput parameter domain payload)
    with
  | none => rfl
  | some leafIndex =>
      obtain ⟨input, hinput⟩ :=
        exists_encodingInput_of_encodingInputLeafIndex?_eq_some _ _ _ _ h
      exact (encodingHashInput_ne_tweakableHashInput _ _ _ _ _ _ _ _ hpayload hinput).elim

theorem keyHashInput_chain (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex)
    (chain : ChainIndex) (step : ChainStep) (payload : HashInput)
    (hpayload : payload.length ≠ 82) :
    KeyHashInput parameter root leafIndex
      (tweakableHashInput parameter (.chain leafIndex chain step) payload) := by
  refine ⟨encodingInputLeafIndex?_tweakableHashInput parameter root _ payload hpayload, ?_, ?_⟩
  · intro probe hprobe
    unfold globalChainInputProbe? at hprobe
    split at hprobe
    · rename_i h
      have hdomain := domain_eq_of_tweakableHashInput_eq parameter h.choose_spec
      simp only [ChainKey.chainDomain, HashDomain.chain.injEq] at hdomain
      rw [← Option.some.inj hprobe]
      exact hdomain.1.symm
    · cases hprobe
  · intro data hdata
    have h := (globalLeafInputData?_eq_some_iff parameter _ data).mp hdata
    have hdomain := domain_eq_of_tweakableHashInput_eq parameter h
    simp [ChainKey.leafDomain] at hdomain

theorem keyHashInput_leaf (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex)
    (payload : HashInput) (hpayload : payload.length ≠ 82) :
    KeyHashInput parameter root leafIndex
      (tweakableHashInput parameter (.leaf leafIndex) payload) := by
  refine ⟨encodingInputLeafIndex?_tweakableHashInput parameter root _ payload hpayload, ?_, ?_⟩
  · intro probe hprobe
    unfold globalChainInputProbe? at hprobe
    split at hprobe
    · rename_i h
      have hdomain := domain_eq_of_tweakableHashInput_eq parameter h.choose_spec
      simp [ChainKey.chainDomain] at hdomain
    · cases hprobe
  · intro data hdata
    have h := (globalLeafInputData?_eq_some_iff parameter _ data).mp hdata
    have hdomain := domain_eq_of_tweakableHashInput_eq parameter h
    simp only [ChainKey.leafDomain, HashDomain.leaf.injEq] at hdomain
    exact hdomain.symm

/-! ## Verification after the digest -/

theorem isQueryBoundP_zero_of_imp {α : Type} {p q : HashInput → Prop} [DecidablePred p]
    [DecidablePred q] (hpq : ∀ input, q input → p input) :
    ∀ computation : HC α, IsQueryBoundP computation p 0 → IsQueryBoundP computation q 0 := by
  intro computation
  induction computation using OracleComp.inductionOn with
  | pure value => intro _; exact isQueryBoundP_pure _ _ _
  | query_bind input next ih =>
      intro h
      rw [isQueryBoundP_query_bind_iff] at h ⊢
      obtain ⟨hcan, hnext⟩ := h
      have hnp : ¬p input := by simpa using hcan
      have hnq : ¬q input := fun hq => hnp (hpq input hq)
      refine ⟨Or.inl hnq, fun answer => ?_⟩
      have h := hnext answer
      simp only [hnp, hnq, ↓reduceIte] at h ⊢
      exact ih answer h

theorem tweakableHash_isQueryBoundP_zero {p : HashInput → Prop} [DecidablePred p]
    (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput)
    (hinput : ¬p (tweakableHashInput parameter domain payload)) :
    IsQueryBoundP (Concrete.tweakableHash parameter domain payload : HC Digest) p 0 := by
  unfold Concrete.tweakableHash
  rw [Concrete.oracleHash, HasQuery.instOfMonadLift_query, isQueryBoundP_query_bind_iff]
  refine ⟨Or.inl hinput, fun _ => ?_⟩
  simp only [hinput, ↓reduceIte]
  exact isQueryBoundP_pure _ _ _

theorem not_awayHashInput_of_key {parameter : PublicParameter} {root : Digest}
    {leafIndex : LeafIndex} {input : HashInput}
    (hkey : KeyHashInput parameter root leafIndex input) :
    ¬AwayHashInput parameter root leafIndex input :=
  fun haway => haway.2 hkey

theorem chainWalk_isQueryBoundP_away (parameter : PublicParameter) (root : Digest)
    (leafIndex : LeafIndex) (chain : ChainIndex) :
    ∀ (position steps : Nat) (value : Digest),
      IsQueryBoundP (Concrete.chainWalk parameter leafIndex chain position steps value : HC Digest)
        (AwayHashInput parameter root leafIndex) 0
  | _, 0, _ => isQueryBoundP_pure _ _ _
  | position, steps + 1, value => by
      rw [Concrete.chainWalk]
      refine isQueryBoundP_bind (n := 0) (m := 0)
        (chainWalk_isQueryBoundP_away parameter root leafIndex chain position steps value)
        fun previous _ => ?_
      split
      · exact tweakableHash_isQueryBoundP_zero _ _ _
          (not_awayHashInput_of_key (keyHashInput_chain _ _ _ _ _ _ (by simp)))
      · exact isQueryBoundP_pure _ _ _

theorem sequenceFin_isQueryBoundP_zero {α : Type} {p : HashInput → Prop} [DecidablePred p] :
    ∀ {n : Nat} (computation : Fin n → HC α),
      (∀ index, IsQueryBoundP (computation index) p 0) →
      IsQueryBoundP (Concrete.sequenceFin computation) p 0
  | 0, _, _ => isQueryBoundP_pure _ _ _
  | n + 1, computation, h => by
      rw [Concrete.sequenceFin]
      refine isQueryBoundP_bind (n := 0) (m := 0) (h 0) fun _ _ => ?_
      refine isQueryBoundP_bind (n := 0) (m := 0)
        (sequenceFin_isQueryBoundP_zero (fun index : Fin n => computation index.succ)
          fun index => h _) fun _ _ => isQueryBoundP_pure _ _ _

attribute [local irreducible] treeHeight numChains in
/-- After the digest, verification hashes no input the first lane charges away from the forgery's
key. -/
theorem isQueryBoundP_afterDigest_awayHashInput (publicKey : PublicKey) (leafIndex : LeafIndex)
    (signature : Signature) (digest : Digest) :
    IsQueryBoundP
      (liftM (concreteVerificationAfterDigest publicKey leafIndex signature digest) :
        OracleComp OracleWorld Bool)
      (OnHash (AwayHashInput publicKey.parameter publicKey.root leafIndex)) 0 := by
  have hhc : IsQueryBoundP (concreteVerificationAfterDigest publicKey leafIndex signature digest)
      (AwayHashInput publicKey.parameter publicKey.root leafIndex) 0 := by
    unfold concreteVerificationAfterDigest
    split
    · exact isQueryBoundP_pure _ _ _
    · rename_i encoding _
      refine isQueryBoundP_bind (n := 0) (m := 0)
        (sequenceFin_isQueryBoundP_zero _ fun chain =>
          chainWalk_isQueryBoundP_away _ _ _ _ _ _ _) fun endpoints _ => ?_
      refine isQueryBoundP_bind (n := 0) (m := 0) ?_ fun _ _ => ?_
      · unfold Concrete.leafHash
        exact tweakableHash_isQueryBoundP_zero _ _ _
          (not_awayHashInput_of_key (keyHashInput_leaf _ _ _ _
            (by rw [length_leafPayload]; decide)))
      · unfold Concrete.verifyAfterLeaf
        refine isQueryBoundP_bind (n := 0) (m := 0) ?_ fun _ _ => isQueryBoundP_pure _ _ _
        exact isQueryBoundP_zero_of_imp (fun _ haway => haway.1) _
          (authenticationRoot_hazardBound _ _ _ _ _ _)
  exact IsQueryBoundP.liftComp_subSpec (fun _ => Iff.rfl) hhc

/-! ## An input of a revealed key never probes -/

theorem globalFilteredCausalAttackerHashPlan_probeThenFresh_index
    (secretKey : SecretKey) (input : HashInput) (state : GlobalCausalHashState)
    (index : GlobalChainValueIndex) (target : Digest)
    (hplan : globalFilteredCausalAttackerHashPlan secretKey input state =
      .probeThenFresh index target) :
    state.revealed index = none ∧
      ((∃ value, globalChainInputProbe? secretKey.parameter input = some (index, value)) ∨
        ∃ data, globalLeafInputData? secretKey.parameter input = some data ∧
          index.2.1 = data.leafIndex) := by
  unfold globalFilteredCausalAttackerHashPlan at hplan
  split at hplan
  · cases hplan
  · cases hprobe : globalChainInputProbe? secretKey.parameter input with
    | some probe =>
        rw [hprobe] at hplan
        obtain ⟨probeIndex, probeTarget⟩ := probe
        unfold globalFilteredCausalUncachedAttackerHashPlan at hplan
        cases hrevealed : state.revealed probeIndex with
        | some value =>
            simp only [hrevealed] at hplan
            split_ifs at hplan
        | none =>
            simp only [hrevealed] at hplan
            split_ifs at hplan
            cases hplan
            exact ⟨hrevealed, Or.inl ⟨_, rfl⟩⟩
    | none =>
        rw [hprobe] at hplan
        unfold globalFilteredCausalUncachedAttackerHashPlan
          globalFilteredCausalLeafHashPlan at hplan
        cases hdata : globalLeafInputData? secretKey.parameter input with
        | none => simp [hdata] at hplan
        | some data =>
            simp only [hdata] at hplan
            cases hhidden : globalHiddenLeafProbe? state data.leafIndex data.endpoints with
            | some probe =>
                obtain ⟨probeIndex, probeTarget⟩ := probe
                simp only [hhidden] at hplan
                cases hplan
                obtain ⟨chain, hindex, _, hnone⟩ := globalHiddenLeafProbe?_eq_some state
                  data.leafIndex data.endpoints _ _ hhidden
                exact ⟨hnone, Or.inr ⟨data, rfl, by rw [hindex]⟩⟩
            | none =>
                simp only [hhidden] at hplan
                split_ifs at hplan
                split at hplan <;> cases hplan

theorem globalCausalAttackerHashQueryFromHigh_isProbeQueryBoundP_zero
    (high : GlobalChainValueIndex → Residual) (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState)
    (hplan : ∀ index target, globalFilteredCausalAttackerHashPlan secretKey input state ≠
      .probeThenFresh index target) :
    (globalCausalAttackerHashQueryFromHigh high secretKey input).run state
      |>.IsQueryBoundP RevealProbeOracleSimulation.IsProbeQuery 0 := by
  rw [globalCausalAttackerHashQueryFromHigh_run]
  generalize hgen : globalFilteredCausalAttackerHashPlan secretKey input state = plan
  cases plan with
  | cached output => simp
  | redirect output => simp
  | fresh =>
      exact globalCausalHashQuery_run_isProbeQueryBoundP input
        (globalCausalRecordedState secretKey input state)
  | reveal index =>
      exact globalCausalRevealHashQueryFromHigh_isProbeQueryBoundP high secretKey input state index
  | probeThenFresh index target => exact absurd hgen (hplan index target)

/-- Every coordinate of the key `leafIndex` is revealed. -/
def KeyRevealed (state : GlobalCausalHashState) (leafIndex : LeafIndex) : Prop :=
  ∀ chain digit, (state.revealed (chain, leafIndex, digit)).isSome

theorem globalFilteredCausalAttackerHashPlan_ne_probeThenFresh_of_revealed
    (secretKey : SecretKey) (input : HashInput) (state : GlobalCausalHashState)
    (leafIndex : LeafIndex)
    (hkey : KeyHashInput secretKey.parameter secretKey.root leafIndex input)
    (hrevealed : KeyRevealed state leafIndex) (index : GlobalChainValueIndex) (target : Digest) :
    globalFilteredCausalAttackerHashPlan secretKey input state ≠ .probeThenFresh index target := by
  intro hplan
  obtain ⟨hnone, hprobe | ⟨data, hdata, hindex⟩⟩ :=
    globalFilteredCausalAttackerHashPlan_probeThenFresh_index secretKey input state index target
      hplan
  · obtain ⟨value, hvalue⟩ := hprobe
    have hleaf : index.2.1 = leafIndex := hkey.2.1 _ hvalue
    have hsome := hrevealed index.1 index.2.2
    rw [← hleaf, hnone] at hsome
    cases hsome
  · have hleaf : index.2.1 = leafIndex := hindex.trans (hkey.2.2 data hdata)
    have hsome := hrevealed index.1 index.2.2
    rw [← hleaf, hnone] at hsome
    cases hsome

theorem globalFirstLaneAttackerHashQueryFromHigh_hazardBound_of_revealed
    (high : GlobalChainValueIndex → Residual) (secretKey : SecretKey) (leafIndex : LeafIndex)
    (input : HashInput) (state : GlobalCausalHashState)
    (hrevealed : KeyRevealed state leafIndex) :
    (globalFirstLaneAttackerHashQueryFromHighRun high secretKey input state)
      |>.IsQueryBoundP FirstLaneOracleSimulation.IsHazardQuery
        (selectedContinuationCost secretKey.parameter secretKey.root leafIndex (.inr input)) := by
  have hbase := globalFirstLaneAttackerHashQueryFromHigh_hazardBound_of_input high secretKey input
    state
  by_cases haway : AwayHashInput secretKey.parameter secretKey.root leafIndex input
  · rw [ite_eq_left haway.1] at hbase
    simpa only [selectedContinuationCost, haway, ↓reduceIte] using hbase
  · simp only [selectedContinuationCost, haway, ↓reduceIte]
    by_cases hhazard : FirstLaneHazardInput secretKey.parameter secretKey.root input
    · have hkey : KeyHashInput secretKey.parameter secretKey.root leafIndex input := by
        by_contra hnot
        exact haway ⟨hhazard, hnot⟩
      rw [globalFirstLaneAttackerHashQueryFromHighRun_eq_none _ _ _ _ hkey.1]
      exact globalFirstLaneLiftRevealProbe_hazardBound _ 0
        (globalCausalAttackerHashQueryFromHigh_isProbeQueryBoundP_zero _ _ _ _
          (globalFilteredCausalAttackerHashPlan_ne_probeThenFresh_of_revealed _ _ _ _ hkey
            hrevealed))
    · rw [ite_eq_right hhazard] at hbase
      exact hbase

/-- With the key `leafIndex` revealed, a verifier query is charged only away from that key. -/
theorem globalFirstLaneExactTracedVerifierImpl_hazardBound_of_revealed
    (keyView : ProgrammedGlobalChainKeygenView) (edgeHigh : GlobalChainEdgeIndex → Residual)
    (leafIndex : LeafIndex) (input : OracleWorld.Domain) (state : GlobalHighDirectTracedState)
    (hrevealed : KeyRevealed state.causalState leafIndex) :
    ((globalFirstLaneExactTracedVerifierImpl keyView edgeHigh input).run state)
      |>.IsQueryBoundP FirstLaneOracleSimulation.IsHazardQuery
        (selectedContinuationCost keyView.secretKey.parameter keyView.secretKey.root leafIndex
          input) := by
  rw [globalFirstLaneExactTracedVerifierImpl_run_eq_map, map_eq_bind_pure_comp]
  refine OracleComp.isQueryBoundP_bind (m := 0) ?_ fun _ _ =>
    OracleComp.isQueryBoundP_pure _ _ _
  cases input with
  | inl n => exact globalFirstLaneUniformImpl_hazardBound n state.causalState
  | inr hashInput =>
      rw [globalFirstLaneVerifierImpl_hash_eq_run, StateT.run_mk]
      exact globalFirstLaneAttackerHashQueryFromHigh_hazardBound_of_revealed _ _ leafIndex
        hashInput state.causalState hrevealed

/-! ## Reveals persist -/

theorem advanceObserved_revealed_isSome {Index : Type} [Fintype Index] [DecidableEq Index]
    (table : Index → Digest) (monitor final : AdaptiveRevealMonitor.State Index)
    (trace : RevealProbeOracleSimulation.ActionTrace Index)
    (hadvance : RevealProbeOracleSimulation.advanceObserved table monitor trace = some final)
    (index : Index) (hsome : (monitor.revealed index).isSome) :
    (final.revealed index).isSome := by
  induction trace generalizing monitor with
  | nil =>
      simp only [RevealProbeOracleSimulation.advanceObserved] at hadvance
      split at hadvance
      · cases hadvance
      · cases hadvance
        exact hsome
  | cons action rest ih =>
      cases action with
      | probe probed target =>
          simp only [RevealProbeOracleSimulation.advanceObserved] at hadvance
          cases hrevealed : monitor.revealed probed with
          | some value =>
              rw [hrevealed] at hadvance
              exact ih monitor hadvance hsome
          | none =>
              rw [hrevealed] at hadvance
              exact ih _ hadvance hsome
      | reveal revealedIndex value =>
          simp only [RevealProbeOracleSimulation.advanceObserved] at hadvance
          cases hrevealed : monitor.revealed revealedIndex with
          | some previous =>
              rw [hrevealed] at hadvance
              exact ih monitor hadvance hsome
          | none =>
              rw [hrevealed] at hadvance
              split_ifs at hadvance with hhit
              apply ih _ hadvance
              by_cases heq : index = revealedIndex
              · subst heq
                simp [AdaptiveRevealMonitor.State.install]
              · simpa [AdaptiveRevealMonitor.State.install, Function.update_of_ne heq] using hsome

/-- A revealed key stays revealed from one good state to the next. -/
theorem KeyRevealed.of_good {left : ProgrammedGlobalChainKeygenView} {right : KeygenViewWithBase}
    {leftState leftNext : SourceExactTracedState}
    {state next : GlobalHighDirectTracedState}
    {trace fragment : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex}
    (hstate : SourceFirstLaneExactGoodStateRelation left right leftState state trace)
    (hnext : SourceFirstLaneExactGoodStateRelation left right leftNext next (trace ++ fragment))
    {leafIndex : LeafIndex} (hrevealed : KeyRevealed state.causalState leafIndex) :
    KeyRevealed next.causalState leafIndex := by
  obtain ⟨monitor, hmonitor, _, hmonitorRevealed, _⟩ := hstate.1.1
  obtain ⟨final, hfinal, _, hfinalRevealed, _⟩ := hnext.1.1
  change RevealProbeOracleSimulation.advanceObserved right.2 AdaptiveRevealMonitor.State.empty
    trace.chainActions = some monitor at hmonitor
  change RevealProbeOracleSimulation.advanceObserved right.2 AdaptiveRevealMonitor.State.empty
    (trace ++ fragment).chainActions = some final at hfinal
  rw [FirstLaneOracleSimulation.ActionTrace.chainActions_append,
    RevealProbeOracleSimulation.advanceObserved_append, hmonitor] at hfinal
  intro chain digit
  have hsome := hrevealed chain digit
  have hmonitorRevealed : monitor.revealed = state.causalState.revealed := hmonitorRevealed
  have hfinalRevealed : final.revealed = next.causalState.revealed := hfinalRevealed
  rw [← hmonitorRevealed] at hsome
  rw [← hfinalRevealed]
  exact advanceObserved_revealed_isSome right.2 monitor final _ hfinal _ hsome

/-! ## The coupling -/

theorem relTriple_selectedContinuation_action
    (used : Nat) (left : ProgrammedGlobalChainKeygenView) (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen)
    (leafIndex : LeafIndex) (input : OracleWorld.Domain)
    (leftState : SourceExactTracedState) (firstLaneState : GlobalHighDirectTracedState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hstate : SourceFirstLaneExactGoodStateRelation left right.1 leftState firstLaneState trace ∧
      KeyRevealed firstLaneState.causalState leafIndex)
    (hcount : FirstLaneOracleSimulation.hazardCount trace ≤ used) :
    RelTriple
      ((sourceExactTracedVerifierImpl input).run leftState)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
        ((globalFirstLaneExactTracedVerifierImpl right.1.1 right.2 input).run
          firstLaneState)).run)
      (fun leftResult firstLaneResult =>
        (leftResult.1 = firstLaneResult.1.1 ∧
          (SourceFirstLaneExactGoodStateRelation left right.1 leftResult.2
              firstLaneResult.1.2 (trace ++ firstLaneResult.2) ∧
            KeyRevealed firstLaneResult.1.2.causalState leafIndex) ∧
          FirstLaneOracleSimulation.hazardCount (trace ++ firstLaneResult.2) ≤
            used + selectedContinuationCost right.1.1.secretKey.parameter
              right.1.1.secretKey.root leafIndex input ∧
          True) ∨
        (FirstLaneOracleSimulation.CombinedHit right.1.2 (trace ++ firstLaneResult.2) ∧
          FirstLaneOracleSimulation.hazardCount (trace ++ firstLaneResult.2) ≤
            used + selectedContinuationCost right.1.1.secretKey.parameter
              right.1.1.secretKey.root leafIndex input)) := by
  have hbase := relTriple_sourceExact_firstLane_verifier_action used left right hrel
    hleftSupport hrightSupport input leftState firstLaneState trace hstate.1 hcount
  apply relTriple_post_mono (relTriple_with_support hbase)
  intro leftResult firstLaneResult hresult
  obtain ⟨hresult, _hleft, hright⟩ := hresult
  have hfragment : FirstLaneOracleSimulation.hazardCount firstLaneResult.2 ≤
      selectedContinuationCost right.1.1.secretKey.parameter right.1.1.secretKey.root leafIndex
        input :=
    FirstLaneOracleSimulation.simulate_eagerTrace_support_hazardCount_le right.1.2 _ _
      (globalFirstLaneExactTracedVerifierImpl_hazardBound_of_revealed right.1.1 right.2
        leafIndex input firstLaneState hstate.2) firstLaneResult hright
  have htotal : FirstLaneOracleSimulation.hazardCount (trace ++ firstLaneResult.2) ≤
      used + selectedContinuationCost right.1.1.secretKey.parameter right.1.1.secretKey.root
        leafIndex input := by
    rw [FirstLaneOracleSimulation.hazardCount_append]
    omega
  rcases hresult with hgood | hhit
  · exact Or.inl ⟨hgood.1, ⟨hgood.2.1, KeyRevealed.of_good hstate.1 hgood.2.1 hstate.2⟩,
      htotal, trivial⟩
  · exact Or.inr ⟨hhit.1, htotal⟩

/-- **The rest of verification on a revealed key**: it couples with no hazard. -/
theorem relTriple_selectedContinuation_boundedHit
    (countLimit hitLimit used : Nat) (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen)
    (publicKey : PublicKey) (leafIndex : LeafIndex) (signature : Signature) (digest : Digest)
    (hparameter : publicKey.parameter = right.1.1.secretKey.parameter)
    (hroot : publicKey.root = right.1.1.secretKey.root)
    (leftState : SourceExactTracedState) (firstLaneState : GlobalHighDirectTracedState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hstate : SourceFirstLaneExactGoodStateRelation left right.1 leftState firstLaneState trace)
    (hrevealed : KeyRevealed firstLaneState.causalState leafIndex)
    (hcount : FirstLaneOracleSimulation.hazardCount trace ≤ used)
    (htotal : used ≤ countLimit) (hlimits : countLimit ≤ hitLimit) :
    RelTriple
      ((simulateQ sourceExactTracedVerifierImpl
        (liftM (concreteVerificationAfterDigest publicKey leafIndex signature digest) :
          OracleComp OracleWorld Bool)).run leftState)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
        ((simulateQ (globalFirstLaneExactTracedVerifierImpl right.1.1 right.2)
          (liftM (concreteVerificationAfterDigest publicKey leafIndex signature digest) :
            OracleComp OracleWorld Bool)).run firstLaneState)).run)
      (fun leftResult firstLaneResult =>
        (leftResult.1 = firstLaneResult.1.1 ∧
          SourceFirstLaneExactGoodStateRelation left right.1 leftResult.2
            firstLaneResult.1.2 (trace ++ firstLaneResult.2) ∧
          FirstLaneOracleSimulation.hazardCount (trace ++ firstLaneResult.2) ≤ countLimit) ∨
        FirstLaneOracleSimulation.CombinedHit right.1.2
          (FirstLaneOracleSimulation.enforceHazardTrace hitLimit (trace ++ firstLaneResult.2))) := by
  let parameter := right.1.1.secretKey.parameter
  let root := right.1.1.secretKey.root
  let computation : OracleComp OracleWorld Bool :=
    liftM (concreteVerificationAfterDigest publicKey leafIndex signature digest)
  have hbound : IsQueryBoundP computation (OnHash (AwayHashInput parameter root leafIndex)) 0 := by
    have h := isQueryBoundP_afterDigest_awayHashInput publicKey leafIndex signature digest
    rw [hparameter, hroot] at h
    exact h
  let leftFinish := fun (value : Bool) (state : SourceExactTracedState) =>
    (pure (value, state) : ProbComp (Bool × SourceExactTracedState))
  let rightFinish := fun (value : Bool) (state : GlobalHighDirectTracedState) =>
    (pure (value, state) : OracleComp GlobalFirstLaneWorld (Bool × GlobalHighDirectTracedState))
  have hgeneric := relTriple_simulateQ_bind_bounded_firstLane right.1.2
    sourceExactTracedVerifierImpl
    (globalFirstLaneExactTracedVerifierImpl right.1.1 right.2)
    leftFinish rightFinish (selectedContinuationCost parameter root leafIndex)
    (fun leftState firstLaneState trace =>
      SourceFirstLaneExactGoodStateRelation left right.1 leftState firstLaneState trace ∧
        KeyRevealed firstLaneState.causalState leafIndex)
    (fun _state _spent => True)
    (fun rest remaining _state => IsQueryBoundP rest
      (OnHash (AwayHashInput parameter root leafIndex)) remaining)
    (by
      intro input next remaining state result hrest _hresult
      rw [isQueryBoundP_query_bind_iff] at hrest
      obtain ⟨hcan, hnext⟩ := hrest
      have h := hnext result.1
      rcases input with n | hashInput
      · simp only [OnHash, selectedContinuationCost] at hcan h ⊢
        simpa using h
      · by_cases haway : AwayHashInput parameter root leafIndex hashInput
        · have hpos : 0 < remaining := hcan.resolve_left (not_not.mpr haway)
          simp only [OnHash, selectedContinuationCost, haway, ite_true] at h ⊢
          exact ⟨hpos, h⟩
        · simp only [OnHash, selectedContinuationCost, haway, ite_false] at hcan h ⊢
          exact ⟨Nat.zero_le _, by simpa using h⟩)
    (by
      intro spent input state firstState history hstates hprefix _haccounted
      exact relTriple_selectedContinuation_action spent left right hrel hleftSupport
        hrightSupport leafIndex input state firstState history hstates hprefix)
    countLimit hitLimit
    (by
      intro value spent remaining state firstState history _hremaining hstates
        hprefix _haccounted htotal
      simp only [leftFinish, rightFinish, simulateQ_pure, WriterT.run_pure']
      apply relTriple_pure_pure
      exact Or.inl ⟨rfl, by simpa using hstates, by
        simpa using hprefix.trans (by omega : spent ≤ countLimit)⟩)
    used 0 computation leftState firstLaneState hbound trace ⟨hstate, hrevealed⟩ hcount
      True.intro (by omega) hlimits
  have hgeneric' := relTriple_post_mono (R' := fun leftResult firstLaneResult =>
      (leftResult.1 = firstLaneResult.1.1 ∧
        SourceFirstLaneExactGoodStateRelation left right.1 leftResult.2
          firstLaneResult.1.2 (trace ++ firstLaneResult.2) ∧
        FirstLaneOracleSimulation.hazardCount (trace ++ firstLaneResult.2) ≤ countLimit) ∨
      FirstLaneOracleSimulation.CombinedHit right.1.2
        (FirstLaneOracleSimulation.enforceHazardTrace hitLimit (trace ++ firstLaneResult.2)))
    hgeneric (fun leftResult firstLaneResult hresult => by
    rcases hresult with hgood | hhit
    · exact Or.inl ⟨hgood.1, hgood.2.1.1, hgood.2.2⟩
    · exact Or.inr hhit)
  simpa [leftFinish, rightFinish, computation] using hgeneric'

end leanXMSS.Security.Selected
end

end
