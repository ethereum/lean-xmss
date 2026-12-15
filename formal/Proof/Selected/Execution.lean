module

public import Proof.Selected.Coverage

section

@[expose] public section

/-!
# The selected execution

The selected detailed execution (`selectedDetailedExecution`) runs the first-lane adversary phase
and then the selected verification of its forgery. Against the source game's detailed execution it
couples at the adversary's own hash calls plus two (`relTriple_selectedExecution_boundedHit`): the
adversary phase couples at its own calls (`relTriple_selectedAdversary_boundedHit`), and the
selected verification adds two hazards, with the forgery's coordinates covered in the good branch.
-/

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace leanXMSS.Security.Selected

open CappedChain

/-- The first-lane adversary phase followed by `verification` of its forgery. -/
noncomputable def firstLaneDetailedExecutionWith (adversary : Adversary)
    (keyView : ProgrammedGlobalChainKeygenView) (edgeHigh : GlobalChainEdgeIndex → Residual)
    (verification : Forgery →
      StateT GlobalHighDirectTracedState (OracleComp GlobalFirstLaneWorld) Bool) :
    StateT GlobalHighDirectTracedState (OracleComp GlobalFirstLaneWorld) (Forgery × Bool) :=
  StateT.mk fun initial => do
    let handled ← (simulateQ (globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh)
      (adversary.main keyView.publicKey)).run initial
    let verified ← (verification handled.1).run handled.2
    pure ((handled.1, verified.1), verified.2)

/-- The selected detailed execution: the first-lane adversary phase, then the selected
verification of its forgery. -/
noncomputable def selectedDetailedExecution (adversary : Adversary)
    (keyView : ProgrammedGlobalChainKeygenView) (edgeHigh : GlobalChainEdgeIndex → Residual) :
    StateT GlobalHighDirectTracedState (OracleComp GlobalFirstLaneWorld) (Forgery × Bool) :=
  firstLaneDetailedExecutionWith adversary keyView edgeHigh (selectedVerification keyView edgeHigh)

theorem simulate_eagerTrace_firstLaneDetailedExecutionWith (adversary : Adversary)
    (keyView : ProgrammedGlobalChainKeygenView) (edgeHigh : GlobalChainEdgeIndex → Residual)
    (verification : Forgery →
      StateT GlobalHighDirectTracedState (OracleComp GlobalFirstLaneWorld) Bool)
    (table : GlobalChainValueIndex → Digest) (initial : GlobalHighDirectTracedState) :
    (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      ((firstLaneDetailedExecutionWith adversary keyView edgeHigh verification).run initial)).run =
      (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ (globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh)
          (adversary.main keyView.publicKey)).run initial)).run >>= fun handled =>
        Prod.map id (fun suffix => handled.2 ++ suffix) <$>
          ((fun verified => (((handled.1.1, verified.1.1), verified.1.2), verified.2)) <$>
            (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
              ((verification handled.1.1).run handled.1.2)).run) := by
  unfold firstLaneDetailedExecutionWith
  rw [StateT.run_mk, simulateQ_bind, WriterT.run_bind']
  refine bind_congr fun handled => ?_
  obtain ⟨⟨forgery, state⟩, headTrace⟩ := handled
  simp [Functor.map_map, Prod.map]

/-! ## The adversary phase -/

/-- One adversary query spends its cost from the adversary's own budget. -/
theorem advBudget_step (input : (OracleWorld + SigningSpec).Domain)
    (next : (OracleWorld + SigningSpec).Range input → OracleComp (OracleWorld + SigningSpec) Forgery)
    (remaining : Nat)
    (h : IsQueryBoundP (liftM ((OracleWorld + SigningSpec).query input) >>= next) IsAdvHashAction
      remaining)
    (answer : (OracleWorld + SigningSpec).Range input) :
    directHashActionCost input ≤ remaining ∧
      IsQueryBoundP (next answer) IsAdvHashAction (remaining - directHashActionCost input) := by
  rw [isQueryBoundP_query_bind_iff] at h
  obtain ⟨hcan, hnext⟩ := h
  have hn := hnext answer
  rcases input with (n | hashInput) | request
  · simp only [directHashActionCost, IsAdvHashAction, Nat.sub_zero] at hn ⊢
    exact ⟨Nat.zero_le _, by simpa using hn⟩
  · simp only [directHashActionCost, IsAdvHashAction] at hn hcan ⊢
    simp at hn hcan
    exact ⟨by omega, hn⟩
  · simp only [directHashActionCost, IsAdvHashAction, Nat.sub_zero] at hn ⊢
    exact ⟨Nat.zero_le _, by simpa using hn⟩

/-- **The adversary phase at its own budget**: against the source game's adversary phase, the
first-lane adversary phase stays in the good relation with at most `q` hazards, or hits. -/
theorem relTriple_selectedAdversary_boundedHit (q hitLimit : Nat) (adversary : Adversary)
    (left : ProgrammedGlobalChainKeygenView) (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hown : IsQueryBoundP (adversary.main right.1.1.publicKey) IsAdvHashAction q)
    (hlimits : q ≤ hitLimit) :
    RelTriple
      ((simulateQ (cappedBothTracedMappedAdversaryImpl left.publicKey
        (Concrete.materializePrecomputation left.cache left.secretKey))
          (adversary.main right.1.1.publicKey)).run ((((left.cache, []), []), [])))
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
        ((simulateQ (globalFirstLaneExactTracedMappedAdversaryImpl right.1.1 right.2)
          (adversary.main right.1.1.publicKey)).run
            (GlobalHighDirectTracedState.initial
              (globalFilteredCausalKeygenState right.1.1)))).run)
      (fun leftResult firstLaneResult =>
        (leftResult.1 = firstLaneResult.1.1 ∧
          SourceFirstLaneExactGoodStateRelation left right.1 leftResult.2
            firstLaneResult.1.2 firstLaneResult.2 ∧
          FirstLaneOracleSimulation.hazardCount firstLaneResult.2 ≤ q) ∨
        FirstLaneOracleSimulation.CombinedHit right.1.2
          (FirstLaneOracleSimulation.enforceHazardTrace hitLimit firstLaneResult.2)) := by
  let sourceInitial : SourceExactTracedState := ((((left.cache, []), []), []))
  let firstLaneInitial : GlobalHighDirectTracedState :=
    GlobalHighDirectTracedState.initial (globalFilteredCausalKeygenState right.1.1)
  have hinitial : SourceFirstLaneExactGoodStateRelation left right.1
      sourceInitial firstLaneInitial [] := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [sourceInitial, firstLaneInitial,
        globalStateOfFirstLane, sourceExactSigningProjection,
        FirstLaneOracleSimulation.ActionTrace.chainActions] using
        globalSigningMonitoredTracedStateRelation_initial left right hrel
          hleftSupport hrightSupport
    · simp [sourceInitial,
        FirstLaneOracleSimulation.ActionTrace.encodingActions]
    · simp [CappedEncodingMonitor.validObservedSignLeafIndices,
        FirstLaneOracleSimulation.ActionTrace.encodingActions,
        CappedEncodingMonitor.validActions,
        EncodingMonitor.observedSignLeafIndices]
  have hcoupling := relTriple_simulateQ_bind_bounded_firstLane right.1.2
    (cappedBothTracedMappedAdversaryImpl left.publicKey
      (Concrete.materializePrecomputation left.cache left.secretKey))
    (globalFirstLaneExactTracedMappedAdversaryImpl right.1.1 right.2)
    (fun (forgery : Forgery) (state : SourceExactTracedState) =>
      (pure (forgery, state) : ProbComp (Forgery × SourceExactTracedState)))
    (fun (forgery : Forgery) (state : GlobalHighDirectTracedState) =>
      (pure (forgery, state) :
        OracleComp GlobalFirstLaneWorld (Forgery × GlobalHighDirectTracedState)))
    directHashActionCost
    (SourceFirstLaneExactGoodStateRelation left right.1)
    (fun state spent => state.2.hashInputs.length = spent)
    (fun rest remaining _state => IsQueryBoundP rest IsAdvHashAction remaining)
    (by
      intro input next remaining state result hrest _hresult
      exact advBudget_step input next remaining hrest result.1)
    (by
      intro spent input state firstState history hstates hprefix hacct
      apply relTriple_post_mono
        (relTriple_sourceExact_firstLane_action spent left right hrel
          hleftSupport hrightSupport input state firstState history hstates
            hprefix)
      intro leftResult firstResult hresult
      rcases hresult with hgood | hhit
      · exact Or.inl ⟨hgood.1, hgood.2.1, hgood.2.2.1, by
          rw [hgood.2.2.2, hacct]⟩
      · exact Or.inr hhit)
    q hitLimit
    (by
      intro forgery spent remaining state firstState history _hremaining hstates hcount _hacct
        htotal
      simp only [simulateQ_pure, WriterT.run_pure']
      apply relTriple_pure_pure
      exact Or.inl ⟨rfl, by simpa using hstates, by
        simpa using hcount.trans (by omega : spent ≤ q)⟩)
    0 q (adversary.main right.1.1.publicKey) sourceInitial firstLaneInitial hown [] hinitial
    (by simp [FirstLaneOracleSimulation.hazardCount]) (by rfl) (by omega) hlimits
  simpa [sourceInitial, firstLaneInitial] using hcoupling

/-! ## The detailed execution -/

theorem sourceGlobalExactTracedDetailedExecution_eq_bind (adversary : Adversary)
    (left : ProgrammedGlobalChainKeygenView) :
    sourceGlobalExactTracedDetailedExecution adversary left =
      (simulateQ (cappedBothTracedMappedAdversaryImpl left.publicKey
        (Concrete.materializePrecomputation left.cache left.secretKey))
          (adversary.main left.publicKey)).run ((((left.cache, []), []), [])) >>= fun handled =>
        (fun verified : Bool × SourceExactTracedState =>
          ((handled.1, verified.1),
            sourceAppendVerificationState
              (Concrete.materializePrecomputation left.cache left.secretKey) handled.1
              handled.2 verified.2)) <$>
          (simulateQ sourceExactTracedVerifierImpl
            (Concrete.scheme.verify left.publicKey handled.1.leafIndex handled.1.message
              handled.1.signature)).run handled.2 := by
  unfold sourceGlobalExactTracedDetailedExecution
  refine bind_congr fun handled => ?_
  rw [sourceExactTracedVerifierImpl_run_eq]
  simp [sourceAppendVerificationState, sourceExactSigningProjection, map_eq_bind_pure_comp]

theorem appendVerificationEncodingObservation_sublist_of_growth (secretKey : SecretKey)
    (forgery : Forgery) (initialCache finalCache : QueryCache HashSpec)
    (trace : EncodingActionTrace)
    (history fragment : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (htrace : List.Sublist trace history.encodingActions)
    (hgrowth : CacheGrowthRepresented (fun _ : Unit => forgedEncodingInput secretKey forgery)
      (fun _ output => EncodingMonitor.ObservedAction.query forgery.leafIndex output)
      initialCache finalCache fragment.encodingActions) :
    List.Sublist (appendVerificationEncodingObservation secretKey forgery initialCache finalCache
      trace) (history ++ fragment).encodingActions := by
  rw [FirstLaneOracleSimulation.ActionTrace.encodingActions_append]
  unfold appendVerificationEncodingObservation
  dsimp only
  split_ifs with hfresh
  · split
    · exact htrace.trans (List.sublist_append_left _ _)
    · rename_i output hfinal
      exact htrace.append (List.singleton_sublist.mpr (hgrowth.2 () output hfresh hfinal))
  · exact htrace.trans (List.sublist_append_left _ _)

/-- **The selected execution at two hazards over the adversary's own budget**. -/
theorem relTriple_selectedExecution_boundedHit (q hitLimit : Nat) (adversary : Adversary)
    (left : ProgrammedGlobalChainKeygenView) (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hown : IsQueryBoundP (adversary.main left.publicKey) IsAdvHashAction q)
    (hlimits : q + 2 ≤ hitLimit) :
    RelTriple
      (sourceGlobalExactTracedDetailedExecution adversary left)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
        ((selectedDetailedExecution adversary right.1.1 right.2).run
          (GlobalHighDirectTracedState.initial
            (globalFilteredCausalKeygenState right.1.1)))).run)
      (fun leftResult firstLaneResult =>
        (leftResult.1 = firstLaneResult.1.1 ∧
          SourceFirstLaneExactGoodStateRelation left right.1 leftResult.2
            firstLaneResult.1.2 firstLaneResult.2 ∧
          FirstLaneOracleSimulation.hazardCount firstLaneResult.2 ≤ q + 2 ∧
          SelectedCovered right.1.2 right.1.1.secretKey firstLaneResult.1.1.1
            firstLaneResult.1.2) ∨
        FirstLaneOracleSimulation.CombinedHit right.1.2
          (FirstLaneOracleSimulation.enforceHazardTrace hitLimit firstLaneResult.2)) := by
  have hpublicKey : left.publicKey = right.1.1.publicKey := hrel.1.toStable.1.2.1
  have hadversary := relTriple_selectedAdversary_boundedHit q hitLimit adversary left right hrel
    hleftSupport hrightSupport (hpublicKey ▸ hown) (by omega)
  rw [sourceGlobalExactTracedDetailedExecution_eq_bind, selectedDetailedExecution,
    simulate_eagerTrace_firstLaneDetailedExecutionWith]
  have hmain : adversary.main left.publicKey = adversary.main right.1.1.publicKey := by
    rw [hpublicKey]
  rw [hmain]
  refine relTriple_bind (relTriple_with_support hadversary) ?_
  intro handled firstHandled hhandled
  obtain ⟨hhandledRelation, _hleftHandledSupport, hrightHandledSupport⟩ := hhandled
  rcases hhandledRelation with ⟨hforgery, hgood, hcount⟩ | hhit
  · have hverify := relTriple_selectedVerification_boundedHit (q + 2) hitLimit q left right hrel
      hleftSupport hrightSupport firstHandled.1.1 handled.2 firstHandled.1.2 firstHandled.2 hgood
      (fun finalCache hcacheLe => selectedAdversary_support_revealsCovered right
        (adversary.main right.1.1.publicKey) firstHandled hrightHandledSupport finalCache
        hcacheLe)
      hcount le_rfl hlimits
    rw [hpublicKey, hforgery, Functor.map_map]
    apply relTriple_map
    apply relTriple_post_mono (relTriple_with_support hverify)
    rintro leftVerified firstVerified ⟨hverified, hleftVerifiedSupport, _hfirstVerifiedSupport⟩
    rcases hverified with ⟨hresult, hgoodFinal, hcountFinal, hcovered, hgrowth⟩ | hhitFinal
    · have hleftEncoding : leftVerified.2.1.2 = handled.2.1.2 := by
        rw [sourceExactTracedVerifierImpl_run_eq, support_map] at hleftVerifiedSupport
        obtain ⟨baseResult, _hbase, heq⟩ := hleftVerifiedSupport
        subst leftVerified
        rfl
      refine Or.inl ⟨by simp [hresult], ?_, hcountFinal, hcovered⟩
      have happend := SourceFirstLaneExactGoodStateRelation.appendVerification left right hrel
        hleftSupport hrightSupport firstHandled.1.1 handled.2 leftVerified.2 firstHandled.1.2
        firstVerified.1.2 firstHandled.2 (firstHandled.2 ++ firstVerified.2) hgood hgoodFinal
        (appendVerificationEncodingObservation_sublist_of_growth right.1.1.secretKey
          firstHandled.1.1 _ _ _ firstHandled.2 firstVerified.2
          (hleftEncoding ▸ hgood.2.1) hgrowth)
      simpa [firstLaneAppendVerificationState] using happend
    · exact Or.inr hhitFinal
  · have hhit' : FirstLaneOracleSimulation.CombinedHit right.1.2
        (FirstLaneOracleSimulation.enforceHazardTrace hitLimit ([] ++ firstHandled.2)) := by
      simpa using hhit
    exact relTriple_post_mono
      (relTriple_enforcedHit_append right.1.2 hitLimit [] firstHandled.2 hhit' _ _)
      fun _ _ hresult => Or.inr (by simpa using hresult)

end leanXMSS.Security.Selected
end

end
