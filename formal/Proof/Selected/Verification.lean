module

public import Proof.Selected.Continuation

section

@[expose] public section

/-!
# The selected verification

The selected simulation verifies a forgery in three steps (`selectedVerification`): the digest
query, the selected probe with the reveal of the forgery's key (`selectedProbeReveal`), and the rest
of verification. Against the source game's verification it couples at two hazards on top of the
history (`relTriple_selectedVerification_boundedHit`): one for the digest, one for the probe, none
for the rest. In the good branch every coordinate of the forgery whose forged value is the table's
is covered by a returned signature (`SelectedCovered`), as long as every coordinate revealed before
verification is.
-/

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace leanXMSS.Security.Selected

open CappedChain

/-! ## The program -/

/-- The verifier's digest query for a forgery. -/
noncomputable def selectedDigestComputation (publicKey : PublicKey) (forgery : Forgery) :
    OracleComp OracleWorld Digest :=
  liftM (Concrete.encodingHash publicKey.parameter publicKey.root forgery.leafIndex
    forgery.message forgery.signature.randomness : OracleComp HashSpec Digest)

/-- The verifier's work after the digest. -/
noncomputable def selectedAfterDigestComputation (publicKey : PublicKey) (forgery : Forgery)
    (digest : Digest) : OracleComp OracleWorld Bool :=
  liftM (concreteVerificationAfterDigest publicKey forgery.leafIndex forgery.signature digest)

/-- The digest query as a lifted hash computation. Rewriting with this equation, rather than
unfolding the definition, keeps the kernel from unfolding the concrete hash computation. -/
theorem selectedDigestComputation_eq (publicKey : PublicKey) (forgery : Forgery) :
    selectedDigestComputation publicKey forgery =
      liftM (Concrete.encodingHash publicKey.parameter publicKey.root forgery.leafIndex
        forgery.message forgery.signature.randomness : OracleComp HashSpec Digest) :=
  rfl

theorem selectedAfterDigestComputation_eq (publicKey : PublicKey) (forgery : Forgery)
    (digest : Digest) :
    selectedAfterDigestComputation publicKey forgery digest =
      liftM (concreteVerificationAfterDigest publicKey forgery.leafIndex forgery.signature digest) :=
  rfl

theorem scheme_verify_eq_selected (publicKey : PublicKey) (forgery : Forgery) :
    Concrete.scheme.verify publicKey forgery.leafIndex forgery.message forgery.signature =
      selectedDigestComputation publicKey forgery >>=
        selectedAfterDigestComputation publicKey forgery := by
  change liftM (Concrete.verify publicKey forgery.leafIndex forgery.message forgery.signature :
    OracleComp HashSpec Bool) = _
  rw [concreteVerify_eq_encodingHash_bind_afterDigest]
  simp only [selectedDigestComputation, liftM_bind]
  rfl

/-- The selected verification: the digest query, the selected probe and reveal, and the rest of
verification. -/
noncomputable def selectedVerification (keyView : ProgrammedGlobalChainKeygenView)
    (edgeHigh : GlobalChainEdgeIndex → Residual) (forgery : Forgery) :
    StateT GlobalHighDirectTracedState (OracleComp GlobalFirstLaneWorld) Bool := do
  let digest ← simulateQ (globalFirstLaneExactTracedVerifierImpl keyView edgeHigh)
    (selectedDigestComputation keyView.publicKey forgery)
  selectedProbeReveal forgery digest
  simulateQ (globalFirstLaneExactTracedVerifierImpl keyView edgeHigh)
    (selectedAfterDigestComputation keyView.publicKey forgery digest)

/-! ## Support facts -/

/-- The hash input of the forgery's digest under `secretKey`. -/
def forgedEncodingInput (secretKey : SecretKey) (forgery : Forgery) : HashInput :=
  Concrete.CacheView.encodingInput secretKey.parameter secretKey.root forgery.leafIndex
    (forgery.message, forgery.signature.randomness)

/-- A state run over `GlobalFirstLaneWorld`, stated over its unfolded oracle signature, the form the
hash-execution lemmas of the first lane use. -/
theorem stateT_run_globalFirstLaneWorld {σ α : Type}
    (x : StateT σ (OracleComp GlobalFirstLaneWorld) α) (s : σ) :
    x.run s = StateT.run
      (m := OracleComp (FirstLaneOracleSimulation.World GlobalChainValueIndex)) x s :=
  rfl

theorem globalFirstLaneVerifier_liftM_eq_hashExecution {α : Type}
    (keyView : ProgrammedGlobalChainKeygenView) (edgeHigh : GlobalChainEdgeIndex → Residual)
    (computation : OracleComp HashSpec α) :
    simulateQ (globalFirstLaneVerifierImpl keyView edgeHigh)
        (liftM computation : OracleComp OracleWorld α) =
      (simulateQ (fun hashInput => StateT.mk
        (globalFirstLaneVerifierHashExecution keyView edgeHigh hashInput)) computation :
          StateT GlobalCausalHashState
            (OracleComp (FirstLaneOracleSimulation.World GlobalChainValueIndex)) α) := by
  rw [← OracleComp.liftComp_eq_liftM]
  trans simulateQ (globalFirstLaneHashImpl keyView edgeHigh) computation
  · apply QueryImpl.simulateQ_liftComp_right_eq_of_apply
    intro hashInput
    exact globalFirstLaneVerifierImpl_hash keyView edgeHigh hashInput
  · congr 1
    funext hashInput
    unfold globalFirstLaneVerifierHashExecution
    rfl

theorem globalFirstLaneAttackerHashQueryAtLeafIndex_support_revealed
    (table : GlobalChainValueIndex → Digest) (secretKey : SecretKey) (input : HashInput)
    (state : GlobalCausalHashState) (leafIndex : LeafIndex)
    (result : (HashOutput × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        (globalFirstLaneAttackerHashQueryAtLeafIndex secretKey input state leafIndex)).run)) :
    result.1.2.revealed = state.revealed := by
  cases hcache : state.cache input with
  | some output =>
      rw [globalFirstLaneAttackerHashQueryAtLeafIndex_eq_cached _ _ _ _ _ hcache] at hresult
      simp only [simulateQ_pure, WriterT.run_pure', support_pure,
        Set.mem_singleton_iff] at hresult
      subst result
      exact globalCausalRecordedState_revealed secretKey input state
  | none =>
      rw [globalFirstLaneAttackerHashQueryAtLeafIndex_eq_fresh _ _ _ _ hcache] at hresult
      unfold globalFirstLaneFreshEncodingQuery at hresult
      simp [FirstLaneOracleSimulation.encodingQuery,
        FirstLaneOracleSimulation.eagerTraceImpl,
        FirstLaneOracleSimulation.eagerImpl,
        FirstLaneOracleSimulation.traceFragment,
        WriterT.run_tell] at hresult
      obtain ⟨output, _houtput, rfl⟩ := hresult
      simp [GlobalCausalHashState.setCache, globalCausalRecordedState_revealed]

/-- A verifier run of a lifted hash computation, read as the hash execution's run. -/
theorem globalFirstLaneExactTracedVerifier_liftM_support_decompose {α : Type}
    (table : GlobalChainValueIndex → Digest)
    (keyView : ProgrammedGlobalChainKeygenView) (edgeHigh : GlobalChainEdgeIndex → Residual)
    (computation : OracleComp HashSpec α) (state : GlobalHighDirectTracedState)
    (result : (α × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ (globalFirstLaneExactTracedVerifierImpl keyView edgeHigh)
          (liftM computation : OracleComp OracleWorld α)).run state)).run)) :
    ∃ baseResult : (α × GlobalCausalHashState) ×
        FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex,
      baseResult ∈ support
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          ((simulateQ (fun hashInput => StateT.mk
            (globalFirstLaneVerifierHashExecution keyView edgeHigh hashInput))
              computation).run state.causalState)).run) ∧
      result = ((baseResult.1.1, state.withCausalState baseResult.1.2), baseResult.2) := by
  obtain ⟨baseResult, hbase, rfl⟩ :=
    globalFirstLaneExactTracedVerifier_eager_support_decompose table keyView edgeHigh
      (liftM computation) state result hresult
  rw [stateT_run_globalFirstLaneWorld, globalFirstLaneVerifier_liftM_eq_hashExecution] at hbase
  exact ⟨baseResult, hbase, rfl⟩

/-- A run of the digest hash computation is one query to the hash execution. -/
theorem globalFirstLaneEncodingHash_support_decompose_of_eq (table : GlobalChainValueIndex → Digest)
    (keyView : ProgrammedGlobalChainKeygenView) (edgeHigh : GlobalChainEdgeIndex → Residual)
    (forgery : Forgery) (computation : OracleComp HashSpec Digest)
    (hc : computation = Concrete.encodingHash keyView.publicKey.parameter keyView.publicKey.root
      forgery.leafIndex forgery.message forgery.signature.randomness)
    (initialState : GlobalCausalHashState)
    (result : (Digest × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ (fun hashInput => StateT.mk
          (globalFirstLaneVerifierHashExecution keyView edgeHigh hashInput))
            computation).run initialState)).run)) :
    ∃ queryHead : (HashOutput × GlobalCausalHashState) ×
        FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex,
      queryHead ∈ support
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          (globalFirstLaneVerifierHashExecution keyView edgeHigh
            (Concrete.encodingHashInput keyView.publicKey.parameter keyView.publicKey.root
              forgery.leafIndex forgery.message forgery.signature.randomness)
              initialState)).run) ∧
      result = ((truncateHash queryHead.1.1, queryHead.1.2), queryHead.2) := by
  subst hc
  exact globalFirstLaneEncodingHash_support_decompose table keyView edgeHigh forgery.leafIndex
    forgery.message forgery.signature.randomness initialState result hresult

/-- After the digest query the attacker trace and the reveals are unchanged, the cache has grown, and
it holds the forgery's digest. -/
theorem selectedDigest_support (table : GlobalChainValueIndex → Digest)
    (keyView : ProgrammedGlobalChainKeygenView) (edgeHigh : GlobalChainEdgeIndex → Residual)
    (forgery : Forgery)
    (hparameter : keyView.publicKey.parameter = keyView.secretKey.parameter)
    (hroot : keyView.publicKey.root = keyView.secretKey.root)
    (state : GlobalHighDirectTracedState)
    (result : (Digest × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ (globalFirstLaneExactTracedVerifierImpl keyView edgeHigh)
          (selectedDigestComputation keyView.publicKey forgery)).run state)).run)) :
    result.1.2.attackerTrace = state.attackerTrace ∧
      result.1.2.causalState.revealed = state.causalState.revealed ∧
      CacheGrowthRepresented (fun _ : Unit => forgedEncodingInput keyView.secretKey forgery)
        (fun _ output => EncodingMonitor.ObservedAction.query forgery.leafIndex output)
        state.causalState.cache result.1.2.causalState.cache result.2.encodingActions ∧
      ∃ output, result.1.2.causalState.cache (forgedEncodingInput keyView.secretKey forgery) =
        some output ∧ truncateHash output = result.1.1 := by
  rw [selectedDigestComputation_eq] at hresult
  obtain ⟨baseResult, hbase, rfl⟩ :=
    globalFirstLaneExactTracedVerifier_liftM_support_decompose table keyView edgeHigh _ state
      result hresult
  obtain ⟨queryHead, hquery, rfl⟩ :=
    globalFirstLaneEncodingHash_support_decompose_of_eq table keyView edgeHigh forgery _ rfl
      state.causalState baseResult hbase
  let targetInput := forgedEncodingInput keyView.secretKey forgery
  have hqueryInput : Concrete.encodingHashInput keyView.publicKey.parameter keyView.publicKey.root
      forgery.leafIndex forgery.message forgery.signature.randomness = targetInput := by
    simp [targetInput, forgedEncodingInput, Concrete.CacheView.encodingInput, hparameter, hroot]
  have hleafIndex : encodingInputLeafIndex? keyView.secretKey.parameter keyView.secretKey.root
      targetInput = some forgery.leafIndex := by
    simp [targetInput, forgedEncodingInput]
  have hexecution : globalFirstLaneVerifierHashExecution keyView edgeHigh
      (Concrete.encodingHashInput keyView.publicKey.parameter keyView.publicKey.root
        forgery.leafIndex forgery.message forgery.signature.randomness) state.causalState =
      globalFirstLaneAttackerHashQueryAtLeafIndex keyView.secretKey targetInput state.causalState
        forgery.leafIndex := by
    rw [hqueryInput]
    unfold globalFirstLaneVerifierHashExecution
    exact globalFirstLaneAttackerHashQueryFromHighRun_eq_some _ _ _ _ forgery.leafIndex hleafIndex
  rw [hexecution] at hquery
  have hgrowth := globalFirstLaneAttackerHashQueryAtLeafIndex_cacheGrowth table keyView.secretKey
    targetInput state.causalState forgery.leafIndex queryHead hquery
  have hrevealed := globalFirstLaneAttackerHashQueryAtLeafIndex_support_revealed table
    keyView.secretKey targetInput state.causalState forgery.leafIndex queryHead hquery
  exact ⟨rfl, hrevealed, hgrowth.1, queryHead.1.1, hgrowth.2, rfl⟩

/-- After the rest of verification the attacker trace is unchanged and the cache has grown. -/
theorem selectedAfterDigest_support (table : GlobalChainValueIndex → Digest)
    (keyView : ProgrammedGlobalChainKeygenView) (edgeHigh : GlobalChainEdgeIndex → Residual)
    (publicKey : PublicKey) (forgery : Forgery) (digest : Digest)
    (state : GlobalHighDirectTracedState)
    (result : (Bool × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ (globalFirstLaneExactTracedVerifierImpl keyView edgeHigh)
          (selectedAfterDigestComputation publicKey forgery digest)).run state)).run)) :
    result.1.2.attackerTrace = state.attackerTrace ∧
      state.causalState.cache ≤ result.1.2.causalState.cache := by
  obtain ⟨baseResult, hbase, rfl⟩ :=
    globalFirstLaneExactTracedVerifier_eager_support_decompose table keyView edgeHigh
      (selectedAfterDigestComputation publicKey forgery digest) state result hresult
  unfold selectedAfterDigestComputation at hbase
  rw [stateT_run_globalFirstLaneWorld, globalFirstLaneVerifier_liftM_eq_hashExecution] at hbase
  exact ⟨rfl, globalFirstLaneVerifierHashExecution_simulateQ_cache_le table keyView edgeHigh _
    state.causalState baseResult hbase⟩

/-! ## The eager run -/

/-- The selected verification after the digest: the selected probe and reveal, then the rest of
verification, from the state after the digest. -/
noncomputable def selectedVerificationTail (keyView : ProgrammedGlobalChainKeygenView)
    (edgeHigh : GlobalChainEdgeIndex → Residual) (table : GlobalChainValueIndex → Digest)
    (forgery : Forgery) (digest : Digest) (state : GlobalHighDirectTracedState) :
    ProbComp ((Bool × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex) :=
  (fun rest => (rest.1, liftGlobalChainTrace
      (selectedProbeRevealActions table forgery digest state.causalState) ++ rest.2)) <$>
    (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      ((simulateQ (globalFirstLaneExactTracedVerifierImpl keyView edgeHigh)
        (selectedAfterDigestComputation keyView.publicKey forgery digest)).run
          (state.withCausalState (revealedCausalState table (keyCoordinates forgery.leafIndex)
            state.causalState)))).run

theorem simulate_eagerTrace_selectedVerification (keyView : ProgrammedGlobalChainKeygenView)
    (edgeHigh : GlobalChainEdgeIndex → Residual) (table : GlobalChainValueIndex → Digest)
    (forgery : Forgery) (state : GlobalHighDirectTracedState) :
    (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      ((selectedVerification keyView edgeHigh forgery).run state)).run =
      (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
        ((simulateQ (globalFirstLaneExactTracedVerifierImpl keyView edgeHigh)
          (selectedDigestComputation keyView.publicKey forgery)).run state)).run >>= fun first =>
        Prod.map id (fun suffix => first.2 ++ suffix) <$>
          selectedVerificationTail keyView edgeHigh table forgery first.1.1 first.1.2 := by
  unfold selectedVerification
  rw [StateT.run_bind, simulateQ_bind, WriterT.run_bind']
  refine bind_congr fun first => ?_
  obtain ⟨⟨digest, middle⟩, headTrace⟩ := first
  dsimp only
  rw [StateT.run_bind, simulateQ_bind, WriterT.run_bind', simulate_eagerTrace_selectedProbeReveal,
    pure_bind]
  unfold selectedVerificationTail
  simp [Functor.map_map, Prod.map]

/-! ## The coupling -/

theorem withCausalState_attackerTrace (state : GlobalHighDirectTracedState)
    (causalState : GlobalCausalHashState) :
    (state.withCausalState causalState).attackerTrace = state.attackerTrace :=
  rfl

theorem withCausalState_causalState (state : GlobalHighDirectTracedState)
    (causalState : GlobalCausalHashState) :
    (state.withCausalState causalState).causalState = causalState :=
  rfl

/-- Every coordinate of the forgery is covered by a returned signature, as long as every forged
value is the table's at its digit of the encoding the cached digest decodes to. -/
def SelectedCovered (table : GlobalChainValueIndex → Digest) (secretKey : SecretKey)
    (forgery : Forgery) (state : GlobalHighDirectTracedState) : Prop :=
  ∀ encoding, TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash state.causalState.cache secretKey.parameter secretKey.root
        forgery.leafIndex (forgery.message, forgery.signature.randomness)) = some encoding →
    (∀ chain, forgery.signature.chainValue chain =
      table (chain, forgery.leafIndex, encoding chain)) →
    ∀ chain, (chain, forgery.leafIndex, encoding chain) ∈
      GlobalReturnedChainValueCovered state.causalState.cache secretKey
        state.attackerTrace.toSigningLog

/-- **The selected verification at two hazards**: against the source verification, the selected
verification adds at most two hazards to the history, and in the good branch the forgery's
coordinates are covered and its digest is observed. -/
theorem relTriple_selectedVerification_boundedHit
    (countLimit hitLimit used : Nat) (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen)
    (forgery : Forgery) (leftState : SourceExactTracedState)
    (firstLaneState : GlobalHighDirectTracedState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hstate : SourceFirstLaneExactGoodStateRelation left right.1 leftState firstLaneState trace)
    (hcovered : ∀ finalCache, firstLaneState.causalState.cache ≤ finalCache →
      GlobalCausalRevealsCovered (GlobalReturnedChainValueCovered finalCache
        right.1.1.secretKey firstLaneState.attackerTrace.toSigningLog) firstLaneState.causalState)
    (hcount : FirstLaneOracleSimulation.hazardCount trace ≤ used)
    (htotal : used + 2 ≤ countLimit) (hlimits : countLimit ≤ hitLimit) :
    RelTriple
      ((simulateQ sourceExactTracedVerifierImpl
        (Concrete.scheme.verify right.1.1.publicKey forgery.leafIndex forgery.message
          forgery.signature)).run leftState)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
        ((selectedVerification right.1.1 right.2 forgery).run firstLaneState)).run)
      (fun leftResult firstLaneResult =>
        (leftResult.1 = firstLaneResult.1.1 ∧
          SourceFirstLaneExactGoodStateRelation left right.1 leftResult.2
            firstLaneResult.1.2 (trace ++ firstLaneResult.2) ∧
          FirstLaneOracleSimulation.hazardCount (trace ++ firstLaneResult.2) ≤ countLimit ∧
          SelectedCovered right.1.2 right.1.1.secretKey forgery firstLaneResult.1.2 ∧
          CacheGrowthRepresented (fun _ : Unit => forgedEncodingInput right.1.1.secretKey forgery)
            (fun _ output => EncodingMonitor.ObservedAction.query forgery.leafIndex output)
            firstLaneState.causalState.cache firstLaneResult.1.2.causalState.cache
            firstLaneResult.2.encodingActions) ∨
        FirstLaneOracleSimulation.CombinedHit right.1.2
          (FirstLaneOracleSimulation.enforceHazardTrace hitLimit
            (trace ++ firstLaneResult.2))) := by
  have hkeyResult :=
    trajectoryProgrammedGlobalChainKeygen_support_keyResult right.1.1 hrightSupport
  have hparameter : right.1.1.publicKey.parameter = right.1.1.secretKey.parameter :=
    keygen_parameter_eq right.1.1.keyResult hkeyResult
  have hroot : right.1.1.publicKey.root = right.1.1.secretKey.root :=
    keygen_root_eq right.1.1.keyResult hkeyResult
  have hdigestBound : IsQueryBoundP (selectedDigestComputation right.1.1.publicKey forgery)
      (OnHash (FirstLaneHazardInput right.1.1.secretKey.parameter right.1.1.secretKey.root)) 1 :=
    IsQueryBoundP.liftComp_subSpec (fun _ => Iff.rfl) (total_encodingHash _ _ _ _ _).isQueryBoundP
  have hdigest := relTriple_sourceExact_firstLane_verifier_boundedHit (used + 1) hitLimit used 1
    left right hrel hleftSupport hrightSupport (selectedDigestComputation right.1.1.publicKey forgery)
    leftState hdigestBound firstLaneState trace hstate hcount le_rfl (by omega)
  rw [scheme_verify_eq_selected, simulateQ_bind, StateT.run_bind,
    simulate_eagerTrace_selectedVerification]
  refine relTriple_bind (relTriple_with_support hdigest) ?_
  intro leftFirst first hfirst
  obtain ⟨hfirstRelation, _hleftFirstSupport, hfirstSupport⟩ := hfirst
  rcases hfirstRelation with ⟨hdigestEq, hgood, hcountFirst⟩ | hhit
  · obtain ⟨hattackerFirst, hrevealedFirst, hgrowthFirst, output, houtput, htruncate⟩ :=
      selectedDigest_support right.1.2 right.1.1 right.2 forgery hparameter hroot firstLaneState
        first hfirstSupport
    rw [hdigestEq]
    let fragment := liftGlobalChainTrace
      (selectedProbeRevealActions right.1.2 forgery first.1.1 first.1.2.causalState)
    let middle := first.1.2.withCausalState
      (revealedCausalState right.1.2 (keyCoordinates forgery.leafIndex) first.1.2.causalState)
    let afterRun := (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
      ((simulateQ (globalFirstLaneExactTracedVerifierImpl right.1.1 right.2)
        (selectedAfterDigestComputation right.1.1.publicKey forgery first.1.1)).run middle)).run
    have hshape : (Prod.map id fun suffix => first.2 ++ suffix) <$>
        selectedVerificationTail right.1.1 right.2 right.1.2 forgery first.1.1 first.1.2 =
          (fun rest => (rest.1, first.2 ++ fragment ++ rest.2)) <$> afterRun := by
      unfold selectedVerificationTail
      simp [afterRun, middle, fragment, Functor.map_map, Prod.map, List.append_assoc]
    rw [hshape]
    have hcountMiddle : FirstLaneOracleSimulation.hazardCount (trace ++ first.2 ++ fragment) ≤
        used + 2 := by
      have : FirstLaneOracleSimulation.hazardCount fragment ≤ 1 :=
        hazardCount_selectedProbeRevealTrace_le right.1.2 forgery first.1.1 first.1.2.causalState
      rw [FirstLaneOracleSimulation.hazardCount_append]
      omega
    rcases selectedProbeReveal_good_or_hit left right.1 leftFirst.2 first.1.2 (trace ++ first.2)
        forgery first.1.1 hgood with ⟨hgoodMiddle, hmissed⟩ | hhitMiddle
    · have hrevealedMiddle : KeyRevealed middle.causalState forgery.leafIndex :=
        fun _ _ => revealedCausalState_revealed_isSome _ _ _ _ (Or.inl (mem_keyCoordinates _ _ _))
      have hcont := relTriple_selectedContinuation_boundedHit countLimit hitLimit (used + 2) left
        right hrel hleftSupport hrightSupport right.1.1.publicKey forgery.leafIndex
        forgery.signature first.1.1 hparameter hroot leftFirst.2 middle (trace ++ first.2 ++ fragment)
        hgoodMiddle hrevealedMiddle hcountMiddle htotal hlimits
      rw [← selectedAfterDigestComputation_eq] at hcont
      have hmapped : RelTriple
          (id <$> (simulateQ sourceExactTracedVerifierImpl
            (selectedAfterDigestComputation right.1.1.publicKey forgery first.1.1)).run leftFirst.2)
          ((fun rest => (rest.1, first.2 ++ fragment ++ rest.2)) <$> afterRun)
          (fun leftResult firstLaneResult =>
            (leftResult.1 = firstLaneResult.1.1 ∧
              SourceFirstLaneExactGoodStateRelation left right.1 leftResult.2
                firstLaneResult.1.2 (trace ++ firstLaneResult.2) ∧
              FirstLaneOracleSimulation.hazardCount (trace ++ firstLaneResult.2) ≤ countLimit ∧
              SelectedCovered right.1.2 right.1.1.secretKey forgery firstLaneResult.1.2 ∧
              CacheGrowthRepresented
                (fun _ : Unit => forgedEncodingInput right.1.1.secretKey forgery)
                (fun _ output => EncodingMonitor.ObservedAction.query forgery.leafIndex output)
                firstLaneState.causalState.cache firstLaneResult.1.2.causalState.cache
                firstLaneResult.2.encodingActions) ∨
            FirstLaneOracleSimulation.CombinedHit right.1.2
              (FirstLaneOracleSimulation.enforceHazardTrace hitLimit
                (trace ++ firstLaneResult.2))) := by
        apply relTriple_map
        apply relTriple_post_mono (relTriple_with_support hcont)
        rintro leftResult rest ⟨hrestRelation, _hleftRestSupport, hrestSupport⟩
        rcases hrestRelation with ⟨hresultEq, hgoodFinal, hcountFinal⟩ | hhitFinal
        · obtain ⟨hattackerRest, hcacheRest⟩ := selectedAfterDigest_support right.1.2 right.1.1
            right.2 right.1.1.publicKey forgery first.1.1 middle rest hrestSupport
          have hmiddleCache : middle.causalState.cache = first.1.2.causalState.cache :=
            (congrArg GlobalCausalHashState.cache (withCausalState_causalState _ _)).trans
              (revealedCausalState_cache _ _ _)
          have hfirstRest : first.1.2.causalState.cache ≤ rest.1.2.causalState.cache :=
            hmiddleCache ▸ hcacheRest
          have hattacker : rest.1.2.attackerTrace = firstLaneState.attackerTrace :=
            (hattackerRest.trans (withCausalState_attackerTrace _ _)).trans hattackerFirst
          have hinitialRest : firstLaneState.causalState.cache ≤ rest.1.2.causalState.cache :=
            hgrowthFirst.1.trans hfirstRest
          have hrestOutput : rest.1.2.causalState.cache
              (forgedEncodingInput right.1.1.secretKey forgery) = some output :=
            hfirstRest houtput
          refine Or.inl ⟨hresultEq, ?_, ?_, ?_, ?_⟩
          · simpa [List.append_assoc] using hgoodFinal
          · simpa [List.append_assoc] using hcountFinal
          · intro encoding hdecode hhonest chain
            have hdigestRest : Concrete.CacheView.encodingHash rest.1.2.causalState.cache
                right.1.1.secretKey.parameter right.1.1.secretKey.root forgery.leafIndex
                (forgery.message, forgery.signature.randomness) = first.1.1 := by
              have h : Concrete.CacheView.digestAt rest.1.2.causalState.cache
                  (forgedEncodingInput right.1.1.secretKey forgery) = first.1.1 := by
                rw [Concrete.CacheView.digestAt, hrestOutput]
                exact htruncate
              exact h
            rw [hdigestRest] at hdecode
            obtain ⟨value, hvalue⟩ := Option.isSome_iff_exists.mp
              (hmissed encoding hdecode hhonest chain)
            rw [hrevealedFirst] at hvalue
            show (chain, forgery.leafIndex, encoding chain) ∈
              GlobalReturnedChainValueCovered rest.1.2.causalState.cache right.1.1.secretKey
                rest.1.2.attackerTrace.toSigningLog
            rw [hattacker]
            exact hcovered _ hinitialRest _ value hvalue
          · refine ⟨hinitialRest, fun _ finalOutput hfresh hfinal => ?_⟩
            have hsame : finalOutput = output :=
              Option.some.inj (hfinal.symm.trans hrestOutput)
            subst hsame
            have hmem := hgrowthFirst.2 () finalOutput hfresh houtput
            rw [FirstLaneOracleSimulation.ActionTrace.encodingActions_append,
              FirstLaneOracleSimulation.ActionTrace.encodingActions_append]
            exact List.mem_append_left _ (List.mem_append_left _ hmem)
        · exact Or.inr (by simpa [List.append_assoc] using hhitFinal)
      simpa only [id_map] using hmapped
    · have henforced : FirstLaneOracleSimulation.CombinedHit right.1.2
          (FirstLaneOracleSimulation.enforceHazardTrace hitLimit (trace ++ (first.2 ++ fragment))) := by
        rw [← List.append_assoc, FirstLaneOracleSimulation.enforceHazardTrace_eq_self_of_count_le
          _ _ (by omega)]
        exact hhitMiddle
      have hmapped := relTriple_enforcedHit_append right.1.2 hitLimit trace (first.2 ++ fragment)
        henforced ((simulateQ sourceExactTracedVerifierImpl
          (selectedAfterDigestComputation right.1.1.publicKey forgery first.1.1)).run leftFirst.2)
        afterRun
      have hsame : (Prod.map id fun suffix => first.2 ++ fragment ++ suffix) <$> afterRun =
          (fun rest => (rest.1, first.2 ++ fragment ++ rest.2)) <$> afterRun := rfl
      rw [hsame] at hmapped
      exact relTriple_post_mono hmapped fun _ _ hresult => Or.inr hresult
  · exact relTriple_post_mono
      (relTriple_enforcedHit_append right.1.2 hitLimit trace first.2 hhit _ _)
      fun _ _ hresult => Or.inr hresult

end leanXMSS.Security.Selected
end

end
