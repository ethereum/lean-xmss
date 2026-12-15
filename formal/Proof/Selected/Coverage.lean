module

public import Proof.Selected.Verification

section

@[expose] public section

/-!
# Coverage after the first-lane adversary phase

Each first-lane step of the adversary is a step of the high-monitored simulation
(`globalFirstLaneExactTracedMappedAdversaryImpl_support_high`), so the high-level coverage facts
carry over. After the adversary, every revealed coordinate is covered by a signature returned to it,
read through any cache that extends the current one
(`selectedAdversary_support_revealsCovered`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security.Selected

open CappedChain

/-! ## One step -/

/-- A first-lane step of the adversary is a step of the high-monitored simulation from the same
causal state and attacker trace, under any chain history. -/
theorem globalFirstLaneExactTracedMappedAdversaryImpl_support_high
    (keyView : ProgrammedGlobalChainKeygenView) (base : GlobalChainValueIndex → Digest)
    (edgeHigh : GlobalChainEdgeIndex → Residual) (input : (OracleWorld + SigningSpec).Domain)
    (state : GlobalHighDirectTracedState)
    (history : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (result : ((OracleWorld + SigningSpec).Range input × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl base)
        ((globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh input).run state)).run)) :
    ∃ highResult ∈ support
        ((globalHighMonitoredMappedAdversaryImpl ((keyView, base), edgeHigh) input).run
          (⟨state.causalState, history⟩, state.attackerTrace)),
      highResult.2.1.causal = result.1.2.causalState ∧
        highResult.2.2 = result.1.2.attackerTrace ∧
        highResult.2.1.trace = history ++ result.2.chainActions := by
  have hmap := map_globalHighMonitored_action_eq_firstLane keyView base edgeHigh input
    (⟨state.causalState, history⟩, state.attackerTrace)
  have hmem : globalFirstLaneExactFullProjection history result ∈ support
      ((fun result => ((result.1, (result.2.1.causal, result.2.2)), result.2.1.trace)) <$>
        (globalHighMonitoredMappedAdversaryImpl ((keyView, base), edgeHigh) input).run
          (⟨state.causalState, history⟩, state.attackerTrace)) := by
    rw [hmap, support_map]
    exact ⟨result, hresult, rfl⟩
  rw [support_map] at hmem
  obtain ⟨highResult, hhigh, heq⟩ := hmem
  refine ⟨highResult, hhigh, ?_, ?_, ?_⟩
  · exact congrArg (fun result => result.1.2.1) heq
  · exact congrArg (fun result => result.1.2.2) heq
  · exact congrArg Prod.snd heq

/-! ## The invariant -/

/-- The signatures of `finalTrace`, read through `finalCache`, cover `covered`. -/
def ReturnedSignaturesCover (secretKey : SecretKey) (covered : Set GlobalChainValueIndex)
    (finalCache : QueryCache HashSpec) (finalTrace : AttackerActionTrace) : Prop :=
  ∀ request signature encoding chain,
    AttackerAction.sign request (some signature) ∈ finalTrace →
    TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash finalCache secretKey.parameter secretKey.root
        request.leafIndex (request.message, signature.randomness)) = some encoding →
    (chain, request.leafIndex, encoding chain) ∈ covered

/-- The invariant of the adversary phase between two states: the cache and the attacker trace
grow, and coverage of the reveals and of the chain history is kept for any covered set that the
final signatures cover. -/
def AdversaryCoverageInvariant (secretKey : SecretKey) (initial : GlobalHighDirectTracedState)
    (fragment : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (final : GlobalHighDirectTracedState) : Prop :=
  initial.causalState.cache ≤ final.causalState.cache ∧
    (∀ action ∈ initial.attackerTrace, action ∈ final.attackerTrace) ∧
    ∀ (covered : Set GlobalChainValueIndex) (finalCache : QueryCache HashSpec)
      (finalTrace : AttackerActionTrace)
      (history : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex),
      GlobalChainValueIndicesForwardClosed covered →
      final.causalState.cache ≤ finalCache →
      (∀ action ∈ final.attackerTrace, action ∈ finalTrace) →
      ReturnedSignaturesCover secretKey covered finalCache finalTrace →
      GlobalMonitoredCausalStateCovered covered ⟨initial.causalState, history⟩ →
      GlobalMonitoredCausalStateCovered covered
        ⟨final.causalState, history ++ fragment.chainActions⟩

theorem adversaryCoverageInvariant_step (keyView : ProgrammedGlobalChainKeygenView)
    (base : GlobalChainValueIndex → Digest) (edgeHigh : GlobalChainEdgeIndex → Residual)
    (input : (OracleWorld + SigningSpec).Domain) (state : GlobalHighDirectTracedState)
    (result : ((OracleWorld + SigningSpec).Range input × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl base)
        ((globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh input).run state)).run)) :
    AdversaryCoverageInvariant keyView.secretKey state result.2 result.1.2 := by
  obtain ⟨highResult, hhigh, hcausal, hattacker, -⟩ :=
    globalFirstLaneExactTracedMappedAdversaryImpl_support_high keyView base edgeHigh input state []
      result hresult
  refine ⟨?_, ?_, ?_⟩
  · rw [← hcausal]
    exact globalHighMonitoredMappedAdversaryImpl_support_cache_le ((keyView, base), edgeHigh)
      input _ highResult hhigh
  · rw [← hattacker]
    exact globalHighMonitoredMappedAdversaryImpl_preserves_trace_extension
      ((keyView, base), edgeHigh) state.attackerTrace input _ (fun _ haction => haction)
      highResult hhigh
  · intro covered finalCache finalTrace history hforward hcacheLe htraceLe hdirect hcovered
    obtain ⟨highResult, hhigh, hcausal, hattacker, htrace⟩ :=
      globalFirstLaneExactTracedMappedAdversaryImpl_support_high keyView base edgeHigh input state
        history result hresult
    have hfinal := globalHighMonitoredMappedAdversaryImpl_support_covered_of_final
      ((keyView, base), edgeHigh) input _ covered finalCache hcovered hforward highResult
      (by rw [hcausal]; exact hcacheLe)
      (fun request signature encoding chain haction hdecode =>
        hdirect request signature encoding chain (htraceLe _ (hattacker ▸ haction)) hdecode)
      hhigh
    have hstate : highResult.2.1 = ⟨result.1.2.causalState, history ++ result.2.chainActions⟩ := by
      rw [← hcausal, ← htrace]
    rw [hstate] at hfinal
    exact hfinal

theorem adversaryCoverageInvariant_append (secretKey : SecretKey)
    (initial middle final : GlobalHighDirectTracedState)
    (headTrace tailTrace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hhead : AdversaryCoverageInvariant secretKey initial headTrace middle)
    (htail : AdversaryCoverageInvariant secretKey middle tailTrace final) :
    AdversaryCoverageInvariant secretKey initial (headTrace ++ tailTrace) final := by
  refine ⟨hhead.1.trans htail.1, fun action haction => htail.2.1 _ (hhead.2.1 _ haction), ?_⟩
  intro covered finalCache finalTrace history hforward hcacheLe htraceLe hdirect hcovered
  have hmiddle := hhead.2.2 covered finalCache finalTrace history hforward
    (htail.1.trans hcacheLe) (fun action haction => htraceLe _ (htail.2.1 _ haction)) hdirect
    hcovered
  have hfinal := htail.2.2 covered finalCache finalTrace (history ++ headTrace.chainActions)
    hforward hcacheLe htraceLe hdirect hmiddle
  rw [FirstLaneOracleSimulation.ActionTrace.chainActions_append, ← List.append_assoc]
  exact hfinal

theorem adversaryCoverageInvariant_simulate {α : Type} (keyView : ProgrammedGlobalChainKeygenView)
    (base : GlobalChainValueIndex → Digest) (edgeHigh : GlobalChainEdgeIndex → Residual)
    (computation : OracleComp (OracleWorld + SigningSpec) α) (state : GlobalHighDirectTracedState)
    (result : (α × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl base)
        ((simulateQ (globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh)
          computation).run state)).run)) :
    AdversaryCoverageInvariant keyView.secretKey state result.2 result.1.2 :=
  simulateQ_eagerTrace_support_invariant base
    (globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh)
    (AdversaryCoverageInvariant keyView.secretKey)
    (fun state => ⟨le_rfl, fun _ haction => haction,
      fun _ _ _ history _ _ _ _ hcovered => by
        simpa [FirstLaneOracleSimulation.ActionTrace.chainActions] using hcovered⟩)
    (adversaryCoverageInvariant_append keyView.secretKey)
    (adversaryCoverageInvariant_step keyView base edgeHigh)
    computation state result hresult

/-! ## After the adversary -/

/-- **Coverage after the adversary**: from the key-generation state, every coordinate revealed
during the adversary phase is covered by a signature returned to the adversary, read through any
cache that extends the final one. -/
theorem selectedAdversary_support_revealsCovered {α : Type}
    (right : KeygenViewWithBaseHigh) (computation : OracleComp (OracleWorld + SigningSpec) α)
    (result : (α × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hresult : result ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
        ((simulateQ (globalFirstLaneExactTracedMappedAdversaryImpl right.1.1 right.2)
          computation).run
            (GlobalHighDirectTracedState.initial
              (globalFilteredCausalKeygenState right.1.1)))).run))
    (finalCache : QueryCache HashSpec)
    (hcacheLe : result.1.2.causalState.cache ≤ finalCache) :
    GlobalCausalRevealsCovered
      (GlobalReturnedChainValueCovered finalCache right.1.1.secretKey
        result.1.2.attackerTrace.toSigningLog) result.1.2.causalState := by
  let covered := GlobalReturnedChainValueCovered finalCache right.1.1.secretKey
    result.1.2.attackerTrace.toSigningLog
  have hinvariant := adversaryCoverageInvariant_simulate right.1.1 right.1.2 right.2 computation
    _ result hresult
  have hinitial : GlobalMonitoredCausalStateCovered covered
      ⟨(GlobalHighDirectTracedState.initial
        (globalFilteredCausalKeygenState right.1.1)).causalState, []⟩ := by
    constructor
    · intro index value hrevealed
      simp [globalFilteredCausalKeygenState] at hrevealed
    · simp [GlobalCausalTraceRevealsCovered]
  exact (hinvariant.2.2 covered finalCache result.1.2.attackerTrace []
    (globalReturnedChainValueCovered_forwardClosed _ _ _) hcacheLe (fun _ haction => haction)
    (fun request signature encoding chain haction hdecode =>
      globalReturnedChainValueCovered_contains_returned finalCache right.1.1.secretKey
        result.1.2.attackerTrace.toSigningLog request signature encoding
        (result.1.2.attackerTrace.sign_mem_toSigningLog request signature haction) hdecode chain)
    hinitial).1

end leanXMSS.Security.Selected
end

end
