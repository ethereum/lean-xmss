module

public import Proof.Own.FirstLane
public import Proof.Selected.Events

section

@[expose] public section

/-!
# The selected probe and the reveal of a key

After the verifier's digest query, the selected simulation probes one hidden coordinate of the
forgery and then reveals every coordinate of its key (`selectedProbeReveal`). The probed coordinate
is the first chain whose value at its digit of the forgery's encoding is still hidden
(`firstHiddenChain?`), and the probe's target is the forged value there. Run eagerly, the step is
deterministic (`simulate_eagerTrace_selectedProbeReveal`) and costs at most one hazard
(`hazardCount_selectedProbeRevealTrace_le`). Its reveals agree with the table, so the monitored state
relation survives them unless the monitor hits (`GlobalMonitoredFilteredStateRelation.of_reveals`).
When it survives, the probe missed: if every forged value is the table's, no coordinate of the
forgery was hidden before the step (`selectedProbeReveal_good_or_hit`).
-/

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace leanXMSS.Security.Selected

open CappedChain

/-! ## The step -/

/-- The first chain whose coordinate at its digit of `encoding`, on the key `leafIndex`, is hidden. -/
def firstHiddenChain? (revealed : GlobalChainValueIndex → Option Digest)
    (leafIndex : LeafIndex) (encoding : Encoding) : Option ChainIndex :=
  (List.finRange numChains).find? fun chain =>
    (revealed (chain, leafIndex, encoding chain)).isNone

/-- Every coordinate of the key `leafIndex`. -/
def keyCoordinates (leafIndex : LeafIndex) : List GlobalChainValueIndex :=
  (List.finRange numChains).flatMap fun chain =>
    (List.finRange chainLength).map fun digit => (chain, leafIndex, digit)

/-- Reveal the coordinates in order, recording each value in the causal state. -/
noncomputable def revealCoordinates :
    List GlobalChainValueIndex → GlobalCausalHashState →
      OracleComp GlobalFirstLaneWorld GlobalCausalHashState
  | [], state => pure state
  | index :: rest, state => do
      let value ← FirstLaneOracleSimulation.revealQuery index
      revealCoordinates rest (state.recordReveal index value)

/-- The probe of the selected step: the forged value at the first hidden coordinate, if any. -/
noncomputable def selectedProbe (forgery : Forgery) (encoding : Encoding)
    (state : GlobalCausalHashState) : OracleComp GlobalFirstLaneWorld Unit :=
  match firstHiddenChain? state.revealed forgery.leafIndex encoding with
  | none => pure ()
  | some chain =>
      FirstLaneOracleSimulation.probeQuery (chain, forgery.leafIndex, encoding chain)
        (forgery.signature.chainValue chain)

/-- The selected probe for a digest: none when the digest does not decode. -/
noncomputable def selectedDigestProbe (forgery : Forgery) (digest : Digest)
    (state : GlobalCausalHashState) : OracleComp GlobalFirstLaneWorld Unit :=
  match TargetSum.decodeDigest digest with
  | none => pure ()
  | some encoding => selectedProbe forgery encoding state

/-- The selected step after the verifier's digest query: probe the first hidden coordinate of the
forgery with its forged value, then reveal every coordinate of its key. -/
noncomputable def selectedProbeReveal (forgery : Forgery) (digest : Digest) :
    StateT GlobalHighDirectTracedState (OracleComp GlobalFirstLaneWorld) Unit :=
  StateT.mk fun state => do
    selectedDigestProbe forgery digest state.causalState
    let causal ← revealCoordinates (keyCoordinates forgery.leafIndex) state.causalState
    pure ((), state.withCausalState causal)

/-! ## Its eager run -/

/-- The causal state after revealing `indices` from `table`. -/
def revealedCausalState (table : GlobalChainValueIndex → Digest) :
    List GlobalChainValueIndex → GlobalCausalHashState → GlobalCausalHashState
  | [], state => state
  | index :: rest, state => revealedCausalState table rest (state.recordReveal index (table index))

/-- The reveals of `indices` from `table`, as reveal-probe actions. -/
def revealActions (table : GlobalChainValueIndex → Digest) (indices : List GlobalChainValueIndex) :
    RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex :=
  indices.map fun index => .reveal index (table index)

theorem simulate_eagerTrace_revealQuery (table : GlobalChainValueIndex → Digest)
    (index : GlobalChainValueIndex) :
    (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      (FirstLaneOracleSimulation.revealQuery index)).run =
      pure (table index, [.chain (.reveal index (table index))]) := by
  simp [FirstLaneOracleSimulation.revealQuery, FirstLaneOracleSimulation.eagerTraceImpl,
    FirstLaneOracleSimulation.eagerImpl, FirstLaneOracleSimulation.traceFragment,
    WriterT.run_tell]

theorem simulate_eagerTrace_probeQuery (table : GlobalChainValueIndex → Digest)
    (index : GlobalChainValueIndex) (target : Digest) :
    (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      (FirstLaneOracleSimulation.probeQuery index target)).run =
      pure ((), [.chain (.probe index target)]) := by
  simp [FirstLaneOracleSimulation.probeQuery, FirstLaneOracleSimulation.eagerTraceImpl,
    FirstLaneOracleSimulation.eagerImpl, FirstLaneOracleSimulation.traceFragment,
    WriterT.run_tell]

theorem simulate_eagerTrace_revealCoordinates (table : GlobalChainValueIndex → Digest)
    (indices : List GlobalChainValueIndex) (state : GlobalCausalHashState) :
    (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      (revealCoordinates indices state)).run =
      pure (revealedCausalState table indices state,
        liftGlobalChainTrace (revealActions table indices)) := by
  induction indices generalizing state with
  | nil => simp [revealCoordinates, revealedCausalState, revealActions, liftGlobalChainTrace]
  | cons index rest ih =>
      simp only [revealCoordinates, simulateQ_bind, WriterT.run_bind',
        simulate_eagerTrace_revealQuery, pure_bind, ih, map_pure]
      simp [revealedCausalState, revealActions, liftGlobalChainTrace, Prod.map]

/-- The reveal-probe actions of the selected probe. -/
def selectedProbeActions (forgery : Forgery)
    (encoding : Encoding) (state : GlobalCausalHashState) :
    RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex :=
  match firstHiddenChain? state.revealed forgery.leafIndex encoding with
  | none => []
  | some chain =>
      [.probe (chain, forgery.leafIndex, encoding chain) (forgery.signature.chainValue chain)]

theorem simulate_eagerTrace_selectedProbe (table : GlobalChainValueIndex → Digest)
    (forgery : Forgery) (encoding : Encoding) (state : GlobalCausalHashState) :
    (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      (selectedProbe forgery encoding state)).run =
      pure ((), liftGlobalChainTrace (selectedProbeActions forgery encoding state)) := by
  unfold selectedProbe selectedProbeActions
  cases firstHiddenChain? state.revealed forgery.leafIndex encoding with
  | none => simp [liftGlobalChainTrace]
  | some chain => simp [simulate_eagerTrace_probeQuery, liftGlobalChainTrace]

/-- The reveal-probe actions of the selected probe for a digest. -/
def selectedDigestProbeActions (forgery : Forgery) (digest : Digest)
    (state : GlobalCausalHashState) :
    RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex :=
  match TargetSum.decodeDigest digest with
  | none => []
  | some encoding => selectedProbeActions forgery encoding state

theorem simulate_eagerTrace_selectedDigestProbe (table : GlobalChainValueIndex → Digest)
    (forgery : Forgery) (digest : Digest) (state : GlobalCausalHashState) :
    (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      (selectedDigestProbe forgery digest state)).run =
      pure ((), liftGlobalChainTrace (selectedDigestProbeActions forgery digest state)) := by
  unfold selectedDigestProbe selectedDigestProbeActions
  cases TargetSum.decodeDigest digest with
  | none => simp [liftGlobalChainTrace]
  | some encoding => exact simulate_eagerTrace_selectedProbe table forgery encoding state

/-- The reveal-probe actions of the selected step. -/
def selectedProbeRevealActions (table : GlobalChainValueIndex → Digest) (forgery : Forgery)
    (digest : Digest) (state : GlobalCausalHashState) :
    RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex :=
  selectedDigestProbeActions forgery digest state ++
    revealActions table (keyCoordinates forgery.leafIndex)

theorem simulate_eagerTrace_selectedProbeReveal (table : GlobalChainValueIndex → Digest)
    (forgery : Forgery) (digest : Digest) (state : GlobalHighDirectTracedState) :
    (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
      ((selectedProbeReveal forgery digest).run state)).run =
      pure (((), state.withCausalState
          (revealedCausalState table (keyCoordinates forgery.leafIndex) state.causalState)),
        liftGlobalChainTrace
          (selectedProbeRevealActions table forgery digest state.causalState)) := by
  unfold selectedProbeReveal selectedProbeRevealActions
  simp only [StateT.run_mk, simulateQ_bind, WriterT.run_bind', simulate_eagerTrace_selectedDigestProbe,
    simulate_eagerTrace_revealCoordinates, pure_bind, simulateQ_pure, WriterT.run_pure', map_pure]
  simp [liftGlobalChainTrace, Prod.map]

/-! ## Facts about the step -/

theorem liftGlobalChainTrace_encodingActions
    (trace : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) :
    (liftGlobalChainTrace trace).encodingActions = [] := by
  simp [liftGlobalChainTrace, FirstLaneOracleSimulation.ActionTrace.encodingActions]

theorem observedProbeCount_revealActions (table : GlobalChainValueIndex → Digest)
    (indices : List GlobalChainValueIndex) :
    RevealProbeOracleSimulation.observedProbeCount (revealActions table indices) = 0 := by
  induction indices with
  | nil => rfl
  | cons index rest ih =>
      simpa [revealActions, RevealProbeOracleSimulation.observedProbeCount] using ih

theorem observedProbeCount_append
    (left right : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex) :
    RevealProbeOracleSimulation.observedProbeCount (left ++ right) =
      RevealProbeOracleSimulation.observedProbeCount left +
        RevealProbeOracleSimulation.observedProbeCount right := by
  induction left with
  | nil => simp [RevealProbeOracleSimulation.observedProbeCount]
  | cons action rest ih =>
      cases action <;> simp [RevealProbeOracleSimulation.observedProbeCount, ih]
      omega

theorem observedProbeCount_selectedDigestProbeActions_le (forgery : Forgery) (digest : Digest)
    (state : GlobalCausalHashState) :
    RevealProbeOracleSimulation.observedProbeCount
      (selectedDigestProbeActions forgery digest state) ≤ 1 := by
  unfold selectedDigestProbeActions selectedProbeActions
  split
  · simp [RevealProbeOracleSimulation.observedProbeCount]
  · split <;> simp [RevealProbeOracleSimulation.observedProbeCount]

/-- The selected step costs at most one hazard: its probe. -/
theorem hazardCount_selectedProbeRevealTrace_le (table : GlobalChainValueIndex → Digest)
    (forgery : Forgery) (digest : Digest) (state : GlobalCausalHashState) :
    FirstLaneOracleSimulation.hazardCount
      (liftGlobalChainTrace (selectedProbeRevealActions table forgery digest state)) ≤ 1 := by
  rw [liftGlobalChainTrace_hazardCount]
  unfold selectedProbeRevealActions
  rw [observedProbeCount_append, observedProbeCount_revealActions]
  simpa using observedProbeCount_selectedDigestProbeActions_le forgery digest state

theorem revealedCausalState_cache (table : GlobalChainValueIndex → Digest)
    (indices : List GlobalChainValueIndex) (state : GlobalCausalHashState) :
    (revealedCausalState table indices state).cache = state.cache := by
  induction indices generalizing state with
  | nil => rfl
  | cons index rest ih => exact (ih _).trans rfl

theorem revealedCausalState_eq (table : GlobalChainValueIndex → Digest)
    (indices : List GlobalChainValueIndex) (state : GlobalCausalHashState) :
    revealedCausalState table indices state =
      { state with revealed := (revealedCausalState table indices state).revealed } := by
  induction indices generalizing state with
  | nil => rfl
  | cons index rest ih =>
      rw [revealedCausalState, ih]
      rfl

theorem replaysCausalReveals_revealActions (table : GlobalChainValueIndex → Digest)
    (indices : List GlobalChainValueIndex) (state : GlobalCausalHashState) :
    ReplaysCausalReveals state.revealed (revealActions table indices)
      (revealedCausalState table indices state).revealed := by
  induction indices generalizing state with
  | nil => exact .nil _
  | cons index rest ih =>
      refine .reveal _ _ index (table index) _ (state.recordReveal index (table index)).revealed
        ?_ (ih _)
      refine ⟨by simp [GlobalCausalHashState.recordReveal], fun candidate hne => ?_⟩
      simp [GlobalCausalHashState.recordReveal, Function.update_of_ne hne]

theorem traceAgrees_revealActions (table : GlobalChainValueIndex → Digest)
    (indices : List GlobalChainValueIndex) :
    RevealProbeOracleSimulation.TraceAgrees table (revealActions table indices) := by
  induction indices with
  | nil => trivial
  | cons index rest ih => exact ⟨rfl, ih⟩

theorem revealedCausalState_revealed_isSome (table : GlobalChainValueIndex → Digest)
    (indices : List GlobalChainValueIndex) (state : GlobalCausalHashState)
    (index : GlobalChainValueIndex) (hindex : index ∈ indices ∨ (state.revealed index).isSome) :
    ((revealedCausalState table indices state).revealed index).isSome := by
  induction indices generalizing state with
  | nil => simpa [revealedCausalState] using hindex
  | cons head rest ih =>
      apply ih
      rcases hindex with hmem | hsome
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · right
          simp [GlobalCausalHashState.recordReveal]
        · exact Or.inl hrest
      · right
        by_cases heq : index = head
        · subst heq
          simp [GlobalCausalHashState.recordReveal]
        · simpa [GlobalCausalHashState.recordReveal, Function.update_of_ne heq] using hsome

theorem mem_keyCoordinates (leafIndex : LeafIndex) (chain : ChainIndex) (digit : Digit) :
    (chain, leafIndex, digit) ∈ keyCoordinates leafIndex := by
  simp [keyCoordinates]

theorem firstHiddenChain?_eq_none_iff (revealed : GlobalChainValueIndex → Option Digest)
    (leafIndex : LeafIndex) (encoding : Encoding) :
    firstHiddenChain? revealed leafIndex encoding = none ↔
      ∀ chain, (revealed (chain, leafIndex, encoding chain)).isSome := by
  unfold firstHiddenChain?
  rw [List.find?_eq_none]
  simp [Option.isNone_iff_eq_none, ← Option.ne_none_iff_isSome]

theorem firstHiddenChain?_hidden {revealed : GlobalChainValueIndex → Option Digest}
    {leafIndex : LeafIndex} {encoding : Encoding} {chain : ChainIndex}
    (h : firstHiddenChain? revealed leafIndex encoding = some chain) :
    revealed (chain, leafIndex, encoding chain) = none := by
  unfold firstHiddenChain? at h
  have := List.find?_some h
  simpa using this

/-! ## The monitored relation through reveals -/

/-- Reveals that agree with the table and leave the caches alone keep the monitored relation, unless
the monitor hits on them. -/
theorem GlobalMonitoredFilteredStateRelation.of_reveals
    (left : ProgrammedGlobalChainKeygenView) (right : KeygenViewWithBase)
    (leftCache : QueryCache HashSpec) (state : GlobalMonitoredCausalState)
    (hrel : GlobalMonitoredFilteredStateRelation left right leftCache state)
    (fragment : RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (revealed : GlobalChainValueIndex → Option Digest)
    (hagrees : RevealProbeOracleSimulation.TraceAgrees right.2 fragment)
    (hreplay : ReplaysCausalReveals state.causal.revealed fragment revealed) :
    GlobalMonitoredFilteredStateRelation left right leftCache
        ⟨{ state.causal with revealed := revealed }, state.trace ++ fragment⟩ ∨
      RevealProbeOracleSimulation.runObserved right.2 AdaptiveRevealMonitor.State.empty
        (state.trace ++ fragment) = true := by
  obtain ⟨monitor, hobserved, hmonitorAgrees, hmonitorRevealed, hfiltered, hretained⟩ := hrel
  cases hnext : RevealProbeOracleSimulation.advanceObserved right.2 monitor fragment with
  | none =>
      right
      apply (RevealProbeOracleSimulation.advanceObserved_eq_none_iff_runObserved_eq_true
        right.2 _ _).1
      rw [RevealProbeOracleSimulation.advanceObserved_append]
      change (GlobalMonitoredCausalState.observed right.2 state).bind _ = none
      rw [hobserved]
      exact hnext
  | some final =>
      left
      have hfinalAgrees := RevealProbeOracleSimulation.advanceObserved_preserves_stateAgrees
        right.2 monitor final fragment hnext hmonitorAgrees
      have hfinalRevealed := RevealProbeOracleSimulation.advanceObserved_preserves_replayed_reveals
        right.2 monitor final state.causal.revealed revealed fragment hnext hmonitorAgrees
          hmonitorRevealed hagrees hreplay
      refine ⟨final, ?_, hfinalAgrees, hfinalRevealed, ?_, ?_⟩
      · change RevealProbeOracleSimulation.advanceObserved right.2
          AdaptiveRevealMonitor.State.empty (state.trace ++ fragment) = some final
        rw [RevealProbeOracleSimulation.advanceObserved_append]
        change (GlobalMonitoredCausalState.observed right.2 state).bind _ = some final
        rw [hobserved]
        exact hnext
      · refine ⟨hfiltered.1, hfiltered.2.1, hfiltered.2.2.1, hfiltered.2.2.2.1, ?_⟩
        intro index value hvalue
        change revealed index = some value at hvalue
        rw [← hfinalRevealed] at hvalue
        exact hfinalAgrees index value hvalue
      · exact hretained

/-! ## The selected step keeps the relation or hits -/

theorem revealActions_cons (table : GlobalChainValueIndex → Digest)
    (index : GlobalChainValueIndex) (rest : List GlobalChainValueIndex) :
    revealActions table (index :: rest) = .reveal index (table index) :: revealActions table rest :=
  rfl

/-- Revealing a hidden coordinate whose table value is pending makes the monitor hit. -/
theorem advanceObserved_revealActions_eq_none (table : GlobalChainValueIndex → Digest)
    (monitor : AdaptiveRevealMonitor.State GlobalChainValueIndex) (index : GlobalChainValueIndex)
    (hhidden : monitor.revealed index = none) (hpending : table index ∈ monitor.pending index)
    (indices : List GlobalChainValueIndex) (hmem : index ∈ indices) :
    RevealProbeOracleSimulation.advanceObserved table monitor (revealActions table indices) =
      none := by
  induction indices generalizing monitor with
  | nil => cases hmem
  | cons head rest ih =>
      rw [revealActions_cons]
      by_cases heq : head = index
      · subst heq
        simp [RevealProbeOracleSimulation.advanceObserved, hhidden, hpending]
      · have hrest : index ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm heq)
        have hne : index ≠ head := Ne.symm heq
        simp only [RevealProbeOracleSimulation.advanceObserved]
        cases hrevealed : monitor.revealed head with
        | some value => exact ih monitor hhidden hpending hrest
        | none =>
            simp only []
            split_ifs with hhit
            · rfl
            · apply ih _ _ _ hrest
              · simpa [AdaptiveRevealMonitor.State.install, Function.update_of_ne hne] using hhidden
              · simpa [AdaptiveRevealMonitor.State.install, Function.update_of_ne hne] using hpending

/-- The selected probe missed: if every forged value is the table's at its digit, every
coordinate of the forgery was already revealed. -/
def SelectedProbeMissed (table : GlobalChainValueIndex → Digest) (forgery : Forgery)
    (digest : Digest) (state : GlobalCausalHashState) : Prop :=
  ∀ encoding, TargetSum.decodeDigest digest = some encoding →
    (∀ chain, forgery.signature.chainValue chain = table (chain, forgery.leafIndex, encoding chain)) →
    ∀ chain, (state.revealed (chain, forgery.leafIndex, encoding chain)).isSome

theorem traceAgrees_selectedProbeRevealActions (table : GlobalChainValueIndex → Digest)
    (forgery : Forgery) (digest : Digest) (state : GlobalCausalHashState) :
    RevealProbeOracleSimulation.TraceAgrees table
      (selectedProbeRevealActions table forgery digest state) := by
  unfold selectedProbeRevealActions selectedDigestProbeActions selectedProbeActions
  split
  · exact traceAgrees_revealActions table _
  · split
    · exact traceAgrees_revealActions table _
    · exact traceAgrees_revealActions table _

theorem replaysCausalReveals_selectedProbeRevealActions (table : GlobalChainValueIndex → Digest)
    (forgery : Forgery) (digest : Digest) (state : GlobalCausalHashState) :
    ReplaysCausalReveals state.revealed (selectedProbeRevealActions table forgery digest state)
      (revealedCausalState table (keyCoordinates forgery.leafIndex) state).revealed := by
  unfold selectedProbeRevealActions selectedDigestProbeActions selectedProbeActions
  split
  · exact replaysCausalReveals_revealActions table _ state
  · split
    · exact replaysCausalReveals_revealActions table _ state
    · exact .probe _ _ _ _ _ (replaysCausalReveals_revealActions table _ state)

/-- **The selected step keeps the relation or hits**, and when it keeps it the probe missed. -/
theorem selectedProbeReveal_good_or_hit (left : ProgrammedGlobalChainKeygenView)
    (right : KeygenViewWithBase) (leftState : SourceExactTracedState)
    (state : GlobalHighDirectTracedState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (forgery : Forgery) (digest : Digest)
    (hstate : SourceFirstLaneExactGoodStateRelation left right leftState state trace) :
    (SourceFirstLaneExactGoodStateRelation left right leftState
        (state.withCausalState
          (revealedCausalState right.2 (keyCoordinates forgery.leafIndex) state.causalState))
        (trace ++ liftGlobalChainTrace
          (selectedProbeRevealActions right.2 forgery digest state.causalState)) ∧
      SelectedProbeMissed right.2 forgery digest state.causalState) ∨
    FirstLaneOracleSimulation.CombinedHit right.2
      (trace ++ liftGlobalChainTrace
        (selectedProbeRevealActions right.2 forgery digest state.causalState)) := by
  let fragment := selectedProbeRevealActions right.2 forgery digest state.causalState
  have hchain : (trace ++ liftGlobalChainTrace fragment).chainActions =
      trace.chainActions ++ fragment := by
    rw [FirstLaneOracleSimulation.ActionTrace.chainActions_append,
      liftGlobalChainTrace_chainActions]
  have hencoding : (trace ++ liftGlobalChainTrace fragment).encodingActions =
      trace.encodingActions := by
    rw [FirstLaneOracleSimulation.ActionTrace.encodingActions_append,
      liftGlobalChainTrace_encodingActions, List.append_nil]
  have hhitOf : RevealProbeOracleSimulation.runObserved right.2 AdaptiveRevealMonitor.State.empty
      (trace.chainActions ++ fragment) = true →
      FirstLaneOracleSimulation.CombinedHit right.2 (trace ++ liftGlobalChainTrace fragment) := by
    intro hrun
    right
    rw [hchain]
    exact hrun
  have hfiltered : GlobalMonitoredFilteredStateRelation left right
      (sourceSigningTracedStateProjection (sourceExactSigningProjection leftState)).1
      ⟨state.causalState, trace.chainActions⟩ := hstate.1.1
  by_cases hmissed : SelectedProbeMissed right.2 forgery digest state.causalState
  · rcases GlobalMonitoredFilteredStateRelation.of_reveals left right _ _ hfiltered fragment
        (revealedCausalState right.2 (keyCoordinates forgery.leafIndex) state.causalState).revealed
        (traceAgrees_selectedProbeRevealActions right.2 forgery digest state.causalState)
        (replaysCausalReveals_selectedProbeRevealActions right.2 forgery digest
          state.causalState) with hgood | hhit
    · left
      have hrevealedEq := revealedCausalState_eq right.2 (keyCoordinates forgery.leafIndex)
        state.causalState
      generalize revealedCausalState right.2 (keyCoordinates forgery.leafIndex)
        state.causalState = revealed at hrevealedEq hgood ⊢
      obtain ⟨causal, attacker⟩ := state
      refine ⟨⟨⟨?_, hstate.1.2⟩, ?_, ?_⟩, hmissed⟩
      · change GlobalMonitoredFilteredStateRelation left right _
          ⟨revealed, (trace ++ liftGlobalChainTrace fragment).chainActions⟩
        rw [hchain, hrevealedEq]
        exact hgood
      · rw [hencoding]
        exact hstate.2.1
      · rw [hencoding]
        exact hstate.2.2
    · exact Or.inr (hhitOf hhit)
  · right
    apply hhitOf
    apply (RevealProbeOracleSimulation.advanceObserved_eq_none_iff_runObserved_eq_true
      right.2 _ _).1
    obtain ⟨monitor, hmonitor, _hagrees, hmonitorRevealed, _⟩ := hfiltered
    change RevealProbeOracleSimulation.advanceObserved right.2 AdaptiveRevealMonitor.State.empty
      trace.chainActions = some monitor at hmonitor
    have hmonitorRevealed : monitor.revealed = state.causalState.revealed := hmonitorRevealed
    rw [RevealProbeOracleSimulation.advanceObserved_append, hmonitor, Option.bind_some]
    simp only [SelectedProbeMissed, not_forall] at hmissed
    obtain ⟨encoding, hdecode, hvalues, chain, hhidden⟩ := hmissed
    obtain ⟨first, hfirst⟩ : ∃ first,
        firstHiddenChain? state.causalState.revealed forgery.leafIndex encoding = some first := by
      cases hfind : firstHiddenChain? state.causalState.revealed forgery.leafIndex encoding with
      | none =>
          exact absurd ((firstHiddenChain?_eq_none_iff _ _ _).mp hfind chain) hhidden
      | some first => exact ⟨first, rfl⟩
    have hfirstHidden := firstHiddenChain?_hidden hfirst
    let index : GlobalChainValueIndex := (first, forgery.leafIndex, encoding first)
    have hfragment : fragment =
        .probe index (forgery.signature.chainValue first) ::
          revealActions right.2 (keyCoordinates forgery.leafIndex) := by
      change selectedDigestProbeActions forgery digest state.causalState ++ _ = _
      unfold selectedDigestProbeActions selectedProbeActions
      rw [hdecode]
      simp only [hfirst]
      rfl
    rw [hfragment]
    have hmonitorHidden : monitor.revealed index = none := by
      rw [hmonitorRevealed]
      exact hfirstHidden
    simp only [RevealProbeOracleSimulation.advanceObserved, hmonitorHidden]
    apply advanceObserved_revealActions_eq_none right.2 _ index
    · simpa [AdaptiveRevealMonitor.State.addPending] using hmonitorHidden
    · simp [AdaptiveRevealMonitor.State.addPending, index, hvalues first]
    · exact mem_keyCoordinates _ _ _

end leanXMSS.Security.Selected
end

end
