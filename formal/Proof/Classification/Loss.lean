module

public import Proof.SecondLane.StructuralBound

section

@[expose] public section

/-!
# Winning encoding events of the capped game

In the capped game with its signing trace, a winning encoding event is a cached-selection collision,
a fresh signing collision or a post-signing fresh forged collision of one trace entry
(`cappedWinning_encoding_event_trace_postSigning_decomposition`). `WinningCachedSelectionOccurs` is
a winning execution of the game with the encoding trace whose encoding event is a cached
selection.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security

theorem cappedWinning_encoding_event_trace_postSigning_decomposition
    (adversary : Adversary)
    (execution : GameOutcome × (QueryCache HashSpec × SigningCacheTrace))
    (hmem : execution ∈ support (cappedDetailedGameWithSigningTrace adversary))
    (hevent : WinningOutcomeBadEventOccurs execution.2.1 execution.1 .encoding) :
    ∃ entry ∈ execution.2.2,
      entry.CachedSelectionCollision execution.1.secretKey execution.2.1 ∨
        entry.FreshSigningEncodingCollision execution.1.secretKey ∨
          entry.PostSigningFreshForgedEncodingCollision execution.1.secretKey
            execution.1.forgery execution.2.1 := by
  obtain ⟨hlog, hcaches, hcached⟩ :=
    cappedDetailedGameWithSigningTrace_invariants adversary execution hmem
  obtain ⟨entry, hentry, hcachedSelection | hsigning | ⟨hforged, signature, hsignature,
      hsignedFresh⟩⟩ :=
    winning_encoding_event_trace_monitor_decomposition execution.2.1 execution.1
      execution.2.2 hlog hcaches hcached hevent
  · exact ⟨entry, hentry, Or.inl hcachedSelection⟩
  · exact ⟨entry, hentry, Or.inr (Or.inl hsigning)⟩
  · obtain ⟨encoding, hdecode⟩ := hevent.forgery_decode
    exact ⟨entry, hentry, Or.inr (Or.inr
      (entry.postSigningFreshForgedEncodingCollision_of_valid_fresh
        execution.1.secretKey execution.1.forgery execution.2.1
        (cappedDetailedGameWithSigningTrace_preservesOtherValidEncodingInputs
          adversary execution hmem entry hentry)
        (hcaches entry hentry).2 hforged encoding hdecode
        signature hsignature hsignedFresh))⟩

abbrev CappedEncodingTraceExecution :=
  GameOutcome × ((QueryCache HashSpec × SigningCacheTrace) × EncodingActionTrace)

def WinningCachedSelectionOccurs
    (execution : CappedEncodingTraceExecution) : Prop :=
  WinningOutcomeBadEventOccurs execution.2.1.1 execution.1 .encoding ∧
    ∃ entry ∈ execution.2.1.2,
      entry.CachedSelectionCollision execution.1.secretKey execution.2.1.1

end leanXMSS.Security
end

end
