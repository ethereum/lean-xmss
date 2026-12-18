module

public import Proof.SecondLane.Event

section

@[expose] public section

/-!
# A win is a first-lane or a second-lane event

`WinningExactFirstLaneBadEventOccurs` is a revealed chain value (`GlobalWinningChainValueRevealed`)
or a winning encoding event that is not a cached selection.
Every win of the capped game with the encoding trace is that or a second-lane event
(`capped_winning_implies_exactFirstLane_or_secondLane`), so the forging advantage is at most the sum
of their probabilities (`capped_forgeAdvantage_le_exactFirstLane_add_secondLane`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security

def WinningExactFirstLaneBadEventOccurs
    (execution : CappedEncodingTraceExecution) : Prop :=
  ((WinningOutcomeBadEventOccurs execution.2.1.1 execution.1 .encoding ∧
      ¬WinningCachedSelectionOccurs execution) ∨
    GlobalWinningChainValueRevealed execution.2.1.1 execution.1)

theorem capped_winning_implies_exactFirstLane_or_secondLane
    (adversary : Adversary)
    (execution : CappedEncodingTraceExecution)
    (hmem : execution ∈ support
      (cappedDetailedGameWithEncodingTrace adversary))
    (hwin : execution.1.won = true) :
    WinningExactFirstLaneBadEventOccurs execution ∨
      WinningSecondLaneBadEventOccurs execution := by
  by_cases hcachedSelection : WinningCachedSelectionOccurs execution
  · exact Or.inr (Or.inl hcachedSelection)
  · rcases capped_winning_implies_cachedSelection_or_digestBad
        adversary execution hmem hwin with hcachedSelection' | hdigest
    · exact (hcachedSelection hcachedSelection').elim
    · rcases hdigest with hencoding | hchain | hstructural
      · exact Or.inl (Or.inl ⟨hencoding.1, hcachedSelection⟩)
      · exact Or.inl (Or.inr hchain)
      · exact Or.inr (Or.inr hstructural)

theorem capped_forgeAdvantage_le_exactFirstLane_add_secondLane
    (adversary : Adversary) :
    forgeAdvantage Concrete.scheme adversary ≤
      Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[WinningExactFirstLaneBadEventOccurs x] +
      Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[WinningSecondLaneBadEventOccurs x] := by
  calc
    forgeAdvantage Concrete.scheme adversary =
        Pr{let execution ← cappedDetailedGameWithEncodingTrace adversary}[execution.1.won = true] := by
      rw [forgeAdvantage_eq_detailedGameWithCache,
        ← cappedDetailedGameWithEncodingTrace_cache_projection, prEvent_map]

    _ ≤ Pr{let execution ← cappedDetailedGameWithEncodingTrace adversary}[WinningExactFirstLaneBadEventOccurs execution ∨
            WinningSecondLaneBadEventOccurs execution] := by
      apply prEvent_mono_of_support
      intro execution hmem hwin
      exact capped_winning_implies_exactFirstLane_or_secondLane
        adversary execution hmem hwin
    _ ≤ _ := prEvent_or_le _ _ _

end leanXMSS.Security
end

end
