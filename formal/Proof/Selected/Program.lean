module

public import Proof.Selected.Execution
public import Proof.Selected.Events

section

@[expose] public section

/-!
# The selected program and its hit

The selected coupled program (`selectedCoupledProgram`) samples the coupled key generation and runs
the selected execution under the eager table. It couples with the source program
(`relTriple_selectedProgram_boundedHit`). When the source program's outcome is in the first lane,
the coupled run hits within `q + 2` hazards (`sourceSelectedFirstLane_implies_enforcedHit`): an
encoding event that is not a cached selection is a monitor hit, as in the first lane at the
adversary's own budget, and in the good branch a guessed chain value is impossible
(`not_selectedChainValueGuessed_of_good`), since the selected verification covers every coordinate
whose forged value is the honest one.
-/

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace leanXMSS.Security.Selected

open CappedChain

/-! ## The program -/

/-- The selected coupled program: the coupled key generation, then the selected execution under
the eager table. -/
noncomputable def selectedCoupledProgram (adversary : Adversary) :
    ProbComp GlobalFirstLaneExactCoupledProgramResult := do
  let right ← coupledGlobalChainKeygenWithBaseHighFull
  let execution ← (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
    ((selectedDetailedExecution adversary right.1.1 right.2).run
      (GlobalHighDirectTracedState.initial (globalFilteredCausalKeygenState right.1.1)))).run
  pure (right, execution)

/-- The relation of the source and the selected coupled programs: related keys, and either the good
relation with at most `countLimit` hazards and the forgery covered, or a hit within `hitLimit`. -/
def SelectedProgramRelation (countLimit hitLimit : Nat)
    (left : SourceGlobalExactTracedProgramResult)
    (right : GlobalFirstLaneExactCoupledProgramResult) : Prop :=
  ProgrammedGlobalChainKeygenBaseHighStableRelation left.1 right.1 ∧
    left.1 ∈ support trajectoryProgrammedGlobalChainKeygen ∧
    right.1.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen ∧
    ((left.2.1 = right.2.1.1 ∧
      SourceFirstLaneExactGoodStateRelation left.1 right.1.1 left.2.2 right.2.1.2 right.2.2 ∧
      FirstLaneOracleSimulation.hazardCount right.2.2 ≤ countLimit ∧
      SelectedCovered right.1.1.2 right.1.1.1.secretKey right.2.1.1.1 right.2.1.2) ∨
    FirstLaneOracleSimulation.CombinedHit right.1.1.2
      (FirstLaneOracleSimulation.enforceHazardTrace hitLimit right.2.2))

theorem relTriple_selectedProgram_boundedHit (q hitLimit : Nat) (adversary : Adversary)
    (hown : OwnHashBound adversary q) (hlimits : q + 2 ≤ hitLimit) :
    RelTriple (sourceGlobalExactTracedProgram adversary) (selectedCoupledProgram adversary)
      (SelectedProgramRelation (q + 2) hitLimit) := by
  unfold sourceGlobalExactTracedProgram selectedCoupledProgram
  apply relTriple_bind
    (relTriple_with_support relTriple_trajectoryProgrammedGlobalChainKeygen_withBaseHigh_stable)
  intro left right hkeygen
  obtain ⟨hrel, hleftSupport, hrightSupport⟩ := hkeygen
  have hrightViewSupport :=
    coupledGlobalChainKeygenWithBaseHighFull_support_keyView right hrightSupport
  apply relTriple_bind
    (relTriple_selectedExecution_boundedHit q hitLimit adversary left right hrel hleftSupport
      hrightViewSupport (hown left.publicKey) hlimits)
  intro leftExecution rightExecution hexecution
  apply relTriple_pure_pure
  exact ⟨hrel, hleftSupport, hrightViewSupport, hexecution⟩

/-! ## The event on the source program -/

/-- The first lane on the source program's outcome. -/
def SourceSelectedFirstLaneEvent (result : SourceGlobalExactTracedProgramResult) : Prop :=
  SelectedFirstLaneEvent (cappedBothEncodingProjection (sourceGlobalExactProgramResult result))

theorem selectedFirstLane_probability_eq_source (adversary : Adversary) :
    Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[SelectedFirstLaneEvent x] =
      Pr{let x ← sourceGlobalExactTracedProgram adversary}[SourceSelectedFirstLaneEvent x] := by
  calc
    _ = Pr{let x ← cappedDetailedGameWithKeygenCacheAndBothTraces adversary}[
          (SelectedFirstLaneEvent ∘ cappedBothEncodingProjection) x] := by
      rw [← cappedDetailedGameWithKeygenCacheAndBothTraces_encodingProjection_eq adversary,
        prEvent_map]
      rfl
    _ = Pr{let x ← (sourceGlobalExactProgramResult <$>
          sourceGlobalExactTracedProgram adversary)}[
          (SelectedFirstLaneEvent ∘ cappedBothEncodingProjection) x] :=
      probEvent_eq_of_evalDist_eq _
        (evalDist_sourceGlobalExact_eq_cappedBothTraces adversary).symm
    _ = _ := by
      rw [prEvent_map]
      rfl

/-! ## The chain event in the good branch -/

/-- In the good branch, a guessed chain value is impossible: every forged value that is the honest
one lies at a covered coordinate. -/
theorem not_selectedChainValueGuessed_of_good (adversary : Adversary)
    (left : SourceGlobalExactTracedProgramResult)
    (right : GlobalFirstLaneExactCoupledProgramResult)
    (hleftSupport : left ∈ support (sourceGlobalExactTracedProgram adversary))
    (hkey : ProgrammedGlobalChainKeygenBaseHighStableRelation left.1 right.1)
    (hleftKey : left.1 ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightKey : right.1.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hforgery : left.2.1 = right.2.1.1)
    (hgood : SourceFirstLaneExactGoodStateRelation left.1 right.1.1 left.2.2 right.2.1.2
      right.2.2)
    (hcovered : SelectedCovered right.1.1.2 right.1.1.1.secretKey right.2.1.1.1 right.2.1.2) :
    ¬SelectedChainValueGuessed
      (cappedBothEncodingProjection (sourceGlobalExactProgramResult left)).2.1.1
      (cappedBothEncodingProjection (sourceGlobalExactProgramResult left)).1 := by
  rintro ⟨_hwon, encoding, hdecode, hhonest, chain, hnotCovered⟩
  let both := sourceGlobalExactProgramResult left
  have hbothMapped : both ∈ support
      (sourceGlobalExactProgramResult <$> sourceGlobalExactTracedProgram adversary) := by
    rw [support_map]
    exact ⟨left, hleftSupport, rfl⟩
  have hboth : both ∈ support (cappedDetailedGameWithKeygenCacheAndBothTraces adversary) :=
    (OracleComp.support_eq_of_evalDistEq
      (evalDist_sourceGlobalExact_eq_cappedBothTraces adversary)).subset hbothMapped
  have hlogs := cappedDetailedGameAfterKeygenWithBothTraces_logs_eq adversary both.1.1.1
    both.1.1.2 both.1.2 both.2
    (cappedDetailedGameWithKeygenCacheAndBothTraces_support_execution adversary both hboth)
  have hleftKeyResult := trajectoryProgrammedGlobalChainKeygen_support_keyResult left.1 hleftKey
  have hrightKeyResult :=
    trajectoryProgrammedGlobalChainKeygen_support_keyResult right.1.1.1 hrightKey
  have hpublicKey : left.1.publicKey = right.1.1.1.publicKey := hkey.1.toStable.1.2.1
  have htable : left.1.table = right.1.1.2 := hkey.1.toStable.1.1
  have hparameter : right.1.1.1.secretKey.parameter = left.1.secretKey.parameter := by
    have hright : right.1.1.1.publicKey.parameter = right.1.1.1.secretKey.parameter :=
      keygen_parameter_eq right.1.1.1.keyResult hrightKeyResult
    have hleft : left.1.publicKey.parameter = left.1.secretKey.parameter :=
      keygen_parameter_eq left.1.keyResult hleftKeyResult
    rw [← hright, ← hpublicKey, hleft]
  have hroot : right.1.1.1.secretKey.root = left.1.secretKey.root := by
    have hright : right.1.1.1.publicKey.root = right.1.1.1.secretKey.root :=
      keygen_root_eq right.1.1.1.keyResult hrightKeyResult
    have hleft : left.1.publicKey.root = left.1.secretKey.root :=
      keygen_root_eq left.1.keyResult hleftKeyResult
    rw [← hright, ← hpublicKey, hleft]
  obtain ⟨⟨_monitor, _hobserved, _hagrees, _hrevealed, hcausal, _hretained⟩, hattacker⟩ := hgood.1
  have hagree : HashCachesAgreeOn
      (GlobalSigningComparableHashInput left.1.secretKey.parameter left.1.secretKey.root)
      left.2.2.1.1.1 right.2.1.2.causalState.cache := hcausal.1
  have hkeygenLe : left.1.cache ≤ left.2.2.1.1.1 := hcausal.2.2.1
  have hattackerEq : left.2.2.2 = right.2.1.2.attackerTrace := hattacker
  have hlogEq : left.2.2.1.1.2.toSigningLog = right.2.1.2.attackerTrace.toSigningLog := by
    rw [← hattackerEq]
    exact hlogs
  have hforgeryEq : left.2.1.1 = right.2.1.1.1 := congrArg Prod.fst hforgery
  simp only [cappedBothEncodingProjection, sourceGlobalExactProgramResult,
    sourceGlobalExactExecutionResult, forgedEncoding?, honestChainValue, hforgeryEq]
    at hdecode hhonest hnotCovered
  have hdigest : Concrete.CacheView.encodingHash right.2.1.2.causalState.cache
      right.1.1.1.secretKey.parameter right.1.1.1.secretKey.root right.2.1.1.1.leafIndex
      (right.2.1.1.1.message, right.2.1.1.1.signature.randomness) =
    Concrete.CacheView.encodingHash left.2.2.1.1.1 left.1.secretKey.parameter
      left.1.secretKey.root right.2.1.1.1.leafIndex
      (right.2.1.1.1.message, right.2.1.1.1.signature.randomness) := by
    rw [hparameter, hroot]
    unfold Concrete.CacheView.encodingHash Concrete.CacheView.digestAt
    rw [hagree _ ⟨_, _, _, rfl⟩]
  have hhonestTable : ∀ chain, right.2.1.1.1.signature.chainValue chain =
      right.1.1.2 (chain, right.2.1.1.1.leafIndex, encoding chain) := by
    intro chain
    rw [hhonest chain, ← htable, ← trajectoryProgrammedGlobalChainKeygen_support_table left.1 hleftKey]
    exact Concrete.CacheReplay.signWithEncoding_chainValue_eq_keygenChainValueTable left.1.keyResult
      hleftKeyResult left.2.2.1.1.1 hkeygenLe _ right.2.1.1.1.signature.randomness encoding chain
  have hcov := hcovered encoding (by rw [hdigest]; exact hdecode) hhonestTable chain
  exact hnotCovered (globalReturnedChainValueCovered_of_comparableCaches left.1.secretKey.parameter
    left.1.secretKey.root left.2.2.1.1.1 right.2.1.2.causalState.cache
    (Concrete.materializePrecomputation left.1.cache left.1.secretKey) right.1.1.1.secretKey
    left.2.2.1.1.2.toSigningLog right.2.1.2.attackerTrace.toSigningLog rfl hparameter rfl hroot
    hlogEq.symm hagree _ hcov)

/-! ## The hit -/

/-- The selected coupled program hits within `fuel` hazards. -/
def SelectedCoupledEnforcedHit (fuel : Nat) (result : GlobalFirstLaneExactCoupledProgramResult) :
    Prop :=
  FirstLaneOracleSimulation.CombinedHit result.1.1.2
    (FirstLaneOracleSimulation.enforceHazardTrace fuel result.2.2)

/-- **The first lane hits**: a source outcome in the first lane, related to a selected coupled run,
makes that run hit within `fuel` hazards. -/
theorem sourceSelectedFirstLane_implies_enforcedHit (countLimit fuel : Nat) (adversary : Adversary)
    (left : SourceGlobalExactTracedProgramResult)
    (right : GlobalFirstLaneExactCoupledProgramResult)
    (hleftSupport : left ∈ support (sourceGlobalExactTracedProgram adversary))
    (hrelation : SelectedProgramRelation countLimit fuel left right)
    (hfuel : countLimit ≤ fuel)
    (hevent : SourceSelectedFirstLaneEvent left) :
    SelectedCoupledEnforcedHit fuel right := by
  obtain ⟨hkey, hleftKey, hrightKey, hgood | hhit⟩ := hrelation
  · obtain ⟨hforgery, hstate, hcount, hcovered⟩ := hgood
    unfold SelectedCoupledEnforcedHit
    rw [FirstLaneOracleSimulation.enforceHazardTrace_eq_self_of_count_le _ _
      (hcount.trans hfuel)]
    rcases hevent with hencoding | hchain
    · let both := sourceGlobalExactProgramResult left
      have hbothMapped : both ∈ support
          (sourceGlobalExactProgramResult <$> sourceGlobalExactTracedProgram adversary) := by
        rw [support_map]
        exact ⟨left, hleftSupport, rfl⟩
      have hboth : both ∈ support (cappedDetailedGameWithKeygenCacheAndBothTraces adversary) :=
        (OracleComp.support_eq_of_evalDistEq
          (evalDist_sourceGlobalExact_eq_cappedBothTraces adversary)).subset hbothMapped
      have hencodingSupport : cappedBothEncodingProjection both ∈ support
          (cappedDetailedGameWithEncodingTrace adversary) := by
        rw [← cappedDetailedGameWithKeygenCacheAndBothTraces_encodingProjection_eq,
          support_map]
        exact ⟨both, hboth, rfl⟩
      have hmonitorHit := cappedExactEncodingBranch_implies_monitorHit adversary
        (cappedBothEncodingProjection both) hencodingSupport hencoding
      have hlogs := cappedDetailedGameAfterKeygenWithBothTraces_logs_eq adversary both.1.1.1
        both.1.1.2 both.1.2 both.2
        (cappedDetailedGameWithKeygenCacheAndBothTraces_support_execution adversary both hboth)
      have hattacker : left.2.2.2 = right.2.1.2.attackerTrace := hstate.1.2
      have hvalid : SigningTranscript.Valid right.2.1.2.attackerTrace.toSigningLog := by
        rw [← hattacker]
        have hvalidBoth : SigningTranscript.Valid both.2.2.2.toSigningLog := by
          rw [← hlogs]
          exact hencoding.1.signingTranscript_valid
        exact hvalidBoth
      exact globalHighExactEncodingEvent_implies_combinedHit right.1.1.2 left.2.2.1.2
        right.2.1.2.attackerTrace right.2.2 hstate.2.1 hstate.2.2 hvalid hmonitorHit
    · exact (not_selectedChainValueGuessed_of_good adversary left right hleftSupport hkey
        hleftKey hrightKey hforgery hstate hcovered hchain).elim
  · exact hhit

end leanXMSS.Security.Selected
end

end
