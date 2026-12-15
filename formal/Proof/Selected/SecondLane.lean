module

public import Proof.Selected.Orientation

section

@[expose] public section

/-!
# The selected second lane at the adversary's own count

A selected structural collision is a fresh collision against key generation's structural target
already after the adversary's phase and verification's digest query, charged to the adversary's
own moved queries (`adversaryThenDigest_structural_le`), or a fresh collision of the rest of
verification against the prefix's selected target (`selectedStructuralCollision_orientation`),
which moves only the first dishonest chain's inputs, the leaf inputs and the Merkle inputs: at most
`(chainLength - 1) + (1 + treeHeight)` queries of the rest of verification
(`selectedStructural_afterKeygen_le`). With verification's one encoding query for the cached
selection, lane 2 costs the adversary's own calls and `selectedVerifyHashCalls = 37`
(`selectedSecondLane_add_extra_le`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security.Selected

/-- The verifier's hash calls lane 2 charges: the digest, the selected chain's steps, the leaf and
the Merkle path. -/
def selectedVerifyHashCalls : Nat := 1 + ((chainLength - 1) + (1 + treeHeight))

theorem selectedVerifyHashCalls_eq : selectedVerifyHashCalls = 37 := by
  simp [selectedVerifyHashCalls, chainLength, winternitzBits, treeHeight]

/-! ## The prefix's moved queries are the adversary's -/

theorem allQueriesSatisfy_encodingHash (parameter : PublicParameter) (root : Digest)
    (leafIndex : LeafIndex) (message : Message) (randomness : Randomness) :
    AllQueriesSatisfy
      (Concrete.encodingHash parameter root leafIndex message randomness : OracleComp HashSpec Digest)
      (· = Concrete.encodingHashInput parameter root leafIndex message randomness) := by
  unfold Concrete.encodingHash Concrete.oracleHash
  rw [HasQuery.instOfMonadLift_query]
  exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 rfl) fun _ =>
    allQueriesSatisfy_pure _ _

/-- The prefix's queries moved by key generation's structural target are the adversary's. -/
theorem adversaryThenDigest_structural_le (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support ((simulateQ romImpl Concrete.scheme.keygen).run ∅)) :
    expectedSimulatedQueryCount romImpl (StructuralQuery keyResult)
        (adversaryThenDigest adversary keyResult.1.1 keyResult.1.2) keyResult.2 ≤
      expectedSimulatedQueryCount romImpl (StructuralQuery keyResult)
        (simulateQ (cappedSourceUnloggedMappedAdversaryImpl keyResult.1.1 keyResult.1.2)
          (adversary.main keyResult.1.1)) keyResult.2 := by
  unfold adversaryThenDigest
  rw [expectedSimulatedQueryCount_bind_tsum]
  have hdigest : ∀ result : Forgery × QueryLog SigningSpec, ∀ cache,
      expectedSimulatedQueryCount romImpl (StructuralQuery keyResult)
        (liftM (Concrete.encodingHash keyResult.1.1.parameter keyResult.1.1.root result.1.leafIndex
          result.1.message result.1.signature.randomness : OracleComp HashSpec Digest) >>= fun digest =>
            pure (result, digest)) cache = 0 := by
    intro result cache
    refine le_antisymm ?_ zero_le
    refine (expectedSimulatedQueryCount_le_of_isQueryBoundP romImpl _ _ cache 0 ?_).trans_eq
      Nat.cast_zero
    refine isQueryBoundP_bind_zero _ _ (IsQueryBoundP.liftComp_subSpec
      (p := fun input => keygenStructuralTargetInput keyResult.1.2 keyResult.2 input ≠ input)
      (fun _ => Iff.rfl) (isQueryBoundP_zero_of_allQueriesSatisfy (allQueriesSatisfy_encodingHash _ _ _ _ _)
        fun input hinput hmoved => hmoved ?_)) fun _ => isQueryBoundP_pure _ _ _
    rw [hinput, keygen_parameter_eq keyResult hkeygen, keygen_root_eq keyResult hkeygen]
    exact keygenStructuralTargetInput_encodingInput _ _ _ (result.1.message, result.1.signature.randomness)
  simp only [hdigest, mul_zero, tsum_zero, add_zero]
  rw [← cappedSourceUnloggedMappedAdversaryImpl_withTraceAppend_eq, ← expectedSimulatedQueryCount_map
    romImpl _ Prod.fst, QueryImpl.fst_map_run_withTraceAppend]

/-! ## The rest of verification's moved queries -/

/-- **The rest of verification makes at most `(chainLength - 1) + (1 + treeHeight)` queries moved by
the prefix's selected target.** -/
theorem verifyAfterDigestOutcome_selected_bound
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support ((simulateQ romImpl Concrete.scheme.keygen).run ∅))
    (prefixResult : ((Forgery × QueryLog SigningSpec) × Digest) × QueryCache HashSpec) :
    IsQueryBoundP (verifyAfterDigestOutcome keyResult.1.1 keyResult.1.2 prefixResult.1)
      (Rom.IsRelevantHashQuery fun input => prefixSelectedTargetInput keyResult prefixResult input ≠ input)
      ((chainLength - 1) + (1 + treeHeight)) := by
  set selected := IsSelectedChain prefixResult.2 (prefixOutcome keyResult.1.1 keyResult.1.2 prefixResult.1)
  obtain ⟨chain, hchain⟩ : ∃ chain : ChainIndex, ∀ other, selected other → other = chain := by
    by_cases h : ∃ chain, selected chain
    · obtain ⟨chain, hchain⟩ := h
      exact ⟨chain, fun other hother => IsSelectedChain.eq hother hchain⟩
    · exact ⟨⟨0, by decide⟩, fun other hother => absurd ⟨other, hother⟩ h⟩
  have hmoved : ∀ input, prefixSelectedTargetInput keyResult prefixResult input ≠ input →
      IsSelectedInput keyResult.1.1.parameter prefixResult.1.1.1.leafIndex chain input := by
    intro input hne
    rw [keygen_parameter_eq keyResult hkeygen]
    rcases mem_of_selectedTargetInput_ne hne with ⟨other, hother, hinput⟩ | hleaf | hmerkle
    · rw [hchain other hother] at hinput
      exact Or.inl hinput
    · exact Or.inr (Or.inl hleaf)
    · exact Or.inr (Or.inr hmerkle)
  unfold verifyAfterDigestOutcome
  refine (isQueryBoundP_bind (m := 0) (IsQueryBoundP.liftComp_subSpec
    (p := fun input => prefixSelectedTargetInput keyResult prefixResult input ≠ input) (fun _ => Iff.rfl)
    (IsQueryBoundP.of_imp hmoved (verifyAfterDigest_selectedInput_bound _ _ _ _ chain)))
    fun _ _ => isQueryBoundP_pure _ _ _).mono le_rfl

/-! ## The selected structural collisions -/

/-- A fresh collision against key generation's structural target already after the prefix. -/
def PrefixFresh (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (prefixResult : ((Forgery × QueryLog SigningSpec) × Digest) × QueryCache HashSpec) : Prop :=
  Rom.AdaptiveFreshDigestCollisionWith keyResult.2 prefixResult.2
    (keygenStructuralTargetInput keyResult.1.2 keyResult.2)

noncomputable instance (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec) :
    DecidablePred (PrefixFresh keyResult) :=
  Classical.decPred _

/-- The expected number of the rest of verification's queries moved by the prefix's selected
target. -/
noncomputable def selectedContinuationCount (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (prefixResult : ((Forgery × QueryLog SigningSpec) × Digest) × QueryCache HashSpec) : ℝ≥0∞ :=
  expectedSimulatedQueryCount romImpl
    (Rom.IsRelevantHashQuery fun input => prefixSelectedTargetInput keyResult prefixResult input ≠ input)
    (verifyAfterDigestOutcome keyResult.1.1 keyResult.1.2 prefixResult.1) prefixResult.2

/-- **One key's selected structural collisions**: the adversary's own moved queries and at most
`(chainLength - 1) + (1 + treeHeight)` of verification's, over `2^digestBits`. -/
theorem selectedStructural_afterKeygen_le (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support ((simulateQ romImpl Concrete.scheme.keygen).run ∅)) :
    Pr{let x ← (simulateQ romImpl (detailedGameAfterKeygen Concrete.scheme adversary keyResult.1.1
        keyResult.1.2)).run keyResult.2}[SelectedStructuralCollision x.2 x.1] ≤
      (expectedSimulatedQueryCount romImpl (StructuralQuery keyResult)
          (simulateQ (cappedSourceUnloggedMappedAdversaryImpl keyResult.1.1 keyResult.1.2)
            (adversary.main keyResult.1.1)) keyResult.2 +
        (((chainLength - 1) + (1 + treeHeight) : Nat) : ℝ≥0∞)) /
        ((2 ^ digestBits : Nat) : ℝ≥0∞) := by
  set N : ℝ≥0∞ := ((2 ^ digestBits : Nat) : ℝ≥0∞)
  set head := adversaryThenDigest adversary keyResult.1.1 keyResult.1.2
  set continuation := verifyAfterDigestOutcome keyResult.1.1 keyResult.1.2
  set run := (simulateQ romImpl head).run keyResult.2
  rw [detailedGameAfterKeygen_eq_bind, simulateQ_bind, StateT.run_bind, OracleComp.prEvent_bind_eq_tsum]
  have hstep : ∀ prefixResult, Pr{let x ← run}[x = prefixResult] *
      Pr{let x ← (simulateQ romImpl (continuation prefixResult.1)).run prefixResult.2}[
        SelectedStructuralCollision x.2 x.1] ≤
      Pr{let x ← run}[x = prefixResult] * ((if PrefixFresh keyResult prefixResult then 1 else 0) +
        selectedContinuationCount keyResult prefixResult / N) := by
    intro prefixResult
    by_cases hprefix : prefixResult ∈ support run
    · refine mul_le_mul' le_rfl ?_
      by_cases hfresh : PrefixFresh keyResult prefixResult
      · rw [ite_eq_left hfresh]
        exact (prEvent_le_one _).trans le_self_add
      · rw [ite_eq_right hfresh, zero_add]
        refine Rom.mixed_adaptiveFreshDigestCollisionWith_le_expected_moved _ _ _ _
          fun execution hexecution hevent => ?_
        have hcollision := selectedStructuralCollision_orientation adversary keyResult hkeygen
          prefixResult hprefix execution hexecution hevent
        rcases adaptiveFreshDigestCollisionWith_split (xmssRom_cache_le _ _ _ hprefix)
            (xmssRom_cache_le _ _ _ hexecution) hcollision with
          hearly | hlate
        · exact absurd (adaptiveFreshDigestCollisionWith_structural_of_selected hearly) hfresh
        · exact hlate
    · rw [(prEvent_eq_zero_of_not_mem_support _) hprefix, zero_mul, zero_mul]
  have hprefixFresh : Pr{let x ← run}[PrefixFresh keyResult x] ≤
      expectedSimulatedQueryCount romImpl (StructuralQuery keyResult) head keyResult.2 / N :=
    Rom.mixed_adaptiveFreshDigestCollisionWith_le_expected_moved head keyResult.2 _
      (PrefixFresh keyResult) fun _ _ h => h
  have hcontinuation : ∑' prefixResult, Pr{let x ← run}[x = prefixResult] *
      selectedContinuationCount keyResult prefixResult ≤
        (((chainLength - 1) + (1 + treeHeight) : Nat) : ℝ≥0∞) :=
    calc _ ≤ ∑' prefixResult, Pr{let x ← run}[x = prefixResult] *
            (((chainLength - 1) + (1 + treeHeight) : Nat) : ℝ≥0∞) :=
          tsum_le_tsum fun prefixResult => mul_le_mul' le_rfl
            (expectedSimulatedQueryCount_le_of_isQueryBoundP romImpl _ _ _ _
              (verifyAfterDigestOutcome_selected_bound keyResult hkeygen prefixResult))
      _ = (∑' prefixResult, Pr{let x ← run}[x = prefixResult]) *
            (((chainLength - 1) + (1 + treeHeight) : Nat) : ℝ≥0∞) := ENNReal.tsum_mul_right
      _ ≤ 1 * (((chainLength - 1) + (1 + treeHeight) : Nat) : ℝ≥0∞) :=
          mul_le_mul' (OracleComp.tsum_prEvent_le_one _) le_rfl
      _ = _ := one_mul _
  calc _ ≤ ∑' prefixResult, Pr{let x ← run}[x = prefixResult] *
          ((if PrefixFresh keyResult prefixResult then 1 else 0) +
            selectedContinuationCount keyResult prefixResult / N) :=
        tsum_le_tsum hstep
    _ = Pr{let x ← run}[PrefixFresh keyResult x] +
          (∑' prefixResult, Pr{let x ← run}[x = prefixResult] *
            selectedContinuationCount keyResult prefixResult) / N := by
        rw [OracleComp.prEvent_eq_tsum_ite, div_eq_mul_inv, ← ENNReal.tsum_mul_right, ← tsum_add]
        refine tsum_congr fun prefixResult => ?_
        rw [mul_add, mul_ite, mul_one, mul_zero, div_eq_mul_inv, mul_assoc]
    _ ≤ expectedSimulatedQueryCount romImpl (StructuralQuery keyResult) head keyResult.2 / N +
          (((chainLength - 1) + (1 + treeHeight) : Nat) : ℝ≥0∞) / N :=
        add_le_add hprefixFresh (ENNReal.div_le_div_right hcontinuation _)
    _ ≤ _ := by
        rw [← ENNReal.add_div]
        exact ENNReal.div_le_div_right
          (add_le_add (adversaryThenDigest_structural_le adversary keyResult hkeygen) le_rfl) _

/-- **The selected structural collisions**, key by key. -/
theorem selectedStructural_le (adversary : Adversary) :
    Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[SelectedStructuralCollision x.2.1.1 x.1] ≤
      (∑' keyResult, Pr{let x ← (simulateQ romImpl Concrete.scheme.keygen).run ∅}[x = keyResult] *
        (expectedSimulatedQueryCount romImpl (StructuralQuery keyResult)
            (simulateQ (cappedSourceUnloggedMappedAdversaryImpl keyResult.1.1 keyResult.1.2)
              (adversary.main keyResult.1.1)) keyResult.2 +
          (((chainLength - 1) + (1 + treeHeight) : Nat) : ℝ≥0∞))) /
        ((2 ^ digestBits : Nat) : ℝ≥0∞) := by
  have hprojection : Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[
      SelectedStructuralCollision x.2.1.1 x.1] =
      Pr{let x ← detailedGameWithCache Concrete.scheme adversary}[SelectedStructuralCollision x.2 x.1] := by
    rw [← cappedDetailedGameWithEncodingTrace_cache_projection, prEvent_map]
  rw [hprojection, detailedGameWithCache, detailedGameCore, simulateQ_bind, StateT.run_bind,
    OracleComp.prEvent_bind_eq_tsum, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun keyResult => ?_
  by_cases hkey : keyResult ∈ support ((simulateQ romImpl Concrete.scheme.keygen).run ∅)
  · rw [mul_assoc, ← div_eq_mul_inv]
    exact mul_le_mul' le_rfl (selectedStructural_afterKeygen_le adversary keyResult hkey)
  · rw [(prEvent_eq_zero_of_not_mem_support _) hkey, zero_mul, zero_mul]
    exact zero_le

/-! ## Lane 2 -/

/-- Verification makes one encoding query, after any adversary's phase. -/
theorem expectedVerifyEncodingQueries_le_one (publicKey : PublicKey) (secretKey : SecretKey)
    (run : ProbComp (Forgery × QueryCache HashSpec)) :
    ∑' y, Pr{let x ← run}[x = y] *
        expectedSimulatedQueryCount romImpl
          (CappedEncodingMonitor.IsEncodingHashQuery secretKey.parameter secretKey.root)
          (verifyCont publicKey y.1) y.2 ≤ 1 :=
  calc _ ≤ ∑' y, Pr{let x ← run}[x = y] * ((1 : Nat) : ℝ≥0∞) :=
        tsum_le_tsum fun y => mul_le_mul' le_rfl
          (expectedSimulatedQueryCount_le_of_isQueryBoundP romImpl _ _ _ _
            (verifyCont_encoding_bound _ _ publicKey y.1))
    _ = (∑' y, Pr{let x ← run}[x = y]) * ((1 : Nat) : ℝ≥0∞) := ENNReal.tsum_mul_right
    _ ≤ 1 * ((1 : Nat) : ℝ≥0∞) := mul_le_mul' (OracleComp.tsum_prEvent_le_one _) le_rfl
    _ = 1 := by simp

section Extra

variable {extra : OracleWorld.Domain → Prop} [DecidablePred extra]

/-- One key's cached-selection term, its adversary's moved queries and its `extra` term at weight
`w ≤ 1` cost at most the adversary's own calls and verification's encoding query. -/
theorem ownDigestTerm_add_structural_add_extra_le_succ (q : Nat) (adversary : Adversary)
    (hown : OwnHashBound adversary q) (hextra : OffTweakable extra) (w : ℝ≥0∞) (hw : w ≤ 1)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec) :
    ownDigestTerm adversary keyResult +
        expectedSimulatedQueryCount romImpl (StructuralQuery keyResult)
          (simulateQ (cappedSourceUnloggedMappedAdversaryImpl keyResult.1.1 keyResult.1.2)
            (adversary.main keyResult.1.1)) keyResult.2 +
      w * extraTerm extra adversary keyResult ≤ ((q + 1 : Nat) : ℝ≥0∞) := by
  obtain ⟨⟨publicKey, secretKey⟩, cache0⟩ := keyResult
  set I := Ghost.impl publicKey secretKey
  have hhead := Ghost.expectedSimulatedQueryCount_source_le publicKey secretKey
    (StructuralQuery ((publicKey, secretKey), cache0))
    (fun request cache => sign_structural_zero ((publicKey, secretKey), cache0) request cache)
    (adversary.main publicKey) cache0 [] 0
  have hextraHead := Ghost.expectedSimulatedQueryCount_source_le publicKey secretKey extra
    (fun request cache => sign_extra_zero hextra secretKey request cache)
    (adversary.main publicKey) cache0 [] 0
  have hadv : expectedSimulatedCost I
        (fun input _ => if Ghost.IsAdvEncoding secretKey.parameter secretKey.root input then 1 else 0)
        (adversary.main publicKey) ((cache0, []), 0) +
      expectedSimulatedCost I (fun input _ => if OnWorld (StructuralQuery ((publicKey, secretKey), cache0))
        input then 1 else 0) (adversary.main publicKey) ((cache0, []), 0) +
      w * expectedSimulatedCost I (fun input _ => if OnWorld extra input then 1 else 0)
        (adversary.main publicKey) ((cache0, []), 0) ≤ q := by
    rw [← expectedSimulatedCost_add, ← expectedSimulatedCost_const_mul, ← expectedSimulatedCost_add]
    exact expectedSimulatedCost_le_of_isQueryBoundP I IsAdvHashAction _
      (fun input _ => advEncoding_add_structural_add_extra_le hextra ((publicKey, secretKey), cache0) w hw
        input) _ q _ (hown publicKey)
  have hverify := expectedVerifyEncodingQueries_le_one publicKey secretKey
    ((simulateQ romImpl (simulateQ (cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey)
      (adversary.main publicKey))).run cache0)
  have key : ∀ a b c e x y f : ℝ≥0∞, c ≤ e → x ≤ y → a + e + w * y ≤ f → b ≤ 1 →
      (a + b) + c + w * x ≤ f + 1 := fun a b c e x y f hce hxy h1 h2 =>
    calc (a + b) + c + w * x ≤ (a + b) + e + w * y := by gcongr
      _ = (a + e + w * y) + b := by ring
      _ ≤ f + 1 := add_le_add h1 h2
  unfold ownDigestTerm extraTerm
  refine (key _ _ _ _ _ _ _ hhead hextraHead hadv hverify).trans_eq ?_
  push_cast; rfl

/-- **The selected lane 2 at the adversary's own count, with `extra` at `2^-256` per query.** -/
theorem selectedSecondLane_add_extra_le (q : Nat) (adversary : Adversary)
    (hown : OwnHashBound adversary q) (hq : q < 2 ^ 159) (hextra : OffTweakable extra) :
    Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[SelectedSecondLaneEvent x] +
        (∑' keyResult, Pr{let x ← (simulateQ romImpl Concrete.scheme.keygen).run ∅}[x = keyResult] *
          extraTerm extra adversary keyResult) / ((2 ^ 256 : Nat) : ℝ≥0∞) ≤
      ((q + selectedVerifyHashCalls : Nat) : ℝ≥0∞) / ((2 ^ digestBits : Nat) : ℝ≥0∞) := by
  set keyRun := (simulateQ romImpl Concrete.scheme.keygen).run ∅
  set w : ℝ≥0∞ := ((2 ^ 96 : Nat) : ℝ≥0∞)⁻¹
  set rest : ℝ≥0∞ := (((chainLength - 1) + (1 + treeHeight) : Nat) : ℝ≥0∞)
  have hw : w ≤ 1 := ENNReal.inv_le_one.2 (by exact_mod_cast Nat.one_le_two_pow)
  have hextraScale : (∑' keyResult, Pr{let x ← keyRun}[x = keyResult] *
        extraTerm extra adversary keyResult) / ((2 ^ 256 : Nat) : ℝ≥0∞) =
      (∑' keyResult, Pr{let x ← keyRun}[x = keyResult] *
        (w * extraTerm extra adversary keyResult)) / ((2 ^ digestBits : Nat) : ℝ≥0∞) := by
    simp only [mul_left_comm _ w, ENNReal.tsum_mul_left, div_eq_mul_inv, w]
    rw [mul_comm _ (∑' _, _), mul_assoc, ← ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp)),
      ← Nat.cast_mul, show digestBits = 160 from rfl]
    norm_num
  have hcount : ((q + 1 : Nat) : ℝ≥0∞) + rest = ((q + selectedVerifyHashCalls : Nat) : ℝ≥0∞) := by
    rw [← Nat.cast_add, selectedVerifyHashCalls]
    congr 1
  unfold SelectedSecondLaneEvent
  calc
    _ ≤ Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[WinningCachedSelectionOccurs x] +
        Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[
          SelectedStructuralCollision x.2.1.1 x.1] +
        (∑' keyResult, Pr{let x ← keyRun}[x = keyResult] *
          extraTerm extra adversary keyResult) / ((2 ^ 256 : Nat) : ℝ≥0∞) :=
      add_le_add (prEvent_or_le _ _ _) le_rfl
    _ ≤ (∑' keyResult, Pr{let x ← keyRun}[x = keyResult] *
          ownDigestTerm adversary keyResult) / ((2 ^ digestBits : Nat) : ℝ≥0∞) +
        (∑' keyResult, Pr{let x ← keyRun}[x = keyResult] *
          (expectedSimulatedQueryCount romImpl (StructuralQuery keyResult)
            (simulateQ (cappedSourceUnloggedMappedAdversaryImpl keyResult.1.1 keyResult.1.2)
              (adversary.main keyResult.1.1)) keyResult.2 + rest)) /
          ((2 ^ digestBits : Nat) : ℝ≥0∞) +
        (∑' keyResult, Pr{let x ← keyRun}[x = keyResult] *
          (w * extraTerm extra adversary keyResult)) / ((2 ^ digestBits : Nat) : ℝ≥0∞) := by
      rw [hextraScale]
      exact add_le_add (add_le_add (capped_cachedSelection_le q adversary hown hq)
        (selectedStructural_le adversary)) le_rfl
    _ = (∑' keyResult, Pr{let x ← keyRun}[x = keyResult] *
          ((ownDigestTerm adversary keyResult + expectedSimulatedQueryCount romImpl
            (StructuralQuery keyResult) (simulateQ (cappedSourceUnloggedMappedAdversaryImpl
              keyResult.1.1 keyResult.1.2) (adversary.main keyResult.1.1)) keyResult.2 +
            w * extraTerm extra adversary keyResult) + rest)) /
          ((2 ^ digestBits : Nat) : ℝ≥0∞) := by
      rw [← ENNReal.add_div, ← ENNReal.add_div, ← tsum_add, ← tsum_add]
      congr 1
      refine tsum_congr fun keyResult => ?_
      ring
    _ ≤ ((q + selectedVerifyHashCalls : Nat) : ℝ≥0∞) / ((2 ^ digestBits : Nat) : ℝ≥0∞) := by
      gcongr
      calc _ ≤ ∑' keyResult, Pr{let x ← keyRun}[x = keyResult] *
              ((q + selectedVerifyHashCalls : Nat) : ℝ≥0∞) :=
            tsum_le_tsum fun keyResult => mul_le_mul' le_rfl (hcount ▸ add_le_add
              (ownDigestTerm_add_structural_add_extra_le_succ q adversary hown hextra w hw keyResult) le_rfl)
        _ = (∑' keyResult, Pr{let x ← keyRun}[x = keyResult]) *
              ((q + selectedVerifyHashCalls : Nat) : ℝ≥0∞) := ENNReal.tsum_mul_right
        _ ≤ 1 * ((q + selectedVerifyHashCalls : Nat) : ℝ≥0∞) :=
            mul_le_mul' (OracleComp.tsum_prEvent_le_one _) le_rfl
        _ = _ := one_mul _

end Extra

end leanXMSS.Security.Selected
end

end
