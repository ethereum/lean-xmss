module

public import Proof.SecondLane.CachedSelection

section

@[expose] public section

/-!
# Lane 2 at the adversary's own count

The cached-selection term counts the adversary's own encoding queries and the verification's
(`capped_cachedSelection_le`), and the structural term the adversary's own moved queries
(`StructuralQuery`): the signer's queries are encoding queries, never moved
(`sign_structural_zero`). The adversary's two kinds are disjoint (`advEncoding_add_structural_le`),
so one own hash call pays for at most one of them, also with a third kind of the adversary's queries
added, off the tweakable inputs (the seed guesses), weighted `2^-96`
(`advEncoding_add_structural_add_extra_le`). `Proof/Selected/SecondLane.lean` assembles lane 2.
The potential argument needs only the adversary's own count below `2^159`: the ghost count of its
queries never passes it.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security

section Expected

variable {ι σ : Type} {spec : OracleSpec ι} (implementation : QueryImpl spec (StateT σ ProbComp))

/-- A static bound on the queries a cost charges bounds its expectation. -/
theorem expectedSimulatedCost_le_of_isQueryBoundP {α : Type} (p : ι → Prop) [DecidablePred p]
    (cost : spec.Domain → σ → ℝ≥0∞) (hcost : ∀ t s, cost t s ≤ if p t then 1 else 0)
    (computation : OracleComp spec α) :
    ∀ (n : ℕ) (s : σ), IsQueryBoundP computation p n →
      expectedSimulatedCost implementation cost computation s ≤ n := by
  induction computation using OracleComp.inductionOn with
  | pure value => intros; simp
  | query_bind t next ih =>
      intro n s hbound
      rw [isQueryBoundP_query_bind_iff] at hbound
      rw [expectedSimulatedCost_query_bind]
      have hsum : ∑' r, Pr{let x ← (implementation t).run s}[x = r] *
          expectedSimulatedCost implementation cost (next r.1) r.2 ≤
          ((if p t then n - 1 else n : ℕ) : ℝ≥0∞) := by
        calc _ ≤ ∑' r, Pr{let x ← (implementation t).run s}[x = r] *
              ((if p t then n - 1 else n : ℕ) : ℝ≥0∞) :=
              tsum_le_tsum fun r => mul_le_mul' le_rfl (ih r.1 _ r.2 (hbound.2 r.1))
          _ = (∑' r, Pr{let x ← (implementation t).run s}[x = r]) *
              ((if p t then n - 1 else n : ℕ) : ℝ≥0∞) := ENNReal.tsum_mul_right
          _ ≤ 1 * ((if p t then n - 1 else n : ℕ) : ℝ≥0∞) :=
              mul_le_mul' (OracleComp.tsum_prEvent_le_one _) le_rfl
          _ = _ := one_mul _
      refine (add_le_add (hcost t s) hsum).trans ?_
      by_cases hp : p t
      · have hn := hbound.1.resolve_left (not_not.2 hp)
        rw [ite_eq_left hp, ite_eq_left hp]
        exact_mod_cast (show 1 + (n - 1) ≤ n by omega)
      · rw [ite_eq_right hp, ite_eq_right hp, zero_add]

end Expected

/-! ## The signer's queries are encoding queries -/

theorem isQueryBoundP_liftM_probComp_zero {α : Type} (computation : ProbComp α)
    (p : OracleWorld.Domain → Prop) [DecidablePred p] (hunif : ∀ n, ¬p (.inl n)) :
    IsQueryBoundP (liftM computation : OracleComp OracleWorld α) p 0 := by
  have hall : IsQueryBoundP computation (fun _ => False) 0 :=
    (isQueryBoundP_congr_pred (fun _ => by simp)).mp ((isQueryBoundP_zero_iff computation (fun _ => True)).2
      (allQueriesSatisfy_of_forall (fun _ => trivial) _))
  exact IsQueryBoundP.liftComp_subSpec (q := p) (fun t => iff_of_false not_false (hunif t)) hall

theorem precomputedSignAttempt_zero (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (randomness : Randomness) (p : OracleWorld.Domain → Prop) [DecidablePred p]
    (henc : ∀ payload, ¬p (.inr (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root leafIndex payload))) :
    IsQueryBoundP (liftM (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
      OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld _) p 0 := by
  have hhash : IsQueryBoundP (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
      OracleComp HashSpec (Option Signature)) (fun x => p (.inr x)) 0 := by
    unfold Concrete.precomputedSignAttempt Concrete.encodingHash Concrete.oracleHash
    rw [HasQuery.instOfMonadLift_query, bind_assoc, isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (henc (message, randomness)), fun u => ?_⟩
    simp only [pure_bind]
    split <;> exact isQueryBoundP_pure _ _ _
  exact IsQueryBoundP.liftComp_subSpec (q := p) (fun _ => Iff.rfl) hhash

theorem precomputedSignBoundedAttempts_zero (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (base : Randomness) (p : OracleWorld.Domain → Prop) [DecidablePred p]
    (henc : ∀ payload, ¬p (.inr (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root leafIndex payload))) :
    ∀ attempts trial, IsQueryBoundP (Concrete.precomputedSignBoundedAttempts secretKey leafIndex message
      base attempts trial) p 0
  | 0, _ => isQueryBoundP_pure _ _ _
  | attempts + 1, trial => by
      rw [Concrete.precomputedSignBoundedAttempts]
      refine isQueryBoundP_bind_zero _ _ (precomputedSignAttempt_zero _ _ _ _ p henc) fun result => ?_
      split
      · exact isQueryBoundP_pure _ _ _
      · exact precomputedSignBoundedAttempts_zero secretKey leafIndex message base p henc attempts (trial + 1)

/-- The model signer makes no query outside its leaf index's encoding inputs. -/
theorem precomputedCappedSign_zero (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message)
    (p : OracleWorld.Domain → Prop) [DecidablePred p] (hunif : ∀ n, ¬p (.inl n))
    (henc : ∀ payload, ¬p (.inr (Concrete.CacheView.encodingInput secretKey.parameter secretKey.root leafIndex payload))) :
    IsQueryBoundP (Concrete.precomputedCappedSign secretKey leafIndex message) p 0 := by
  rw [Concrete.precomputedCappedSign]
  exact isQueryBoundP_bind_zero _ _ (isQueryBoundP_liftM_probComp_zero _ p hunif) fun base =>
    precomputedSignBoundedAttempts_zero _ _ _ _ p henc _ _

/-! ## The source game's queries through the adversary's -/

namespace Ghost

variable (publicKey : PublicKey) (secretKey : SecretKey)

/-- **The source game's `P`-queries are the adversary's**, when the signer makes none. -/
theorem expectedSimulatedQueryCount_source_le (P : OracleWorld.Domain → Prop) [DecidablePred P]
    (hsign : ∀ (request : SignRequest) cache,
      expectedSimulatedQueryCount romImpl P (Concrete.scheme.sign secretKey request.leafIndex request.message)
        cache = 0)
    {α : Type} (computation : OracleComp (OracleWorld + SigningSpec) α) :
    ∀ (cache : QueryCache HashSpec) (trace : SigningCacheTrace) (k : ℕ),
      expectedSimulatedQueryCount romImpl P
          (simulateQ (cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey) computation) cache ≤
        expectedSimulatedCost (impl publicKey secretKey) (fun input _ => if OnWorld P input then 1 else 0)
          computation ((cache, trace), k) := by
  induction computation using OracleComp.inductionOn with
  | pure value => intros; simp
  | query_bind input next ih =>
      intro cache trace k
      rw [expectedSimulatedCost_query_bind, simulateQ_source_query_bind, expectedSimulatedQueryCount_bind_tsum,
        impl_run, OracleComp.tsum_prEvent_map_mul]
      refine add_le_add ?_ (tsum_le_tsum fun r => mul_le_mul_right (ih _ _ _ _) _)
      cases input with
      | inl world =>
          rw [source_world, expectedSimulatedQueryCount_query]
          exact le_of_eq rfl
      | inr request =>
          rw [source_sign, hsign]
          exact zero_le

theorem isAdvHash_iff (input : (OracleWorld + SigningSpec).Domain) : IsAdvHash input ↔ IsAdvHashAction input := by
  rcases input with (_ | _) | _ <;> simp [IsAdvHash, IsAdvHashAction]

/-- **The ghost count stays within the adversary's own budget.** -/
theorem expectedSimulatedCost_overBudget (Q : ℕ) {α : Type}
    (computation : OracleComp (OracleWorld + SigningSpec) α) :
    ∀ (cache : QueryCache HashSpec) (trace : SigningCacheTrace) (k n : ℕ),
      IsQueryBoundP computation IsAdvHashAction n → k + n ≤ Q →
      expectedSimulatedCost (impl publicKey secretKey) (overBudget Q) computation ((cache, trace), k) = 0 := by
  induction computation using OracleComp.inductionOn with
  | pure value => intros; simp
  | query_bind input next ih =>
      intro cache trace k n hbound hk
      rw [isQueryBoundP_query_bind_iff] at hbound
      rw [expectedSimulatedCost_query_bind]
      have hcost : overBudget Q input ((cache, trace), k) = 0 := by
        unfold overBudget
        rw [ite_eq_right]
        rintro ⟨hadv, hQ⟩
        have := hbound.1.resolve_left (not_not.2 ((isAdvHash_iff input).1 hadv))
        simp only at hQ
        omega
      rw [hcost, zero_add]
      refine tsum_eq_zero_iff.2 fun r => ?_
      by_cases hr : r ∈ support ((impl publicKey secretKey input).run ((cache, trace), k))
      · cases input with
        | inl world =>
            obtain ⟨r0, _, rfl⟩ := mem_support_world publicKey secretKey hr
            rw [ih r0.1 r0.2 trace _ _ (hbound.2 r0.1), mul_zero]
            by_cases hadv : IsAdvHashAction (.inl world : (OracleWorld + SigningSpec).Domain)
            · have h1 := hbound.1.resolve_left (not_not.2 hadv)
              have htick : tick (.inl world) k = k + 1 := by
                rw [tick, ite_eq_left ((isAdvHash_iff _).2 hadv)]
              rw [htick, ite_eq_left hadv]
              omega
            · have htick : tick (.inl world) k = k := by
                rw [tick, ite_eq_right (fun h => hadv ((isAdvHash_iff _).1 h))]
              rw [htick, ite_eq_right hadv]
              exact hk
        | inr request =>
            obtain ⟨r0, _, rfl⟩ := mem_support_sign publicKey secretKey hr
            have hadv : ¬IsAdvHashAction (.inr request : (OracleWorld + SigningSpec).Domain) := by
              simp [IsAdvHashAction]
            rw [ih r0.1 r0.2 _ k n (by simpa only [ite_eq_right hadv] using hbound.2 r0.1) hk, mul_zero]
      · rw [(prEvent_eq_zero_of_not_mem_support _) hr, zero_mul]

end Ghost

/-! ## Lane 2 -/

/-- One key's cached-selection term: the adversary's own encoding queries and the verification's. -/
noncomputable def ownDigestTerm (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec) : ℝ≥0∞ :=
  expectedSimulatedCost (Ghost.impl keyResult.1.1 keyResult.1.2)
      (fun input _ => if Ghost.IsAdvEncoding keyResult.1.2.parameter keyResult.1.2.root input then 1 else 0)
      (adversary.main keyResult.1.1) ((keyResult.2, []), 0) +
    ∑' y, Pr{let x ← ((simulateQ romImpl (simulateQ (cappedSourceUnloggedMappedAdversaryImpl keyResult.1.1
      keyResult.1.2) (adversary.main keyResult.1.1))).run keyResult.2)}[x = y] *
      expectedSimulatedQueryCount romImpl (CappedEncodingMonitor.IsEncodingHashQuery keyResult.1.2.parameter keyResult.1.2.root)
        (verifyCont keyResult.1.1 y.1) y.2

open Ghost in
/-- Lane 2's digest term, key by key. -/
theorem capped_cachedSelection_le (q : Nat) (adversary : Adversary)
    (hown : OwnHashBound adversary q) (hq : q < 2 ^ 159) :
    Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[WinningCachedSelectionOccurs x] ≤
      (∑' keyResult, Pr{let x ← (simulateQ romImpl Concrete.scheme.keygen).run ∅}[x = keyResult] *
        ownDigestTerm adversary keyResult) / ((2 ^ digestBits : Nat) : ENNReal) := by
  have hproj : Pr{let x ← cappedDetailedGameWithEncodingTrace adversary}[WinningCachedSelectionOccurs x] =
      Pr{let x ← cappedDetailedGameWithSigningTrace adversary}[WinningOutcomeBadEventOccurs x.2.1 x.1 .encoding ∧
            ∃ entry ∈ x.2.2, entry.CachedSelectionCollision x.1.secretKey x.2.1] := by
    rw [← cappedDetailedGameWithEncodingTrace_projection, prEvent_map]
    rfl
  rw [hproj, cappedDetailedGameWithSigningTrace, OracleComp.prEvent_bind_eq_tsum, div_eq_mul_inv,
    ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun keyResult => ?_
  by_cases hkey : keyResult ∈ support ((simulateQ romImpl Concrete.scheme.keygen).run ∅)
  · rw [mul_assoc]
    refine mul_le_mul' le_rfl ?_
    obtain ⟨⟨publicKey, secretKey⟩, cache0⟩ := keyResult
    have hc0 : ∀ e y, cache0 (Partner.input secretKey.parameter secretKey.root e y) = none := fun e y =>
      Concrete.precomputedKeygen_cache_none_encodingInput _ (by simpa [Concrete.scheme] using hkey) _ _ e y
    have hcore := Ghost.collision_le_core publicKey secretKey hc0 _ hq (adversary.main publicKey)
      (verifyCont publicKey)
      (Ghost.expectedSimulatedCost_overBudget publicKey secretKey q _ cache0 [] 0 q (hown publicKey)
        (by omega))
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl Ghost.N_ne_zero) (Or.inl Ghost.N_ne_top)]
    rw [mul_assoc, ENNReal.mul_le_mul_iff_right Ghost.N_ne_zero Ghost.N_ne_top] at hcore
    refine le_trans ?_ hcore
    rw [mul_comm]
    refine mul_le_mul' le_rfl ?_
    rw [cappedDetailedGameAfterKeygenWithSigningTrace_eq_map, prEvent_map]
    refine prEvent_mono_of_support _ _ _ fun y hy hev => ?_
    refine cachedSelection_event_le adversary publicKey secretKey cache0 _ ?_ hev
    rw [cappedDetailedGameAfterKeygenWithSigningTrace_eq_map, support_map]
    exact ⟨y, hy, rfl⟩
  · rw [(prEvent_eq_zero_of_not_mem_support _) hkey, zero_mul]
    exact zero_le

/-- The structural predicate of a key. -/
abbrev StructuralQuery (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec) :
    OracleWorld.Domain → Prop :=
  Rom.IsRelevantHashQuery fun input => keygenStructuralTargetInput keyResult.1.2 keyResult.2 input ≠ input

theorem sign_structural_zero (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (request : SignRequest) (cache : QueryCache HashSpec) :
    expectedSimulatedQueryCount romImpl (StructuralQuery keyResult)
      (Concrete.scheme.sign keyResult.1.2 request.leafIndex request.message) cache = 0 := by
  refine le_antisymm ?_ zero_le
  have h := expectedSimulatedQueryCount_le_of_isQueryBoundP romImpl (StructuralQuery keyResult)
    (Concrete.scheme.sign keyResult.1.2 request.leafIndex request.message) cache 0
    (precomputedCappedSign_zero keyResult.1.2 request.leafIndex request.message _ (fun _ => id)
      fun payload h => h (keygenStructuralTargetInput_encodingInput _ _ _ payload))
  simpa using h

theorem advEncoding_add_structural_le (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (input : (OracleWorld + SigningSpec).Domain) :
    ((if Ghost.IsAdvEncoding keyResult.1.2.parameter keyResult.1.2.root input then 1 else 0) +
      (if OnWorld (StructuralQuery keyResult) input then 1 else 0) : ℝ≥0∞) ≤
      if IsAdvHashAction input then 1 else 0 := by
  rcases input with (n | x) | request
  · rw [ite_eq_right (show ¬Ghost.IsAdvEncoding _ _ (.inl (.inl n)) from id),
      ite_eq_right (show ¬OnWorld (StructuralQuery keyResult) (.inl (.inl n)) from id), zero_add]
    exact zero_le
  · rw [ite_eq_left (show IsAdvHashAction (.inl (.inr x) : (OracleWorld + SigningSpec).Domain) from rfl)]
    have hdisj := encodingHashQuery_structuralQuery_disjoint keyResult.1.2 keyResult.2 (.inr x)
    by_cases henc : Ghost.IsAdvEncoding keyResult.1.2.parameter keyResult.1.2.root (.inl (.inr x))
    · have hstr : ¬OnWorld (StructuralQuery keyResult) (.inl (.inr x) : (OracleWorld + SigningSpec).Domain) :=
        fun h => hdisj ⟨henc, h⟩
      rw [ite_eq_left henc, ite_eq_right hstr, add_zero]
    · rw [ite_eq_right henc, zero_add]
      split <;> simp
  · rw [ite_eq_right (show ¬Ghost.IsAdvEncoding _ _ (.inr request) from id),
      ite_eq_right (show ¬OnWorld (StructuralQuery keyResult) (.inr request) from id), zero_add]
    exact zero_le

/-! ## A third kind of the adversary's queries

Lane 2 charges the adversary's encoding and moved queries at `2^-160` each. Another kind of its own
queries, `extra`, disjoint from the encoding inputs and from the model's tweakable inputs with an
honest payload's length, costs `2^-256` each on top (`Selected.selectedSecondLane_add_extra_le`): one
own call pays for at most one of the three (`advEncoding_add_structural_add_extra_le`). -/

section Extra

variable (extra : OracleWorld.Domain → Prop) [DecidablePred extra]

/-- The lengths of the model's honest payloads: a chain value, a node's two children, a leaf's `80`
chain ends. -/
def HonestPayloadLength (length : ℕ) : Prop := length = 20 ∨ length = 40 ∨ length = 1600

/-- No `extra` query is a uniform sample, an encoding input, or an input of the model's tweakable
hash with an honest payload's length. -/
structure OffTweakable : Prop where
  unif : ∀ n, ¬extra (.inl n)
  tweakable : ∀ parameter domain payload, HonestPayloadLength payload.length →
    ¬extra (.inr (tweakableHashInput parameter domain payload))
  encoding : ∀ parameter root leafIndex message randomness,
    ¬extra (.inr (Concrete.encodingHashInput parameter root leafIndex message randomness))

/-- One key's `extra` term: the adversary's expected `extra` queries after key generation. -/
noncomputable def extraTerm (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec) : ℝ≥0∞ :=
  expectedSimulatedQueryCount romImpl extra
    (simulateQ (cappedSourceUnloggedMappedAdversaryImpl keyResult.1.1 keyResult.1.2)
      (adversary.main keyResult.1.1)) keyResult.2

variable {extra}

theorem keygenStructuralTargetInput_eq_self (secretKey : SecretKey) (cache : QueryCache HashSpec)
    {input : HashInput} (hinput : ∀ parameter domain payload, HonestPayloadLength payload.length →
      input ≠ tweakableHashInput parameter domain payload) :
    keygenStructuralTargetInput secretKey cache input = input := by
  have hchain : keygenChainTargetInput secretKey cache input = input := by
    unfold keygenChainTargetInput
    split
    · rename_i h
      obtain ⟨_, _, h⟩ := h
      exact absurd h (hinput _ _ _ (Or.inl (by simp)))
    · rfl
  have hleaf : CappedLeaf.keygenLeafTargetInput secretKey cache input = input := by
    unfold CappedLeaf.keygenLeafTargetInput
    split
    · rename_i h
      obtain ⟨_, _, h⟩ := h
      exact absurd h (hinput _ _ _ (Or.inr (Or.inr (by simp))))
    · rfl
  have hmerkle : CappedMerkle.keygenMerkleTargetInput secretKey cache input = input := by
    unfold CappedMerkle.keygenMerkleTargetInput
    split
    · rename_i h
      obtain ⟨_, _, _, h⟩ := h
      exact absurd h (hinput _ _ _ (Or.inr (Or.inl (by simp))))
    · rfl
  rw [keygenStructuralTargetInput, hchain, hleaf, hmerkle]

theorem advEncoding_add_structural_add_extra_le (hextra : OffTweakable extra)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec) (w : ℝ≥0∞) (hw : w ≤ 1)
    (input : (OracleWorld + SigningSpec).Domain) :
    ((if Ghost.IsAdvEncoding keyResult.1.2.parameter keyResult.1.2.root input then 1 else 0) +
      (if OnWorld (StructuralQuery keyResult) input then 1 else 0) +
        w * (if OnWorld extra input then 1 else 0) : ℝ≥0∞) ≤
      if IsAdvHashAction input then 1 else 0 := by
  rcases input with (n | x) | request
  · rw [ite_eq_right (show ¬OnWorld extra (.inl (.inl n)) from hextra.unif n), mul_zero, add_zero]
    exact advEncoding_add_structural_le keyResult _
  · by_cases hx : extra (.inr x)
    · have hnot : ∀ parameter domain payload, HonestPayloadLength payload.length →
          x ≠ tweakableHashInput parameter domain payload :=
        fun parameter domain payload hlength h => hextra.tweakable parameter domain payload hlength
          (h ▸ hx)
      have henc : ¬Ghost.IsAdvEncoding keyResult.1.2.parameter keyResult.1.2.root (.inl (.inr x)) := by
        change ¬(encodingInputLeafIndex? keyResult.1.2.parameter keyResult.1.2.root x).isSome
        unfold encodingInputLeafIndex?
        split
        · rename_i h
          obtain ⟨leafIndex, payload, h⟩ := h
          exact absurd (h ▸ hx) (hextra.encoding _ _ _ _ _)
        · simp
      have hstr : ¬OnWorld (StructuralQuery keyResult) (.inl (.inr x) : (OracleWorld + SigningSpec).Domain) :=
        fun h => h (keygenStructuralTargetInput_eq_self _ _ hnot)
      rw [ite_eq_right henc, ite_eq_right hstr, ite_eq_left (show OnWorld extra (.inl (.inr x)) from hx),
        ite_eq_left (show IsAdvHashAction (.inl (.inr x) : (OracleWorld + SigningSpec).Domain) from rfl),
        zero_add, zero_add, mul_one]
      exact hw
    · rw [ite_eq_right (show ¬OnWorld extra (.inl (.inr x)) from hx), mul_zero, add_zero]
      exact advEncoding_add_structural_le keyResult _
  · rw [ite_eq_right (show ¬OnWorld extra (.inr request) from id), mul_zero, add_zero]
    exact advEncoding_add_structural_le keyResult _

theorem sign_extra_zero (hextra : OffTweakable extra) (secretKey : SecretKey) (request : SignRequest)
    (cache : QueryCache HashSpec) :
    expectedSimulatedQueryCount romImpl extra
      (Concrete.scheme.sign secretKey request.leafIndex request.message) cache = 0 := by
  refine le_antisymm ?_ zero_le
  simpa using expectedSimulatedQueryCount_le_of_isQueryBoundP romImpl extra
    (Concrete.scheme.sign secretKey request.leafIndex request.message) cache 0
    (precomputedCappedSign_zero secretKey request.leafIndex request.message _ hextra.unif
      fun _ => hextra.encoding _ _ _ _ _)

end Extra

end leanXMSS.Security
end

end
