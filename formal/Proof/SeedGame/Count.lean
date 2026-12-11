module

public import Proof.SeedGame.Shape
public import Proof.Own.SecondLane

section

@[expose] public section

/-!
# The clean game's seed-shaped queries in the model

The adversary's seed-shaped queries keep their expected number from the clean game to the model's
game: neither signer nor the verification makes one, and the adversary's own count passes through
memoization (`evalDist_runSigning_memoize`) and through the table of randomizer bases
(`evalDist_tableRequests`), each an equality of distributions of the adversary's run with its count
(`counted`). So the clean game's expected seed-shaped queries are at most the model adversary's,
key by key, and the verification's at most `verifyHashCalls` (`cleanSeedQueries_le`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security.Bridge

open Seeded DeterministicSigning QueryCounting

set_option backward.isDefEq.respectTransparency false

/-! ## Counting through the signer, memoization and fresh requests -/

/-- A signer with no counted query: the count of a run is its adversary's. -/
theorem counted_runWorldSigning (P : OracleWorld.Domain → Prop) [DecidablePred P]
    (sign : SignRequest → OracleComp OracleWorld (Option Signature))
    (hsign : ∀ request, IsQueryBoundP (sign request) P 0) {α : Type}
    (computation : OracleComp (OracleWorld + SigningSpec) α) :
    counted P (runWorldSigning sign computation) =
      runWorldSigning sign (counted (OnWorld P) computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp [runWorldSigning, counted_pure]
  | query_bind input next ih =>
      cases input with
      | inl world =>
          simp only [runWorldSigning, counted_query_bind, simulateQ_bind, simulateQ_spec_query,
            simulateQ_pure] at ih ⊢
          change (liftM (OracleWorld.query world) >>= fun a => _) = (liftM (OracleWorld.query world) >>= _)
          refine bind_congr fun answer => ?_
          rw [← ih answer]
          rfl
      | inr request =>
          simp only [runWorldSigning, counted_query_bind, simulateQ_bind, simulateQ_spec_query,
            simulateQ_pure] at ih ⊢
          have hreq : (QueryImpl.ofLift OracleWorld (OracleComp OracleWorld) + sign) (Sum.inr request) =
              sign request := rfl
          rw [hreq, counted_bind, counted_of_isQueryBoundP_zero P _ (hsign request), bind_map_left]
          refine bind_congr fun answer => ?_
          rw [← ih answer]
          simp [OnWorld]

/-- Counting the world queries commutes with memoizing the requests. -/
theorem memoize_counted (P : OracleWorld.Domain → Prop) [DecidablePred P] {α : Type}
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (cache : QueryCache SigningSpec) :
    memoize (counted (OnWorld P) computation) cache = counted (OnWorld P) (memoize computation cache) := by
  induction computation using OracleComp.inductionOn generalizing cache with
  | pure value => rfl
  | query_bind input next ih =>
      cases input with
      | inl world =>
          rw [counted_query_bind, memoize_base, memoize_base, counted_query_bind]
          refine bind_congr fun answer => ?_
          simp only [bind_pure_comp]
          rw [memoize_map, ih]
      | inr request =>
          rw [counted_query_bind]
          simp only [bind_pure_comp]
          rw [memoize_request, memoize_request]
          cases h : cache request with
          | some answer =>
              simp only
              rw [memoize_map, ih]
              simp [OnWorld]
          | none =>
              simp only
              rw [counted_query_bind]
              refine bind_congr fun answer => ?_
              rw [memoize_map, ih]
              simp [OnWorld]

theorem _root_.DeterministicSigning.FreshRequests.counted (P : (OracleWorld + SigningSpec).Domain → Prop) [DecidablePred P]
    {α : Type} {used : Set SignRequest} {computation : OracleComp (OracleWorld + SigningSpec) α}
    (h : FreshRequests used computation) : FreshRequests used (counted P computation) := by
  induction h with
  | pure value => exact .pure _
  | base input next _ ih =>
      rw [counted_query_bind]
      exact .base input _ fun answer => (ih answer).bind _ fun _ _ => .pure _
  | request input hnew next _ ih =>
      rw [counted_query_bind]
      exact .request input hnew _ fun answer => (ih answer).bind _ fun _ _ => .pure _

/-- A run's expected counted queries, as the expectation of the adversary's count. -/
theorem expectedSimulatedQueryCount_runWorldSigning (P : OracleWorld.Domain → Prop) [DecidablePred P]
    (sign : SignRequest → OracleComp OracleWorld (Option Signature))
    (hsign : ∀ request, IsQueryBoundP (sign request) P 0) {α : Type}
    (computation : OracleComp (OracleWorld + SigningSpec) α) (cache : QueryCache HashSpec) :
    expectedSimulatedQueryCount romImpl P (runWorldSigning sign computation) cache =
      ∑' r, Pr{let x ← (simulateQ romImpl (runWorldSigning sign
        (counted (OnWorld P) computation))).run' cache}[x = r] * (r.2 : ℝ≥0∞) := by
  rw [expectedSimulatedQueryCount_eq_counted, counted_runWorldSigning P sign hsign, StateT.run'_eq,
    OracleComp.tsum_prEvent_map_mul]

theorem tsum_mul_eq_of_evalDistEq {β : Type} {mx my : ProbComp β} (h : mx =ᵈ my) (f : β → ℝ≥0∞) :
    ∑' r, Pr{let x ← mx}[x = r] * f r = ∑' r, Pr{let x ← my}[x = r] * f r :=
  tsum_congr fun r => by rw [h.prEvent_eq (· = r)]

/-! ## No signer and no verification makes a seed-shaped query -/

theorem tableSign_zero_of_not_encoding (Q : HashInput → Prop) [DecidablePred Q]
    (hQ : ∀ P root e m rnd, ¬Q (Concrete.encodingHashInput P root e m rnd))
    (randomizers : RandomizerOutputs) (secretKey : SecretKey) (request : SignRequest) :
    IsQueryBoundP (liftM (tableSign randomizers secretKey request.leafIndex request.message :
      OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld _) (hashBad Q) 0 := by
  have hattempt : ∀ (e : LeafIndex) (m : Message) (r0 : Randomness),
      IsQueryBoundP (Concrete.precomputedSignAttempt secretKey e m r0 :
        OracleComp HashSpec (Option Signature)) (fun x => hashBad Q (.inr x)) 0 := by
    intro e m r0
    unfold Concrete.precomputedSignAttempt Concrete.encodingHash Concrete.oracleHash
    rw [HasQuery.instOfMonadLift_query, bind_assoc, isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (hQ _ _ _ _ _), fun _ => ?_⟩
    simp only [pure_bind]
    split <;> exact isQueryBoundP_pure _ _ _
  have hfrom : ∀ (base : Randomness) (e : LeafIndex) (m : Message) (attempts trial : ℕ),
      IsQueryBoundP (tableSignFrom base secretKey e m attempts trial :
        OracleComp HashSpec (Option Signature)) (fun x => hashBad Q (.inr x)) 0 := by
    intro base e m attempts
    induction attempts with
    | zero => intro _; exact isQueryBoundP_pure _ _ _
    | succ a ih =>
        intro trial
        rw [tableSignFrom]
        refine isQueryBoundP_bind_zero _ _ (hattempt _ _ _) fun res => ?_
        split
        · exact isQueryBoundP_pure _ _ _
        · exact ih (trial + 1)
  exact IsQueryBoundP.liftComp_subSpec (q := hashBad Q) (fun _ => Iff.rfl)
    (hfrom _ _ _ _ _)

theorem modelSign_zero_of_not_encoding (Q : HashInput → Prop) [DecidablePred Q]
    (hQ : ∀ P root e m rnd, ¬Q (Concrete.encodingHashInput P root e m rnd))
    (secretKey : SecretKey) (request : SignRequest) :
    IsQueryBoundP (Concrete.scheme.sign secretKey request.leafIndex request.message) (hashBad Q) 0 :=
  precomputedCappedSign_zero secretKey _ _ _ (fun _ => id) fun _ => hQ _ _ _ _ _

theorem tableSign_seed_zero (randomizers : RandomizerOutputs) (secretKey : SecretKey)
    (request : SignRequest) :
    IsQueryBoundP (liftM (tableSign randomizers secretKey request.leafIndex request.message :
      OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld _) (hashBad SeedShape) 0 :=
  tableSign_zero_of_not_encoding SeedShape not_seedShape_encodingHashInput randomizers secretKey request

theorem modelSign_seed_zero (secretKey : SecretKey) (request : SignRequest) :
    IsQueryBoundP (Concrete.scheme.sign secretKey request.leafIndex request.message)
      (hashBad SeedShape) 0 :=
  modelSign_zero_of_not_encoding SeedShape not_seedShape_encodingHashInput secretKey request

theorem finishGame_seed_le (publicKey : PublicKey) (result : Forgery × QueryLog SigningSpec) :
    IsQueryBoundP (finishGame publicKey result) (hashBad SeedShape) verifyHashCalls := by
  unfold finishGame
  rw [show verifyHashCalls = verifyHashCalls + 0 from rfl]
  refine isQueryBoundP_bind (IsQueryBoundP.of_imp (fun t ht => ?_)
    (isQueryBoundP_liftM_of_total _ _ (total_verify _ _ _ _))) fun _ _ => isQueryBoundP_pure _ _ _
  rcases t with _ | _
  · exact absurd ht id
  · exact rfl

/-! ## From the clean game to the model -/

/-- The model adversary's expected seed-shaped queries after key generation, the model's signer
answering. -/
noncomputable def modelSeedQueries (adversary : Adversary)
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec) : ℝ≥0∞ :=
  expectedSimulatedQueryCount romImpl (hashBad SeedShape)
    (runWorldSigning (fun request => Concrete.scheme.sign keyResult.1.2 request.leafIndex request.message)
      (adversary.main keyResult.1.1)) keyResult.2

/-- The table game's expected seed-shaped queries are the adversary's and the verification's. -/
theorem gameRest_seed_le (randomizers : RandomizerOutputs) (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : SecretKey) (cache : QueryCache HashSpec) :
    expectedSimulatedQueryCount romImpl (hashBad SeedShape)
        (gameRest (tableScheme randomizers) adversary publicKey secretKey) cache ≤
      expectedSimulatedQueryCount romImpl (hashBad SeedShape)
        (runSigning (fun (request : SignRequest) => tableSign randomizers secretKey request.leafIndex
          request.message) (adversary.main publicKey)) cache + verifyHashCalls := by
  rw [← runSigning_sourceGame, sourceGame, runSigning, simulateQ_bind, expectedSimulatedQueryCount_bind_tsum]
  refine add_le_add (le_of_eq ?_) ?_
  · conv_rhs => rw [← fst_withRequestLog (adversary.main publicKey)]
    rw [runSigning, simulateQ_map, expectedSimulatedQueryCount_map]
  · calc _ ≤ ∑' r, Pr{let x ← (simulateQ romImpl (simulateQ _ (withRequestLog
            (adversary.main publicKey)))).run cache}[x = r] * (verifyHashCalls : ℝ≥0∞) := by
          refine tsum_le_tsum fun r => mul_le_mul' le_rfl ?_
          rw [simulateQ_baseLift, simulateQ_ofLift_eq_self]
          exact expectedSimulatedQueryCount_le_of_isQueryBoundP _ _ _ _ _ (finishGame_seed_le _ _)
      _ ≤ _ := by
          rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]

/-- **The table signer's expected seed-shaped queries, averaged over the table, are at most the
memoized adversary's against the model's signer and the verification's.** -/
theorem tableSeedQueries_le (adversary : Adversary) (publicKey : PublicKey) (secretKey : SecretKey)
    (cache : QueryCache HashSpec) :
    ∑' randomizers, Pr{let x ← sampleRandomizerOutputs}[x = randomizers] *
        expectedSimulatedQueryCount romImpl (hashBad SeedShape)
          (gameRest (tableScheme randomizers) adversary publicKey secretKey) cache ≤
      modelSeedQueries (memoAdversary adversary) ((publicKey, secretKey), cache) + verifyHashCalls := by
  set X := counted (OnWorld (hashBad SeedShape)) ((memoAdversary adversary).main publicKey)
  have hfresh : FreshRequests ∅ X := by
    have h : FreshRequests ∅ (memoize (adversary.main publicKey) ∅) := by
      simpa only [QueryCache.empty_apply, ne_eq, not_true_eq_false, Set.ofPred_false] using
        freshRequests_memoize (adversary.main publicKey) ∅
    exact h.counted _
  have htable (randomizers : RandomizerOutputs) :
      expectedSimulatedQueryCount romImpl (hashBad SeedShape)
          (runSigning (fun (request : SignRequest) => tableSign randomizers secretKey request.leafIndex
            request.message) (adversary.main publicKey)) cache =
        ∑' r, Pr{let x ← (simulateQ romImpl (runSigning (fun (request : SignRequest) =>
          tableSign randomizers secretKey request.leafIndex request.message) X)).run' cache}[x = r] *
            (r.2 : ℝ≥0∞) := by
    rw [runSigning, ← runWorldSigning, expectedSimulatedQueryCount_runWorldSigning _ _
      (tableSign_seed_zero randomizers secretKey)]
    refine tsum_mul_eq_of_evalDistEq ?_ _
    refine (evalDist_runSigning_memoize _ _ cache).trans (.of_eq ?_)
    rw [memoize_counted]
    rfl
  have hmodel : modelSeedQueries (memoAdversary adversary) ((publicKey, secretKey), cache) =
      ∑' r, Pr{let x ← (simulateQ romImpl (runWorldSigning (fun (request : SignRequest) =>
        Concrete.scheme.sign secretKey request.leafIndex request.message) X)).run' cache}[x = r] *
          (r.2 : ℝ≥0∞) :=
    expectedSimulatedQueryCount_runWorldSigning _ _ (modelSign_seed_zero secretKey) _ _
  have hdist := ((evalDist_tableRequests randomOracle secretKey X hfresh cache).map Prod.fst)
  rw [worldHandler_randomOracle, map_bind, ← simulateQ_runWorldSigning] at hdist
  calc _ ≤ ∑' randomizers, Pr{let x ← sampleRandomizerOutputs}[x = randomizers] *
          (∑' r, Pr{let x ← (simulateQ romImpl (runSigning (fun (request : SignRequest) =>
            tableSign randomizers secretKey request.leafIndex request.message) X)).run' cache}[x = r] *
              (r.2 : ℝ≥0∞) + verifyHashCalls) :=
        tsum_le_tsum fun randomizers => mul_le_mul' le_rfl
          ((gameRest_seed_le randomizers adversary publicKey secretKey cache).trans_eq
            (by rw [htable]))
    _ = _ := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]
        congr 1
        rw [hmodel, ← OracleComp.tsum_prEvent_bind_mul]
        exact tsum_mul_eq_of_evalDistEq hdist _

/-! ## Own-count and signing helpers -/

/-- Memoization forwards each base query once and adds none. -/
theorem memoize_own {ι : Type} {base : OracleSpec ι} {Request Answer : Type} [DecidableEq Request]
    (p : ι → Prop) [DecidablePred p] {α : Type}
    (computation : OracleComp (base + (Request →ₒ Answer)) α) :
    ∀ (n : ℕ) (cache : QueryCache (Request →ₒ Answer)), IsQueryBoundP computation (OnWorld p) n →
      IsQueryBoundP (memoize computation cache) (OnWorld p) n := by
  induction computation using OracleComp.inductionOn with
  | pure value => intro n cache _; exact isQueryBoundP_pure _ _ _
  | query_bind input next ih =>
      intro n cache h
      rw [isQueryBoundP_query_bind_iff] at h
      cases input with
      | inl input =>
          rw [memoize_base, isQueryBoundP_query_bind_iff]
          exact ⟨h.1, fun answer => ih answer _ cache (h.2 answer)⟩
      | inr request =>
          rw [memoize_request]
          have hnext := fun answer => h.2 answer
          rw [ite_eq_right (not_onWorld_inr p request)] at hnext
          split
          · exact ih _ n cache (hnext _)
          · rw [isQueryBoundP_query_bind_iff, ite_eq_right (not_onWorld_inr p request)]
            exact ⟨Or.inl (not_onWorld_inr p request), fun answer => ih answer n _ (hnext answer)⟩

/-- The model's signer, run on a request, is the unlogged source adversary's. -/
theorem runWorldSigning_eq_source (publicKey : PublicKey) (secretKey : SecretKey) {α : Type}
    (computation : OracleComp (OracleWorld + SigningSpec) α) :
    runWorldSigning (fun request => Concrete.scheme.sign secretKey request.leafIndex request.message)
        computation =
      simulateQ (cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey) computation := by
  unfold runWorldSigning
  congr 1
  funext input
  rcases input with _ | _ <;> rfl

/-- The seed-shaped queries are off the model's tweakable and digest inputs. -/
theorem offTweakable_seedShape : OffTweakable (hashBad SeedShape) :=
  ⟨fun _ => id, not_seedShape_tweakableHashInput, not_seedShape_encodingHashInput⟩

end leanXMSS.Security.Bridge
end

end
