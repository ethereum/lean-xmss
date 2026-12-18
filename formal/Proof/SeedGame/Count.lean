module

public import Proof.SeedGame.Model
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

attribute [local instance] leanXMSS.Generic.fullTree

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

theorem precomputedSignAttempt_seed_zero (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (randomness : Randomness) :
    IsQueryBoundP (Concrete.precomputedSignAttempt secretKey leafIndex message randomness :
      OracleComp HashSpec (Option Signature)) (fun x => hashBad SeedShape (.inr x)) 0 := by
  unfold Concrete.precomputedSignAttempt Concrete.encodingHash Concrete.oracleHash
  rw [HasQuery.instOfMonadLift_query, bind_assoc, isQueryBoundP_query_bind_iff]
  refine ⟨Or.inl (not_seedShape_encodingHashInput _ _ _ _ _), fun u => ?_⟩
  simp only [pure_bind]
  split <;> exact isQueryBoundP_pure _ _ _

theorem tableSignFrom_seed_zero (base : Randomness) (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) :
    ∀ attempts trial, IsQueryBoundP (tableSignFrom base secretKey leafIndex message attempts trial :
      OracleComp HashSpec (Option Signature)) (fun x => hashBad SeedShape (.inr x)) 0
  | 0, _ => isQueryBoundP_pure _ _ _
  | attempts + 1, trial => by
      rw [tableSignFrom]
      refine isQueryBoundP_bind_zero _ _ (precomputedSignAttempt_seed_zero _ _ _ _) fun result => ?_
      split
      · exact isQueryBoundP_pure _ _ _
      · exact tableSignFrom_seed_zero base secretKey leafIndex message attempts (trial + 1)

theorem tableSign_seed_zero (randomizers : RandomizerOutputs) (secretKey : SecretKey)
    (request : SignRequest) :
    IsQueryBoundP (liftM (tableSign randomizers secretKey request.leafIndex request.message :
      OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld _) (hashBad SeedShape) 0 :=
  IsQueryBoundP.liftComp_subSpec (q := hashBad SeedShape) (fun _ => Iff.rfl)
    (tableSignFrom_seed_zero _ _ _ _ _ _)

theorem modelSign_seed_zero (secretKey : SecretKey) (request : SignRequest) :
    IsQueryBoundP (Concrete.scheme.sign secretKey request.leafIndex request.message)
      (hashBad SeedShape) 0 :=
  precomputedCappedSign_zero secretKey _ _ _ (fun _ => id) fun _ =>
    not_seedShape_encodingHashInput _ _ _ _ _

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

theorem tsum_drawDerivations (F : Derivations → ℝ≥0∞) :
    ∑' d, Pr{let x ← drawDerivations}[x = d] * F d =
      ∑' param, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = param] *
        ∑' ots, Pr{let x ← sampleOts}[x = ots] *
          ∑' randomizers, Pr{let x ← sampleRandomizerOutputs}[x = randomizers] *
            F ⟨param, ots, randomizers⟩ := by
  simp only [drawDerivations, OracleComp.tsum_prEvent_bind_mul, OracleComp.tsum_prEvent_pure_mul]

theorem tsum_swap_le {R P : Type} (sample : ProbComp R) (run : ProbComp P) (f : R → P → ℝ≥0∞)
    (g : P → ℝ≥0∞) (V : ℝ≥0∞) (h : ∀ p, ∑' r, Pr{let x ← sample}[x = r] * f r p ≤ g p + V) :
    ∑' r, Pr{let x ← sample}[x = r] * ∑' p, Pr{let x ← run}[x = p] * f r p ≤
      ∑' r, Pr{let x ← sample}[x = r] * ∑' p, Pr{let x ← run}[x = p] * g p + V := by
  calc _ = ∑' p, Pr{let x ← run}[x = p] * ∑' r, Pr{let x ← sample}[x = r] * f r p := by
        simp only [← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        exact tsum_congr fun p => tsum_congr fun r => mul_left_comm _ _ _
    _ ≤ ∑' p, Pr{let x ← run}[x = p] * (g p + V) :=
        tsum_le_tsum fun p => mul_le_mul' le_rfl (h p)
    _ = _ := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]

/-- **The clean game's expected seed-shaped queries are at most the model adversary's, key by key,
and the verification's.** -/
theorem cleanSeedQueries_le (adversary : leanXMSS.Generic.Security.Adversary) :
    cleanSeedQueries adversary ≤
      ∑' keyResult, Pr{let x ← (simulateQ romImpl Concrete.scheme.keygen).run ∅}[x = keyResult] *
        modelSeedQueries (modelAdversary adversary) keyResult + verifyHashCalls := by
  have hkeygen := tsum_mul_eq_of_evalDistEq (evalDist_keygen fun publicKey secretKey cache =>
    (pure (modelSeedQueries (modelAdversary adversary) ((publicKey, secretKey), cache)) :
      ProbComp ℝ≥0∞)) id
  simp only [OracleComp.tsum_prEvent_bind_mul, OracleComp.tsum_prEvent_pure_mul, id] at hkeygen
  change _ ≤ ∑' keyResult, Pr{let x ← (simulateQ romImpl Concrete.precomputedKeygen).run ∅}[x = keyResult] *
    modelSeedQueries (modelAdversary adversary) (keyResult.1, keyResult.2) + _
  rw [← hkeygen, cleanSeedQueries, tsum_drawDerivations, tsum_drawDerivations]
  calc _ ≤ ∑' param, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = param] *
        ∑' ots, Pr{let x ← sampleOts}[x = ots] *
          (∑' randomizers, Pr{let x ← sampleRandomizerOutputs}[x = randomizers] *
            ∑' p, Pr{let x ← (simulateQ randomOracle
              (honestRun ⟨param, ots, randomizers⟩).withQueryLog).run ∅}[x = p] *
                modelSeedQueries (modelAdversary adversary)
                  ((modelPublicKey ⟨param, ots, randomizers⟩ p.1,
                    modelSecretKey ⟨param, ots, randomizers⟩ p.1), p.2) + verifyHashCalls) :=
      tsum_le_tsum fun param => mul_le_mul' le_rfl <| tsum_le_tsum fun ots => mul_le_mul' le_rfl <|
        tsum_swap_le sampleRandomizerOutputs
          ((simulateQ randomOracle (honestRun ⟨param, ots, fun _ => 0⟩).withQueryLog).run ∅) _
          (fun p => modelSeedQueries (modelAdversary adversary)
            ((modelPublicKey ⟨param, ots, fun _ => 0⟩ p.1, modelSecretKey ⟨param, ots, fun _ => 0⟩ p.1),
              p.2)) _ fun p =>
          tableSeedQueries_le (toModelAdversary adversary) _ _ p.2
    _ = _ := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]

end leanXMSS.Security.Bridge
end

end
