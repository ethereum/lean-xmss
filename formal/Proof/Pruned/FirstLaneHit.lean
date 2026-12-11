module

public import Proof.Own.Model
public import Proof.Pruned.KeygenSplit

section

@[expose] public section

/-!
# First-lane bound for pruned-subtree chain/leaf hits

When the real pruned game is coupled with the full-tree model game, any query to a chain or leaf
hash input of an inactive leaf that was populated during full-tree keygen (`PrunedChainOrLeaf` with
`keyCache x ≠ none`) is detected before it can read the pruned cache. Because the adversary only
requests signatures on active leaves (`SignsOnlyInRange r adversary`), no chain value of an inactive
leaf is ever revealed in the causal simulation, and no pruned chain/leaf input starts in the filtered
causal cache. Hence the first such query forces a hidden-chain probe hit in the existing first-lane
experiment (`globalFirstLaneExactCoupledProgram`), paying zero extra security loss beyond the
existing `(2q + ownModelSlack) / 2^144` bound.
-/

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational
open leanXMSS.Spec (LeafRange)

namespace leanXMSS.Security.Pruned

open leanXMSS.Security
open leanXMSS.Security.Seeded
open leanXMSS.Security.CappedChain
open leanXMSS.Security.Bridge (OnlyQueries)
open leanXMSS.Pruned

/-! ## `observeHit`: unstopped equivalent of `stopBefore` for `{none, some true}` -/

/-- Run `comp` completely while recording whether any query satisfied `bad`. -/
def observeHit {ι : Type} {spec : OracleSpec ι} {α : Type}
    (bad : spec.Domain → Prop) [DecidablePred bad]
    (comp : OracleComp spec α) : OracleComp spec (α × Bool) :=
  OracleComp.construct (fun a ↦ pure (a, false))
    (fun t _ next ↦ liftM (spec.query t) >>= fun a ↦
      (fun p ↦ (p.1, decide (bad t) || p.2)) <$> next a) comp

@[simp]
theorem observeHit_pure {ι : Type} {spec : OracleSpec ι} {α : Type}
    (bad : spec.Domain → Prop) [DecidablePred bad] (a : α) :
    observeHit bad (pure a : OracleComp spec α) = pure (a, false) := rfl

theorem observeHit_query_bind {ι : Type} {spec : OracleSpec ι} {α : Type}
    (bad : spec.Domain → Prop) [DecidablePred bad] (t : spec.Domain)
    (k : spec.Range t → OracleComp spec α) :
    observeHit bad (liftM (spec.query t) >>= k) =
      liftM (spec.query t) >>= fun a ↦
        (fun p ↦ (p.1, decide (bad t) || p.2)) <$> observeHit bad (k a) := rfl

theorem observeHit_bind {ι : Type} {spec : OracleSpec ι} {α β : Type}
    (bad : spec.Domain → Prop) [DecidablePred bad]
    (oa : OracleComp spec α) (ob : α → OracleComp spec β) :
    observeHit bad (oa >>= ob) =
      observeHit bad oa >>= fun p ↦
        (fun q ↦ (q.1, p.2 || q.2)) <$> observeHit bad (ob p.1) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      simp only [pure_bind, observeHit_pure, Bool.false_or]
      exact (id_map _).symm
  | query_bind t k ih =>
      rw [bind_assoc, observeHit_query_bind, observeHit_query_bind, bind_assoc]
      refine bind_congr fun a ↦ ?_
      rw [ih a, map_bind, bind_map_left]
      refine bind_congr fun p ↦ ?_
      simp only [Functor.map_map]
      congr 1; funext q; simp [Bool.or_assoc]

theorem observeHit_map {ι : Type} {spec : OracleSpec ι} {α β : Type}
    (bad : spec.Domain → Prop) [DecidablePred bad]
    (f : α → β) (oa : OracleComp spec α) :
    observeHit bad (f <$> oa) = Prod.map f id <$> observeHit bad oa := by
  rw [map_eq_bind_pure_comp, observeHit_bind, map_eq_bind_pure_comp]
  refine bind_congr fun p ↦ ?_
  simp [Bool.or_false, Prod.map]

theorem observeHit_of_isQueryBoundP_zero {ι : Type} {spec : OracleSpec ι} {α : Type}
    (bad : spec.Domain → Prop) [DecidablePred bad]
    (oa : OracleComp spec α) (h : IsQueryBoundP oa bad 0) :
    observeHit bad oa = (fun a ↦ (a, false)) <$> oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      have hnb : ¬bad t := by
        rcases h.1 with hnb | hlt
        · exact hnb
        · omega
      rw [observeHit_query_bind, map_bind]
      refine bind_congr fun a ↦ ?_
      have hk := h.2 a
      rw [ite_eq_right hnb] at hk
      rw [ih a hk, Functor.map_map]
      simp [decide_eq_false hnb]

theorem prEvent_stopBefore_eq_observeHit
    (bad : OracleWorld.Domain → Prop) [DecidablePred bad]
    (comp : OracleComp OracleWorld Bool) (s : QueryCache HashSpec) :
    Pr{let x ← (simulateQ romImpl (stopBefore bad comp)).run' s}[x = none ∨ x = some true] =
      Pr{let x ← (simulateQ romImpl (observeHit bad comp)).run' s}[x.2 = true ∨ x.1 = true] := by
  induction comp using OracleComp.inductionOn generalizing s with
  | pure b =>
      simp only [stopBefore_pure, observeHit_pure, simulateQ_pure, StateT.run'_eq, StateT.run_pure,
        map_pure]
      cases b <;> simp
  | query_bind t k ih =>
      rw [stopBefore_query_bind, observeHit_query_bind]
      by_cases hb : bad t
      · rw [ite_eq_left hb, simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure, prEvent_pure,
          ite_eq_left (Or.inl rfl)]
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind,
          OracleComp.prEvent_bind_eq_tsum]
        have h1 : ∀ p : OracleWorld.Range t × QueryCache HashSpec,
            Pr{let x ← Prod.fst <$> (simulateQ romImpl ((fun p ↦ (p.1, decide (bad t) || p.2)) <$>
              observeHit bad (k p.1))).run p.2}[x.2 = true ∨ x.1 = true] = 1 := fun p ↦ by
          rw [simulateQ_map, StateT.run_map, Functor.map_map, prEvent_map]
          simp only [decide_eq_true hb, Bool.true_or, true_or]
          rw [OracleComp.prEvent_eq_tsum_ite]
          simp only [↓reduceIte, OracleComp.tsum_prEvent_eq_one]
        simp_rw [h1, mul_one]
        exact (OracleComp.tsum_prEvent_eq_one _).symm
      · rw [ite_eq_right hb, simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
          map_bind, OracleComp.prEvent_bind_eq_tsum]
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind,
          OracleComp.prEvent_bind_eq_tsum]
        refine tsum_congr fun p ↦ congrArg (_ * ·) ?_
        rw [simulateQ_map, StateT.run_map, Functor.map_map, prEvent_map]
        simp only [decide_eq_false hb, Bool.false_or]
        simpa only [StateT.run'_eq, prEvent_map] using ih p.1 p.2

/-- Extending a `StateT σ ProbComp` handler with a hit bit tracking predicate `bad`. -/
noncomputable def hitFlagImpl {ι : Type} {spec : OracleSpec ι} {σ : Type}
    (bad : spec.Domain → Prop) [DecidablePred bad]
    (impl : QueryImpl spec (StateT σ ProbComp)) :
    QueryImpl spec (StateT (σ × Bool) ProbComp) :=
  QueryImpl.extendState impl (fun t _ _ _ hit ↦ hit || decide (bad t))

theorem simulateQ_hitFlagImpl_eq_observeHit {ι : Type} {spec : OracleSpec ι} {σ α : Type}
    (bad : spec.Domain → Prop) [DecidablePred bad]
    (impl : QueryImpl spec (StateT σ ProbComp))
    (comp : OracleComp spec α) (s : σ) (hit : Bool) :
    (simulateQ (hitFlagImpl bad impl) comp).run (s, hit) =
      (fun p : (α × Bool) × σ ↦ (p.1.1, (p.2, hit || p.1.2))) <$>
        (simulateQ impl (observeHit bad comp)).run s := by
  induction comp using OracleComp.inductionOn generalizing s hit with
  | pure a => simp [Bool.or_false]
  | query_bind t k ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, observeHit_query_bind,
        map_bind]
      change (((impl t).run s >>= fun r ↦ pure (r.1, (r.2, hit || decide (bad t)))) >>= _) = _
      simp only [bind_assoc, pure_bind]
      refine bind_congr fun r ↦ ?_
      rw [ih r.1 r.2 (hit || decide (bad t)), simulateQ_map, StateT.run_map, Functor.map_map]
      congr 1; funext q; simp [Bool.or_assoc]

/-! ## The pruned chain/leaf hit predicate -/

/-- The world-query predicate for hitting a pruned chain or leaf input that was populated by
full-tree key generation. -/
noncomputable def prunedHitPred (r : LeafRange) (parameter : PublicParameter)
    (keyCache : QueryCache HashSpec) : OracleWorld.Domain → Prop :=
  hashBad (fun x ↦ PrunedChainOrLeaf r parameter x ∧ keyCache x ≠ none)

noncomputable instance (r : LeafRange) (parameter : PublicParameter)
    (keyCache : QueryCache HashSpec) :
    DecidablePred (prunedHitPred r parameter keyCache) := by
  classical exact inferInstance

theorem not_prunedChainOrLeaf_encodingInput (r : LeafRange) (parameter : PublicParameter)
    (root : Digest) (leafIndex : LeafIndex) (input : Message × Randomness) :
    ¬PrunedChainOrLeaf r parameter
      (Concrete.CacheView.encodingInput parameter root leafIndex input) := by
  rintro (⟨e, ch, st, v, -, h⟩ | ⟨e, ep, -, h⟩)
  · unfold Concrete.CacheView.encodingInput Concrete.CacheView.keyChainInput at h
    exact encodingHashInput_ne_tweakableHashInput _ _ _ _ _ _ _ _
      (by rw [Concrete.digestBytes, length_valueBytes]; omega) h
  · unfold Concrete.CacheView.encodingInput Concrete.CacheView.keyLeafInput at h
    exact encodingHashInput_ne_tweakableHashInput _ _ _ _ _ _ _ _ (by simp) h

theorem modelSign_prunedHit_zero (r : LeafRange) (parameter : PublicParameter)
    (keyCache : QueryCache HashSpec) (secretKey : SecretKey) (request : SignRequest) :
    IsQueryBoundP (Concrete.scheme.sign secretKey request.leafIndex request.message)
      (prunedHitPred r parameter keyCache) 0 := by
  refine precomputedCappedSign_zero secretKey _ _ _ (fun _ ↦ id) fun _ h ↦ ?_
  rcases h with ⟨hpl, _⟩
  rcases hpl with ⟨e, ch, st, v, -, h⟩ | ⟨e, ep, -, h⟩
  · unfold Concrete.CacheView.keyChainInput at h
    exact encodingHashInput_ne_tweakableHashInput _ _ _ _ _ _ _ _
      (by rw [Concrete.digestBytes, length_valueBytes]; omega) h
  · unfold Concrete.CacheView.keyLeafInput at h
    exact encodingHashInput_ne_tweakableHashInput _ _ _ _ _ _ _ _ (by simp) h

/-! ## Source game with pruned-hit flag -/

/-- Source adversary handler with an extra hit flag recording pruned chain/leaf cache hits. -/
noncomputable def sourcePrunedTracedMappedAdversaryImpl (r : LeafRange)
    (keyView : ProgrammedGlobalChainKeygenView) :
    QueryImpl (OracleWorld + SigningSpec)
      (StateT (SourceExactTracedState × Bool) ProbComp) :=
  hitFlagImpl (OnWorld (prunedHitPred r keyView.publicKey.parameter keyView.cache))
    (cappedBothTracedMappedAdversaryImpl keyView.publicKey
      (Concrete.materializePrecomputation keyView.cache keyView.secretKey))

/-- Source verifier handler with an extra hit flag recording pruned chain/leaf cache hits. -/
noncomputable def sourcePrunedTracedVerifierImpl (r : LeafRange)
    (keyView : ProgrammedGlobalChainKeygenView) :
    QueryImpl OracleWorld (StateT (SourceExactTracedState × Bool) ProbComp) :=
  hitFlagImpl (prunedHitPred r keyView.publicKey.parameter keyView.cache)
    sourceExactTracedVerifierImpl

/-- Detailed execution of `sourceGlobalExactTracedDetailedExecution` together with the pruned-hit
flag. -/
noncomputable def sourcePrunedTracedDetailedExecution (r : LeafRange)
    (adversary : Adversary) (keyView : ProgrammedGlobalChainKeygenView) :
    ProbComp (((Forgery × Bool) × SourceExactTracedState) × Bool) := do
  let secretKey := Concrete.materializePrecomputation keyView.cache keyView.secretKey
  let handled ← (simulateQ (sourcePrunedTracedMappedAdversaryImpl r keyView)
    (adversary.main keyView.publicKey)).run (((((keyView.cache, []), []), []), false))
  let verified ← (simulateQ (sourcePrunedTracedVerifierImpl r keyView)
    (Concrete.scheme.verify keyView.publicKey handled.1.leafIndex
      handled.1.message handled.1.signature)).run handled.2
  let finalEncodingTrace := appendVerificationEncodingObservation secretKey
    handled.1 handled.2.1.1.1.1 verified.2.1.1.1.1 handled.2.1.1.2
  pure (((handled.1, verified.1),
    ((verified.2.1.1.1, finalEncodingTrace), verified.2.1.2)), verified.2.2)

abbrev SourcePrunedTracedProgramResult :=
  ProgrammedGlobalChainKeygenView × (((Forgery × Bool) × SourceExactTracedState) × Bool)

noncomputable def sourcePrunedTracedProgram (r : LeafRange) (adversary : Adversary) :
    ProbComp SourcePrunedTracedProgramResult := do
  let keyView ← trajectoryProgrammedGlobalChainKeygen
  let execution ← sourcePrunedTracedDetailedExecution r adversary keyView
  pure (keyView, execution)

/-- Dropping the pruned-hit flag recovers `sourceGlobalExactTracedDetailedExecution`. -/
theorem sourcePrunedTracedDetailedExecution_eraseHit (r : LeafRange)
    (adversary : Adversary) (keyView : ProgrammedGlobalChainKeygenView) :
    Prod.fst <$> sourcePrunedTracedDetailedExecution r adversary keyView =
      sourceGlobalExactTracedDetailedExecution adversary keyView := by
  unfold sourcePrunedTracedDetailedExecution sourceGlobalExactTracedDetailedExecution
  let secretKey := Concrete.materializePrecomputation keyView.cache keyView.secretKey
  let finishP : Forgery × (SourceExactTracedState × Bool) →
      ProbComp ((Forgery × Bool) × SourceExactTracedState) := fun handled ↦ do
    let verified ← (simulateQ (sourcePrunedTracedVerifierImpl r keyView)
      (Concrete.scheme.verify keyView.publicKey handled.1.leafIndex
        handled.1.message handled.1.signature)).run handled.2
    let finalEncodingTrace := appendVerificationEncodingObservation secretKey
      handled.1 handled.2.1.1.1.1 verified.2.1.1.1.1 handled.2.1.1.2
    pure ((handled.1, verified.1),
      ((verified.2.1.1.1, finalEncodingTrace), verified.2.1.2))
  let finishE : Forgery × SourceExactTracedState →
      ProbComp ((Forgery × Bool) × SourceExactTracedState) := fun handled ↦ do
    let verified ← (simulateQ sourceSigningTracedVerifierImpl
      (Concrete.scheme.verify keyView.publicKey handled.1.leafIndex
        handled.1.message handled.1.signature)).run (sourceExactSigningProjection handled.2)
    let finalEncodingTrace := appendVerificationEncodingObservation secretKey
      handled.1 handled.2.1.1.1 verified.2.1.1 handled.2.1.2
    pure ((handled.1, verified.1),
      ((verified.2.1, finalEncodingTrace), verified.2.2))
  have hfin : ∀ handled : Forgery × (SourceExactTracedState × Bool),
      finishP handled = finishE (handled.1, handled.2.1) := fun handled ↦ by
    have hproj := OracleComp.extendState_run_proj_eq sourceExactTracedVerifierImpl
      (fun t _ _ _ hit ↦ hit || decide (prunedHitPred r keyView.publicKey.parameter keyView.cache t))
      (Concrete.scheme.verify keyView.publicKey handled.1.leafIndex
        handled.1.message handled.1.signature) handled.2.1 handled.2.2
    have hver := sourceExactTracedVerifierImpl_run_eq
      (Concrete.scheme.verify keyView.publicKey handled.1.leafIndex
        handled.1.message handled.1.signature) handled.2.1
    change (simulateQ (sourcePrunedTracedVerifierImpl r keyView) _).run handled.2 >>= _ = _
    have hlift : ∀ (f : Bool × SourceExactTracedState →
          ProbComp ((Forgery × Bool) × SourceExactTracedState)),
        ((simulateQ (sourcePrunedTracedVerifierImpl r keyView)
          (Concrete.scheme.verify keyView.publicKey handled.1.leafIndex
            handled.1.message handled.1.signature)).run handled.2 >>= fun v ↦ f (v.1, v.2.1)) =
        ((simulateQ sourceExactTracedVerifierImpl
          (Concrete.scheme.verify keyView.publicKey handled.1.leafIndex
            handled.1.message handled.1.signature)).run handled.2.1 >>= f) := fun f ↦ by
      rw [← hproj, bind_map_left]; rfl
    rw [hlift (fun v ↦ pure ((handled.1, v.1),
      ((v.2.1.1, appendVerificationEncodingObservation secretKey
        handled.1 handled.2.1.1.1.1 v.2.1.1.1 handled.2.1.1.2), v.2.2))), hver, bind_map_left]
  change (Prod.fst <$> (_ >>= _)) = _
  rw [map_bind]
  have hstep : (fun h : Forgery × (SourceExactTracedState × Bool) ↦
      Prod.fst <$> ((simulateQ (sourcePrunedTracedVerifierImpl r keyView)
      (Concrete.scheme.verify keyView.publicKey h.1.leafIndex
        h.1.message h.1.signature)).run h.2 >>= fun v ↦
      pure (((h.1, v.1), ((v.2.1.1.1, appendVerificationEncodingObservation secretKey
        h.1 h.2.1.1.1.1 v.2.1.1.1.1 h.2.1.1.2), v.2.1.2)), v.2.2))) =
      fun h ↦ finishE (h.1, h.2.1) := by
    funext h
    rw [map_bind]
    exact hfin h
  rw [hstep]
  have hprojA := OracleComp.extendState_run_proj_eq
    (cappedBothTracedMappedAdversaryImpl keyView.publicKey secretKey)
    (fun t _ _ _ hit ↦ hit || decide (OnWorld (prunedHitPred r keyView.publicKey.parameter keyView.cache) t))
    (adversary.main keyView.publicKey) ((((keyView.cache, []), []), [])) false
  change ((simulateQ (sourcePrunedTracedMappedAdversaryImpl r keyView) _).run _ >>=
    fun h ↦ finishE (Prod.map id Prod.fst h)) = _
  rw [← bind_map_left]
  unfold sourcePrunedTracedMappedAdversaryImpl hitFlagImpl
  rw [hprojA]

theorem sourcePrunedTracedProgram_eraseHit (r : LeafRange) (adversary : Adversary) :
    (fun x : SourcePrunedTracedProgramResult ↦ (x.1, x.2.1)) <$>
        sourcePrunedTracedProgram r adversary =
      sourceGlobalExactTracedProgram adversary := by
  unfold sourcePrunedTracedProgram sourceGlobalExactTracedProgram
  simp only [map_bind]
  refine bind_congr fun keyView ↦ ?_
  rw [← sourcePrunedTracedDetailedExecution_eraseHit r adversary keyView]
  simp [map_eq_bind_pure_comp]

/-- Commuting `observeHit` through `detailedGameAfterKeygen` when the signer never triggers `bad`. -/
theorem observeHit_detailedGameAfterKeygen (r : LeafRange) (adversary : Adversary)
    (publicKey : PublicKey) (secretKey : SecretKey) (keyCache : QueryCache HashSpec) :
    let B := prunedHitPred r publicKey.parameter keyCache
    observeHit B (detailedGameAfterKeygen Concrete.scheme adversary publicKey secretKey) =
      (do
        let ((forgery, hitAdv), signingLog) ←
          (simulateQ (forwardOracles + signingOracle Concrete.scheme secretKey)
            (observeHit (OnWorld B) (adversary.main publicKey))).run
        let (verified, hitVer) ← observeHit B
          (Concrete.scheme.verify publicKey forgery.leafIndex forgery.message forgery.signature)
        pure (⟨publicKey, secretKey, forgery, signingLog, verified⟩, hitAdv || hitVer)) := by
  intro B
  unfold detailedGameAfterKeygen
  rw [observeHit_bind]
  have hrun : ∀ {α : Type} (c : OracleComp (OracleWorld + SigningSpec) α),
      observeHit B ((simulateQ (forwardOracles + signingOracle Concrete.scheme secretKey) c).run) =
        (fun p : (α × Bool) × QueryLog SigningSpec ↦ ((p.1.1, p.2), p.1.2)) <$>
          (simulateQ (forwardOracles + signingOracle Concrete.scheme secretKey)
            (observeHit (OnWorld B) c)).run := by
    intro α c
    induction c using OracleComp.inductionOn with
    | pure a => simp [observeHit_pure]
    | query_bind t k ih =>
        cases t with
        | inl w =>
            simp only [observeHit_query_bind, simulateQ_bind, simulateQ_spec_query,
              WriterT.run_bind', map_bind]
            change observeHit B (liftM (OracleWorld.query w) >>= fun a ↦
                Prod.map id ([] ++ ·) <$> (simulateQ (forwardOracles + signingOracle Concrete.scheme secretKey) (k a)).run) = _
            rw [observeHit_query_bind]
            change liftM (OracleWorld.query w) >>= _ =
              (liftM (OracleWorld.query w) >>= fun a ↦ pure (a, [])) >>= _
            simp only [bind_assoc, pure_bind]
            refine bind_congr fun a ↦ ?_
            rw [observeHit_map, ih a, simulateQ_map, WriterT.run_map]
            simp only [Functor.map_map, Prod.map, id_eq, List.nil_append, OnWorld]
            rfl
        | inr req =>
            simp only [observeHit_query_bind, simulateQ_bind, simulateQ_spec_query,
              WriterT.run_bind', map_bind]
            have hsign_run : ((forwardOracles + signingOracle Concrete.scheme secretKey)
                (Sum.inr req)).run =
                Concrete.scheme.sign secretKey req.leafIndex req.message >>= fun a ↦
                  pure (a, [⟨req, a⟩]) := by
              simp [QueryImpl.add_apply_inr, signingOracle]
            rw [hsign_run, bind_assoc, bind_assoc]
            simp only [pure_bind]
            rw [observeHit_bind, observeHit_of_isQueryBoundP_zero B _
              (modelSign_prunedHit_zero r publicKey.parameter keyCache secretKey req),
              bind_map_left]
            refine bind_congr fun a ↦ ?_
            rw [observeHit_map, ih a, simulateQ_map, WriterT.run_map]
            simp only [Functor.map_map, Prod.map, id_eq, OnWorld, Bool.false_or]
            rfl
  rw [hrun, bind_map_left]
  refine bind_congr fun p ↦ ?_
  rw [observeHit_bind]
  simp only [observeHit_pure, map_bind, map_pure, Bool.or_false]

/-- Relating `sourcePrunedTracedProgram` directly to `stopBefore` on `Seeded.gameRest`. -/
theorem prob_stopBefore_gameRest_eq_sourcePruned (r : LeafRange) (adversary : Adversary) :
    Pr{let res ← (do
       let kr ← (simulateQ romImpl Concrete.scheme.keygen).run ∅
       (simulateQ romImpl (stopBefore (prunedHitPred r kr.1.1.parameter kr.2)
         (Seeded.gameRest Concrete.scheme adversary kr.1.1 kr.1.2))).run' kr.2)}[
       res = none ∨ res = some true] =
      Pr{let x ← sourcePrunedTracedProgram r adversary}[
        x.2.2 = true ∨ (sourceGlobalExactProgramResult (x.1, x.2.1)).2.1.won = true] := by
  have hstep1 :
      Pr{let res ← (do
         let kr ← (simulateQ romImpl Concrete.scheme.keygen).run ∅
         (simulateQ romImpl (stopBefore (prunedHitPred r kr.1.1.parameter kr.2)
           (Seeded.gameRest Concrete.scheme adversary kr.1.1 kr.1.2))).run' kr.2)}[
         res = none ∨ res = some true] =
      Pr{let p ← (do
         let kr ← (simulateQ romImpl Concrete.scheme.keygen).run ∅
         (simulateQ romImpl (observeHit (prunedHitPred r kr.1.1.parameter kr.2)
           (Seeded.gameRest Concrete.scheme adversary kr.1.1 kr.1.2))).run' kr.2)}[
         p.2 = true ∨ p.1 = true] := by
    rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum]
    refine tsum_congr fun kr ↦ congrArg (_ * ·) ?_
    exact prEvent_stopBefore_eq_observeHit _ _ kr.2
  rw [hstep1]
  -- Move keygen from `Concrete.scheme.keygen` to `trajectoryProgrammedGlobalChainKeygen`.
  have hkg := evalDist_materializedTrajectoryGlobalChainKeygen_eq_cappedKeygen.symm
  have hstep2 :
      Pr{let p ← (do
         let kr ← (simulateQ romImpl Concrete.scheme.keygen).run ∅
         (simulateQ romImpl (observeHit (prunedHitPred r kr.1.1.parameter kr.2)
           (Seeded.gameRest Concrete.scheme adversary kr.1.1 kr.1.2))).run' kr.2)}[
         p.2 = true ∨ p.1 = true] =
      Pr{let p ← (do
         let keyView ← trajectoryProgrammedGlobalChainKeygen
         (simulateQ romImpl (observeHit (prunedHitPred r keyView.publicKey.parameter keyView.cache)
           (Seeded.gameRest Concrete.scheme adversary keyView.publicKey
             (Concrete.materializePrecomputation keyView.cache keyView.secretKey)))).run'
             keyView.cache)}[p.2 = true ∨ p.1 = true] := by
    rw [(hkg.bind_left _).prEvent_eq, bind_map_left]
    rfl
  rw [hstep2]
  unfold sourcePrunedTracedProgram
  rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum]
  refine tsum_congr fun keyView ↦ congrArg (_ * ·) ?_
  -- For a fixed `keyView`, compare `observeHit` on `gameRest` vs `sourcePrunedTracedDetailedExecution`.
  set pk := keyView.publicKey
  set sk := Concrete.materializePrecomputation keyView.cache keyView.secretKey
  set B := prunedHitPred r pk.parameter keyView.cache
  have hgr : Seeded.gameRest Concrete.scheme adversary pk sk =
      GameOutcome.won <$> detailedGameAfterKeygen Concrete.scheme adversary pk sk := by
    classical
    simp [Seeded.gameRest, detailedGameAfterKeygen, GameOutcome.won]
  have hobs : (simulateQ romImpl (observeHit B (Seeded.gameRest Concrete.scheme adversary pk sk))).run'
      keyView.cache =
      (fun x : (((Forgery × Bool) × SourceExactTracedState) × Bool) ↦
        ((sourceGlobalExactExecutionResult keyView x.1).1.won, x.2)) <$>
        sourcePrunedTracedDetailedExecution r adversary keyView := by
    rw [hgr, observeHit_map, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]
    rw [observeHit_detailedGameAfterKeygen r adversary pk sk keyView.cache]
    -- Project `sourcePrunedTracedDetailedExecution` down to `observeHit`.
    unfold sourcePrunedTracedDetailedExecution sourcePrunedTracedMappedAdversaryImpl
      sourcePrunedTracedVerifierImpl
    rw [simulateQ_hitFlagImpl_eq_observeHit]
    simp only [Bool.false_or, map_bind, bind_map_left]
    -- Replace `cappedBothTracedMappedAdversaryImpl` on `observeHit (OnWorld B) (adversary.main pk)`
    -- by `cappedMappedAdversaryImpl`!
    have hadv_proj :
        (fun p : ((Forgery × Bool) × SourceExactTracedState) ↦
            ((p.1, p.2.1.1.2.toSigningLog), p.2.1.1.1)) <$>
          (simulateQ (cappedBothTracedMappedAdversaryImpl pk sk)
            (observeHit (OnWorld B) (adversary.main pk))).run ((((keyView.cache, []), []), [])) =
        (simulateQ romImpl (simulateQ (forwardOracles + signingOracle Concrete.scheme sk)
          (observeHit (OnWorld B) (adversary.main pk))).run).run keyView.cache := by
      have h1 := OracleComp.extendState_run_proj_eq
        (cappedEncodingTracedMappedAdversaryImpl pk sk)
        (fun input _ output _ trace ↦ trace ++ attackerActionFragment input output)
        (observeHit (OnWorld B) (adversary.main pk)) ((keyView.cache, []), []) []
      have h2 := cappedEncodingTracedMappedAdversaryImpl_projection pk sk
        (observeHit (OnWorld B) (adversary.main pk)) (keyView.cache, []) []
      have h3 := cappedCacheTracedMappedAdversaryImpl_log_projection_eq_mapped pk sk
        (observeHit (OnWorld B) (adversary.main pk)) keyView.cache
      have h4 : (fun result : ((Forgery × Bool) × QueryLog SigningSpec) × QueryCache HashSpec ↦
            (result.1.1, (result.2, result.1.2))) <$>
          (simulateQ romImpl (simulateQ (forwardOracles + signingOracle Concrete.scheme sk)
            (observeHit (OnWorld B) (adversary.main pk))).run).run keyView.cache =
          (fun result ↦ (result.1.1, (result.2, result.1.2))) <$>
            ((simulateQ (cappedMappedAdversaryImpl pk sk)
              (observeHit (OnWorld B) (adversary.main pk))).run).run keyView.cache := by
        simp [cappedMappedAdversaryImpl, QueryImpl.simulateQ_writerTMapBase_run]
      calc (fun p : ((Forgery × Bool) × SourceExactTracedState) ↦
              ((p.1, p.2.1.1.2.toSigningLog), p.2.1.1.1)) <$>
            (simulateQ (cappedBothTracedMappedAdversaryImpl pk sk)
              (observeHit (OnWorld B) (adversary.main pk))).run ((((keyView.cache, []), []), []))
          = (fun q : (Forgery × Bool) × (QueryCache HashSpec × QueryLog SigningSpec) ↦
              ((q.1, q.2.2), q.2.1)) <$>
            (Prod.map id (fun s : QueryCache HashSpec × SigningCacheTrace ↦ (s.1, s.2.toSigningLog)) <$>
              (Prod.map id Prod.fst <$>
                (Prod.map id Prod.fst <$>
                  (simulateQ (cappedBothTracedMappedAdversaryImpl pk sk)
                    (observeHit (OnWorld B) (adversary.main pk))).run
                      ((((keyView.cache, []), []), []))))) := by
            simp only [Functor.map_map]; rfl
        _ = (fun q : (Forgery × Bool) × (QueryCache HashSpec × QueryLog SigningSpec) ↦
              ((q.1, q.2.2), q.2.1)) <$>
            (Prod.map id (fun s : QueryCache HashSpec × SigningCacheTrace ↦ (s.1, s.2.toSigningLog)) <$>
              (simulateQ (cappedCacheTracedMappedAdversaryImpl pk sk)
                (observeHit (OnWorld B) (adversary.main pk))).run (keyView.cache, [])) := by
            have h1' : Prod.map id Prod.fst <$>
                (simulateQ (cappedBothTracedMappedAdversaryImpl pk sk)
                  (observeHit (OnWorld B) (adversary.main pk))).run
                    ((((keyView.cache, []), []), [])) =
                (simulateQ (cappedEncodingTracedMappedAdversaryImpl pk sk)
                  (observeHit (OnWorld B) (adversary.main pk))).run ((keyView.cache, []), []) := h1
            rw [h1', h2]
        _ = _ := by
            rw [h3, ← h4, Functor.map_map]
            exact id_map _
    rw [simulateQ_bind, StateT.run_bind, map_bind, ← hadv_proj, bind_map_left]
    refine bind_congr fun p ↦ ?_
    rw [simulateQ_hitFlagImpl_eq_observeHit, bind_map_left]
    rw [sourceExactTracedVerifierImpl_run_eq, sourceSigningTracedVerifierImpl_run_eq,
      Functor.map_map, bind_map_left]
    rw [simulateQ_bind, StateT.run_bind, map_bind]
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    refine bind_congr fun q ↦ ?_
    simp [sourceGlobalExactExecutionResult, GameOutcome.won, Prod.map, sourceExactSigningProjection]
  rw [hobs, prEvent_map]
  rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_eq_tsum_ite]
  refine tsum_congr fun x ↦ ?_
  simp only [prEvent_pure, mul_ite, mul_one, mul_zero, sourceGlobalExactProgramResult]

/-! ## Causal invariants outside the active range -/

/-- No chain value at any inactive leaf has been revealed in the causal state. -/
def UnrevealedOutside (r : LeafRange) (s : GlobalCausalHashState) : Prop :=
  ∀ (c : ChainIndex) (e : LeafIndex) (d : Digit), ¬ActiveLeaf r e → s.revealed (c, e, d) = none

/-- No pruned chain/leaf input that was populated in `left.cache` has entered `s.cache`. -/
def CacheNoneOnPrunedChain (r : LeafRange) (left : ProgrammedGlobalChainKeygenView)
    (s : GlobalCausalHashState) : Prop :=
  ∀ x, PrunedChainOrLeaf r left.secretKey.parameter x → left.cache x ≠ none → s.cache x = none

theorem unrevealedOutside_initial (r : LeafRange) (view : ProgrammedGlobalChainKeygenView) :
    UnrevealedOutside r (globalFilteredCausalKeygenState view) :=
  fun _ _ _ _ ↦ rfl

theorem not_merkleHashInput_of_prunedChainOrLeaf (r : LeafRange) (P : PublicParameter) (x : HashInput)
    (h : PrunedChainOrLeaf r P x) : ¬MerkleHashInput P x := by
  rintro ⟨domain, hret, hat⟩
  rcases h with ⟨e, ch, st, v, -, rfl⟩ | ⟨e, ep, -, rfl⟩
  · unfold Concrete.CacheView.keyChainInput at hat
    have hd := ((atHashAddress_tweakableHashInput_iff P domain _ _).1 hat).1
    rw [← hd] at hret
    simp [ChainKey.chainDomain, HashDomain.Retained] at hret
  · unfold Concrete.CacheView.keyLeafInput at hat
    have hd := ((atHashAddress_tweakableHashInput_iff P domain _ _).1 hat).1
    rw [← hd] at hret
    simp [ChainKey.leafDomain, HashDomain.Retained] at hret

theorem cacheNoneOnPrunedChain_initial (r : LeafRange)
    (left : ProgrammedGlobalChainKeygenView) (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen) :
    CacheNoneOnPrunedChain r left (globalFilteredCausalKeygenState right.1.1) := by
  intro x hpl _
  have hparam := programmedGlobal_secretKey_parameter_eq left right hrel hleftSupport hrightSupport
  unfold globalFilteredCausalKeygenState
  simp only [QueryCache.ofFn_apply]
  rw [hparam, ite_eq_right (not_merkleHashInput_of_prunedChainOrLeaf r left.secretKey.parameter x hpl)]

theorem prunedChainOrLeaf_encodingInputLeafIndex?_none (r : LeafRange)
    (P : PublicParameter) (root : Digest) (x : HashInput) (h : PrunedChainOrLeaf r P x) :
    encodingInputLeafIndex? P root x = none := by
  cases he : encodingInputLeafIndex? P root x with
  | none => rfl
  | some leafIndex =>
      obtain ⟨input, hinput⟩ :=
        exists_encodingInput_of_encodingInputLeafIndex?_eq_some P root x leafIndex he
      rw [← hinput] at h
      exact (not_prunedChainOrLeaf_encodingInput r P root leafIndex input h).elim

set_option backward.isDefEq.respectTransparency false in
theorem firstLaneHazardInput_of_prunedChainOrLeaf (r : LeafRange)
    (P : PublicParameter) (root : Digest) (x : HashInput) (h : PrunedChainOrLeaf r P x) :
    FirstLaneHazardInput P root x := by
  rcases h with ⟨e, ch, st, v, -, rfl⟩ | ⟨e, ep, -, rfl⟩
  · right; left
    rw [globalChainInputProbe?_keyChainInput]; rfl
  · right; right
    rw [globalLeafInputData?_leafInput]; rfl

set_option backward.isDefEq.respectTransparency false in
/-- On a pruned chain/leaf query that was populated in `left.cache`, under `UnrevealedOutside` and
`CacheNoneOnPrunedChain`, the causal plan is `.probeThenFresh index target` with `index` hidden
and `right.1.2 index = target`. -/
theorem prunedHit_plan_probeThenFresh (r : LeafRange)
    (left : ProgrammedGlobalChainKeygenView) (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen)
    (s : GlobalCausalHashState) (x : HashInput)
    (hunrev : UnrevealedOutside r s)
    (hnone : CacheNoneOnPrunedChain r left s)
    (hpl : PrunedChainOrLeaf r left.secretKey.parameter x)
    (hcache : left.cache x ≠ none) :
    ∃ (index : GlobalChainValueIndex) (target : Digest),
      globalFilteredCausalAttackerHashPlan right.1.1.secretKey x s =
        .probeThenFresh index target ∧
      s.revealed index = none ∧
      right.1.2 index = target := by
  have hparam := programmedGlobal_secretKey_parameter_eq left right hrel hleftSupport hrightSupport
  have hsc : s.cache x = none := hnone x hpl hcache
  rcases hpl with ⟨e, ch, st, v, hne, rfl⟩ | ⟨e, ep, hne, rfl⟩
  · refine ⟨(ch, e, chainStepDigit st), v, ?_, hunrev ch e _ hne, ?_⟩
    · have hprobe : globalChainInputProbe? right.1.1.secretKey.parameter
          (Concrete.CacheView.keyChainInput left.secretKey.parameter e ch st v) =
          some ((ch, e, chainStepDigit st), v) := by
        rw [hparam, globalChainInputProbe?_keyChainInput]
      unfold globalFilteredCausalAttackerHashPlan
      rw [hsc, hprobe]; dsimp only
      unfold globalFilteredCausalUncachedAttackerHashPlan
      dsimp only
      rw [hunrev ch e _ hne]
      have hlt : (chainStepDigit st).val + 1 < chainLength := (chainStepNextDigit st).isLt
      simp [hlt]
    · by_contra hmiss
      exact hcache (programmedGlobal_left_cache_chainInput_eq_none_of_probe_miss
        left right hrel hleftSupport _ (ch, e, chainStepDigit st) v
        (by rw [globalChainInputProbe?_keyChainInput]) hmiss)
  · have hprobeNone : globalChainInputProbe? right.1.1.secretKey.parameter
        (Concrete.CacheView.keyLeafInput left.secretKey.parameter e ep) = none := by
      rw [hparam, globalChainInputProbe?_keyLeafInput]
    have hleafData : globalLeafInputData? right.1.1.secretKey.parameter
        (Concrete.CacheView.keyLeafInput left.secretKey.parameter e ep) = some ⟨e, ep⟩ := by
      rw [hparam, globalLeafInputData?_leafInput]
    have hex : ∃ c : ChainIndex, s.revealed (c, e, chainEndpointDigit) = none :=
      ⟨⟨0, by decide⟩, hunrev ⟨0, by decide⟩ e _ hne⟩
    have hhidden_some : ∃ index target,
        globalHiddenLeafProbe? s e ep = some (index, target) := by
      unfold globalHiddenLeafProbe?
      rw [dite_eq_left hex]
      exact ⟨_, _, rfl⟩
    obtain ⟨index, target, hp⟩ := hhidden_some
    obtain ⟨c, rfl, rfl, hrev⟩ := globalHiddenLeafProbe?_eq_some s e ep index target hp
    refine ⟨(c, e, chainEndpointDigit), ep c, ?_, hrev, ?_⟩
    · unfold globalFilteredCausalAttackerHashPlan
      rw [hsc, hprobeNone]; dsimp only
      unfold globalFilteredCausalUncachedAttackerHashPlan globalFilteredCausalLeafHashPlan
      rw [hleafData]; dsimp only
      rw [hp]
    · by_contra hmiss
      exact hcache (programmedGlobal_left_leaf_cache_none_of_endpoint_miss
        left right hrel hleftSupport e ep c hmiss)

/-- Preservation of `UnrevealedOutside` and `CacheNoneOnPrunedChain` across a single
`globalCausalAttackerHashQueryFromHigh` step when `x` is not a pruned-hit input. -/
theorem causalHashQuery_preserves_invariants (r : LeafRange)
    (left : ProgrammedGlobalChainKeygenView) (right : KeygenViewWithBaseHigh)
    (s : GlobalCausalHashState) (x : HashInput)
    (hunrev : UnrevealedOutside r s)
    (hnone : CacheNoneOnPrunedChain r left s)
    (hnohit : ¬(PrunedChainOrLeaf r left.secretKey.parameter x ∧ left.cache x ≠ none))
    (res : (HashOutput × GlobalCausalHashState) ×
      RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hres : res ∈ support ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
      ((globalCausalAttackerHashQueryFromHigh (globalChainValueHighTableOfEdges right.2)
        right.1.1.secretKey x).run s)).run)) :
    UnrevealedOutside r res.1.2 ∧ CacheNoneOnPrunedChain r left res.1.2 := by
  have hcache_upd : ∀ (c' : QueryCache HashSpec),
      (∀ y, y ≠ x → c' y = s.cache y) →
      CacheNoneOnPrunedChain r left { s with cache := c' } := by
    intro c' hc' y hpl hy
    have hne : y ≠ x := fun hxy ↦ hnohit (hxy ▸ ⟨hpl, hy⟩)
    rw [hc' y hne]
    exact hnone y hpl hy
  have hhash_step : ∀ (rec : GlobalCausalHashState),
      rec.cache = s.cache → rec.revealed = s.revealed →
      ∀ (r' : (HashOutput × GlobalCausalHashState) ×
        RevealProbeOracleSimulation.ActionTrace GlobalChainValueIndex),
        r' ∈ support ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
          ((globalCausalHashQuery x).run rec)).run) →
        UnrevealedOutside r r'.1.2 ∧ CacheNoneOnPrunedChain r left r'.1.2 := by
    intro rec hrc hrr r' hr'
    rw [globalCausalHashQuery_run, simulateQ_map, WriterT.run_map, support_map] at hr'
    obtain ⟨⟨raw, tr⟩, hraw, rfl⟩ := hr'
    rw [RevealProbeOracleSimulation.simulate_eagerTrace_liftProbComp, support_map] at hraw
    obtain ⟨raw', hraw', hraw_eq⟩ := hraw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hraw_eq
    refine ⟨fun c e d hne ↦ by dsimp only [GlobalCausalHashState.setCache]; rw [hrr]; exact hunrev c e d hne, ?_⟩
    intro y hpl hy
    have hne : y ≠ x := fun hxy ↦ hnohit (hxy ▸ ⟨hpl, hy⟩)
    dsimp only [GlobalCausalHashState.setCache]
    have hcache_ne : raw'.2 y = rec.cache y := by
      have hoq : Bridge.OnlyQueries (fun z ↦ z = x)
          (liftM (HashSpec.query x) : OracleComp HashSpec HashOutput) :=
        Bridge.OnlyQueries.query (S := fun z ↦ z = x) x rfl _ fun _ ↦ .pure _
      have hraw'' : raw' ∈ support ((simulateQ randomOracle
          (liftM (HashSpec.query x) : OracleComp HashSpec HashOutput)).run rec.cache) := by
        simpa [simulateQ_spec_query] using hraw'
      exact onlyQueries_support_cache hoq hraw'' y hne
    rw [hcache_ne, hrc]
    exact hnone y hpl hy
  rw [globalCausalAttackerHashQueryFromHigh_run] at hres
  dsimp only at hres
  cases hplan : globalFilteredCausalAttackerHashPlan right.1.1.secretKey x s with
  | cached output =>
      rw [hplan, simulateQ_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at hres
      subst hres
      exact ⟨fun c e d hne ↦ by dsimp only; rw [globalCausalRecordedState_revealed]; exact hunrev c e d hne,
        fun y hpl hy ↦ by dsimp only; rw [globalCausalRecordedState_cache]; exact hnone y hpl hy⟩
  | redirect output =>
      rw [hplan, simulateQ_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at hres
      subst hres
      refine ⟨fun c e d hne ↦ by
        dsimp only; rw [globalFilteredCausalRedirectResultState_revealed]; exact hunrev c e d hne, ?_⟩
      intro y hpl hy
      have hne : y ≠ x := fun hxy ↦ hnohit (hxy ▸ ⟨hpl, hy⟩)
      dsimp only [globalFilteredCausalRedirectResultState, GlobalCausalHashState.setCache]
      rw [QueryCache.cacheQuery_of_ne _ _ hne, globalCausalRecordedState_cache]
      exact hnone y hpl hy
  | probeThenFresh index target =>
      rw [hplan, simulateQ_bind, WriterT.run_bind', mem_support_bind_iff] at hres
      obtain ⟨_, _, hres2⟩ := hres
      rw [support_map] at hres2
      obtain ⟨r', hr', rfl⟩ := hres2
      exact hhash_step _ (globalCausalRecordedState_cache _ _ _)
        (globalCausalRecordedState_revealed _ _ _) r' hr'
  | fresh =>
      rw [hplan] at hres
      exact hhash_step _ (globalCausalRecordedState_cache _ _ _)
        (globalCausalRecordedState_revealed _ _ _) res hres
  | reveal index =>
      rw [hplan] at hres
      -- `.reveal index` only fires when `s.revealed (index.1, index.2.1, d) = some target`!
      -- By `hunrev`, `index.2.1` MUST be an active leaf!
      have hactive_idx : ActiveLeaf r index.2.1 := by
        by_contra hne
        unfold globalFilteredCausalAttackerHashPlan at hplan
        cases hc : s.cache x with
        | some _ => rw [hc] at hplan; cases hplan
        | none =>
          rw [hc] at hplan; dsimp only at hplan
          cases hp : globalChainInputProbe? right.1.1.secretKey.parameter x with
          | none =>
              rw [hp] at hplan
              dsimp only [globalFilteredCausalUncachedAttackerHashPlan,
                globalFilteredCausalLeafHashPlan] at hplan
              cases hd : globalLeafInputData? right.1.1.secretKey.parameter x with
              | none => rw [hd] at hplan; cases hplan
              | some data =>
                  rw [hd] at hplan; dsimp only at hplan
                  cases hh : globalHiddenLeafProbe? s data.leafIndex data.endpoints with
                  | some _ => rw [hh] at hplan; cases hplan
                  | none =>
                      rw [hh] at hplan; dsimp only at hplan
                      split_ifs at hplan
                      · cases hk : s.keygenCache
                            (keygenKeyLeafTargetInput right.1.1.secretKey s.keygenCache x) <;>
                          (rw [hk] at hplan; cases hplan)
          | some p =>
              rw [hp] at hplan
              dsimp only [globalFilteredCausalUncachedAttackerHashPlan] at hplan
              cases hr : s.revealed p.1 with
              | none =>
                  rw [hr] at hplan; dsimp only at hplan
                  split_ifs at hplan
              | some val =>
                  rw [hr] at hplan; dsimp only at hplan
                  split_ifs at hplan
                  cases hplan
                  have := hunrev p.1.1 p.1.2.1 p.1.2.2 hne
                  rw [this] at hr; cases hr
      unfold globalCausalRevealHashQueryFromHigh at hres
      rw [simulateQ_bind, WriterT.run_bind', mem_support_bind_iff] at hres
      obtain ⟨p1, _, hres2⟩ := hres
      rw [support_map] at hres2
      obtain ⟨p2, hp2, rfl⟩ := hres2
      rw [simulateQ_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at hp2
      subst hp2
      refine ⟨?_, ?_⟩
      · intro c e d hne_e
        have hidx_ne : (c, e, d) ≠ index := fun heq ↦ hne_e (by
          have : e = index.2.1 := congrArg (fun z : GlobalChainValueIndex ↦ z.2.1) heq
          rwa [this])
        dsimp only [Prod.map, id_eq]
        unfold globalFilteredCausalRevealResultState
        dsimp only
        rw [Function.update_of_ne hidx_ne]
        exact hunrev c e d hne_e
      · intro y hpl hy
        have hne : y ≠ x := fun hxy ↦ hnohit (hxy ▸ ⟨hpl, hy⟩)
        dsimp only [Prod.map, id_eq]
        unfold globalFilteredCausalRevealResultState
        dsimp only
        rw [QueryCache.cacheQuery_of_ne _ _ hne]
        exact hnone y hpl hy

/-- `globalSignatureRevealResult` only reveals indices at `key`, leaving all other leaves intact. -/
theorem globalSignatureRevealResult_revealed_of_ne
    (table : GlobalChainValueIndex → Digest) (key : ChainKey) (encoding : ChainIndex → Digit)
    (chains : List ChainIndex) (signature : Signature) (state : GlobalCausalHashState)
    (c : ChainIndex) (e : LeafIndex) (d : Digit) (hne : e ≠ key) :
    (globalSignatureRevealResult table key encoding chains signature state).2.revealed (c, e, d) =
      state.revealed (c, e, d) := by
  induction chains generalizing signature state with
  | nil => rfl
  | cons chain chains ih =>
      rw [globalSignatureRevealResult, ih]
      have hidx_ne : (c, e, d) ≠ (chain, key, encoding chain) := fun heq ↦
        hne (congrArg (fun z : GlobalChainValueIndex ↦ z.2.1) heq)
      simp [GlobalCausalHashState.recordReveal, Function.update_of_ne hidx_ne]

private theorem globalFirstLaneOracleExecution_inl (keyView : ProgrammedGlobalChainKeygenView)
    (edgeHigh : GlobalChainEdgeIndex → Residual) (n : Nat) (s : GlobalCausalHashState) :
    globalFirstLaneOracleExecution keyView edgeHigh (.inl n) s =
      (FirstLaneOracleSimulation.uniformQuery n >>= fun output ↦ pure (output, s)) := rfl

private theorem globalFirstLaneOracleExecution_inr (keyView : ProgrammedGlobalChainKeygenView)
    (edgeHigh : GlobalChainEdgeIndex → Residual) (x : HashInput) (s : GlobalCausalHashState) :
    globalFirstLaneOracleExecution keyView edgeHigh (.inr x) s =
      globalFirstLaneAttackerHashQueryFromHighRun (globalChainValueHighTableOfEdges edgeHigh)
        keyView.secretKey x s := rfl

private theorem globalFirstLaneExactTracedVerifierImpl_run (keyView : ProgrammedGlobalChainKeygenView)
    (edgeHigh : GlobalChainEdgeIndex → Residual) (input : OracleWorld.Domain)
    (fs : GlobalHighDirectTracedState) :
    (globalFirstLaneExactTracedVerifierImpl keyView edgeHigh input).run fs =
      (fun result ↦ (result.1, fs.withCausalState result.2)) <$>
        globalFirstLaneOracleExecution keyView edgeHigh input fs.causalState := rfl

private theorem globalFirstLaneExactTracedMappedAdversaryImpl_run_inl
    (keyView : ProgrammedGlobalChainKeygenView) (edgeHigh : GlobalChainEdgeIndex → Residual)
    (w : OracleWorld.Domain) (fs : GlobalHighDirectTracedState) :
    (globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh (.inl w)).run fs =
      (fun result ↦ (result.1, globalExactTracedNextState keyView (.inl w) fs result.1 result.2)) <$>
        globalFirstLaneOracleExecution keyView edgeHigh w fs.causalState := rfl

private theorem globalFirstLaneExactTracedMappedAdversaryImpl_run_inr
    (keyView : ProgrammedGlobalChainKeygenView) (edgeHigh : GlobalChainEdgeIndex → Residual)
    (req : SignRequest) (fs : GlobalHighDirectTracedState) :
    (globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh (.inr req)).run fs =
      (fun result ↦ (result.1, globalExactTracedNextState keyView (.inr req) fs result.1 result.2)) <$>
        globalFirstLaneSigningQuery keyView req fs.causalState := rfl

/-- Preservation of `UnrevealedOutside` and `CacheNoneOnPrunedChain` across a single
`globalFirstLaneOracleExecution` step when `input` is not a pruned-hit hash query. -/
theorem firstLaneOracleExecution_preserves_invariants (r : LeafRange)
    (left : ProgrammedGlobalChainKeygenView) (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen)
    (s : GlobalCausalHashState) (input : OracleWorld.Domain)
    (hunrev : UnrevealedOutside r s)
    (hnone : CacheNoneOnPrunedChain r left s)
    (hnohit : ¬prunedHitPred r left.secretKey.parameter left.cache input)
    (res : (OracleWorld.Range input × GlobalCausalHashState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hres : res ∈ support ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
      (globalFirstLaneOracleExecution right.1.1 right.2 input s)).run)) :
    UnrevealedOutside r res.1.2 ∧ CacheNoneOnPrunedChain r left res.1.2 := by
  have hparam := programmedGlobal_secretKey_parameter_eq left right hrel hleftSupport hrightSupport
  cases input with
  | inl n =>
      rw [globalFirstLaneOracleExecution_inl] at hres
      rw [simulateQ_bind, WriterT.run_bind', mem_support_bind_iff] at hres
      obtain ⟨_, _, h2⟩ := hres
      rw [support_map] at h2
      obtain ⟨p2, hp2, rfl⟩ := h2
      rw [simulateQ_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at hp2
      subst hp2
      exact ⟨hunrev, hnone⟩
  | inr x =>
      rw [globalFirstLaneOracleExecution_inr] at hres
      cases henc : encodingInputLeafIndex? right.1.1.secretKey.parameter right.1.1.secretKey.root x with
      | some leafIndex =>
          rw [globalFirstLaneAttackerHashQueryFromHighRun_eq_some _ _ _ _ _ henc] at hres
          obtain ⟨inp, rfl⟩ :=
            exists_encodingInput_of_encodingInputLeafIndex?_eq_some _ _ _ _ henc
          cases hc : s.cache (Concrete.CacheView.encodingInput right.1.1.secretKey.parameter
              right.1.1.secretKey.root leafIndex inp) with
          | some out =>
              rw [globalFirstLaneAttackerHashQueryAtLeafIndex_eq_cached _ _ _ _ _ hc,
                simulateQ_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at hres
              subst hres
              exact ⟨fun c e d hne ↦ by
                  dsimp only; rw [globalCausalRecordedState_revealed]; exact hunrev c e d hne,
                fun y hpl hy ↦ by
                  dsimp only; rw [globalCausalRecordedState_cache]; exact hnone y hpl hy⟩
          | none =>
              rw [globalFirstLaneAttackerHashQueryAtLeafIndex_eq_fresh _ _ _ _ hc] at hres
              unfold globalFirstLaneFreshEncodingQuery at hres
              rw [simulateQ_bind, WriterT.run_bind', mem_support_bind_iff] at hres
              obtain ⟨_, _, h2⟩ := hres
              rw [support_map] at h2
              obtain ⟨p2, hp2, rfl⟩ := h2
              rw [simulateQ_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at hp2
              subst hp2
              refine ⟨fun c e d hne ↦ by
                dsimp only [Prod.map, id_eq, GlobalCausalHashState.setCache]
                rw [globalCausalRecordedState_revealed]; exact hunrev c e d hne, ?_⟩
              intro y hpl hy
              have hne : y ≠ Concrete.CacheView.encodingInput right.1.1.secretKey.parameter
                  right.1.1.secretKey.root leafIndex inp := fun hxy ↦ by
                rw [hxy, hparam] at hpl
                exact not_prunedChainOrLeaf_encodingInput r _ _ _ _ hpl
              dsimp only [Prod.map, id_eq, GlobalCausalHashState.setCache]
              rw [QueryCache.cacheQuery_of_ne _ _ hne, globalCausalRecordedState_cache]
              exact hnone y hpl hy
      | none =>
          rw [globalFirstLaneAttackerHashQueryFromHighRun_eq_none _ _ _ _ henc] at hres
          have herase := simulate_globalFirstLaneEagerTrace_chainProjection right.1.2
            (globalFirstLaneLiftRevealProbe
              ((globalCausalAttackerHashQueryFromHigh
                (globalChainValueHighTableOfEdges right.2) right.1.1.secretKey x).run s))
          rw [globalFirstLaneErase_liftRevealProbe] at herase
          have hmem : (res.1, res.2.chainActions) ∈ support
              ((simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
                ((globalCausalAttackerHashQueryFromHigh
                  (globalChainValueHighTableOfEdges right.2) right.1.1.secretKey x).run s)).run) := by
            rw [← herase, support_map]
            exact ⟨res, hres, rfl⟩
          exact causalHashQuery_preserves_invariants r left right
            s x hunrev hnone hnohit (res.1, res.2.chainActions) hmem

/-- Preservation of `UnrevealedOutside` and `CacheNoneOnPrunedChain` across a signing query on an
active leaf. -/
theorem firstLaneSigningQuery_preserves_invariants (r : LeafRange)
    (left : ProgrammedGlobalChainKeygenView) (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen)
    (request : SignRequest) (hact : ActiveLeaf r request.leafIndex) :
    ∀ (s : GlobalCausalHashState)
      (res : (Option Signature × GlobalCausalHashState) ×
        FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex),
      UnrevealedOutside r s →
      CacheNoneOnPrunedChain r left s →
      res ∈ support ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
        (globalFirstLaneSigningQuery right.1.1 request s)).run) →
      UnrevealedOutside r res.1.2 ∧ CacheNoneOnPrunedChain r left res.1.2 := by
  have hparam := programmedGlobal_secretKey_parameter_eq left right hrel hleftSupport hrightSupport
  have hattempt : ∀ (rnd : Randomness) (s : GlobalCausalHashState)
      (res : (Option Signature × GlobalCausalHashState) ×
        FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex),
      UnrevealedOutside r s → CacheNoneOnPrunedChain r left s →
      res ∈ support ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
        (globalFirstLaneSigningAttempt right.1.1 request rnd s)).run) →
      UnrevealedOutside r res.1.2 ∧ CacheNoneOnPrunedChain r left res.1.2 := by
    intro rnd s res hunrev hnone hres
    unfold globalFirstLaneSigningAttempt at hres
    rw [simulateQ_bind, WriterT.run_bind', mem_support_bind_iff] at hres
    obtain ⟨enc, henc, hrest⟩ := hres
    -- Encoding hash query only updates cache at `encodingInput` and leaves `revealed` unchanged.
    have henc_inv : UnrevealedOutside r enc.1.2 ∧ CacheNoneOnPrunedChain r left enc.1.2 := by
      unfold globalFirstLaneEncodingHashQuery at henc
      dsimp only at henc
      cases hc : s.cache (Concrete.CacheView.encodingInput right.1.1.secretKey.parameter
          right.1.1.secretKey.root request.leafIndex (request.message, rnd)) with
      | some out =>
          rw [hc, simulateQ_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at henc
          subst henc; exact ⟨hunrev, hnone⟩
      | none =>
          rw [hc] at henc
          unfold globalFirstLaneFreshEncodingQuery at henc
          rw [simulateQ_bind, WriterT.run_bind', mem_support_bind_iff] at henc
          obtain ⟨_, _, h2⟩ := henc
          rw [support_map] at h2
          obtain ⟨p2, hp2, rfl⟩ := h2
          rw [simulateQ_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at hp2
          subst hp2
          refine ⟨hunrev, fun y hpl hy ↦ ?_⟩
          have hne : y ≠ Concrete.CacheView.encodingInput right.1.1.secretKey.parameter
              right.1.1.secretKey.root request.leafIndex (request.message, rnd) := fun hxy ↦ by
            rw [hxy, hparam] at hpl
            exact not_prunedChainOrLeaf_encodingInput r _ _ _ _ hpl
          dsimp only [Prod.map, id_eq, GlobalCausalHashState.setCache]
          rw [QueryCache.cacheQuery_of_ne _ _ hne]
          exact hnone y hpl hy
    rw [support_map] at hrest
    obtain ⟨r2, hr2, rfl⟩ := hrest
    cases hdec : TargetSum.decodeDigest (truncateHash enc.1.1) with
    | none =>
        rw [hdec, simulateQ_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at hr2
        subst hr2; exact henc_inv
    | some encoding =>
        rw [hdec, simulateQ_bind, WriterT.run_bind', mem_support_bind_iff] at hr2
        obtain ⟨rev, hrev, hfin⟩ := hr2
        rw [support_map] at hfin
        obtain ⟨pfin, hpfin, rfl⟩ := hfin
        rw [simulateQ_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at hpfin
        subst hpfin
        have herase := simulate_globalFirstLaneEagerTrace_chainProjection right.1.2
          (globalFirstLaneLiftRevealProbe
            ((revealGlobalSignature request encoding
              (Concrete.CacheReplay.signWithEncoding right.1.1.cache right.1.1.secretKey
                request.leafIndex rnd encoding)).run enc.1.2))
        rw [globalFirstLaneErase_liftRevealProbe,
          simulate_eagerTrace_revealGlobalSignature] at herase
        have hmem : (rev.1, rev.2.chainActions) ∈ support
            (pure (globalSignatureFullRevealResult right.1.2 request encoding
              (Concrete.CacheReplay.signWithEncoding right.1.1.cache right.1.1.secretKey
                request.leafIndex rnd encoding) enc.1.2,
              globalSignatureFullRevealTrace right.1.2 request encoding) :
              ProbComp _) := by
          rw [← herase, support_map]
          exact ⟨rev, hrev, rfl⟩
        rw [support_pure, Set.mem_singleton_iff] at hmem
        have hrev_eq : rev.1 = globalSignatureFullRevealResult right.1.2 request encoding
            (Concrete.CacheReplay.signWithEncoding right.1.1.cache right.1.1.secretKey
              request.leafIndex rnd encoding) enc.1.2 := congrArg Prod.fst hmem
        rw [hrev_eq]
        refine ⟨fun c e d hne ↦ ?_, fun y hpl hy ↦ ?_⟩
        · have he_ne : e ≠ request.leafIndex := fun heq ↦ hne (heq ▸ hact)
          dsimp only [Prod.map, id_eq]
          rw [globalSignatureFullRevealResult, globalSignatureRevealResult_revealed_of_ne
            _ _ _ _ _ _ c e d he_ne]
          exact henc_inv.1 c e d hne
        · dsimp only [Prod.map, id_eq]
          rw [globalSignatureFullRevealResult, globalSignatureRevealResult_cache]
          exact henc_inv.2 y hpl hy
  have hloop : ∀ (attempts trial : Nat) (base : Randomness) (s : GlobalCausalHashState)
      (res : (Option Signature × GlobalCausalHashState) ×
        FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex),
      UnrevealedOutside r s → CacheNoneOnPrunedChain r left s →
      res ∈ support ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
        (globalFirstLaneSignBoundedAttempts right.1.1 request base attempts trial s)).run) →
      UnrevealedOutside r res.1.2 ∧ CacheNoneOnPrunedChain r left res.1.2 := by
    intro attempts
    induction attempts with
    | zero =>
        intro trial base s res hunrev hnone hres
        unfold globalFirstLaneSignBoundedAttempts at hres
        rw [simulateQ_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at hres
        subst hres; exact ⟨hunrev, hnone⟩
    | succ attempts ih =>
        intro trial base s res hunrev hnone hres
        unfold globalFirstLaneSignBoundedAttempts at hres
        rw [simulateQ_bind, WriterT.run_bind', mem_support_bind_iff] at hres
        obtain ⟨a1, ha1, hrest⟩ := hres
        have h1 := hattempt _ s a1 hunrev hnone ha1
        rw [support_map] at hrest
        obtain ⟨a2, ha2, rfl⟩ := hrest
        cases hopt : a1.1.1 with
        | some sig =>
            rw [hopt, simulateQ_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at ha2
            subst ha2; exact h1
        | none =>
            rw [hopt] at ha2
            exact ih (trial + 1) base a1.1.2 a2 h1.1 h1.2 ha2
  intro s res hunrev hnone hres
  unfold globalFirstLaneSigningQuery at hres
  rw [simulateQ_bind, WriterT.run_bind', mem_support_bind_iff] at hres
  obtain ⟨base, _, hrest⟩ := hres
  rw [support_map] at hrest
  obtain ⟨r2, hr2, rfl⟩ := hrest
  exact hloop signingAttemptLimit 0 base.1 s r2 hunrev hnone hr2

/-! ## Forced `CombinedHit` on a pruned-hit hash query -/

private theorem globalHighMonitoredMappedAdversaryImpl_run_hash
    (right : KeygenViewWithBaseHigh) (x : HashInput) (highState : GlobalMonitoredTracedState) :
    (globalHighMonitoredMappedAdversaryImpl right (.inl (.inr x))).run highState =
      (fun raw : (OracleWorld + SigningSpec).Range (.inl (.inr x)) × GlobalMonitoredCausalState ↦
        (raw.1, (raw.2, highState.2 ++ attackerActionFragment (.inl (.inr x)) raw.1))) <$>
      (globalMonitoredCausalResult highState.1 <$>
        (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
          ((globalCausalAttackerHashQueryFromHigh (globalChainValueHighTableOfEdges right.2)
            right.1.1.secretKey x).run highState.1.causal)).run) := by
  unfold globalHighMonitoredMappedAdversaryImpl actionTracedStateImpl
    globalHighMonitoredBaseMappedAdversaryImpl monitorGlobalCausalTrace
  simp only [StateT.run_mk, map_eq_bind_pure_comp, Function.comp_def]
  rfl

private theorem globalHighMonitoredVerifierImpl_run_hash
    (right : KeygenViewWithBaseHigh) (x : HashInput) (highState : GlobalMonitoredTracedState) :
    (globalHighMonitoredVerifierImpl right (.inr x)).run highState =
      (fun raw : OracleWorld.Range (.inr x) × GlobalMonitoredCausalState ↦ (raw.1, (raw.2, highState.2))) <$>
      (globalMonitoredCausalResult highState.1 <$>
        (simulateQ (RevealProbeOracleSimulation.eagerTraceImpl right.1.2)
          ((globalCausalAttackerHashQueryFromHigh (globalChainValueHighTableOfEdges right.2)
            right.1.1.secretKey x).run highState.1.causal)).run) := rfl

private theorem globalFirstLaneExactTracedDetailedExecution_run
    (adversary : Adversary) (keyView : ProgrammedGlobalChainKeygenView)
    (edgeHigh : GlobalChainEdgeIndex → Residual) (initial : GlobalHighDirectTracedState) :
    (globalFirstLaneExactTracedDetailedExecution adversary keyView edgeHigh).run initial =
      (do
        let result ← (simulateQ (globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh)
          (adversary.main keyView.publicKey)).run initial
        let verified ← (simulateQ (globalFirstLaneExactTracedVerifierImpl keyView edgeHigh)
          (Concrete.scheme.verify keyView.publicKey result.1.leafIndex result.1.message
            result.1.signature)).run result.2
        pure ((result.1, verified.1),
          firstLaneAppendVerificationState keyView.secretKey result.1 result.2 verified.2)) := rfl

private theorem exists_highResult_of_firstLane_action
    (keyView : ProgrammedGlobalChainKeygenView) (base : GlobalChainValueIndex → Digest)
    (edgeHigh : GlobalChainEdgeIndex → Residual)
    (input : (OracleWorld + SigningSpec).Domain)
    (firstLaneState : GlobalHighDirectTracedState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (firstLaneResult : ((OracleWorld + SigningSpec).Range input × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hmem : firstLaneResult ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl base)
        ((globalFirstLaneExactTracedMappedAdversaryImpl keyView edgeHigh input).run
          firstLaneState)).run)) :
    ∃ highResult ∈ support
      ((globalHighMonitoredMappedAdversaryImpl ((keyView, base), edgeHigh) input).run
        (globalStateOfFirstLane firstLaneState trace)),
      GlobalFirstLaneProjectionFacts trace highResult firstLaneResult := by
  let highState := globalStateOfFirstLane firstLaneState trace
  have hmap := map_globalHighMonitored_action_eq_firstLane keyView base edgeHigh input highState
  have hst : GlobalHighDirectTracedState.mk highState.1.causal highState.2 = firstLaneState := by
    cases firstLaneState; rfl
  rw [hst] at hmap
  have hproj_mem : globalFirstLaneExactFullProjection highState.1.trace firstLaneResult ∈
      support ((fun result ↦ ((result.1, GlobalHighDirectTracedState.mk
        result.2.1.causal result.2.2), result.2.1.trace)) <$>
          (globalHighMonitoredMappedAdversaryImpl ((keyView, base), edgeHigh) input).run highState) := by
    rw [hmap, support_map]
    exact ⟨firstLaneResult, hmem, rfl⟩
  rw [support_map] at hproj_mem
  obtain ⟨highResult, hhigh_mem, hproj_eq⟩ := hproj_mem
  exact ⟨highResult, hhigh_mem, GlobalFirstLaneProjectionFacts.of_projection trace highResult
    firstLaneResult (by simpa [highState, globalStateOfFirstLane] using hproj_eq)⟩

private theorem exists_highResult_of_firstLane_verifier
    (keyView : ProgrammedGlobalChainKeygenView) (base : GlobalChainValueIndex → Digest)
    (edgeHigh : GlobalChainEdgeIndex → Residual)
    (input : OracleWorld.Domain)
    (firstLaneState : GlobalHighDirectTracedState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (firstLaneResult : (OracleWorld.Range input × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hmem : firstLaneResult ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl base)
        ((globalFirstLaneExactTracedVerifierImpl keyView edgeHigh input).run
          firstLaneState)).run)) :
    ∃ highResult ∈ support
      ((globalHighMonitoredVerifierImpl ((keyView, base), edgeHigh) input).run
        (globalStateOfFirstLane firstLaneState trace)),
      GlobalFirstLaneProjectionFacts trace highResult firstLaneResult := by
  let highState := globalStateOfFirstLane firstLaneState trace
  have hmap := map_globalHighMonitored_verifier_action_eq_firstLane keyView base edgeHigh
    input highState
  have hst : GlobalHighDirectTracedState.mk highState.1.causal highState.2 = firstLaneState := by
    cases firstLaneState; rfl
  rw [hst] at hmap
  have hproj_mem : globalFirstLaneExactFullProjection highState.1.trace firstLaneResult ∈
      support ((fun result ↦ ((result.1, GlobalHighDirectTracedState.mk
        result.2.1.causal result.2.2), result.2.1.trace)) <$>
          (globalHighMonitoredVerifierImpl ((keyView, base), edgeHigh) input).run highState) := by
    rw [hmap, support_map]
    exact ⟨firstLaneResult, hmem, rfl⟩
  rw [support_map] at hproj_mem
  obtain ⟨highResult, hhigh_mem, hproj_eq⟩ := hproj_mem
  exact ⟨highResult, hhigh_mem, GlobalFirstLaneProjectionFacts.of_projection trace highResult
    firstLaneResult (by simpa [highState, globalStateOfFirstLane] using hproj_eq)⟩

/-- Any `firstLaneResult` in the support of a pruned-hit adversary hash query produces a
`CombinedHit` within `used + 1` hazards. -/
theorem firstLane_combinedHit_of_prunedHit_adversary (r : LeafRange) (used : Nat)
    (left : ProgrammedGlobalChainKeygenView) (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen)
    (leftState : SourceExactTracedState) (firstLaneState : GlobalHighDirectTracedState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hstate : SourceFirstLaneExactGoodStateRelation left right.1 leftState firstLaneState trace)
    (hcount : FirstLaneOracleSimulation.hazardCount trace ≤ used)
    (hunrev : UnrevealedOutside r firstLaneState.causalState)
    (hnone : CacheNoneOnPrunedChain r left firstLaneState.causalState)
    (x : HashInput)
    (hpl : PrunedChainOrLeaf r left.secretKey.parameter x)
    (hcache : left.cache x ≠ none)
    (firstLaneResult : ((OracleWorld + SigningSpec).Range (.inl (.inr x)) × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hmem : firstLaneResult ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
        ((globalFirstLaneExactTracedMappedAdversaryImpl right.1.1 right.2 (.inl (.inr x))).run
          firstLaneState)).run)) :
    FirstLaneOracleSimulation.CombinedHit right.1.2 (trace ++ firstLaneResult.2) ∧
      FirstLaneOracleSimulation.hazardCount (trace ++ firstLaneResult.2) ≤ used + 1 := by
  have hfrag : FirstLaneOracleSimulation.hazardCount firstLaneResult.2 ≤ 1 := by
    simpa [directHashActionCost] using
      FirstLaneOracleSimulation.simulate_eagerTrace_support_hazardCount_le right.1.2
        ((globalFirstLaneExactTracedMappedAdversaryImpl right.1.1 right.2 (.inl (.inr x))).run
          firstLaneState)
        (directHashActionCost (.inl (.inr x)))
        (globalFirstLaneExactTracedMappedAdversaryImpl_hazardBound right.1.1 right.2
          (.inl (.inr x)) firstLaneState)
        firstLaneResult hmem
  have htotal : FirstLaneOracleSimulation.hazardCount (trace ++ firstLaneResult.2) ≤ used + 1 := by
    rw [FirstLaneOracleSimulation.hazardCount_append]; omega
  refine ⟨?_, htotal⟩
  obtain ⟨index, target, hplan, hhidden, hhit⟩ :=
    prunedHit_plan_probeThenFresh r left right hrel hleftSupport hrightSupport
      firstLaneState.causalState x hunrev hnone hpl hcache
  let highState := globalStateOfFirstLane firstLaneState trace
  obtain ⟨monitor, hobs, _, hrev_eq, _, _⟩ := hstate.1.1
  obtain ⟨highResult, hhigh_mem, hfacts⟩ := exists_highResult_of_firstLane_action
    right.1.1 right.1.2 right.2 (.inl (.inr x)) firstLaneState trace firstLaneResult hmem
  -- Show `highResult.2.1.bad right.1.2`.
  have hbad : highResult.2.1.bad right.1.2 := by
    rw [globalHighMonitoredMappedAdversaryImpl_run_hash, support_map] at hhigh_mem
    obtain ⟨raw, hraw, rfl⟩ := hhigh_mem
    rw [support_map] at hraw
    obtain ⟨step, hstep, rfl⟩ := hraw
    rw [simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_probeThenFresh
      right.1.2 (globalChainValueHighTableOfEdges right.2) right.1.1.secretKey x
      highState.1.causal index target hplan, support_map] at hstep
    obtain ⟨raw2, _, rfl⟩ := hstep
    have hmon_hid : monitor.revealed index = none := by rw [hrev_eq]; exact hhidden
    have hrun := globalRunObserved_probe_hit_hidden right.1.2 monitor index target [] hmon_hid hhit
    unfold GlobalMonitoredCausalState.bad GlobalMonitoredCausalState.observed
      globalMonitoredCausalResult
    dsimp only
    rw [RevealProbeOracleSimulation.advanceObserved_append]
    have hobs' : RevealProbeOracleSimulation.advanceObserved right.1.2
        AdaptiveRevealMonitor.State.empty highState.1.trace = some monitor := hobs
    rw [hobs']
    exact (RevealProbeOracleSimulation.advanceObserved_eq_none_iff_runObserved_eq_true
      right.1.2 monitor _).2 hrun
  exact hfacts.combinedHit_of_bad right.1.2 hbad

/-- Same forced `CombinedHit` for a pruned-hit verifier hash query. -/
theorem firstLane_combinedHit_of_prunedHit_verifier (r : LeafRange) (used : Nat)
    (left : ProgrammedGlobalChainKeygenView) (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen)
    (leftState : SourceExactTracedState) (firstLaneState : GlobalHighDirectTracedState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hstate : SourceFirstLaneExactGoodStateRelation left right.1 leftState firstLaneState trace)
    (hcount : FirstLaneOracleSimulation.hazardCount trace ≤ used)
    (hunrev : UnrevealedOutside r firstLaneState.causalState)
    (hnone : CacheNoneOnPrunedChain r left firstLaneState.causalState)
    (x : HashInput)
    (hpl : PrunedChainOrLeaf r left.secretKey.parameter x)
    (hcache : left.cache x ≠ none)
    (firstLaneResult : (OracleWorld.Range (.inr x) × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hmem : firstLaneResult ∈ support
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
        ((globalFirstLaneExactTracedVerifierImpl right.1.1 right.2 (.inr x)).run
          firstLaneState)).run)) :
    FirstLaneOracleSimulation.CombinedHit right.1.2 (trace ++ firstLaneResult.2) ∧
      FirstLaneOracleSimulation.hazardCount (trace ++ firstLaneResult.2) ≤
        used + firstLaneHazardCost right.1.1.secretKey.parameter right.1.1.secretKey.root (.inr x) := by
  have hfrag : FirstLaneOracleSimulation.hazardCount firstLaneResult.2 ≤
      firstLaneHazardCost right.1.1.secretKey.parameter right.1.1.secretKey.root (.inr x) :=
    FirstLaneOracleSimulation.simulate_eagerTrace_support_hazardCount_le right.1.2
      ((globalFirstLaneExactTracedVerifierImpl right.1.1 right.2 (.inr x)).run firstLaneState)
      (firstLaneHazardCost right.1.1.secretKey.parameter right.1.1.secretKey.root (.inr x))
      (globalFirstLaneExactTracedVerifierImpl_hazardBound_of_input right.1.1 right.2
        (.inr x) firstLaneState)
      firstLaneResult hmem
  have htotal : FirstLaneOracleSimulation.hazardCount (trace ++ firstLaneResult.2) ≤
      used + firstLaneHazardCost right.1.1.secretKey.parameter right.1.1.secretKey.root (.inr x) := by
    rw [FirstLaneOracleSimulation.hazardCount_append]; omega
  refine ⟨?_, htotal⟩
  obtain ⟨index, target, hplan, hhidden, hhit⟩ :=
    prunedHit_plan_probeThenFresh r left right hrel hleftSupport hrightSupport
      firstLaneState.causalState x hunrev hnone hpl hcache
  let highState := globalStateOfFirstLane firstLaneState trace
  obtain ⟨monitor, hobs, _, hrev_eq, _, _⟩ := hstate.1.1
  obtain ⟨highResult, hhigh_mem, hfacts⟩ := exists_highResult_of_firstLane_verifier
    right.1.1 right.1.2 right.2 (.inr x) firstLaneState trace firstLaneResult hmem
  have hbad : highResult.2.1.bad right.1.2 := by
    rw [globalHighMonitoredVerifierImpl_run_hash, support_map] at hhigh_mem
    obtain ⟨raw, hraw, rfl⟩ := hhigh_mem
    rw [support_map] at hraw
    obtain ⟨step, hstep, rfl⟩ := hraw
    rw [simulate_eagerTrace_globalCausalAttackerHashQueryFromHigh_probeThenFresh
      right.1.2 (globalChainValueHighTableOfEdges right.2) right.1.1.secretKey x
      highState.1.causal index target hplan, support_map] at hstep
    obtain ⟨raw2, _, rfl⟩ := hstep
    have hmon_hid : monitor.revealed index = none := by rw [hrev_eq]; exact hhidden
    have hrun := globalRunObserved_probe_hit_hidden right.1.2 monitor index target [] hmon_hid hhit
    unfold GlobalMonitoredCausalState.bad GlobalMonitoredCausalState.observed
      globalMonitoredCausalResult
    dsimp only
    rw [RevealProbeOracleSimulation.advanceObserved_append]
    have hobs' : RevealProbeOracleSimulation.advanceObserved right.1.2
        AdaptiveRevealMonitor.State.empty highState.1.trace = some monitor := hobs
    rw [hobs']
    exact (RevealProbeOracleSimulation.advanceObserved_eq_none_iff_runObserved_eq_true
      right.1.2 monitor _).2 hrun
  exact hfacts.combinedHit_of_bad right.1.2 hbad

/-! ## Bounded coupling with `OnlyQueries` -/

/-- Version of `relTriple_simulateQ_bind_bounded_firstLane` that threads an `OnlyQueries P`
hypothesis to `stepCoupling`. -/
theorem relTriple_simulateQ_bind_bounded_firstLane_only
    {ι : Type _} {Index : Type _} {σ₁ : Type _} {σ₂ : Type _} {α : Type _} {β : Type _}
    {spec : OracleSpec ι}
    [Fintype Index] [DecidableEq Index]
    (table : Index → Digest)
    (P : spec.Domain → Prop)
    (leftImpl : QueryImpl spec (StateT σ₁ ProbComp))
    (rightImpl : QueryImpl spec
      (StateT σ₂ (OracleComp (FirstLaneOracleSimulation.World Index))))
    (leftFinish : α → σ₁ → ProbComp (β × σ₁))
    (rightFinish : α → σ₂ →
      OracleComp (FirstLaneOracleSimulation.World Index) (β × σ₂))
    (cost : spec.Domain → Nat)
    (stateRel : σ₁ → σ₂ → FirstLaneOracleSimulation.ActionTrace Index → Prop)
    (accounted : σ₁ → Nat → Prop)
    (Budget : OracleComp spec α → Nat → σ₁ → Prop)
    (stepBudget : ∀ (input : spec.Domain)
      (next : spec.Range input → OracleComp spec α) (fuel : Nat)
      (leftState : σ₁) (result : spec.Range input × σ₁),
      Budget (liftM (spec.query input) >>= next) fuel leftState →
      result ∈ support ((leftImpl input).run leftState) →
      cost input ≤ fuel ∧ Budget (next result.1) (fuel - cost input) result.2)
    (stepCoupling : ∀ (used : Nat) (input : spec.Domain)
      (leftState : σ₁) (rightState : σ₂)
      (trace : FirstLaneOracleSimulation.ActionTrace Index),
      P input →
      stateRel leftState rightState trace →
      FirstLaneOracleSimulation.hazardCount trace ≤ used →
      accounted leftState used →
      RelTriple ((leftImpl input).run leftState)
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          ((rightImpl input).run rightState)).run)
        (fun leftResult rightResult ↦
          (leftResult.1 = rightResult.1.1 ∧
            stateRel leftResult.2 rightResult.1.2 (trace ++ rightResult.2) ∧
            FirstLaneOracleSimulation.hazardCount (trace ++ rightResult.2) ≤ used + cost input ∧
            accounted leftResult.2 (used + cost input)) ∨
          (FirstLaneOracleSimulation.CombinedHit table (trace ++ rightResult.2) ∧
            FirstLaneOracleSimulation.hazardCount (trace ++ rightResult.2) ≤ used + cost input)))
    (countLimit hitLimit : Nat)
    (terminalCoupling : ∀ (value : α) (used fuel : Nat)
      (leftState : σ₁) (rightState : σ₂)
      (trace : FirstLaneOracleSimulation.ActionTrace Index),
      Budget (pure value) fuel leftState →
      stateRel leftState rightState trace →
      FirstLaneOracleSimulation.hazardCount trace ≤ used →
      accounted leftState used →
      used + fuel ≤ countLimit →
      RelTriple (leftFinish value leftState)
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
          (rightFinish value rightState)).run)
        (fun leftResult rightResult ↦
          (leftResult.1 = rightResult.1.1 ∧
            stateRel leftResult.2 rightResult.1.2 (trace ++ rightResult.2) ∧
            FirstLaneOracleSimulation.hazardCount (trace ++ rightResult.2) ≤ countLimit) ∨
          FirstLaneOracleSimulation.CombinedHit table
            (FirstLaneOracleSimulation.enforceHazardTrace hitLimit (trace ++ rightResult.2))))
    (used fuel : Nat)
    (computation : OracleComp spec α)
    (honly : AllQueriesSatisfy computation P)
    (leftState : σ₁) (rightState : σ₂)
    (hbudget : Budget computation fuel leftState)
    (trace : FirstLaneOracleSimulation.ActionTrace Index)
    (hstate : stateRel leftState rightState trace)
    (hcount : FirstLaneOracleSimulation.hazardCount trace ≤ used)
    (haccounted : accounted leftState used)
    (htotal : used + fuel ≤ countLimit)
    (hlimits : countLimit ≤ hitLimit) :
    RelTriple
      ((simulateQ leftImpl computation).run leftState >>= fun result ↦
        leftFinish result.1 result.2)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table) (do
        let result ← (simulateQ rightImpl computation).run rightState
        rightFinish result.1 result.2)).run)
      (fun leftResult rightResult ↦
        (leftResult.1 = rightResult.1.1 ∧
          stateRel leftResult.2 rightResult.1.2 (trace ++ rightResult.2) ∧
          FirstLaneOracleSimulation.hazardCount (trace ++ rightResult.2) ≤ countLimit) ∨
        FirstLaneOracleSimulation.CombinedHit table
          (FirstLaneOracleSimulation.enforceHazardTrace hitLimit (trace ++ rightResult.2))) := by
  induction computation using OracleComp.inductionOn generalizing leftState rightState trace used fuel with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact terminalCoupling value used fuel leftState rightState trace hbudget
        hstate hcount haccounted htotal
  | query_bind input next ih =>
      rw [allQueriesSatisfy_query_bind_iff] at honly
      obtain ⟨hP, hnext_only⟩ := honly
      simp only [StateT.run_bind, simulateQ_bind, WriterT.run_bind',
        simulateQ_spec_query, bind_assoc]
      apply relTriple_bind (relTriple_with_support
        (stepCoupling used input leftState rightState trace hP hstate hcount haccounted))
      intro headLeft headRight hhead
      have hnextBudget := stepBudget input next fuel leftState headLeft hbudget hhead.2.1
      rcases hhead.1 with hgood | hhit
      · obtain ⟨hvalue, hnextState, hnextCount, hnextAccounted⟩ := hgood
        have hnextBudget' : Budget (next headRight.1.1) (fuel - cost input) headLeft.2 := by
          rw [← hvalue]; exact hnextBudget.2
        let appendTrace := fun result :
            ((β × σ₂) × FirstLaneOracleSimulation.ActionTrace Index) ↦
          Prod.map id (fun tail ↦ headRight.2 ++ tail) result
        have hrec := ih headRight.1.1 (used + cost input) (fuel - cost input)
          (hnext_only headRight.1.1) headLeft.2 headRight.1.2 hnextBudget' (trace ++ headRight.2)
          hnextState hnextCount hnextAccounted (by omega)
        rw [simulateQ_bind, WriterT.run_bind'] at hrec
        change RelTriple _ _ _ at hrec
        have hlifted : RelTriple
            (id <$> ((simulateQ leftImpl (next headRight.1.1)).run headLeft.2 >>=
              fun result ↦ leftFinish result.1 result.2))
            (appendTrace <$>
              (do
                let handled ←
                  (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
                    ((simulateQ rightImpl (next headRight.1.1)).run headRight.1.2)).run
                Prod.map id (fun tail ↦ handled.2 ++ tail) <$>
                  (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
                    (rightFinish handled.1.1 handled.1.2)).run))
            (fun leftResult rightResult ↦
              (leftResult.1 = rightResult.1.1 ∧
                stateRel leftResult.2 rightResult.1.2 (trace ++ rightResult.2) ∧
                FirstLaneOracleSimulation.hazardCount (trace ++ rightResult.2) ≤ countLimit) ∨
              FirstLaneOracleSimulation.CombinedHit table
                (FirstLaneOracleSimulation.enforceHazardTrace hitLimit
                  (trace ++ rightResult.2))) := by
          apply relTriple_map
          apply relTriple_post_mono hrec
          intro leftResult rightResult hresult
          simpa [appendTrace, Prod.map, List.append_assoc] using hresult
        rw [hvalue]
        change RelTriple _ (appendTrace <$> _) _
        simpa only [id_map] using hlifted
      · obtain ⟨hhit, hnextCount⟩ := hhit
        have hnextLimit : FirstLaneOracleSimulation.hazardCount
            (trace ++ headRight.2) ≤ hitLimit := hnextCount.trans (by omega)
        have henforced : FirstLaneOracleSimulation.CombinedHit table
            (FirstLaneOracleSimulation.enforceHazardTrace hitLimit (trace ++ headRight.2)) := by
          rw [FirstLaneOracleSimulation.enforceHazardTrace_eq_self_of_count_le
            (trace ++ headRight.2) hitLimit hnextLimit]
          exact hhit
        apply relTriple_post_mono
          (relTriple_enforcedHit_append table hitLimit trace headRight.2 henforced
            ((simulateQ leftImpl (next headLeft.1)).run headLeft.2 >>=
              fun result ↦ leftFinish result.1 result.2)
            (do
              let handled ←
                (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
                  ((simulateQ rightImpl (next headRight.1.1)).run headRight.1.2)).run
              Prod.map id (fun tail ↦ handled.2 ++ tail) <$>
                (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl table)
                  (rightFinish handled.1.1 handled.1.2)).run))
        intro _leftResult _rightResult hresult
        exact Or.inr (by simpa [List.append_assoc] using hresult)

/-! ## Enriched state relation and step couplings -/

def SourcePrunedFirstLaneGoodStateRelation (r : LeafRange)
    (left : ProgrammedGlobalChainKeygenView) (right : KeygenViewWithBase)
    (leftState : SourceExactTracedState × Bool)
    (firstLaneState : GlobalHighDirectTracedState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex) : Prop :=
  leftState.2 = false ∧
    SourceFirstLaneExactGoodStateRelation left right leftState.1 firstLaneState trace ∧
    UnrevealedOutside r firstLaneState.causalState ∧
    CacheNoneOnPrunedChain r left firstLaneState.causalState

theorem relTriple_sourcePruned_firstLane_verifier_boundedHit (r : LeafRange)
    (countLimit hitLimit used fuel : Nat)
    (left : ProgrammedGlobalChainKeygenView) (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen)
    {α : Type} (computation : OracleComp OracleWorld α)
    (leftState : SourceExactTracedState × Bool)
    (hbound : IsQueryBoundP computation
      (OnHash (FirstLaneHazardInput right.1.1.secretKey.parameter right.1.1.secretKey.root)) fuel)
    (firstLaneState : GlobalHighDirectTracedState)
    (trace : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hstate : SourcePrunedFirstLaneGoodStateRelation r left right.1 leftState firstLaneState trace)
    (hcount : FirstLaneOracleSimulation.hazardCount trace ≤ used)
    (htotal : used + fuel ≤ countLimit)
    (hlimits : countLimit ≤ hitLimit) :
    RelTriple
      ((simulateQ (sourcePrunedTracedVerifierImpl r left) computation).run leftState)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
        ((simulateQ (globalFirstLaneExactTracedVerifierImpl right.1.1 right.2)
          computation).run firstLaneState)).run)
      (fun leftResult firstLaneResult ↦
        (leftResult.1 = firstLaneResult.1.1 ∧
          SourcePrunedFirstLaneGoodStateRelation r left right.1 leftResult.2
            firstLaneResult.1.2 (trace ++ firstLaneResult.2) ∧
          FirstLaneOracleSimulation.hazardCount (trace ++ firstLaneResult.2) ≤ countLimit) ∨
        FirstLaneOracleSimulation.CombinedHit right.1.2
          (FirstLaneOracleSimulation.enforceHazardTrace hitLimit
            (trace ++ firstLaneResult.2))) := by
  have hparam_pk : left.publicKey.parameter = left.secretKey.parameter :=
    keygen_parameter_eq left.keyResult
      (trajectoryProgrammedGlobalChainKeygen_support_keyResult left hleftSupport)
  have hstep : ∀ (u : Nat) (input : OracleWorld.Domain)
      (ls : SourceExactTracedState × Bool) (fs : GlobalHighDirectTracedState)
      (tr : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex),
      True →
      SourcePrunedFirstLaneGoodStateRelation r left right.1 ls fs tr →
      FirstLaneOracleSimulation.hazardCount tr ≤ u →
      True →
      RelTriple
        ((sourcePrunedTracedVerifierImpl r left input).run ls)
        ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
          ((globalFirstLaneExactTracedVerifierImpl right.1.1 right.2 input).run fs)).run)
        (fun lRes fRes ↦
          (lRes.1 = fRes.1.1 ∧
            SourcePrunedFirstLaneGoodStateRelation r left right.1 lRes.2 fRes.1.2 (tr ++ fRes.2) ∧
            FirstLaneOracleSimulation.hazardCount (tr ++ fRes.2) ≤
              u + firstLaneHazardCost right.1.1.secretKey.parameter right.1.1.secretKey.root input ∧
            True) ∨
          (FirstLaneOracleSimulation.CombinedHit right.1.2 (tr ++ fRes.2) ∧
            FirstLaneOracleSimulation.hazardCount (tr ++ fRes.2) ≤
              u + firstLaneHazardCost right.1.1.secretKey.parameter right.1.1.secretKey.root input)) := by
    intro u input ls fs tr _ hst hc _
    obtain ⟨hhit_false, hgood, hunrev, hnone⟩ := hst
    by_cases hhit_in : prunedHitPred r left.publicKey.parameter left.cache input
    · -- Hitting hash query: force `CombinedHit` directly!
      rcases input with n | x
      · exact (hhit_in).elim
      · have hhit_in' : PrunedChainOrLeaf r left.secretKey.parameter x ∧ left.cache x ≠ none := by
          simpa [prunedHitPred, hashBad, hparam_pk] using hhit_in
        apply relTriple_post_mono
          (relTriple_prod
            (P := fun _ ↦ True)
            (Q := fun fRes ↦
              FirstLaneOracleSimulation.CombinedHit right.1.2 (tr ++ fRes.2) ∧
              FirstLaneOracleSimulation.hazardCount (tr ++ fRes.2) ≤
                u + firstLaneHazardCost right.1.1.secretKey.parameter
                  right.1.1.secretKey.root (.inr x))
            (fun _ _ ↦ True.intro)
            (fun fRes hfRes ↦ firstLane_combinedHit_of_prunedHit_verifier r u left right hrel
              hleftSupport hrightSupport ls.1 fs tr hgood hc hunrev hnone x
              hhit_in'.1 hhit_in'.2 fRes hfRes))
        intro _ _ h; exact Or.inr h.2
    · -- Non-hitting query: reuse `relTriple_sourceExact_firstLane_verifier_action`!
      have hleft_eq : (sourcePrunedTracedVerifierImpl r left input).run ls =
          (fun p : OracleWorld.Range input × SourceExactTracedState ↦ (p.1, (p.2, false))) <$>
            (sourceExactTracedVerifierImpl input).run ls.1 := by
        unfold sourcePrunedTracedVerifierImpl hitFlagImpl QueryImpl.extendState
        simp only [StateT.run_mk, hhit_false, decide_eq_false hhit_in, Bool.false_or,
          map_eq_bind_pure_comp, Function.comp_def]
      rw [hleft_eq]
      have hbase := relTriple_with_support (relTriple_sourceExact_firstLane_verifier_action u
        left right hrel hleftSupport hrightSupport input ls.1 fs tr hgood hc)
      have hmapped : RelTriple
          ((fun p : OracleWorld.Range input × SourceExactTracedState ↦ (p.1, (p.2, false))) <$>
            (sourceExactTracedVerifierImpl input).run ls.1)
          (id <$> (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
            ((globalFirstLaneExactTracedVerifierImpl right.1.1 right.2 input).run fs)).run)
          (fun lRes fRes ↦
            (lRes.1 = fRes.1.1 ∧
              SourcePrunedFirstLaneGoodStateRelation r left right.1 lRes.2 fRes.1.2 (tr ++ fRes.2) ∧
              FirstLaneOracleSimulation.hazardCount (tr ++ fRes.2) ≤
                u + firstLaneHazardCost right.1.1.secretKey.parameter
                  right.1.1.secretKey.root input ∧ True) ∨
            (FirstLaneOracleSimulation.CombinedHit right.1.2 (tr ++ fRes.2) ∧
              FirstLaneOracleSimulation.hazardCount (tr ++ fRes.2) ≤
                u + firstLaneHazardCost right.1.1.secretKey.parameter
                  right.1.1.secretKey.root input)) := by
        apply relTriple_map
        apply relTriple_post_mono hbase
        intro lRes fRes ⟨hrel_step, _, hfRes⟩
        rcases hrel_step with hgood' | hhit'
        · -- Check invariants on `fRes.1.2.causalState` from `hfRes`!
          rw [globalFirstLaneExactTracedVerifierImpl_run, simulateQ_map, WriterT.run_map,
            support_map] at hfRes
          obtain ⟨raw, hraw, heq⟩ := hfRes
          have hnohit' : ¬prunedHitPred r left.secretKey.parameter left.cache input := by
            rwa [← hparam_pk]
          have hinv := firstLaneOracleExecution_preserves_invariants r left right hrel
            hleftSupport hrightSupport fs.causalState input hunrev hnone hnohit' raw hraw
          have hcausal_eq : fRes.1.2.causalState = raw.1.2 := by
            have := congrArg (fun z ↦ z.1.2.causalState) heq.symm
            simpa [GlobalHighDirectTracedState.withCausalState] using this
          exact Or.inl ⟨hgood'.1, ⟨rfl, hgood'.2.1, hcausal_eq ▸ hinv.1, hcausal_eq ▸ hinv.2⟩,
            hgood'.2.2, trivial⟩
        · exact Or.inr hhit'
      rw [id_map] at hmapped
      exact hmapped
  have hmain := relTriple_simulateQ_bind_bounded_firstLane_only right.1.2
    (fun _ ↦ True)
    (sourcePrunedTracedVerifierImpl r left)
    (globalFirstLaneExactTracedVerifierImpl right.1.1 right.2)
    (fun v s ↦ pure (v, s))
    (fun v s ↦ pure (v, s))
    (firstLaneHazardCost right.1.1.secretKey.parameter right.1.1.secretKey.root)
    (SourcePrunedFirstLaneGoodStateRelation r left right.1)
    (fun _ _ ↦ True)
    (fun c f _ ↦ IsQueryBoundP c
      (OnHash (FirstLaneHazardInput right.1.1.secretKey.parameter right.1.1.secretKey.root)) f)
    (by
      intro input next f _ result hrest _
      rw [isQueryBoundP_query_bind_iff] at hrest
      obtain ⟨hcan, hnext⟩ := hrest
      have h := hnext result.1
      cases input with
      | inl n =>
          simp only [OnHash, firstLaneHazardCost, Nat.sub_zero] at h ⊢
          exact ⟨Nat.zero_le _, by simpa using h⟩
      | inr x =>
          simp only [OnHash, firstLaneHazardCost] at hcan h ⊢
          by_cases hh : FirstLaneHazardInput right.1.1.secretKey.parameter right.1.1.secretKey.root x
          · simp only [hh, ite_true] at hcan h ⊢
            rcases hcan with hfalse | hpos
            · exact (hfalse trivial).elim
            · exact ⟨by omega, h⟩
          · simp only [hh, ite_false, Nat.sub_zero] at hcan h ⊢
            exact ⟨Nat.zero_le _, h⟩)
    hstep countLimit hitLimit
    (by
      intro v u f ls fs tr _ hst hc _ ht
      simp only [simulateQ_pure, WriterT.run_pure']
      apply relTriple_pure_pure
      refine Or.inl ⟨rfl, by simpa using hst, ?_⟩
      show FirstLaneOracleSimulation.hazardCount (tr ++ []) ≤ countLimit
      rw [List.append_nil]
      exact hc.trans (by omega))
    used fuel computation
    (by
      clear * - computation
      induction computation using OracleComp.inductionOn with
      | pure a => simp
      | query_bind t k ih => rw [allQueriesSatisfy_query_bind_iff]; exact ⟨trivial, ih⟩)
    leftState firstLaneState hbound trace hstate
    hcount trivial htotal hlimits
  simpa only [Prod.mk.eta, bind_pure, simulateQ_bind, WriterT.run_bind', simulateQ_pure,
    WriterT.run_pure', map_pure, List.append_nil, Prod.map, id_eq] using hmain

private theorem firstLaneMappedAdversary_preserves_invariants (r : LeafRange)
    (left : ProgrammedGlobalChainKeygenView) (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen)
    (input : (OracleWorld + SigningSpec).Domain)
    (fs : GlobalHighDirectTracedState)
    (hunrev : UnrevealedOutside r fs.causalState)
    (hnone : CacheNoneOnPrunedChain r left fs.causalState)
    (hP : match input with | .inl _ => True | .inr req => ActiveLeaf r req.leafIndex)
    (hhit_in : ¬OnWorld (prunedHitPred r left.publicKey.parameter left.cache) input)
    (fRes : ((OracleWorld + SigningSpec).Range input × GlobalHighDirectTracedState) ×
      FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hfRes : fRes ∈ support ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
      ((globalFirstLaneExactTracedMappedAdversaryImpl right.1.1 right.2 input).run fs)).run)) :
    UnrevealedOutside r fRes.1.2.causalState ∧ CacheNoneOnPrunedChain r left fRes.1.2.causalState := by
  have hparam_pk : left.publicKey.parameter = left.secretKey.parameter :=
    keygen_parameter_eq left.keyResult
      (trajectoryProgrammedGlobalChainKeygen_support_keyResult left hleftSupport)
  cases input with
  | inl w =>
      have hnohit' : ¬prunedHitPred r left.secretKey.parameter left.cache w := by
        simpa [OnWorld, hparam_pk] using hhit_in
      rw [globalFirstLaneExactTracedMappedAdversaryImpl_run_inl, simulateQ_map,
        WriterT.run_map, support_map] at hfRes
      obtain ⟨raw, hraw, heq⟩ := hfRes
      have hinv' := firstLaneOracleExecution_preserves_invariants r left right hrel
        hleftSupport hrightSupport fs.causalState w hunrev hnone hnohit' raw hraw
      have hcausal_eq : fRes.1.2.causalState = raw.1.2 := by
        have := congrArg (fun z ↦ z.1.2.causalState) heq.symm
        simpa [globalExactTracedNextState] using this
      exact hcausal_eq ▸ hinv'
  | inr req =>
      have hact : ActiveLeaf r req.leafIndex := hP
      rw [globalFirstLaneExactTracedMappedAdversaryImpl_run_inr, simulateQ_map,
        WriterT.run_map, support_map] at hfRes
      obtain ⟨raw, hraw, heq⟩ := hfRes
      have hinv' := firstLaneSigningQuery_preserves_invariants r left right hrel
        hleftSupport hrightSupport req hact fs.causalState raw hunrev hnone hraw
      have hcausal_eq : fRes.1.2.causalState = raw.1.2 := by
        have := congrArg (fun z ↦ z.1.2.causalState) heq.symm
        simpa [globalExactTracedNextState] using this
      exact hcausal_eq ▸ hinv'

private theorem relTriple_sourcePruned_firstLane_action_step (r : LeafRange) (spent : Nat)
    (left : ProgrammedGlobalChainKeygenView) (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen)
    (input : (OracleWorld + SigningSpec).Domain)
    (ls : SourceExactTracedState × Bool) (fs : GlobalHighDirectTracedState)
    (tr : FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex)
    (hP : (fun | .inl _ => True | .inr req => ActiveLeaf r req.leafIndex) input)
    (hst : SourcePrunedFirstLaneGoodStateRelation r left right.1 ls fs tr)
    (hc : FirstLaneOracleSimulation.hazardCount tr ≤ spent)
    (hacct : ls.1.2.hashInputs.length = spent) :
    RelTriple
      ((sourcePrunedTracedMappedAdversaryImpl r left input).run ls)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
        ((globalFirstLaneExactTracedMappedAdversaryImpl right.1.1 right.2 input).run fs)).run)
      (fun lRes fRes ↦
        (lRes.1 = fRes.1.1 ∧
          SourcePrunedFirstLaneGoodStateRelation r left right.1 lRes.2 fRes.1.2 (tr ++ fRes.2) ∧
          FirstLaneOracleSimulation.hazardCount (tr ++ fRes.2) ≤
            spent + directHashActionCost input ∧
          lRes.2.1.2.hashInputs.length = spent + directHashActionCost input) ∨
        (FirstLaneOracleSimulation.CombinedHit right.1.2 (tr ++ fRes.2) ∧
          FirstLaneOracleSimulation.hazardCount (tr ++ fRes.2) ≤
            spent + directHashActionCost input)) := by
  have hparam_pk : left.publicKey.parameter = left.secretKey.parameter :=
    keygen_parameter_eq left.keyResult
      (trajectoryProgrammedGlobalChainKeygen_support_keyResult left hleftSupport)
  let secretKey := Concrete.materializePrecomputation left.cache left.secretKey
  obtain ⟨hhit_false, hgood, hunrev, hnone⟩ := hst
  by_cases hhit_in : OnWorld (prunedHitPred r left.publicKey.parameter left.cache) input
  · rcases input with (n | x) | req
    · exact hhit_in.elim
    · have hhit_in' : PrunedChainOrLeaf r left.secretKey.parameter x ∧ left.cache x ≠ none := by
        simpa [OnWorld, prunedHitPred, hashBad, hparam_pk] using hhit_in
      apply relTriple_post_mono
        (relTriple_prod
          (P := fun _ ↦ True)
          (Q := fun fRes ↦
            FirstLaneOracleSimulation.CombinedHit right.1.2 (tr ++ fRes.2) ∧
            FirstLaneOracleSimulation.hazardCount (tr ++ fRes.2) ≤
              spent + directHashActionCost (.inl (.inr x)))
          (fun _ _ ↦ True.intro)
          (fun fRes hfRes ↦ by
            simpa [directHashActionCost] using
              firstLane_combinedHit_of_prunedHit_adversary r spent left right hrel
                hleftSupport hrightSupport ls.1 fs tr hgood hc hunrev hnone x
                hhit_in'.1 hhit_in'.2 fRes hfRes))
      intro _ _ h; exact Or.inr h.2
    · exact hhit_in.elim
  · have hleft_eq : (sourcePrunedTracedMappedAdversaryImpl r left input).run ls =
        (fun p : (OracleWorld + SigningSpec).Range input × SourceExactTracedState ↦
          (p.1, (p.2, false))) <$>
          (cappedBothTracedMappedAdversaryImpl left.publicKey secretKey input).run ls.1 := by
      unfold sourcePrunedTracedMappedAdversaryImpl hitFlagImpl QueryImpl.extendState
      simp only [StateT.run_mk, hhit_false, decide_eq_false hhit_in, Bool.false_or,
        map_eq_bind_pure_comp, Function.comp_def]
      rfl
    rw [hleft_eq]
    have hbase := relTriple_with_support (relTriple_sourceExact_firstLane_action spent left
      right hrel hleftSupport hrightSupport input ls.1 fs tr hgood hc)
    have hmapped : RelTriple
        ((fun p : (OracleWorld + SigningSpec).Range input × SourceExactTracedState ↦
          (p.1, (p.2, false))) <$>
          (cappedBothTracedMappedAdversaryImpl left.publicKey secretKey input).run ls.1)
        (id <$> (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
          ((globalFirstLaneExactTracedMappedAdversaryImpl right.1.1 right.2 input).run fs)).run)
        (fun lRes fRes ↦
          (lRes.1 = fRes.1.1 ∧
            SourcePrunedFirstLaneGoodStateRelation r left right.1 lRes.2 fRes.1.2 (tr ++ fRes.2) ∧
            FirstLaneOracleSimulation.hazardCount (tr ++ fRes.2) ≤
              spent + directHashActionCost input ∧
            lRes.2.1.2.hashInputs.length = spent + directHashActionCost input) ∨
          (FirstLaneOracleSimulation.CombinedHit right.1.2 (tr ++ fRes.2) ∧
            FirstLaneOracleSimulation.hazardCount (tr ++ fRes.2) ≤
              spent + directHashActionCost input)) := by
      apply relTriple_map
      apply relTriple_post_mono hbase
      intro lRes fRes ⟨hrel_step, _, hfRes⟩
      rcases hrel_step with hgood' | hhit'
      · have hinv := firstLaneMappedAdversary_preserves_invariants r left right hrel
          hleftSupport hrightSupport input fs hunrev hnone hP hhit_in fRes hfRes
        exact Or.inl ⟨hgood'.1, ⟨rfl, hgood'.2.1, hinv.1, hinv.2⟩,
          hgood'.2.2.1, by rw [hgood'.2.2.2, hacct]⟩
      · exact Or.inr hhit'
    rw [id_map] at hmapped
    exact hmapped

theorem relTriple_sourcePruned_firstLane_detailedExecution_boundedHit (r : LeafRange)
    (countLimit hitLimit : Nat)
    (adversary : Adversary)
    (left : ProgrammedGlobalChainKeygenView) (right : KeygenViewWithBaseHigh)
    (hrel : ProgrammedGlobalChainKeygenBaseHighStableRelation left right)
    (hleftSupport : left ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hrightSupport : right.1.1 ∈ support trajectoryProgrammedGlobalChainKeygen)
    (hown : IsQueryBoundP (adversary.main left.publicKey) IsAdvHashAction
      (countLimit - verifierHazardCalls))
    (hrange : SignsOnlyInRange r adversary)
    (hV : verifierHazardCalls ≤ countLimit)
    (hlimits : countLimit ≤ hitLimit) :
    RelTriple
      (sourcePrunedTracedDetailedExecution r adversary left)
      ((simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
        ((globalFirstLaneExactTracedDetailedExecution adversary right.1.1 right.2).run
          (GlobalHighDirectTracedState.initial
            (globalFilteredCausalKeygenState right.1.1)))).run)
      (fun leftResult firstLaneResult ↦
        (leftResult.2 = false ∧
          leftResult.1.1 = firstLaneResult.1.1 ∧
          SourceFirstLaneExactGoodStateRelation left right.1 leftResult.1.2
            firstLaneResult.1.2 firstLaneResult.2 ∧
          FirstLaneOracleSimulation.hazardCount firstLaneResult.2 ≤ countLimit) ∨
        FirstLaneOracleSimulation.CombinedHit right.1.2
          (FirstLaneOracleSimulation.enforceHazardTrace hitLimit firstLaneResult.2)) := by
  let secretKey := Concrete.materializePrecomputation left.cache left.secretKey
  let sourceInitial : SourceExactTracedState × Bool := (((((left.cache, []), []), []), false))
  let firstLaneInitial : GlobalHighDirectTracedState :=
    GlobalHighDirectTracedState.initial (globalFilteredCausalKeygenState right.1.1)
  have hinitial : SourcePrunedFirstLaneGoodStateRelation r left right.1
      sourceInitial firstLaneInitial [] := by
    refine ⟨rfl, ?_, unrevealedOutside_initial r right.1.1,
      cacheNoneOnPrunedChain_initial r left right hrel hleftSupport hrightSupport⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [sourceInitial, firstLaneInitial, globalStateOfFirstLane,
        sourceExactSigningProjection, FirstLaneOracleSimulation.ActionTrace.chainActions] using
        globalSigningMonitoredTracedStateRelation_initial left right hrel
          hleftSupport hrightSupport
    · simp [sourceInitial, FirstLaneOracleSimulation.ActionTrace.encodingActions]
    · simp [CappedEncodingMonitor.validObservedSignLeafIndices,
        FirstLaneOracleSimulation.ActionTrace.encodingActions,
        CappedEncodingMonitor.validActions, EncodingMonitor.observedSignLeafIndices]
  let Budget := fun (rest : OracleComp (OracleWorld + SigningSpec) Forgery)
      (remaining : Nat) (_ : SourceExactTracedState × Bool) ↦
    verifierHazardCalls ≤ remaining ∧
      IsQueryBoundP rest IsAdvHashAction (remaining - verifierHazardCalls)
  let leftFinish := fun (forgery : Forgery) (initial : SourceExactTracedState × Bool) ↦ do
    let verified ← (simulateQ (sourcePrunedTracedVerifierImpl r left)
      (Concrete.scheme.verify left.publicKey forgery.leafIndex forgery.message
        forgery.signature)).run initial
    pure ((forgery, verified.1),
      (((verified.2.1.1.1,
        appendVerificationEncodingObservation secretKey forgery
          initial.1.1.1.1 verified.2.1.1.1.1 initial.1.1.2), verified.2.1.2), verified.2.2))
  let rightFinish := fun (forgery : Forgery) (initial : GlobalHighDirectTracedState) ↦ do
    let verified ← (simulateQ (globalFirstLaneExactTracedVerifierImpl right.1.1 right.2)
      (Concrete.scheme.verify left.publicKey forgery.leafIndex forgery.message
        forgery.signature)).run initial
    pure ((forgery, verified.1),
      firstLaneAppendVerificationState right.1.1.secretKey forgery initial verified.2)
  have hcoupling := relTriple_simulateQ_bind_bounded_firstLane_only right.1.2
    (fun | .inl _ => True | .inr req => ActiveLeaf r req.leafIndex)
    (sourcePrunedTracedMappedAdversaryImpl r left)
    (globalFirstLaneExactTracedMappedAdversaryImpl right.1.1 right.2)
    leftFinish rightFinish directHashActionCost
    (SourcePrunedFirstLaneGoodStateRelation r left right.1)
    (fun state spent ↦ state.1.2.hashInputs.length = spent) Budget
    (by
      intro input next remaining state result hrest _
      exact ownBudget_step input next remaining hrest result.1)
    (fun spent input ls fs tr hP hst hc hacct ↦
      relTriple_sourcePruned_firstLane_action_step r spent left right hrel hleftSupport
        hrightSupport input ls fs tr hP hst hc hacct)
    countLimit hitLimit
    (by
      intro forgery spent remaining ls fs tr hremaining hst hc _ htotal
      have hparameter : left.publicKey.parameter = right.1.1.secretKey.parameter := by
        rw [hrel.1.toStable.1.2.1]
        exact keygen_parameter_eq right.1.1.keyResult
          (trajectoryProgrammedGlobalChainKeygen_support_keyResult right.1.1 hrightSupport)
      have hroot : left.publicKey.root = right.1.1.secretKey.root := by
        rw [hrel.1.toStable.1.2.1]
        exact keygen_root_eq right.1.1.keyResult
          (trajectoryProgrammedGlobalChainKeygen_support_keyResult right.1.1 hrightSupport)
      have hverifyBound : IsQueryBoundP (Concrete.scheme.verify left.publicKey forgery.leafIndex
            forgery.message forgery.signature)
          (OnHash (FirstLaneHazardInput right.1.1.secretKey.parameter right.1.1.secretKey.root))
          remaining := by
        rw [← hparameter, ← hroot]
        exact (verify_firstLaneHazardBound _ _ _ _).mono hremaining.1
      have hverifier := relTriple_sourcePruned_firstLane_verifier_boundedHit r countLimit hitLimit
        spent remaining left right hrel hleftSupport hrightSupport
        (Concrete.scheme.verify left.publicKey forgery.leafIndex forgery.message forgery.signature)
        ls hverifyBound fs tr hst hc htotal hlimits
      let sourceFinish := fun verified : Bool × (SourceExactTracedState × Bool) ↦
        ((forgery, verified.1),
          (sourceAppendVerificationState secretKey forgery ls.1 verified.2.1, verified.2.2))
      let firstFinish := fun verified :
          ((Bool × GlobalHighDirectTracedState) ×
            FirstLaneOracleSimulation.ActionTrace GlobalChainValueIndex) ↦
        (((forgery, verified.1.1),
          firstLaneAppendVerificationState right.1.1.secretKey forgery fs verified.1.2), verified.2)
      have hlifted : RelTriple
          (sourceFinish <$> (simulateQ (sourcePrunedTracedVerifierImpl r left)
            (Concrete.scheme.verify left.publicKey forgery.leafIndex forgery.message
              forgery.signature)).run ls)
          (firstFinish <$> (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
            ((simulateQ (globalFirstLaneExactTracedVerifierImpl right.1.1 right.2)
              (Concrete.scheme.verify left.publicKey forgery.leafIndex forgery.message
                forgery.signature)).run fs)).run)
          (fun lRes fRes ↦
            (lRes.1 = fRes.1.1 ∧
              SourcePrunedFirstLaneGoodStateRelation r left right.1 lRes.2 fRes.1.2 (tr ++ fRes.2) ∧
              FirstLaneOracleSimulation.hazardCount (tr ++ fRes.2) ≤ countLimit) ∨
            FirstLaneOracleSimulation.CombinedHit right.1.2
              (FirstLaneOracleSimulation.enforceHazardTrace hitLimit (tr ++ fRes.2))) := by
        apply relTriple_map
        apply relTriple_post_mono (relTriple_with_support hverifier)
        intro lVer fVer ⟨hver, hlVer, hfVer⟩
        rcases hver with hgood | hhit
        · refine Or.inl ⟨congrArg (Prod.mk forgery) hgood.1,
            ⟨hgood.2.1.1, ?_, hgood.2.1.2.2.1, hgood.2.1.2.2.2⟩, hgood.2.2⟩
          refine SourceFirstLaneExactGoodStateRelation.appendVerification left right hrel
            hleftSupport hrightSupport forgery ls.1 lVer.2.1 fs fVer.1.2 tr (tr ++ fVer.2)
            hst.2.1 hgood.2.1.2.1 ?_
          rw [FirstLaneOracleSimulation.ActionTrace.encodingActions_append]
          have hpublicKey : left.publicKey = right.1.1.publicKey := hrel.1.toStable.1.2.1
          rw [hpublicKey] at hfVer
          have hlocal := globalFirstLaneExactTracedVerifier_append_trace_sublist right.1.2 right.1.1
            right.2 forgery fs lVer.2.1.1.2
            (keygen_parameter_eq right.1.1.keyResult
              (trajectoryProgrammedGlobalChainKeygen_support_keyResult right.1.1 hrightSupport))
            (keygen_root_eq right.1.1.keyResult
              (trajectoryProgrammedGlobalChainKeygen_support_keyResult right.1.1 hrightSupport))
            fVer hfVer
          have hleftEncoding : lVer.2.1.1.2 = ls.1.1.2 := by
            have hproj := OracleComp.extendState_run_proj_eq sourceExactTracedVerifierImpl
              (fun t _ _ _ hit ↦ hit || decide (prunedHitPred r left.publicKey.parameter left.cache t))
              (Concrete.scheme.verify left.publicKey forgery.leafIndex forgery.message forgery.signature)
              ls.1 ls.2
            have hlmem : (lVer.1, lVer.2.1) ∈ support
                ((simulateQ sourceExactTracedVerifierImpl
                  (Concrete.scheme.verify left.publicKey forgery.leafIndex forgery.message
                    forgery.signature)).run ls.1) := by
              rw [← hproj, support_map]
              exact ⟨lVer, hlVer, rfl⟩
            rw [sourceExactTracedVerifierImpl_run_eq, support_map] at hlmem
            obtain ⟨baseResult, _, heq⟩ := hlmem
            have := congrArg (fun z : Bool × SourceExactTracedState ↦ z.2.1.2) heq.symm
            exact this
          rw [hleftEncoding] at hlocal ⊢
          exact hlocal.trans (hst.2.1.2.1.append (List.Sublist.refl _))
        · exact Or.inr hhit
      have hsource : leftFinish forgery ls =ᵈ sourceFinish <$>
          (simulateQ (sourcePrunedTracedVerifierImpl r left)
            (Concrete.scheme.verify left.publicKey forgery.leafIndex forgery.message
              forgery.signature)).run ls := by
        simp only [leftFinish, sourceFinish, sourceAppendVerificationState, map_eq_bind_pure_comp]
        apply OracleComp.EvalDistEq.bind_congr_of_support
        intro v hv
        have hproj := OracleComp.extendState_run_proj_eq sourceExactTracedVerifierImpl
          (fun t _ _ _ hit ↦ hit || decide (prunedHitPred r left.publicKey.parameter left.cache t))
          (Concrete.scheme.verify left.publicKey forgery.leafIndex forgery.message forgery.signature)
          ls.1 ls.2
        have hlmem : (v.1, v.2.1) ∈ support
            ((simulateQ sourceExactTracedVerifierImpl
              (Concrete.scheme.verify left.publicKey forgery.leafIndex forgery.message
                forgery.signature)).run ls.1) := by
          rw [← hproj, support_map]
          exact ⟨v, hv, rfl⟩
        rw [sourceExactTracedVerifierImpl_run_eq, support_map] at hlmem
        obtain ⟨baseResult, _, heq⟩ := hlmem
        have hv_enc : v.2.1.1.2 = ls.1.1.2 :=
          congrArg (fun z : Bool × SourceExactTracedState ↦ z.2.1.2) heq.symm
        simp only [Function.comp_apply, hv_enc]
        exact EvalDistEq.rfl
      have hright : (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
          (rightFinish forgery fs)).run =
          firstFinish <$> (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
            ((simulateQ (globalFirstLaneExactTracedVerifierImpl right.1.1 right.2)
              (Concrete.scheme.verify left.publicKey forgery.leafIndex forgery.message
                forgery.signature)).run fs)).run := by
        unfold rightFinish
        rw [simulateQ_bind, WriterT.run_bind']
        simp [firstFinish, firstLaneAppendVerificationState]
      rw [hright]
      exact relTriple_of_evalDistEq_left hsource hlifted)
    0 countLimit (adversary.main left.publicKey) (hrange left.publicKey)
    sourceInitial firstLaneInitial ⟨hV, hown⟩ [] hinitial
    (by simp [FirstLaneOracleSimulation.hazardCount]) rfl (by omega) hlimits
  have hpublicKey : left.publicKey = right.1.1.publicKey := hrel.1.toStable.1.2.1
  have hlhs_eq : sourcePrunedTracedDetailedExecution r adversary left =
      (fun p : (Forgery × Bool) × (SourceExactTracedState × Bool) ↦ ((p.1, p.2.1), p.2.2)) <$>
        ((simulateQ (sourcePrunedTracedMappedAdversaryImpl r left)
          (adversary.main left.publicKey)).run sourceInitial >>=
          fun result ↦ leftFinish result.1 result.2) := by
    unfold sourcePrunedTracedDetailedExecution
    simp only [leftFinish, sourceInitial, map_bind, map_pure]
    rfl
  rw [hlhs_eq]
  unfold globalFirstLaneExactTracedDetailedExecution
  simp only [StateT.run_mk]
  rw [← hpublicKey]
  have hmap : RelTriple
      ((fun p : (Forgery × Bool) × (SourceExactTracedState × Bool) ↦ ((p.1, p.2.1), p.2.2)) <$>
        ((simulateQ (sourcePrunedTracedMappedAdversaryImpl r left)
          (adversary.main left.publicKey)).run sourceInitial >>=
          fun result ↦ leftFinish result.1 result.2))
      (id <$> (simulateQ (FirstLaneOracleSimulation.eagerTraceImpl right.1.2)
        (do
          let result ← (simulateQ (globalFirstLaneExactTracedMappedAdversaryImpl right.1.1 right.2)
            (adversary.main left.publicKey)).run firstLaneInitial
          rightFinish result.1 result.2)).run)
      (fun lRes fRes ↦
        (lRes.2 = false ∧ lRes.1.1 = fRes.1.1 ∧
          SourceFirstLaneExactGoodStateRelation left right.1 lRes.1.2 fRes.1.2 fRes.2 ∧
          FirstLaneOracleSimulation.hazardCount fRes.2 ≤ countLimit) ∨
        FirstLaneOracleSimulation.CombinedHit right.1.2
          (FirstLaneOracleSimulation.enforceHazardTrace hitLimit fRes.2)) := by
    apply relTriple_map
    apply relTriple_post_mono hcoupling
    intro lRes fRes h
    rcases h with hgood | hhit
    · exact Or.inl ⟨hgood.2.1.1, hgood.1, hgood.2.1.2.1, hgood.2.2⟩
    · exact Or.inr hhit
  rw [id_map] at hmap
  exact hmap

theorem relTriple_sourcePruned_firstLane_program_boundedHit (r : LeafRange)
    (q hitLimit : Nat) (adversary : Adversary)
    (hown : OwnHashBound adversary q) (hrange : SignsOnlyInRange r adversary)
    (hlimits : q + verifierHazardCalls ≤ hitLimit) :
    RelTriple (sourcePrunedTracedProgram r adversary)
      (globalFirstLaneExactCoupledProgram adversary)
      (fun left right ↦
        ProgrammedGlobalChainKeygenBaseHighStableRelation left.1 right.1 ∧
        ((left.2.2 = false ∧
          left.2.1.1 = right.2.1.1 ∧
          SourceFirstLaneExactGoodStateRelation left.1 right.1.1 left.2.1.2
            right.2.1.2 right.2.2 ∧
          FirstLaneOracleSimulation.hazardCount right.2.2 ≤ q + verifierHazardCalls) ∨
        FirstLaneOracleSimulation.CombinedHit right.1.1.2
          (FirstLaneOracleSimulation.enforceHazardTrace hitLimit right.2.2))) := by
  unfold sourcePrunedTracedProgram globalFirstLaneExactCoupledProgram
  apply relTriple_bind
    (relTriple_with_support relTriple_trajectoryProgrammedGlobalChainKeygen_withBaseHigh_stable)
  intro left right ⟨hrel, hleftSupport, hrightSupport⟩
  have hrightViewSupport :=
    coupledGlobalChainKeygenWithBaseHighFull_support_keyView right hrightSupport
  apply relTriple_bind
    (relTriple_sourcePruned_firstLane_detailedExecution_boundedHit r
      (q + verifierHazardCalls) hitLimit adversary left right hrel hleftSupport hrightViewSupport
      (by simpa using hown left.publicKey) hrange (Nat.le_add_left _ _) hlimits)
  intro leftExecution rightExecution hexecution
  apply relTriple_pure_pure
  exact ⟨hrel, hexecution⟩

/-- **Pruned first-lane bound**: hitting a pruned chain/leaf keygen entry OR triggering a winning
exact first-lane event has probability at most `(q + verifierHazardCalls + forgeryProbeCount) / 2^144`. -/
theorem prunedExactFirstLane_probability_le (r : LeafRange) (q : Nat) (adversary : Adversary)
    (hown : OwnHashBound adversary q) (hrange : SignsOnlyInRange r adversary) :
    Pr{let x ← sourcePrunedTracedProgram r adversary}[
      x.2.2 = true ∨
        WinningExactFirstLaneBadEventOccurs
          (cappedBothEncodingProjection (sourceGlobalExactProgramResult (x.1, x.2.1)))] ≤
      ((q + verifierHazardCalls + forgeryProbeCount : Nat) : ℝ≥0∞) /
        ((2 ^ digestBits : Nat) : ℝ≥0∞) := by
  let fuel := q + verifierHazardCalls + forgeryProbeCount
  calc
    _ ≤ Pr{let x ← globalFirstLaneExactCoupledProgram adversary}[
          (GlobalFirstLaneExactCoupledEnforcedHit fuel) x] := by
      apply prEvent_le_of_relTriple
        (relTriple_with_support
          (relTriple_sourcePruned_firstLane_program_boundedHit r q fuel adversary hown hrange
            (by simp [fuel])))
      intro left right ⟨⟨hrel, hstep⟩, hleftSupp, hrightSupp⟩ hevent
      rcases hstep with ⟨hfalse, hforg, hstate, hcount⟩ | hhit
      · rcases hevent with htrue | hwin
        · rw [hfalse] at htrue; cases htrue
        · have hleftExact : (left.1, left.2.1) ∈ support (sourceGlobalExactTracedProgram adversary) := by
            rw [← sourcePrunedTracedProgram_eraseHit r adversary, support_map]
            exact ⟨left, hleftSupp, rfl⟩
          exact sourceWinningExactFirstLane_implies_coupled_enforcedHit
            (q + verifierHazardCalls) fuel adversary (left.1, left.2.1) right
            hleftExact hrightSupp ⟨hrel, Or.inl ⟨hforg, hstate, hcount⟩⟩
            (by simp [fuel]) hwin
      · exact sourceWinningExactFirstLane_hit_implies_public_enforcedHit fuel right hhit
    _ = Pr{let x ← globalFirstLaneExactPublicEagerExperiment adversary}[
          (GlobalFirstLaneExactPublicEnforcedHit fuel) x] :=
      coupled_enforcedHit_probability_eq_public_eager fuel adversary
    _ ≤ _ := public_eager_enforcedHit_probability_le fuel adversary

/-- **Combined pruned-hit + model security bound**: stopping on `prunedHitPred` or winning, plus
the `extra` seed-query cost in lane 2, still satisfies `(2q + ownModelSlack) / 2^144`! -/
theorem concreteScheme_pruned_security (r : LeafRange) (q : Nat) (adversary : Adversary)
    (hown : OwnHashBound adversary q) (hrange : SignsOnlyInRange r adversary)
    (hq : q < 2 ^ 143) (extra : OracleWorld.Domain → Prop) [DecidablePred extra]
    (hextra : OffTweakable extra) :
    Pr{let res ← (do
       let kr ← (simulateQ romImpl Concrete.scheme.keygen).run ∅
       (simulateQ romImpl (stopBefore (prunedHitPred r kr.1.1.parameter kr.2)
         (Seeded.gameRest Concrete.scheme adversary kr.1.1 kr.1.2))).run' kr.2)}[
       res = none ∨ res = some true] +
      (∑' keyResult, Pr{let x ← (simulateQ romImpl Concrete.scheme.keygen).run ∅}[x = keyResult] *
        extraTerm extra adversary keyResult) / ((2 ^ 256 : Nat) : ℝ≥0∞) ≤
      ((2 * q + ownModelSlack : Nat) : ℝ≥0∞) / ((2 ^ 144 : Nat) : ℝ≥0∞) := by
  rw [prob_stopBefore_gameRest_eq_sourcePruned r adversary]
  -- Split `hit ∨ won` into `(hit ∨ WinningExactFirstLane) ∨ WinningSecondLane`.
  have hproj_dist :
      (fun x : SourcePrunedTracedProgramResult ↦
        cappedBothEncodingProjection (sourceGlobalExactProgramResult (x.1, x.2.1))) <$>
          sourcePrunedTracedProgram r adversary =ᵈ
        cappedDetailedGameWithEncodingTrace adversary := by
    have h1 : (fun x : SourcePrunedTracedProgramResult ↦
          cappedBothEncodingProjection (sourceGlobalExactProgramResult (x.1, x.2.1))) <$>
            sourcePrunedTracedProgram r adversary =
        (fun y ↦ cappedBothEncodingProjection (sourceGlobalExactProgramResult y)) <$>
          sourceGlobalExactTracedProgram adversary := by
      rw [← sourcePrunedTracedProgram_eraseHit r adversary, Functor.map_map]
    rw [h1]
    have h2 : (fun y ↦ cappedBothEncodingProjection (sourceGlobalExactProgramResult y)) <$>
          sourceGlobalExactTracedProgram adversary =
        cappedBothEncodingProjection <$>
          (sourceGlobalExactProgramResult <$> sourceGlobalExactTracedProgram adversary) := by
      rw [Functor.map_map]
    rw [h2]
    exact (evalDist_sourceGlobalExact_eq_cappedBothTraces adversary).map _ |>.trans
      (.of_eq (cappedDetailedGameWithKeygenCacheAndBothTraces_encodingProjection_eq adversary))
  have hsplit :
      Pr{let x ← sourcePrunedTracedProgram r adversary}[
        x.2.2 = true ∨ (sourceGlobalExactProgramResult (x.1, x.2.1)).2.1.won = true] ≤
      Pr{let x ← sourcePrunedTracedProgram r adversary}[
        x.2.2 = true ∨ WinningExactFirstLaneBadEventOccurs
          (cappedBothEncodingProjection (sourceGlobalExactProgramResult (x.1, x.2.1)))] +
      Pr{let e ← cappedDetailedGameWithEncodingTrace adversary}[
        WinningSecondLaneBadEventOccurs e] := by
    calc _ ≤ Pr{let x ← sourcePrunedTracedProgram r adversary}[
            (x.2.2 = true ∨ WinningExactFirstLaneBadEventOccurs
              (cappedBothEncodingProjection (sourceGlobalExactProgramResult (x.1, x.2.1)))) ∨
            WinningSecondLaneBadEventOccurs
              (cappedBothEncodingProjection (sourceGlobalExactProgramResult (x.1, x.2.1)))] := by
          apply prEvent_mono_of_support
          intro x hx h
          rcases h with hhit | hwon
          · exact Or.inl (Or.inl hhit)
          · have hsupp : cappedBothEncodingProjection
                (sourceGlobalExactProgramResult (x.1, x.2.1)) ∈
                support (cappedDetailedGameWithEncodingTrace adversary) := by
              rw [← OracleComp.support_eq_of_evalDistEq hproj_dist, support_map]
              exact ⟨x, hx, rfl⟩
            rcases capped_winning_implies_exactFirstLane_or_secondLane adversary _ hsupp hwon with
              h1 | h2
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h2
      _ ≤ Pr{let x ← sourcePrunedTracedProgram r adversary}[
            x.2.2 = true ∨ WinningExactFirstLaneBadEventOccurs
              (cappedBothEncodingProjection (sourceGlobalExactProgramResult (x.1, x.2.1)))] +
          Pr{let x ← sourcePrunedTracedProgram r adversary}[
            WinningSecondLaneBadEventOccurs
              (cappedBothEncodingProjection (sourceGlobalExactProgramResult (x.1, x.2.1)))] :=
          prEvent_or_le _ _ _
      _ = _ := by
          congr 1
          rw [← hproj_dist.prEvent_eq, prEvent_map]
  refine (add_le_add hsplit le_rfl).trans ?_
  rw [add_assoc]
  refine (add_le_add (prunedExactFirstLane_probability_le r q adversary hown hrange)
    (secondLane_add_extra_le q adversary hown hq hextra)).trans ?_
  rw [← ENNReal.add_div, show digestBits = 144 from rfl]
  refine ENNReal.div_le_div ?_ le_rfl
  exact_mod_cast (show q + verifierHazardCalls + forgeryProbeCount + (q + verifyHashCalls) ≤
    2 * q + ownModelSlack by simp only [ownModelSlack]; omega)

end leanXMSS.Security.Pruned
end

end
