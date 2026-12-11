module

public import Proof.Pruned.FirstLaneHit
public import Proof.Rpm.Bridge

section

@[expose] public section

/-!
# Pruned-key SUF-CMA security in the ROM and RPM

For any leaf range `r : Spec.LeafRange`, we assemble the pruned-key security proof:

1. **Three-way stop (`stopBefore3`)**: comparing the real pruned cache `C_real` (with programmed
   seed derivations over `act.2`), the clean pruned cache `C_clean = act.2`, and the full-tree
   cache `C_full = overlay (prunedCacheOf r below out) act.2`, which all agree outside
   `A ∨ B ∨ C` where:
   - `A`: seed/PRF-named queries (`SeedsHit x seeds`, off `Tweakable`),
   - `B`: pruned chain/leaf keygen entries (`PrunedChainOrLeaf r P x ∧ C_full x ≠ none`),
   - `C`: pruned Merkle keygen entries (`PrunedMerkle r P x ∧ prunedDomain r below x`).
2. **Term 1 + Term 2 (full-tree game with `B`-stop + seed guesses)**:
   - Memoization and lazy randomizer sampling pass cleanly through `stopBefore (hashBad B)`,
     and `evalDist_honestKeygen_split` recombines `(below, out, act)` into full `Concrete.scheme.keygen`.
   - `FirstLaneHit.concreteScheme_pruned_security` bounds `Term 1 + (adversary seed guesses) / 2^256`
     by `(2 * q + ownModelSlack) / 2^144`, leaving `verifyHashCalls / 2^256`.
3. **Term 3 (pruned Merkle hits)**:
   - Splitting `secret` into active and inactive leaves (`evalDist_sampleSecret_split`) makes
     `below` independent of the active-tree game, so `prEvent_prunedDomain_merkle_le` and
     `probOutput_stopBefore_le_expected` bound Term 3 by `(q + verifyHashCalls) / 2^288`.
4. **RPM transfer & 143-bit arithmetic**:
   - `advantageAtMost_of_romBoundAdv` lifts `romBoundAdv r` to `SufCma.AdvantageAtMost (sufCmaScheme r)
     Generic.lifetime (rpmBound r)`, and below `2^143` queries `rpmBound r q ≤ (2q + ownModelSlack + 1) * 2^-144`.
-/

open OracleComp OracleSpec ENNReal
open leanXMSS.Spec leanXMSS.Security leanXMSS.Security.Seeded leanXMSS.Security.Bridge
  leanXMSS.Security.Pruned leanXMSS.Security.CappedChain DeterministicSigning QueryCounting

namespace leanXMSS.Pruned

open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-! ## Section 1: Three-way stopped execution (`stopBefore3`) -/

/-- Outcome of running a computation stopped before the first query in `A`, `B`, or `C`. -/
inductive Stop3 (α : Type) where
  | done (value : α)
  | hitA
  | hitB
  | hitC
deriving DecidableEq

/-- Stop a computation before its first query satisfying `A`, `B`, or `C`. -/
noncomputable def stopBefore3 (A B C : OracleWorld.Domain → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C] {α : Type}
    (comp : OracleComp OracleWorld α) : OracleComp OracleWorld (Stop3 α) :=
  OracleComp.construct (fun a ↦ pure (.done a))
    (fun t _ rec ↦
      if A t then pure .hitA
      else if B t then pure .hitB
      else if C t then pure .hitC
      else liftM (OracleWorld.query t) >>= rec)
    comp

theorem stopBefore3_pure (A B C : OracleWorld.Domain → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C] {α : Type} (a : α) :
    stopBefore3 A B C (pure a : OracleComp OracleWorld α) = pure (.done a) := rfl

theorem stopBefore3_query_bind (A B C : OracleWorld.Domain → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C] {α : Type}
    (t : OracleWorld.Domain) (next : OracleWorld.Range t → OracleComp OracleWorld α) :
    stopBefore3 A B C (liftM (OracleWorld.query t) >>= next) =
      if A t then pure .hitA
      else if B t then pure .hitB
      else if C t then pure .hitC
      else liftM (OracleWorld.query t) >>= fun u ↦ stopBefore3 A B C (next u) := rfl

/-- Two caches agreeing outside `A ∨ B ∨ C` give identical `stopBefore3` runs. -/
theorem run'_stopBefore3_eq {α : Type} (A B C : HashInput → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C]
    (comp : OracleComp OracleWorld α) (left right : QueryCache HashSpec)
    (h : AgreeOutside (fun x ↦ A x ∨ B x ∨ C x) left right) :
    (simulateQ romImpl (stopBefore3 (hashBad A) (hashBad B) (hashBad C) comp)).run' left =
      (simulateQ romImpl (stopBefore3 (hashBad A) (hashBad B) (hashBad C) comp)).run' right := by
  induction comp using OracleComp.inductionOn generalizing left right with
  | pure value => simp [stopBefore3_pure]
  | query_bind input next ih =>
      rw [stopBefore3_query_bind]
      by_cases hA : hashBad A input
      · simp [hA]
      · by_cases hB : hashBad B input
        · simp [hA, hB]
        · by_cases hC : hashBad C input
          · simp [hA, hB, hC]
          · simp only [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, run'_query_bind]
            cases input with
            | inl input =>
                dsimp [OracleWorld] at next ih ⊢
                change ((fun answer ↦ (answer, left)) <$> (liftM (unifSpec.query input) : ProbComp _) >>= _) =
                  ((fun answer ↦ (answer, right)) <$> (liftM (unifSpec.query input) : ProbComp _) >>= _)
                simp only [bind_map_left]
                congr 1; funext answer; exact ih answer left right h
            | inr input =>
                dsimp [OracleWorld] at next ih ⊢
                change ((randomOracle input).run left >>= _) = ((randomOracle input).run right >>= _)
                have heq : left input = right input := h input (by
                  rintro (h1 | h2 | h3)
                  · exact hA h1
                  · exact hB h2
                  · exact hC h3)
                cases hleft : left input with
                | none =>
                    have hright : right input = none := heq.symm.trans hleft
                    rw [QueryImpl.withCaching_run_none _ hleft, QueryImpl.withCaching_run_none _ hright]
                    simp only [bind_map_left]
                    congr 1; funext answer; exact ih answer _ _ (h.cacheQuery input answer)
                | some answer =>
                    have hright : right input = some answer := heq.symm.trans hleft
                    rw [QueryImpl.withCaching_run_some _ hleft, QueryImpl.withCaching_run_some _ hright]
                    simp only [pure_bind]
                    exact ih answer left right h

/-- Decomposing `Pr[comp = true]` via `stopBefore3`: winning without hitting `A/B/C`, or hitting
`B`, plus hitting `A`, plus hitting `C`. -/
theorem prEvent_le_stopBefore3_split (A B C : OracleWorld.Domain → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C]
    (comp : OracleComp OracleWorld Bool) (cache : QueryCache HashSpec) :
    Pr{let x ← (simulateQ romImpl comp).run' cache}[x = true] ≤
      Pr{let y ← (simulateQ romImpl (stopBefore3 A B C comp)).run' cache}[
        y = .done true ∨ y = .hitB] +
      Pr{let y ← (simulateQ romImpl (stopBefore3 A B C comp)).run' cache}[y = .hitA] +
      Pr{let y ← (simulateQ romImpl (stopBefore3 A B C comp)).run' cache}[y = .hitC] := by
  induction comp using OracleComp.inductionOn generalizing cache with
  | pure b =>
      cases b <;> simp [stopBefore3_pure]
  | query_bind input next ih =>
      rw [stopBefore3_query_bind]
      by_cases hA : A input
      · simp [ite_eq_left hA]
      · by_cases hB : B input
        · simp [ite_eq_right hA, ite_eq_left hB]
        · by_cases hC : C input
          · simp [ite_eq_right hA, ite_eq_right hB, ite_eq_left hC]
          · simp only [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, run'_query_bind,
              OracleComp.prEvent_bind_eq_tsum]
            rw [← tsum_add, ← tsum_add]
            refine tsum_le_tsum fun r ↦ ?_
            calc _ ≤ Pr{let x ← (romImpl input).run cache}[x = r] *
                  (Pr{let y ← (simulateQ romImpl (stopBefore3 A B C (next r.1))).run' r.2}[
                    y = .done true ∨ y = .hitB] +
                  Pr{let y ← (simulateQ romImpl (stopBefore3 A B C (next r.1))).run' r.2}[y = .hitA] +
                  Pr{let y ← (simulateQ romImpl (stopBefore3 A B C (next r.1))).run' r.2}[y = .hitC]) :=
                  mul_le_mul' le_rfl (ih r.1 r.2)
              _ = _ := by ring

theorem prEvent_stopBefore3_doneOrB_le (A B C : OracleWorld.Domain → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C]
    (comp : OracleComp OracleWorld Bool) (cache : QueryCache HashSpec) :
    Pr{let y ← (simulateQ romImpl (stopBefore3 A B C comp)).run' cache}[
        y = .done true ∨ y = .hitB] ≤
      Pr{let y ← (simulateQ romImpl (stopBefore B comp)).run' cache}[
        y = none ∨ y = some true] := by
  induction comp using OracleComp.inductionOn generalizing cache with
  | pure b =>
      cases b <;> simp [stopBefore3_pure, stopBefore_pure]
  | query_bind input next ih =>
      rw [stopBefore3_query_bind, stopBefore_query_bind]
      by_cases hA : A input
      · simp [ite_eq_left hA]
      · by_cases hB : B input
        · simp [ite_eq_right hA, ite_eq_left hB]
        · by_cases hC : C input
          · simp [ite_eq_right hA, ite_eq_right hB, ite_eq_left hC]
          · simp only [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, run'_query_bind,
              OracleComp.prEvent_bind_eq_tsum]
            exact tsum_le_tsum fun r ↦ mul_le_mul' le_rfl (ih r.1 r.2)

theorem prEvent_stopBefore3_hitA_le (A B C : OracleWorld.Domain → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C]
    {α : Type} (comp : OracleComp OracleWorld α) (cache : QueryCache HashSpec) :
    Pr{let y ← (simulateQ romImpl (stopBefore3 A B C comp)).run' cache}[y = .hitA] ≤
      Pr{let y ← (simulateQ romImpl (stopBefore A comp)).run' cache}[y = none] := by
  induction comp using OracleComp.inductionOn generalizing cache with
  | pure _ => simp [stopBefore3_pure, stopBefore_pure]
  | query_bind input next ih =>
      rw [stopBefore3_query_bind, stopBefore_query_bind]
      by_cases hA : A input
      · simp [ite_eq_left hA]
      · by_cases hB : B input
        · simp [ite_eq_right hA, ite_eq_left hB]
        · by_cases hC : C input
          · simp [ite_eq_right hA, ite_eq_right hB, ite_eq_left hC]
          · simp only [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, run'_query_bind,
              OracleComp.prEvent_bind_eq_tsum]
            exact tsum_le_tsum fun r ↦ mul_le_mul' le_rfl (ih r.1 r.2)

theorem prEvent_stopBefore3_hitC_le (A B C : OracleWorld.Domain → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C]
    {α : Type} (comp : OracleComp OracleWorld α) (cache : QueryCache HashSpec) :
    Pr{let y ← (simulateQ romImpl (stopBefore3 A B C comp)).run' cache}[y = .hitC] ≤
      Pr{let y ← (simulateQ romImpl (stopBefore C comp)).run' cache}[y = none] := by
  induction comp using OracleComp.inductionOn generalizing cache with
  | pure _ => simp [stopBefore3_pure, stopBefore_pure]
  | query_bind input next ih =>
      rw [stopBefore3_query_bind, stopBefore_query_bind]
      by_cases hA : A input
      · simp [ite_eq_left hA]
      · by_cases hB : B input
        · simp [ite_eq_right hA, ite_eq_left hB]
        · by_cases hC : C input
          · simp [ite_eq_right hA, ite_eq_right hB, ite_eq_left hC]
          · simp only [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, run'_query_bind,
              OracleComp.prEvent_bind_eq_tsum]
            exact tsum_le_tsum fun r ↦ mul_le_mul' le_rfl (ih r.1 r.2)

/-! ## Section 2: Passing `stopBefore` through signing, memoization, and table requests -/

/-- General `stopBefore` on `(OracleWorld + SigningSpec)` (stopping on world queries satisfying `P`). -/
noncomputable def stopBeforeWS (P : (OracleWorld + SigningSpec).Domain → Prop)
    [DecidablePred P] {α : Type} (comp : OracleComp (OracleWorld + SigningSpec) α) :
    OracleComp (OracleWorld + SigningSpec) (Option α) :=
  OracleComp.construct (fun a ↦ pure (some a))
    (fun t _ rec ↦ if P t then pure none else liftM ((OracleWorld + SigningSpec).query t) >>= rec)
    comp

theorem stopBeforeWS_pure (P : (OracleWorld + SigningSpec).Domain → Prop) [DecidablePred P]
    {α : Type} (a : α) :
    stopBeforeWS P (pure a : OracleComp (OracleWorld + SigningSpec) α) = pure (some a) := rfl

theorem stopBeforeWS_query_bind (P : (OracleWorld + SigningSpec).Domain → Prop) [DecidablePred P]
    {α : Type} (t : (OracleWorld + SigningSpec).Domain)
    (next : (OracleWorld + SigningSpec).Range t → OracleComp (OracleWorld + SigningSpec) α) :
    stopBeforeWS P (liftM ((OracleWorld + SigningSpec).query t) >>= next) =
      if P t then pure none
      else liftM ((OracleWorld + SigningSpec).query t) >>= fun u ↦ stopBeforeWS P (next u) := rfl

theorem stopBefore_of_isQueryBoundP_zero (P : OracleWorld.Domain → Prop) [DecidablePred P]
    {α : Type} (c : OracleComp OracleWorld α) (h : IsQueryBoundP c P 0) :
    stopBefore P c = some <$> c := by
  induction c using OracleComp.inductionOn with
  | pure a => simp [stopBefore_pure]
  | query_bind t next ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      have hnot : ¬P t := by
        rcases h.1 with h1 | h2
        · exact h1
        · omega
      rw [stopBefore_query_bind, ite_eq_right hnot, map_bind]
      refine bind_congr fun u ↦ ?_
      have hu := h.2 u
      rw [ite_eq_right hnot] at hu
      exact ih u hu

theorem stopBefore_bind (P : OracleWorld.Domain → Prop) [DecidablePred P]
    {α β : Type} (c : OracleComp OracleWorld α) (k : α → OracleComp OracleWorld β) :
    stopBefore P (c >>= k) = stopBefore P c >>= fun
      | none => pure none
      | some a => stopBefore P (k a) := by
  induction c using OracleComp.inductionOn with
  | pure a => simp [stopBefore_pure]
  | query_bind t next ih =>
      rw [bind_assoc, stopBefore_query_bind, stopBefore_query_bind]
      split_ifs
      · simp
      · rw [bind_assoc]
        exact bind_congr fun u ↦ ih u

theorem stopBeforeWS_bind (P : (OracleWorld + SigningSpec).Domain → Prop) [DecidablePred P]
    {α β : Type} (c : OracleComp (OracleWorld + SigningSpec) α)
    (k : α → OracleComp (OracleWorld + SigningSpec) β) :
    stopBeforeWS P (c >>= k) = stopBeforeWS P c >>= fun
      | none => pure none
      | some a => stopBeforeWS P (k a) := by
  induction c using OracleComp.inductionOn with
  | pure a => simp [stopBeforeWS_pure]
  | query_bind t next ih =>
      rw [bind_assoc, stopBeforeWS_query_bind, stopBeforeWS_query_bind]
      split_ifs
      · simp
      · rw [bind_assoc]
        exact bind_congr fun u ↦ ih u

theorem stopBeforeWS_map (P : (OracleWorld + SigningSpec).Domain → Prop) [DecidablePred P]
    {α β : Type} (f : α → β) (c : OracleComp (OracleWorld + SigningSpec) α) :
    stopBeforeWS P (f <$> c) = Option.map f <$> stopBeforeWS P c := by
  rw [map_eq_bind_pure_comp, stopBeforeWS_bind, map_eq_bind_pure_comp]
  refine bind_congr fun x ↦ ?_
  cases x with
  | none => rfl
  | some a => simp [stopBeforeWS_pure]

theorem mem_support_of_some_mem_support_stopBeforeWS
    (P : (OracleWorld + SigningSpec).Domain → Prop) [DecidablePred P]
    {α : Type} (c : OracleComp (OracleWorld + SigningSpec) α) {a : α}
    (h : some a ∈ support (stopBeforeWS P c)) : a ∈ support c := by
  induction c using OracleComp.inductionOn with
  | pure b =>
      simp only [stopBeforeWS_pure, support_pure, Set.mem_singleton_iff, Option.some.injEq] at h
      subst h; simp
  | query_bind t next ih =>
      rw [stopBeforeWS_query_bind] at h
      split_ifs at h with ht
      · simp at h
      · simp only [support_bind, Set.mem_iUnion] at h ⊢
        obtain ⟨u, _, hnext⟩ := h
        exact ⟨u, by simp, ih u hnext⟩

theorem stopBefore_runWorldSigning (P : OracleWorld.Domain → Prop) [DecidablePred P]
    (sign : Security.SignRequest → OracleComp OracleWorld (Option Signature))
    (hsign : ∀ req, IsQueryBoundP (sign req) P 0) {α : Type}
    (comp : OracleComp (OracleWorld + SigningSpec) α) :
    stopBefore P (runWorldSigning sign comp) =
      runWorldSigning sign (stopBeforeWS (OnWorld P) comp) := by
  induction comp using OracleComp.inductionOn with
  | pure a => simp [runWorldSigning, stopBefore_pure, stopBeforeWS_pure]
  | query_bind input next ih =>
      cases input with
      | inl world =>
          rw [stopBeforeWS_query_bind]
          change stopBefore P (liftM (OracleWorld.query world) >>= fun u ↦
            runWorldSigning sign (next u)) = _
          rw [stopBefore_query_bind]
          by_cases hP : P world
          · simp [OnWorld, ite_eq_left hP, runWorldSigning]
          · simp only [OnWorld, ite_eq_right hP]
            change (liftM (OracleWorld.query world) >>= fun u ↦ _) =
              (liftM (OracleWorld.query world) >>= fun u ↦ _)
            exact bind_congr fun u ↦ ih u
      | inr req =>
          rw [stopBeforeWS_query_bind, ite_eq_right (not_onWorld_inr P req)]
          change stopBefore P (sign req >>= fun u ↦ runWorldSigning sign (next u)) =
            sign req >>= fun u ↦ runWorldSigning sign (stopBeforeWS (OnWorld P) (next u))
          rw [stopBefore_bind, stopBefore_of_isQueryBoundP_zero P (sign req) (hsign req),
            bind_map_left]
          exact bind_congr fun u ↦ ih u

theorem stopBefore_runSigning (P : OracleWorld.Domain → Prop) [DecidablePred P]
    (sign : Security.SignRequest → OracleComp HashSpec (Option Signature))
    (hsign : ∀ req, IsQueryBoundP (liftM (sign req) : OracleComp OracleWorld _) P 0) {α : Type}
    (comp : OracleComp (OracleWorld + SigningSpec) α) :
    stopBefore P (runSigning sign comp) = runSigning sign (stopBeforeWS (OnWorld P) comp) :=
  stopBefore_runWorldSigning P (fun req ↦ liftM (sign req)) hsign comp

theorem memoize_stopBeforeWS (P : OracleWorld.Domain → Prop) [DecidablePred P] {α : Type}
    (comp : OracleComp (OracleWorld + SigningSpec) α) (cache : QueryCache SigningSpec) :
    memoize (stopBeforeWS (OnWorld P) comp) cache = stopBeforeWS (OnWorld P) (memoize comp cache) := by
  induction comp using OracleComp.inductionOn generalizing cache with
  | pure a => simp [stopBeforeWS_pure, memoize_pure]
  | query_bind input next ih =>
      cases input with
      | inl world =>
          rw [stopBeforeWS_query_bind, memoize_base, stopBeforeWS_query_bind]
          by_cases hP : P world
          · simp [OnWorld, ite_eq_left hP, memoize_pure]
          · simp only [OnWorld, ite_eq_right hP, memoize_base]
            exact bind_congr fun u ↦ ih u cache
      | inr req =>
          rw [stopBeforeWS_query_bind, ite_eq_right (not_onWorld_inr P req),
            memoize_request, memoize_request]
          cases cache req with
          | none =>
              simp only [stopBeforeWS_query_bind, ite_eq_right (not_onWorld_inr P req)]
              exact bind_congr fun u ↦ ih u _
          | some ans =>
              simp only
              exact ih ans cache

theorem freshRequests_stopBeforeWS (P : (OracleWorld + SigningSpec).Domain → Prop)
    [DecidablePred P] {α : Type} {used : Set Security.SignRequest}
    {comp : OracleComp (OracleWorld + SigningSpec) α} (h : FreshRequests used comp) :
    FreshRequests used (stopBeforeWS P comp) := by
  induction h with
  | pure value => exact .pure _
  | base input next _ ih =>
      rw [stopBeforeWS_query_bind]
      split_ifs
      · exact .pure _
      · exact .base input _ ih
  | request input hnew next _ ih =>
      rw [stopBeforeWS_query_bind]
      split_ifs
      · exact .pure _
      · exact .request input hnew _ ih

/-- Memoizing the adversary can only help it to either win or trigger a `P`-stop. -/
theorem prob_stopBefore_table_le_memo (P : OracleWorld.Domain → Prop) [DecidablePred P]
    (adv : Adversary) (rnd : RandomizerOutputs) (pk : PublicKey) (sk : Security.SecretKey)
    (cache : QueryCache HashSpec)
    (hsign : ∀ req : Security.SignRequest, IsQueryBoundP (liftM (tableSign rnd sk req.leafIndex req.message :
      OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld _) P 0) :
    Pr{let x ← (simulateQ romImpl (stopBefore P
        (gameRest (tableScheme rnd) adv pk sk))).run' cache}[x = none ∨ x = some true] ≤
      Pr{let x ← (simulateQ romImpl (stopBefore P
        (gameRest (tableScheme rnd) (memoAdversary adv) pk sk))).run' cache}[
          x = none ∨ x = some true] := by
  let sign : Security.SignRequest → OracleComp HashSpec (Option Signature) :=
    fun req ↦ tableSign rnd sk req.leafIndex req.message
  rw [← runSigning_sourceGame, ← runSigning_sourceGame,
    stopBefore_runSigning P sign hsign, stopBefore_runSigning P sign hsign]
  change Pr{let x ← evaluateSource sign (stopBeforeWS (OnWorld P) (sourceGame pk adv)) cache}[
      x = none ∨ x = some true] ≤
    Pr{let x ← evaluateSource sign (stopBeforeWS (OnWorld P) (sourceGame pk (memoAdversary adv))) cache}[
      x = none ∨ x = some true]
  refine le_of_eq_of_le
    ((evalDist_runSigning_memoize sign (stopBeforeWS (OnWorld P) (sourceGame pk adv)) cache).prEvent_eq _) ?_
  change Pr{let x ← evaluateSource sign (memoize (stopBeforeWS (OnWorld P) (sourceGame pk adv)) ∅) cache}[
      x = none ∨ x = some true] ≤ _
  rw [memoize_stopBeforeWS, ← fst_transcriptReduction, ← snd_transcriptReduction,
    stopBeforeWS_map, stopBeforeWS_map, evaluateSource_map, evaluateSource_map]
  simp only [prEvent_map]
  apply prEvent_mono_of_support
  intro res hres hwin
  cases res with
  | none => exact Or.inl rfl
  | some p =>
      rcases hwin with hnone | htrue
      · cases hnone
      · simp only [Option.map_some, Option.some.injEq] at htrue ⊢
        have hsupp_stop := evaluateSource_support sign _ cache hres
        have hsupp := mem_support_of_some_mem_support_stopBeforeWS _ _ hsupp_stop
        exact Or.inr (transcriptReduction_win pk adv p hsupp htrue)

/-- Averaging over the randomizer table turns `tableScheme` into `Concrete.scheme` inside `stopBefore`. -/
theorem evalDist_stopBefore_table_memo (P : OracleWorld.Domain → Prop) [DecidablePred P]
    (adv : Adversary) (pk : PublicKey) (sk : Security.SecretKey) (cache : QueryCache HashSpec)
    (htable : ∀ rnd (req : Security.SignRequest), IsQueryBoundP (liftM (tableSign rnd sk req.leafIndex req.message :
      OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld _) P 0)
    (hmodel : ∀ req : Security.SignRequest, IsQueryBoundP (Concrete.scheme.sign sk req.leafIndex req.message) P 0) :
    (do
      let rnd ← sampleRandomizerOutputs
      (simulateQ romImpl (stopBefore P
        (gameRest (tableScheme rnd) (memoAdversary adv) pk sk))).run' cache) =ᵈ
      ((simulateQ romImpl (stopBefore P
        (gameRest Concrete.scheme (memoAdversary adv) pk sk))).run' cache) := by
  have hleft (rnd : RandomizerOutputs) :
      stopBefore P (gameRest (tableScheme rnd) (memoAdversary adv) pk sk) =
        runSigning (fun req : Security.SignRequest ↦ tableSign rnd sk req.leafIndex req.message)
          (stopBeforeWS (OnWorld P) (sourceGame pk (memoAdversary adv))) := by
    rw [← runSigning_sourceGame, stopBefore_runSigning P _ (htable rnd)]
  simp_rw [hleft]
  rw [← runWorldSigning_sourceGame]
  change (do let rnd ← sampleRandomizerOutputs; _) =ᵈ
    ((simulateQ romImpl (stopBefore P (runWorldSigning
      (fun req : Security.SignRequest ↦ Concrete.scheme.sign sk req.leafIndex req.message)
      (sourceGame pk (memoAdversary adv))))).run' cache)
  rw [stopBefore_runWorldSigning P _ hmodel]
  have h := evalDist_tableRequests randomOracle sk
    (stopBeforeWS (OnWorld P) (sourceGame pk (memoAdversary adv)))
    (freshRequests_stopBeforeWS _ (freshRequests_sourceGame_memo pk adv)) cache
  rw [worldHandler_randomOracle, ← simulateQ_runWorldSigning] at h
  have heq := h.map Prod.fst
  simpa only [StateT.run'_eq, map_bind, Concrete.scheme] using heq

/-! ## Section 3: Query bounds for pruned chain/leaf and pruned Merkle predicates -/

theorem not_prunedTweakable_encodingHashInput (r : LeafRange) (P : PublicParameter)
    (P' : PublicParameter) (root : Digest) (e : LeafIndex) (m : Message) (rnd : Randomness) :
    ¬PrunedTweakable r P (Concrete.encodingHashInput P' root e m rnd) := by
  rintro ((⟨e', ch, st, val, _, heq⟩ | ⟨e', ends, _, heq⟩) | ⟨l, nd, L, R, _, heq⟩)
  · exact encodingHashInput_ne_tweakableHashInput _ _ _ _ _ _ _ _ (by simp) heq
  · exact encodingHashInput_ne_tweakableHashInput _ _ _ _ _ _ _ _ (by simp [Concrete.leafPayload]) heq
  · exact encodingHashInput_ne_tweakableHashInput _ _ _ _ _ _ _ _ (by simp [Concrete.nodePayload]) heq

theorem tableSign_zero_of_not_encoding (Q : HashInput → Prop) [DecidablePred Q]
    (hQ : ∀ P root e m rnd, ¬Q (Concrete.encodingHashInput P root e m rnd))
    (rnd : RandomizerOutputs) (sk : Security.SecretKey) (req : Security.SignRequest) :
    IsQueryBoundP (liftM (tableSign rnd sk req.leafIndex req.message :
      OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld _) (hashBad Q) 0 := by
  have hattempt : ∀ (e : LeafIndex) (m : Message) (r0 : Randomness),
      IsQueryBoundP (Concrete.precomputedSignAttempt sk e m r0 :
        OracleComp HashSpec (Option Signature)) (fun x ↦ hashBad Q (.inr x)) 0 := by
    intro e m r0
    unfold Concrete.precomputedSignAttempt Concrete.encodingHash Concrete.oracleHash
    rw [HasQuery.instOfMonadLift_query, bind_assoc, isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (hQ _ _ _ _ _), fun _ ↦ ?_⟩
    simp only [pure_bind]
    split <;> exact isQueryBoundP_pure _ _ _
  have hfrom : ∀ (base : Randomness) (e : LeafIndex) (m : Message) (attempts trial : ℕ),
      IsQueryBoundP (tableSignFrom base sk e m attempts trial :
        OracleComp HashSpec (Option Signature)) (fun x ↦ hashBad Q (.inr x)) 0 := by
    intro base e m attempts
    induction attempts with
    | zero => intro _; exact isQueryBoundP_pure _ _ _
    | succ a ih =>
        intro trial
        rw [tableSignFrom]
        refine isQueryBoundP_bind_zero _ _ (hattempt _ _ _) fun res ↦ ?_
        split
        · exact isQueryBoundP_pure _ _ _
        · exact ih (trial + 1)
  exact IsQueryBoundP.liftComp_subSpec (q := hashBad Q) (fun _ ↦ Iff.rfl)
    (hfrom _ _ _ _ _)

theorem modelSign_zero_of_not_encoding (Q : HashInput → Prop) [DecidablePred Q]
    (hQ : ∀ P root e m rnd, ¬Q (Concrete.encodingHashInput P root e m rnd))
    (sk : Security.SecretKey) (req : Security.SignRequest) :
    IsQueryBoundP (Concrete.scheme.sign sk req.leafIndex req.message) (hashBad Q) 0 :=
  precomputedCappedSign_zero sk _ _ _ (fun _ ↦ id) fun _ ↦ hQ _ _ _ _ _

theorem tableSign_prunedHitPred_zero (r : LeafRange) (P : PublicParameter)
    (cache : QueryCache HashSpec) (rnd : RandomizerOutputs) (sk : Security.SecretKey)
    (req : Security.SignRequest) :
    IsQueryBoundP (liftM (tableSign rnd sk req.leafIndex req.message :
      OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld _)
        (prunedHitPred r P cache) 0 := by
  convert tableSign_zero_of_not_encoding (fun x ↦ PrunedChainOrLeaf r P x ∧ cache x ≠ none)
    (fun _ _ _ _ _ h ↦ not_prunedTweakable_encodingHashInput r P _ _ _ _ _ (Or.inl h.1))
    rnd sk req
  rfl

theorem modelSign_prunedHitPred_zero (r : LeafRange) (P : PublicParameter)
    (cache : QueryCache HashSpec) (sk : Security.SecretKey) (req : Security.SignRequest) :
    IsQueryBoundP (Concrete.scheme.sign sk req.leafIndex req.message) (prunedHitPred r P cache) 0 := by
  convert modelSign_zero_of_not_encoding (fun x ↦ PrunedChainOrLeaf r P x ∧ cache x ≠ none)
    (fun _ _ _ _ _ h ↦ not_prunedTweakable_encodingHashInput r P _ _ _ _ _ (Or.inl h.1))
    sk req
  rfl

theorem tableSign_prunedMerkle_zero (r : LeafRange) (P : PublicParameter)
    (rnd : RandomizerOutputs) (sk : Security.SecretKey) (req : Security.SignRequest) :
    IsQueryBoundP (liftM (tableSign rnd sk req.leafIndex req.message :
      OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld _)
        (hashBad (PrunedMerkle r P)) 0 :=
  tableSign_zero_of_not_encoding (PrunedMerkle r P)
    (fun _ _ _ _ _ h ↦ not_prunedTweakable_encodingHashInput r P _ _ _ _ _ (Or.inr h))
    rnd sk req

/-- Running `runSigning sign c` when `sign` makes 0 `P`-queries preserves a `P`-query bound. -/
theorem isQueryBoundP_runSigning_of_zero (P : OracleWorld.Domain → Prop) [DecidablePred P]
    (sign : Security.SignRequest → OracleComp HashSpec (Option Signature))
    (hsign : ∀ req, IsQueryBoundP (liftM (sign req) : OracleComp OracleWorld _) P 0)
    {α : Type} (c : OracleComp (OracleWorld + SigningSpec) α) :
    ∀ n, IsQueryBoundP c (OnWorld P) n → IsQueryBoundP (runSigning sign c) P n := by
  induction c using OracleComp.inductionOn with
  | pure _ => intro _ _; exact isQueryBoundP_pure _ _ _
  | query_bind input next ih =>
      intro n h
      rw [isQueryBoundP_query_bind_iff] at h
      cases input with
      | inl world =>
          change IsQueryBoundP (liftM (OracleWorld.query world) >>= fun u ↦
            runSigning sign (next u)) P n
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨h.1, fun u ↦ ih u _ (h.2 u)⟩
      | inr req =>
          change IsQueryBoundP ((liftM (sign req) : OracleComp OracleWorld _) >>= fun u ↦
            runSigning sign (next u)) P n
          have hnext := fun u ↦ h.2 u
          rw [ite_eq_right (not_onWorld_inr P req)] at hnext
          have := isQueryBoundP_bind (n := 0) (m := n) (hsign req) (fun u _ ↦ ih u n (hnext u))
          simpa using this

/-- Every `PrunedMerkle` query of `gameRest (tableScheme rnd) (toModelAdversaryPruned r main)` is
bounded by `q + verifyHashCalls`. -/
theorem gameRest_prunedMerkle_le (r : LeafRange) (P : PublicParameter) (q : ℕ)
    (main : leanXMSS.HashSig.PublicKey →
      OracleComp (leanXMSS.Generic.OracleWorld +
        (ActiveSigningRequest r →ₒ Option leanXMSS.Generic.Signature)) leanXMSS.Generic.Forgery)
    (hadv : ∀ pk, leanXMSS.Model.QueryCostAtMost (main pk) leanXMSS.Transfer.advHashCalls q)
    (rnd : RandomizerOutputs) (pk : PublicKey) (sk : Security.SecretKey)
    (cache : QueryCache HashSpec) :
    expectedSimulatedQueryCount romImpl (hashBad (PrunedMerkle r P))
        (gameRest (tableScheme rnd) (toModelAdversaryPruned r main) pk sk) cache ≤
      ((q + verifyHashCalls : ℕ) : ℝ≥0∞) := by
  rw [← runSigning_sourceGame, sourceGame, runSigning, simulateQ_bind,
    expectedSimulatedQueryCount_bind_tsum, Nat.cast_add]
  refine add_le_add ?_ ?_
  · have hadv_hash : IsQueryBoundP ((toModelAdversaryPruned r main).main pk)
        (OnWorld IsWorldHashQuery) q := by
      change IsQueryBoundP (toModelForgery <$> simulateQ (prunedAdversaryImpl r)
        (main (toRealPk pk))) _ q
      rw [isQueryBoundP_map_iff]
      exact prunedAdversaryImpl_own r _ q (hadv _)
    have hadv_m : IsQueryBoundP ((toModelAdversaryPruned r main).main pk)
        (OnWorld (hashBad (PrunedMerkle r P))) q :=
      IsQueryBoundP.of_imp (fun t ht ↦ by
        rcases t with (n | x) | req
        · exact ht.elim
        · exact rfl
        · exact ht.elim) hadv_hash
    have hrun := isQueryBoundP_runSigning_of_zero _ _ (tableSign_prunedMerkle_zero r P rnd sk) _ q hadv_m
    have hmap : expectedSimulatedQueryCount romImpl (hashBad (PrunedMerkle r P))
          (simulateQ (QueryImpl.ofLift OracleWorld (OracleComp OracleWorld) +
            fun req : Security.SignRequest ↦ (liftM (tableSign rnd sk req.leafIndex req.message :
              OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld _))
            (withRequestLog ((toModelAdversaryPruned r main).main pk))) cache =
        expectedSimulatedQueryCount romImpl (hashBad (PrunedMerkle r P))
          (runSigning (fun req : Security.SignRequest ↦ tableSign rnd sk req.leafIndex req.message)
            ((toModelAdversaryPruned r main).main pk)) cache := by
      conv_rhs => rw [← fst_withRequestLog ((toModelAdversaryPruned r main).main pk)]
      rw [runSigning, simulateQ_map, expectedSimulatedQueryCount_map]
    rw [hmap]
    exact expectedSimulatedQueryCount_le_of_isQueryBoundP _ _ _ _ _ hrun
  · calc _ ≤ ∑' res, Pr{let x ← (simulateQ romImpl (simulateQ _
            (withRequestLog ((toModelAdversaryPruned r main).main pk)))).run cache}[x = res] *
            (verifyHashCalls : ℝ≥0∞) := by
          refine tsum_le_tsum fun res ↦ mul_le_mul' le_rfl ?_
          rw [simulateQ_baseLift, simulateQ_ofLift_eq_self]
          have hfin : IsQueryBoundP (finishGame pk res.1) (hashBad (PrunedMerkle r P)) verifyHashCalls := by
            unfold finishGame
            rw [show verifyHashCalls = verifyHashCalls + 0 from rfl]
            refine isQueryBoundP_bind (IsQueryBoundP.of_imp (fun t ht ↦ ?_)
              (isQueryBoundP_liftM_of_total _ _ (total_verify _ _ _ _))) fun _ _ ↦
              isQueryBoundP_pure _ _ _
            rcases t with _ | _
            · exact absurd ht id
            · exact rfl
          exact expectedSimulatedQueryCount_le_of_isQueryBoundP _ _ _ _ _ hfin
      _ = (verifyHashCalls : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]

/-- `prunedSecretKey` built with `mergeSecrets r sAct sInact` agrees on all active leaves with
`prunedSecretKey` built with `sAct`. -/
theorem prunedSecretKey_mergeSecrets_agrees_active (r : LeafRange) (P : PublicParameter)
    (root : Digest) (sAct sInact : LeafIndex → ChainIndex → Digest)
    (surr : ActiveSlot r → Digest) (cache : QueryCache HashSpec) :
    SecretKeyAgreesActive r
      (prunedSecretKey r P root (mergeSecrets r sAct sInact) surr cache)
      (prunedSecretKey r P root sAct surr cache) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro e he ch d
    simp only [prunedSecretKey, mergeSecrets, ite_eq_left he]
  · intro e he l
    simp only [prunedSecretKey, Fin.val_castSucc]
    have hl : l.val < 32 := l.isLt
    have hb : e.val / 2 ^ l.val < 2 ^ (32 - l.val) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, show 32 - l.val + l.val = 32 by omega]
      exact lt_of_lt_of_eq e.isLt (by simp [leanXMSS.Generic.lifetime, leanXMSS.Generic.logLifetime])
    have hj_lt : Nat.xor (e.val / 2 ^ l.val) 1 < 2 ^ (32 - l.val) := by
      have hpos : 1 < 2 ^ (32 - l.val) := by
        have : 1 ≤ 32 - l.val := by omega
        exact lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) this)
      exact Nat.xor_lt_two_pow hb hpos
    have hj_life : Nat.xor (e.val / 2 ^ l.val) 1 < lifetime :=
      lt_of_lt_of_le hj_lt (by show 2 ^ (32 - l.val) ≤ 2 ^ 32; exact Nat.pow_le_pow_right (by decide) (by omega))
    have hval : (Concrete.authenticationPathNode e l).val = Nat.xor (e.val / 2 ^ l.val) 1 := by
      simp only [Concrete.authenticationPathNode]
      exact merkleNodeOfNat_val_of_lt hj_life
    rw [hval, prunedTreeNode_mergeSecrets r P sAct sInact surr l.val (by omega)
      (Nat.xor (e.val / 2 ^ l.val) 1) hj_lt]

/-! ## Section 4: Pruned ROM and RPM security -/

/-- **The pruned ROM security bound** at the adversary's own count `q`:
`(2q + ownModelSlack) / 2^144 + verifyHashCalls / 2^256 + (q + verifyHashCalls) / 2^288`. -/
noncomputable def romAdversaryBound (q : ℕ) : ℝ≥0∞ :=
  ((2 * q + ownModelSlack : ℕ) : ℝ≥0∞) / ((2 ^ 144 : ℕ) : ℝ≥0∞) +
    (verifyHashCalls : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
    ((q + verifyHashCalls : ℕ) : ℝ≥0∞) / ((2 ^ 288 : ℕ) : ℝ≥0∞)

/-- `prunedHitPred` on the full overlaid cache equals `PrunedChainOrLeaf ∧ prunedCacheOf ≠ none`
whenever `act` comes from `prunedHonestKeygen`. -/
private theorem prunedHitPred_overlay_iff {r : LeafRange} {P : PublicParameter}
    {secret : LeafIndex → ChainIndex → Digest} {out : ActiveSlot r → HashOutput}
    {below : (ActiveSlot r → Option HashInput) × QueryCache HashSpec}
    {act : Digest × QueryCache HashSpec}
    (hact : act ∈ support ((simulateQ randomOracle
      (prunedHonestKeygen r P secret (fun s ↦ truncateHash (out s)))).run ∅))
    (t : OracleWorld.Domain) :
    prunedHitPred r P (overlay (prunedCacheOf r below out) act.2) t ↔
      hashBad (fun x ↦ PrunedChainOrLeaf r P x ∧ prunedCacheOf r below out x ≠ none) t := by
  cases t with
  | inl _ => simp [prunedHitPred, hashBad]
  | inr x =>
      simp only [prunedHitPred, hashBad]
      constructor
      · rintro ⟨hC, hne⟩
        refine ⟨hC, fun hnone ↦ hne ?_⟩
        rw [overlay_of_none hnone]
        have honly : OnlyQueries (ActiveTweakable r P)
            (prunedHonestKeygen r P secret (fun s ↦ truncateHash (out s))) :=
          prunedTreeNode_onlyQueries_active r P secret _ treeHeight le_rfl 0 (by simp [treeHeight])
        exact onlyQueries_support_cache honly hact x fun hA ↦
          activeTweakable_disjoint_prunedTweakable hA (Or.inl hC)
      · rintro ⟨hC, hne⟩
        refine ⟨hC, ?_⟩
        cases hval : prunedCacheOf r below out x with
        | none => exact (hne hval).elim
        | some v => rw [overlay_of_some hval]; simp

/-- Helper: `AgreeOutside (A ∨ B ∨ C)` between `C_real` and `C_clean`. -/
private theorem agreeOutside_real_clean {r : LeafRange} (d : PrunedDerivations r)
    (below : (ActiveSlot r → Option HashInput) × QueryCache HashSpec)
    (act : QueryCache HashSpec) (seeds : MasterSeed × Residual) :
    AgreeOutside (fun x ↦
      SeedsHit x seeds ∨
      (PrunedChainOrLeaf r d.parameter x ∧ prunedCacheOf r below d.surrogates x ≠ none) ∨
      (PrunedMerkle r d.parameter x ∧ prunedDomain r below x))
      (overlay (progCachePruned r seeds.1 (d.withResidual seeds.2)) act) act := by
  intro x hnot
  have hseeds : ¬SeedsHit x seeds := fun h ↦ hnot (Or.inl h)
  have h := agreeOutside_overlay_progCachePruned r seeds.1 (d.withResidual seeds.2) act x
  rw [PrunedDerivations.withResidual_prf] at h
  exact h hseeds

/-- Helper: `AgreeOutside (A ∨ B ∨ C)` between `C_clean` and `C_full`. -/
private theorem agreeOutside_clean_full {r : LeafRange} {P : PublicParameter}
    {secret : LeafIndex → ChainIndex → Digest}
    {below : (ActiveSlot r → Option HashInput) × QueryCache HashSpec}
    (hbelow : below ∈ support (prunedForestBelow r P secret))
    (out : ActiveSlot r → HashOutput) (act : QueryCache HashSpec) (seeds : MasterSeed × Residual) :
    AgreeOutside (fun x ↦
      SeedsHit x seeds ∨
      (PrunedChainOrLeaf r P x ∧ prunedCacheOf r below out x ≠ none) ∨
      (PrunedMerkle r P x ∧ prunedDomain r below x))
      act (overlay (prunedCacheOf r below out) act) := by
  have inv := prunedSubtreesBelow_inv r P secret treeHeight le_rfl 0 (by simp [treeHeight])
    (Or.inl (activeNode_top r)) below hbelow
  intro x hnot
  cases hpc : prunedCacheOf r below out x with
  | none => rw [overlay_of_none hpc]
  | some v =>
      exfalso
      have hne : prunedCacheOf r below out x ≠ none := by rw [hpc]; simp
      have hdom : prunedDomain r below x := (prunedCacheOf_ne_none_iff inv out x).1 hne
      have hpruned : PrunedTweakable r P x := by
        rcases hdom with hc | ⟨s, hs⟩
        · by_contra hnp; exact hc (inv.cache_pruned x hnp)
        · exact inv.top_pruned s x hs
      rcases hpruned with hCL | hM
      · exact hnot (Or.inr (Or.inl ⟨hCL, hne⟩))
      · exact hnot (Or.inr (Or.inr ⟨hM, hdom⟩))

/-- Helper: `AgreeOutside` transitivity. -/
private theorem agreeOutside_trans {bad : HashInput → Prop} {c₁ c₂ c₃ : QueryCache HashSpec}
    (h12 : AgreeOutside bad c₁ c₂) (h23 : AgreeOutside bad c₂ c₃) :
    AgreeOutside bad c₁ c₃ :=
  fun x hx ↦ (h12 x hx).trans (h23 x hx)

/-- Helper: recombine `(param, ots, out, below, act)` into full `Concrete.scheme.keygen`. -/
private theorem evalDist_recombine_keygen (r : LeafRange) {β : Type}
    (F : (PublicKey × Security.SecretKey) × QueryCache HashSpec → ProbComp β) :
    (do
      let param ← ($ᵗ HashOutput : ProbComp HashOutput)
      let ots ← sampleOts
      let out ← sampleSurr r
      let P := truncateHash param
      let secret := secretsOf ots
      let below ← prunedForestBelow r P secret
      let act ← (simulateQ randomOracle
        (prunedHonestKeygen r P secret (fun s ↦ truncateHash (out s)))).run ∅
      let cFull := overlay (prunedCacheOf r below out) act.2
      F ((⟨act.1, P⟩, Concrete.precomputedSecretKey P act.1 secret cFull), cFull)) =ᵈ
    ((simulateQ romImpl Concrete.scheme.keygen).run ∅ >>= F) := by
  have houter :
      (do
        let param ← ($ᵗ HashOutput : ProbComp HashOutput)
        let ots ← sampleOts
        (simulateQ randomOracle (Concrete.honestKeygen (truncateHash param) (secretsOf ots) :
            OracleComp HashSpec Digest)).run ∅ >>=
          fun p ↦ F ((⟨p.1, truncateHash param⟩,
            Concrete.precomputedSecretKey (truncateHash param) p.1 (secretsOf ots) p.2), p.2)) =ᵈ
      ((simulateQ romImpl Concrete.scheme.keygen).run ∅ >>= F) := by
    change _ =ᵈ ((simulateQ romImpl Concrete.precomputedKeygen).run ∅ >>= F)
    unfold Concrete.precomputedKeygen
    simp only [run_lift_sample_bind, run_lift_hash_bind, bind_assoc, simulateQ_pure, StateT.run_pure,
      pure_bind]
    have hlog_rhs : ∀ (P : PublicParameter) (secret : LeafIndex → ChainIndex → Digest),
        ((simulateQ randomOracle (Concrete.honestKeygen P secret :
            OracleComp HashSpec Digest)).run ∅ >>=
          fun p ↦ F ((⟨p.1, P⟩, Concrete.precomputedSecretKey P p.1 secret p.2), p.2)) =ᵈ
        ((simulateQ randomOracle (Concrete.honestKeygen P secret :
            OracleComp HashSpec Digest).withQueryLog).run ∅ >>=
          fun p ↦ F ((⟨p.1.1, P⟩, Concrete.precomputedSecretKey P p.1.1 secret (hashCacheOfLog p.1.2)),
            p.2)) :=
      fun P secret ↦ (evalDist_logged (Concrete.honestKeygen P secret)
        (fun root cLog cFin ↦ F ((⟨root, P⟩, Concrete.precomputedSecretKey P root secret cLog), cFin))).symm
    refine (evalDist_samplePublicParameter_bind (fun P ↦ sampleOts >>= fun ots ↦
      (simulateQ randomOracle (Concrete.honestKeygen P (secretsOf ots) :
          OracleComp HashSpec Digest)).run ∅ >>=
        fun p ↦ F ((⟨p.1, P⟩, Concrete.precomputedSecretKey P p.1 (secretsOf ots) p.2), p.2))).symm.trans ?_
    refine EvalDistEq.bind_right _ fun P ↦ ?_
    refine (evalDist_sampleSecret_bind (fun secret ↦
      (simulateQ randomOracle (Concrete.honestKeygen P secret :
          OracleComp HashSpec Digest)).run ∅ >>=
        fun p ↦ F ((⟨p.1, P⟩, Concrete.precomputedSecretKey P p.1 secret p.2), p.2))).symm.trans ?_
    exact EvalDistEq.bind_right _ fun secret ↦ hlog_rhs P secret
  refine (EvalDistEq.bind_right _ fun param ↦
    EvalDistEq.bind_right _ fun ots ↦ ?_).trans houter
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  have hsp := (evalDist_honestKeygen_split r (truncateHash param) (secretsOf ots)).symm.bind_left
    (fun p ↦ F ((⟨p.1, truncateHash param⟩,
      Concrete.precomputedSecretKey (truncateHash param) p.1 (secretsOf ots) p.2), p.2))
  simpa only [bind_assoc, pure_bind] using hsp

/-- **Pruned ROM security**: for any leaf range `r : LeafRange` and adversary making at most `q`
own hash calls, its forging advantage in the pruned ROM game is at most `romAdversaryBound q`. -/
theorem pruned_rom_security (r : LeafRange) (q : ℕ)
    (main : leanXMSS.HashSig.PublicKey →
      OracleComp (leanXMSS.Generic.OracleWorld +
        (ActiveSigningRequest r →ₒ Option leanXMSS.Generic.Signature)) leanXMSS.Generic.Forgery)
    (hadv : ∀ pk, leanXMSS.Model.QueryCostAtMost (main pk) leanXMSS.Transfer.advHashCalls q) :
    Pr{let res ← leanXMSS.Transfer.romExperiment leanXMSS.HashSig.xofPrefix
        (schemeWithHash r) main}[res.1 = true] ≤ romAdversaryBound q := by
  by_cases hq : q < 2 ^ 143
  · let adv := toModelAdversaryPruned r main
    let madv := memoAdversary adv
    have hrange_adv : SignsOnlyInRange r adv := signsOnlyInRange_toModelAdversaryPruned r main
    have hrange_madv : SignsOnlyInRange r madv := signsOnlyInRange_memoAdversary r adv hrange_adv
    have hown_madv : OwnHashBound madv q := modelAdversaryPruned_own r q main hadv
    -- Step 1: Rewrite the pruned ROM game via `evalDist_prunedRomGame`, drop `withQueryLog`,
    -- and insert an independent sample `below ← prunedForestBelow r d.parameter d.secret`.
    have hgame_dist :
        ((simulateQ romImpl (prunedTaggedGame r main)).run' ∅) =ᵈ
        (do
          let d ← drawPrunedDerivations r
          let below ← prunedForestBelow r d.parameter d.secret
          let act ← (simulateQ randomOracle (prunedHonestRun d)).run ∅
          let seeds ← sampleSeeds
          (simulateQ romImpl (gameRest (tableScheme d.rnd) adv
            ⟨act.1, d.parameter⟩
            (prunedSecretKey r d.parameter act.1 d.secret
              (fun s ↦ truncateHash (d.surrogates s)) act.2))).run'
              (overlay (progCachePruned r seeds.1 (d.withResidual seeds.2)) act.2)) := by
      refine (evalDist_prunedRomGame r main).trans ?_
      refine EvalDistEq.bind_right _ fun d ↦ ?_
      have hlog := evalDist_logged (prunedHonestRun d)
        (fun root cLog cFin ↦ sampleSeeds >>= fun seeds ↦
          (simulateQ romImpl (gameRest (tableScheme d.rnd) adv
            ⟨root, d.parameter⟩
            (prunedSecretKey r d.parameter root d.secret
              (fun s ↦ truncateHash (d.surrogates s)) cLog))).run'
              (overlay (progCachePruned r seeds.1 (d.withResidual seeds.2)) cFin))
      refine hlog.trans ?_
      exact (OracleComp.EvalDistEq.bind_const (prunedForestBelow r d.parameter d.secret) _).symm
    -- Step 2: For fixed `(d, below, act)` in support, apply the 3-way stop split.
    have hpointwise : ∀ (d : PrunedDerivations r)
        (below : (ActiveSlot r → Option HashInput) × QueryCache HashSpec)
        (_hbelow : below ∈ support (prunedForestBelow r d.parameter d.secret))
        (act : Digest × QueryCache HashSpec)
        (_hact : act ∈ support ((simulateQ randomOracle (prunedHonestRun d)).run ∅)),
        let cFull := overlay (prunedCacheOf r below d.surrogates) act.2
        let pk : PublicKey := ⟨act.1, d.parameter⟩
        let skPruned := prunedSecretKey r d.parameter act.1 d.secret
          (fun s ↦ truncateHash (d.surrogates s)) act.2
        let skFull := Concrete.precomputedSecretKey d.parameter act.1 d.secret cFull
        Pr{let res ← sampleSeeds >>= fun seeds ↦
            (simulateQ romImpl (gameRest (tableScheme d.rnd) adv pk skPruned)).run'
              (overlay (progCachePruned r seeds.1 (d.withResidual seeds.2)) act.2)}[res = true] ≤
          Pr{let y ← (simulateQ romImpl (stopBefore (prunedHitPred r d.parameter cFull)
              (gameRest (tableScheme d.rnd) adv pk skFull))).run' cFull}[
                y = none ∨ y = some true] +
          (1 / ((2 ^ 256 : ℕ) : ℝ≥0∞)) *
            expectedSimulatedQueryCount romImpl (hashBad SeedShape)
              (gameRest (tableScheme d.rnd) adv pk skFull) cFull +
          Pr{let y ← (simulateQ romImpl (stopBefore
              (hashBad fun x ↦ PrunedMerkle r d.parameter x ∧ prunedDomain r below x)
              (gameRest (tableScheme d.rnd) adv pk skPruned))).run' act.2}[y = none] := by
      intro d below hbelow act hact cFull pk skPruned skFull
      have hagrees : SecretKeyAgreesActive r skPruned skFull :=
        prunedSecretKey_agrees_active r d.parameter d.secret hbelow d.surrogates
      have hgame_eq : gameRest (tableScheme d.rnd) adv pk skPruned =
          gameRest (tableScheme d.rnd) adv pk skFull :=
        gameRest_eq_of_agrees_active (tableScheme d.rnd)
          (fun _ he msg ↦ congrArg liftM (tableSign_eq_of_agrees_active hagrees d.rnd he msg))
          adv hrange_adv pk
      have hhit_eq : stopBefore (prunedHitPred r d.parameter cFull)
            (gameRest (tableScheme d.rnd) adv pk skFull) =
          stopBefore (hashBad fun x ↦
              PrunedChainOrLeaf r d.parameter x ∧ prunedCacheOf r below d.surrogates x ≠ none)
            (gameRest (tableScheme d.rnd) adv pk skFull) := by
        have hpred : prunedHitPred r d.parameter cFull =
            hashBad fun x ↦ PrunedChainOrLeaf r d.parameter x ∧
              prunedCacheOf r below d.surrogates x ≠ none := by
          funext t; exact propext (prunedHitPred_overlay_iff hact t)
        simp only [hpred]
      have hseed_bound :
          Pr{let y ← sampleSeeds >>= fun seeds ↦
              (simulateQ romImpl (stopBefore (hashBad fun x ↦ SeedsHit x seeds)
                (gameRest (tableScheme d.rnd) adv pk skFull))).run' cFull}[y = none] ≤
            (1 / ((2 ^ 256 : ℕ) : ℝ≥0∞)) *
              expectedSimulatedQueryCount romImpl (hashBad SeedShape)
                (gameRest (tableScheme d.rnd) adv pk skFull) cFull :=
        probOutput_stopBefore_le_expected shapedGuessBound_seeds _ cFull
      have hperSeed : ∀ seeds : MasterSeed × Residual,
          Pr{let res ← (simulateQ romImpl (gameRest (tableScheme d.rnd) adv pk skPruned)).run'
              (overlay (progCachePruned r seeds.1 (d.withResidual seeds.2)) act.2)}[res = true] ≤
            Pr{let y ← (simulateQ romImpl (stopBefore (prunedHitPred r d.parameter cFull)
                (gameRest (tableScheme d.rnd) adv pk skFull))).run' cFull}[
                  y = none ∨ y = some true] +
            Pr{let y ← (simulateQ romImpl (stopBefore (hashBad fun x ↦ SeedsHit x seeds)
                (gameRest (tableScheme d.rnd) adv pk skFull))).run' cFull}[y = none] +
            Pr{let y ← (simulateQ romImpl (stopBefore
                (hashBad fun x ↦ PrunedMerkle r d.parameter x ∧ prunedDomain r below x)
                (gameRest (tableScheme d.rnd) adv pk skPruned))).run' act.2}[y = none] := by
        intro seeds
        let A : HashInput → Prop := fun x ↦ SeedsHit x seeds
        let B : HashInput → Prop := fun x ↦
          PrunedChainOrLeaf r d.parameter x ∧ prunedCacheOf r below d.surrogates x ≠ none
        let C : HashInput → Prop := fun x ↦
          PrunedMerkle r d.parameter x ∧ prunedDomain r below x
        let cReal := overlay (progCachePruned r seeds.1 (d.withResidual seeds.2)) act.2
        let comp3 := stopBefore3 (hashBad A) (hashBad B) (hashBad C)
          (gameRest (tableScheme d.rnd) adv pk skPruned)
        have hRC := agreeOutside_real_clean d below act.2 seeds
        have hCF := agreeOutside_clean_full hbelow d.surrogates act.2 seeds
        have hRF := agreeOutside_trans hRC hCF
        have hsplit := prEvent_le_stopBefore3_split (hashBad A) (hashBad B) (hashBad C)
          (gameRest (tableScheme d.rnd) adv pk skPruned) cReal
        have h1 : Pr{let y ← (simulateQ romImpl comp3).run' cReal}[y = .done true ∨ y = .hitB] ≤
            Pr{let y ← (simulateQ romImpl (stopBefore (prunedHitPred r d.parameter cFull)
              (gameRest (tableScheme d.rnd) adv pk skFull))).run' cFull}[
                y = none ∨ y = some true] := by
          dsimp only [comp3]
          rw [run'_stopBefore3_eq A B C _ cReal cFull hRF, hgame_eq, hhit_eq]
          exact prEvent_stopBefore3_doneOrB_le (hashBad A) (hashBad B) (hashBad C) _ cFull
        have h2 : Pr{let y ← (simulateQ romImpl comp3).run' cReal}[y = .hitA] ≤
            Pr{let y ← (simulateQ romImpl (stopBefore (hashBad A)
              (gameRest (tableScheme d.rnd) adv pk skFull))).run' cFull}[y = none] := by
          dsimp only [comp3]
          rw [run'_stopBefore3_eq A B C _ cReal cFull hRF, hgame_eq]
          exact prEvent_stopBefore3_hitA_le (hashBad A) (hashBad B) (hashBad C) _ cFull
        have h3 : Pr{let y ← (simulateQ romImpl comp3).run' cReal}[y = .hitC] ≤
            Pr{let y ← (simulateQ romImpl (stopBefore (hashBad C)
              (gameRest (tableScheme d.rnd) adv pk skPruned))).run' act.2}[y = none] := by
          dsimp only [comp3]
          rw [run'_stopBefore3_eq A B C _ cReal act.2 hRC]
          exact prEvent_stopBefore3_hitC_le (hashBad A) (hashBad B) (hashBad C) _ act.2
        exact hsplit.trans (add_le_add (add_le_add h1 h2) h3)
      rw [OracleComp.prEvent_bind_eq_tsum]
      calc _ ≤ ∑' seeds, Pr{let s ← sampleSeeds}[s = seeds] *
            (Pr{let y ← (simulateQ romImpl (stopBefore (prunedHitPred r d.parameter cFull)
                (gameRest (tableScheme d.rnd) adv pk skFull))).run' cFull}[
                  y = none ∨ y = some true] +
              Pr{let y ← (simulateQ romImpl (stopBefore (hashBad fun x ↦ SeedsHit x seeds)
                (gameRest (tableScheme d.rnd) adv pk skFull))).run' cFull}[y = none] +
              Pr{let y ← (simulateQ romImpl (stopBefore
                (hashBad fun x ↦ PrunedMerkle r d.parameter x ∧ prunedDomain r below x)
                (gameRest (tableScheme d.rnd) adv pk skPruned))).run' act.2}[y = none]) :=
            tsum_le_tsum fun seeds ↦ mul_le_mul' le_rfl (hperSeed seeds)
        _ = Pr{let y ← (simulateQ romImpl (stopBefore (prunedHitPred r d.parameter cFull)
              (gameRest (tableScheme d.rnd) adv pk skFull))).run' cFull}[
                y = none ∨ y = some true] +
            Pr{let y ← sampleSeeds >>= fun seeds ↦
              (simulateQ romImpl (stopBefore (hashBad fun x ↦ SeedsHit x seeds)
                (gameRest (tableScheme d.rnd) adv pk skFull))).run' cFull}[y = none] +
            Pr{let y ← (simulateQ romImpl (stopBefore
              (hashBad fun x ↦ PrunedMerkle r d.parameter x ∧ prunedDomain r below x)
              (gameRest (tableScheme d.rnd) adv pk skPruned))).run' act.2}[y = none] := by
            simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one,
              one_mul, OracleComp.prEvent_bind_eq_tsum]
        _ ≤ _ := add_le_add (add_le_add le_rfl hseed_bound) le_rfl
    -- Step 3: Integrate the 3 terms over `(d, below, act)`.
    let sampleJoint : ProbComp (PrunedDerivations r ×
        ((ActiveSlot r → Option HashInput) × QueryCache HashSpec) ×
        (Digest × QueryCache HashSpec)) := do
      let d ← drawPrunedDerivations r
      let below ← prunedForestBelow r d.parameter d.secret
      let act ← (simulateQ randomOracle (prunedHonestRun d)).run ∅
      pure (d, below, act)
    let T1 : ℝ≥0∞ := ∑' j, Pr{let x ← sampleJoint}[x = j] *
      let d := j.1; let below := j.2.1; let act := j.2.2
      let cFull := overlay (prunedCacheOf r below d.surrogates) act.2
      let pk : PublicKey := ⟨act.1, d.parameter⟩
      let skFull := Concrete.precomputedSecretKey d.parameter act.1 d.secret cFull
      Pr{let y ← (simulateQ romImpl (stopBefore (prunedHitPred r d.parameter cFull)
          (gameRest (tableScheme d.rnd) adv pk skFull))).run' cFull}[y = none ∨ y = some true]
    let T2 : ℝ≥0∞ := ∑' j, Pr{let x ← sampleJoint}[x = j] *
      let d := j.1; let below := j.2.1; let act := j.2.2
      let cFull := overlay (prunedCacheOf r below d.surrogates) act.2
      let pk : PublicKey := ⟨act.1, d.parameter⟩
      let skFull := Concrete.precomputedSecretKey d.parameter act.1 d.secret cFull
      ((1 / ((2 ^ 256 : ℕ) : ℝ≥0∞)) *
        expectedSimulatedQueryCount romImpl (hashBad SeedShape)
          (gameRest (tableScheme d.rnd) adv pk skFull) cFull)
    let T3 : ℝ≥0∞ := ∑' j, Pr{let x ← sampleJoint}[x = j] *
      let d := j.1; let below := j.2.1; let act := j.2.2
      let pk : PublicKey := ⟨act.1, d.parameter⟩
      let skPruned := prunedSecretKey r d.parameter act.1 d.secret
        (fun s ↦ truncateHash (d.surrogates s)) act.2
      Pr{let y ← (simulateQ romImpl (stopBefore
          (hashBad fun x ↦ PrunedMerkle r d.parameter x ∧ prunedDomain r below x)
          (gameRest (tableScheme d.rnd) adv pk skPruned))).run' act.2}[y = none]
    have htotal_le : Pr{let res ← (leanXMSS.Transfer.romExperiment leanXMSS.HashSig.xofPrefix
        (schemeWithHash r) main)}[res.1 = true] ≤ T1 + T2 + T3 := by
      rw [prob_prunedRomGame_eq_tagged, hgame_dist.prEvent_eq (· = true)]
      have hflat : (do
            let d ← drawPrunedDerivations r
            let below ← prunedForestBelow r d.parameter d.secret
            let act ← (simulateQ randomOracle (prunedHonestRun d)).run ∅
            let seeds ← sampleSeeds
            (simulateQ romImpl (gameRest (tableScheme d.rnd) adv
              ⟨act.1, d.parameter⟩
              (prunedSecretKey r d.parameter act.1 d.secret
                (fun s ↦ truncateHash (d.surrogates s)) act.2))).run'
                (overlay (progCachePruned r seeds.1 (d.withResidual seeds.2)) act.2)) =
          (sampleJoint >>= fun j ↦ sampleSeeds >>= fun seeds ↦
            (simulateQ romImpl (gameRest (tableScheme j.1.rnd) adv
              ⟨j.2.2.1, j.1.parameter⟩
              (prunedSecretKey r j.1.parameter j.2.2.1 j.1.secret
                (fun s ↦ truncateHash (j.1.surrogates s)) j.2.2.2))).run'
                (overlay (progCachePruned r seeds.1 (j.1.withResidual seeds.2)) j.2.2.2)) := by
        simp only [sampleJoint, bind_assoc, pure_bind]
      rw [hflat, OracleComp.prEvent_bind_eq_tsum]
      simp only [T1, T2, T3, ← tsum_add]
      refine tsum_le_tsum fun j ↦ ?_
      by_cases hj : j ∈ support sampleJoint
      · simp only [sampleJoint, support_bind, support_pure, Set.mem_iUnion,
          Set.mem_singleton_iff] at hj
        obtain ⟨d, _, below, hbelow, act, hact, rfl⟩ := hj
        calc _ ≤ Pr{let x ← sampleJoint}[x = (d, below, act)] * _ :=
              mul_le_mul' le_rfl (hpointwise d below hbelow act hact)
          _ = _ := by ring
      · simp [(prEvent_eq_zero_of_not_mem_support _) hj]
    -- Helper: expand `∑' j, Pr[sampleJoint = j] * f j` into nested sums over `(param, ots, out, below, act, rnd)`.
    have htsum_joint : ∀ f : (PrunedDerivations r ×
        ((ActiveSlot r → Option HashInput) × QueryCache HashSpec) ×
        (Digest × QueryCache HashSpec)) → ℝ≥0∞,
        ∑' j, Pr{let x ← sampleJoint}[x = j] * f j =
        ∑' param, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = param] *
          ∑' ots, Pr{let x ← sampleOts}[x = ots] *
            ∑' out, Pr{let x ← sampleSurr r}[x = out] *
              ∑' below, Pr{let x ← prunedForestBelow r (truncateHash param) (secretsOf ots)}[x = below] *
                ∑' act, Pr{let x ← (simulateQ randomOracle (prunedHonestKeygen r
                    (truncateHash param) (secretsOf ots) (fun s ↦ truncateHash (out s)))).run ∅}[x = act] *
                  ∑' rnd, Pr{let x ← sampleRandomizerOutputs}[x = rnd] *
                    f (⟨param, ots, out, rnd⟩, below, act) := by
      intro f
      have hswap_joint : sampleJoint =ᵈ (do
          let param ← ($ᵗ HashOutput : ProbComp HashOutput)
          let ots ← sampleOts
          let out ← sampleSurr r
          let below ← prunedForestBelow r (truncateHash param) (secretsOf ots)
          let act ← (simulateQ randomOracle (prunedHonestKeygen r
              (truncateHash param) (secretsOf ots) (fun s ↦ truncateHash (out s)))).run ∅
          let rnd ← sampleRandomizerOutputs
          pure (⟨param, ots, out, rnd⟩, below, act)) := by
        unfold sampleJoint drawPrunedDerivations
        simp only [bind_assoc, pure_bind]
        refine EvalDistEq.bind_right _ fun param ↦ EvalDistEq.bind_right _ fun ots ↦
          EvalDistEq.bind_right _ fun out ↦ ?_
        have hsec : ∀ rnd, PrunedDerivations.secret ⟨param, ots, out, rnd⟩ = secretsOf ots := fun _ ↦ by
          funext e ch; exact secretOf_chains (ots e) ch
        have hpar : ∀ rnd, PrunedDerivations.parameter ⟨param, ots, out, rnd⟩ = truncateHash param :=
          fun _ ↦ rfl
        have hrun : ∀ rnd, prunedHonestRun ⟨param, ots, out, rnd⟩ =
            prunedHonestKeygen r (truncateHash param) (secretsOf ots) (fun s ↦ truncateHash (out s)) :=
          fun rnd ↦ by simp only [prunedHonestRun, hsec rnd, hpar rnd]; rfl
        simp only [hsec, hpar, hrun]
        refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
        refine EvalDistEq.bind_right _ fun below ↦ ?_
        exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
      rw [tsum_mul_eq_of_evalDistEq hswap_joint f]
      simp only [OracleComp.tsum_prEvent_bind_mul, OracleComp.tsum_prEvent_pure_mul]
    -- Step 4: Bound `T1` by the full-tree `stopBefore` probability against `Concrete.scheme` and `madv`.
    have hT1 : T1 ≤ Pr{let res ← (do
        let kr ← (simulateQ romImpl Concrete.scheme.keygen).run ∅
        (simulateQ romImpl (stopBefore (prunedHitPred r kr.1.1.parameter kr.2)
          (Seeded.gameRest Concrete.scheme madv kr.1.1 kr.1.2))).run' kr.2)}[
        res = none ∨ res = some true] := by
      dsimp only [T1]
      rw [htsum_joint]
      have hstep : ∀ param ots out below (act : Digest × QueryCache HashSpec),
          ∑' rnd, Pr{let x ← sampleRandomizerOutputs}[x = rnd] *
              Pr{let y ← (simulateQ romImpl (stopBefore
                (prunedHitPred r (truncateHash param) (overlay (prunedCacheOf r below out) act.2))
                (gameRest (tableScheme rnd) adv ⟨act.1, truncateHash param⟩
                  (Concrete.precomputedSecretKey (truncateHash param) act.1 (secretsOf ots)
                    (overlay (prunedCacheOf r below out) act.2))))).run'
                  (overlay (prunedCacheOf r below out) act.2)}[y = none ∨ y = some true] ≤
          Pr{let y ← (simulateQ romImpl (stopBefore
              (prunedHitPred r (truncateHash param) (overlay (prunedCacheOf r below out) act.2))
              (gameRest Concrete.scheme madv ⟨act.1, truncateHash param⟩
                (Concrete.precomputedSecretKey (truncateHash param) act.1 (secretsOf ots)
                  (overlay (prunedCacheOf r below out) act.2))))).run'
                (overlay (prunedCacheOf r below out) act.2)}[y = none ∨ y = some true] := by
        intro param ots out below act
        set P := truncateHash param
        set cFull := overlay (prunedCacheOf r below out) act.2
        set skFull := Concrete.precomputedSecretKey P act.1 (secretsOf ots) cFull
        calc _ ≤ ∑' rnd, Pr{let x ← sampleRandomizerOutputs}[x = rnd] *
              Pr{let y ← (simulateQ romImpl (stopBefore (prunedHitPred r P cFull)
                (gameRest (tableScheme rnd) madv ⟨act.1, P⟩ skFull))).run' cFull}[
                  y = none ∨ y = some true] :=
              tsum_le_tsum fun rnd ↦ mul_le_mul' le_rfl
                (prob_stopBefore_table_le_memo _ adv rnd ⟨act.1, P⟩ skFull cFull
                  (tableSign_prunedHitPred_zero r P cFull rnd skFull))
          _ = Pr{let y ← sampleRandomizerOutputs >>= fun rnd ↦
                (simulateQ romImpl (stopBefore (prunedHitPred r P cFull)
                  (gameRest (tableScheme rnd) madv ⟨act.1, P⟩ skFull))).run' cFull}[
                    y = none ∨ y = some true] :=
              (OracleComp.prEvent_bind_eq_tsum _ _ _).symm
          _ = _ :=
              (evalDist_stopBefore_table_memo _ adv ⟨act.1, P⟩ skFull cFull
                (fun rnd ↦ tableSign_prunedHitPred_zero r P cFull rnd skFull)
                (modelSign_prunedHitPred_zero r P cFull skFull)).prEvent_eq _
      have hsec_eq : ∀ param ots (out : ActiveSlot r → HashOutput) rnd,
          PrunedDerivations.secret ⟨param, ots, out, rnd⟩ = secretsOf ots := fun _ _ _ _ ↦ by
        funext e ch; exact secretOf_chains _ _
      let recombComp : ProbComp (Option Bool) := do
        let param ← ($ᵗ HashOutput : ProbComp HashOutput)
        let ots ← sampleOts
        let out ← sampleSurr r
        let P := truncateHash param
        let secret := secretsOf ots
        let below ← prunedForestBelow r P secret
        let act ← (simulateQ randomOracle
          (prunedHonestKeygen r P secret (fun s ↦ truncateHash (out s)))).run ∅
        let cFull := overlay (prunedCacheOf r below out) act.2
        (simulateQ romImpl (stopBefore (prunedHitPred r P cFull)
          (gameRest Concrete.scheme madv ⟨act.1, P⟩
            (Concrete.precomputedSecretKey P act.1 secret cFull)))).run' cFull
      calc _ ≤ ∑' param, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = param] *
            ∑' ots, Pr{let x ← sampleOts}[x = ots] *
              ∑' out, Pr{let x ← sampleSurr r}[x = out] *
                ∑' below, Pr{let x ← prunedForestBelow r (truncateHash param) (secretsOf ots)}[x = below] *
                  ∑' act, Pr{let x ← (simulateQ randomOracle (prunedHonestKeygen r
                      (truncateHash param) (secretsOf ots) (fun s ↦ truncateHash (out s)))).run ∅}[x = act] *
                    Pr{let y ← (simulateQ romImpl (stopBefore
                      (prunedHitPred r (truncateHash param) (overlay (prunedCacheOf r below out) act.2))
                      (gameRest Concrete.scheme madv ⟨act.1, truncateHash param⟩
                        (Concrete.precomputedSecretKey (truncateHash param) act.1 (secretsOf ots)
                          (overlay (prunedCacheOf r below out) act.2))))).run'
                        (overlay (prunedCacheOf r below out) act.2)}[y = none ∨ y = some true] := by
            refine tsum_le_tsum fun param ↦ mul_le_mul' le_rfl <|
              tsum_le_tsum fun ots ↦ mul_le_mul' le_rfl <|
                tsum_le_tsum fun out ↦ mul_le_mul' le_rfl <|
                  tsum_le_tsum fun below ↦ mul_le_mul' le_rfl <|
                    tsum_le_tsum fun act ↦ mul_le_mul' le_rfl ?_
            simpa only [hsec_eq, PrunedDerivations.parameter, keysParameter] using hstep param ots out below act
        _ = Pr{let res ← recombComp}[res = none ∨ res = some true] := by
            simp only [recombComp, OracleComp.prEvent_bind_eq_tsum]
        _ = _ := (evalDist_recombine_keygen r fun kr ↦
            (simulateQ romImpl (stopBefore (prunedHitPred r kr.1.1.parameter kr.2)
              (gameRest Concrete.scheme madv kr.1.1 kr.1.2))).run' kr.2).prEvent_eq _
    -- Step 5: Bound `T2` by `(∑' kr, Pr[keygen = kr] * extraTerm ...) / 2^256 + verifyHashCalls / 2^256`.
    have hT2 : T2 ≤
        (∑' kr, Pr{let x ← (simulateQ romImpl Concrete.scheme.keygen).run ∅}[x = kr] *
          extraTerm (hashBad SeedShape) madv kr) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
        (verifyHashCalls : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) := by
      dsimp only [T2]
      rw [htsum_joint]
      have hsec_eq : ∀ param ots (out : ActiveSlot r → HashOutput) rnd,
          PrunedDerivations.secret ⟨param, ots, out, rnd⟩ = secretsOf ots := fun _ _ _ _ ↦ by
        funext e ch; exact secretOf_chains _ _
      have hterm_eq : ∀ kr, extraTerm (hashBad SeedShape) madv kr = modelSeedQueries madv kr :=
        fun kr ↦ by rw [extraTerm, modelSeedQueries, runWorldSigning_eq_source kr.1.1]
      simp only [hterm_eq]
      have hstep : ∀ param ots out below (act : Digest × QueryCache HashSpec),
          ∑' rnd, Pr{let x ← sampleRandomizerOutputs}[x = rnd] *
              ((1 / ((2 ^ 256 : ℕ) : ℝ≥0∞)) *
                expectedSimulatedQueryCount romImpl (hashBad SeedShape)
                  (gameRest (tableScheme rnd) adv ⟨act.1, truncateHash param⟩
                    (Concrete.precomputedSecretKey (truncateHash param) act.1 (secretsOf ots)
                      (overlay (prunedCacheOf r below out) act.2)))
                  (overlay (prunedCacheOf r below out) act.2)) ≤
            (1 / ((2 ^ 256 : ℕ) : ℝ≥0∞)) *
              (modelSeedQueries madv ((⟨act.1, truncateHash param⟩,
                Concrete.precomputedSecretKey (truncateHash param) act.1 (secretsOf ots)
                  (overlay (prunedCacheOf r below out) act.2)),
                overlay (prunedCacheOf r below out) act.2) + verifyHashCalls) := by
        intro param ots out below act
        have hmul : ∀ rnd, Pr{let x ← sampleRandomizerOutputs}[x = rnd] *
            ((1 / ((2 ^ 256 : ℕ) : ℝ≥0∞)) *
              expectedSimulatedQueryCount romImpl (hashBad SeedShape)
                (gameRest (tableScheme rnd) adv ⟨act.1, truncateHash param⟩
                  (Concrete.precomputedSecretKey (truncateHash param) act.1 (secretsOf ots)
                    (overlay (prunedCacheOf r below out) act.2)))
                (overlay (prunedCacheOf r below out) act.2)) =
            (1 / ((2 ^ 256 : ℕ) : ℝ≥0∞)) *
              (Pr{let x ← sampleRandomizerOutputs}[x = rnd] *
                expectedSimulatedQueryCount romImpl (hashBad SeedShape)
                  (gameRest (tableScheme rnd) adv ⟨act.1, truncateHash param⟩
                    (Concrete.precomputedSecretKey (truncateHash param) act.1 (secretsOf ots)
                      (overlay (prunedCacheOf r below out) act.2)))
                  (overlay (prunedCacheOf r below out) act.2)) := fun rnd ↦ by ring
        simp_rw [hmul, ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl (tableSeedQueries_le adv _ _ _)
      have hrecomb :
          ∑' param, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = param] *
            ∑' ots, Pr{let x ← sampleOts}[x = ots] *
              ∑' out, Pr{let x ← sampleSurr r}[x = out] *
                ∑' below, Pr{let x ← prunedForestBelow r (truncateHash param) (secretsOf ots)}[x = below] *
                  ∑' act, Pr{let x ← (simulateQ randomOracle (prunedHonestKeygen r
                      (truncateHash param) (secretsOf ots) (fun s ↦ truncateHash (out s)))).run ∅}[x = act] *
                    modelSeedQueries madv ((⟨act.1, truncateHash param⟩,
                      Concrete.precomputedSecretKey (truncateHash param) act.1 (secretsOf ots)
                        (overlay (prunedCacheOf r below out) act.2)),
                      overlay (prunedCacheOf r below out) act.2) =
          ∑' kr, Pr{let x ← (simulateQ romImpl Concrete.scheme.keygen).run ∅}[x = kr] *
            modelSeedQueries madv kr := by
        have hd := evalDist_recombine_keygen r (fun kr ↦ (pure kr : ProbComp _))
        rw [bind_pure] at hd
        have heq := tsum_mul_eq_of_evalDistEq hd (modelSeedQueries madv)
        simpa only [OracleComp.tsum_prEvent_bind_mul, OracleComp.tsum_prEvent_pure_mul] using heq
      have hpull : ∀ {α : Type} (s : ProbComp α) (k : ℝ≥0∞) (f : α → ℝ≥0∞),
          ∑' a, Pr{let x ← s}[x = a] * (k * f a) = k * ∑' a, Pr{let x ← s}[x = a] * f a := by
        intro α s k f
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun a ↦ by ring
      have hadd : ∀ {α : Type} (s : ProbComp α) (f : α → ℝ≥0∞) (v : ℝ≥0∞),
          ∑' a, Pr{let x ← s}[x = a] * (f a + v) = (∑' a, Pr{let x ← s}[x = a] * f a) + v := by
        intro α s f v
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]
      calc _ ≤ ∑' param, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = param] *
            ∑' ots, Pr{let x ← sampleOts}[x = ots] *
              ∑' out, Pr{let x ← sampleSurr r}[x = out] *
                ∑' below, Pr{let x ← prunedForestBelow r (truncateHash param) (secretsOf ots)}[x = below] *
                  ∑' act, Pr{let x ← (simulateQ randomOracle (prunedHonestKeygen r
                      (truncateHash param) (secretsOf ots) (fun s ↦ truncateHash (out s)))).run ∅}[x = act] *
                    ((1 / ((2 ^ 256 : ℕ) : ℝ≥0∞)) *
                      (modelSeedQueries madv ((⟨act.1, truncateHash param⟩,
                        Concrete.precomputedSecretKey (truncateHash param) act.1 (secretsOf ots)
                          (overlay (prunedCacheOf r below out) act.2)),
                        overlay (prunedCacheOf r below out) act.2) + verifyHashCalls)) := by
            refine tsum_le_tsum fun param ↦ mul_le_mul' le_rfl <|
              tsum_le_tsum fun ots ↦ mul_le_mul' le_rfl <|
                tsum_le_tsum fun out ↦ mul_le_mul' le_rfl <|
                  tsum_le_tsum fun below ↦ mul_le_mul' le_rfl <|
                    tsum_le_tsum fun act ↦ mul_le_mul' le_rfl ?_
            simpa only [hsec_eq, PrunedDerivations.parameter, keysParameter] using hstep param ots out below act
        _ = (1 / ((2 ^ 256 : ℕ) : ℝ≥0∞)) *
              ((∑' kr, Pr{let x ← (simulateQ romImpl Concrete.scheme.keygen).run ∅}[x = kr] *
                  modelSeedQueries madv kr) + verifyHashCalls) := by
            rw [← hrecomb]
            simp only [hpull, hadd]
        _ = _ := by
            rw [mul_add]
            simp only [div_eq_mul_inv, one_mul, mul_comm]
    -- Step 6: Bound `T3` by `(q + verifyHashCalls) / 2^288` using `evalDist_sampleSecret_split`
    -- and `prEvent_prunedDomain_merkle_le`.
    have hT3 : T3 ≤ ((q + verifyHashCalls : ℕ) : ℝ≥0∞) / ((2 ^ 288 : ℕ) : ℝ≥0∞) := by
      let merkleComp : ProbComp (Option Bool) := do
        let param ← ($ᵗ HashOutput : ProbComp HashOutput)
        let ots ← sampleOts
        let out ← sampleSurr r
        let rnd ← sampleRandomizerOutputs
        let P := truncateHash param
        let secret := secretsOf ots
        let below ← prunedForestBelow r P secret
        let act ← (simulateQ randomOracle
          (prunedHonestKeygen r P secret (fun s ↦ truncateHash (out s)))).run ∅
        let skPruned := prunedSecretKey r P act.1 secret (fun s ↦ truncateHash (out s)) act.2
        (simulateQ romImpl (stopBefore
          (hashBad fun x ↦ PrunedMerkle r P x ∧ prunedDomain r below x)
          (gameRest (tableScheme rnd) adv ⟨act.1, P⟩ skPruned))).run' act.2
      have hT3_eq : T3 = Pr{let y ← merkleComp}[y = none] := by
        dsimp only [T3]
        rw [← OracleComp.prEvent_bind_eq_tsum]
        congr 2
        simp only [sampleJoint, drawPrunedDerivations, merkleComp, bind_assoc, pure_bind]
        refine bind_congr fun param ↦ bind_congr fun ots ↦ bind_congr fun out ↦
          bind_congr fun rnd ↦ ?_
        have hsec : PrunedDerivations.secret ⟨param, ots, out, rnd⟩ = secretsOf ots := by
          funext e ch; exact secretOf_chains _ _
        have hrun : prunedHonestRun ⟨param, ots, out, rnd⟩ =
            prunedHonestKeygen r (truncateHash param) (secretsOf ots) (fun s ↦ truncateHash (out s)) := by
          simp only [prunedHonestRun, hsec]; rfl
        simp only [hsec, hrun, PrunedDerivations.parameter, keysParameter]
      rw [hT3_eq]
      let splitComp : ProbComp (Option Bool) := do
        let param ← ($ᵗ HashOutput : ProbComp HashOutput)
        let P := truncateHash param
        let sAct ← Concrete.sampleSecret
        let out ← sampleSurr r
        let rnd ← sampleRandomizerOutputs
        let act ← (simulateQ randomOracle
          (prunedHonestKeygen r P sAct (fun s ↦ truncateHash (out s)))).run ∅
        let skAct := prunedSecretKey r P act.1 sAct (fun s ↦ truncateHash (out s)) act.2
        let below ← Concrete.sampleSecret >>= prunedForestBelow r P
        (simulateQ romImpl (stopBefore
          (hashBad fun x ↦ PrunedMerkle r P x ∧ prunedDomain r below x)
          (gameRest (tableScheme rnd) adv ⟨act.1, P⟩ skAct))).run' act.2
      have hsplit_dist : merkleComp =ᵈ splitComp := by
        unfold merkleComp splitComp
        refine EvalDistEq.bind_right _ fun param ↦ ?_
        set P := truncateHash param
        dsimp only
        refine (evalDist_sampleSecret_bind (fun secret ↦ do
          let out ← sampleSurr r
          let rnd ← sampleRandomizerOutputs
          let below ← prunedForestBelow r P secret
          let act ← (simulateQ randomOracle
            (prunedHonestKeygen r P secret (fun s ↦ truncateHash (out s)))).run ∅
          let skPruned := prunedSecretKey r P act.1 secret (fun s ↦ truncateHash (out s)) act.2
          (simulateQ romImpl (stopBefore
            (hashBad fun x ↦ PrunedMerkle r P x ∧ prunedDomain r below x)
            (gameRest (tableScheme rnd) adv ⟨act.1, P⟩ skPruned))).run' act.2)).symm.trans ?_
        refine ((evalDist_sampleSecret_split r).symm.bind_left _).trans ?_
        simp only [bind_assoc, pure_bind]
        refine EvalDistEq.bind_right _ fun sAct ↦ ?_
        have hrewrite : ∀ (sInact : LeafIndex → ChainIndex → Digest) (out : ActiveSlot r → HashOutput)
            (rnd : RandomizerOutputs),
            (do
              let below ← prunedForestBelow r P (mergeSecrets r sAct sInact)
              let act ← (simulateQ randomOracle
                (prunedHonestKeygen r P (mergeSecrets r sAct sInact)
                  (fun s ↦ truncateHash (out s)))).run ∅
              let skPruned := prunedSecretKey r P act.1 (mergeSecrets r sAct sInact)
                (fun s ↦ truncateHash (out s)) act.2
              (simulateQ romImpl (stopBefore
                (hashBad fun x ↦ PrunedMerkle r P x ∧ prunedDomain r below x)
                (gameRest (tableScheme rnd) adv ⟨act.1, P⟩ skPruned))).run' act.2) =ᵈ
            (do
              let act ← (simulateQ randomOracle
                (prunedHonestKeygen r P sAct (fun s ↦ truncateHash (out s)))).run ∅
              let skAct := prunedSecretKey r P act.1 sAct (fun s ↦ truncateHash (out s)) act.2
              let below ← prunedForestBelow r P sInact
              (simulateQ romImpl (stopBefore
                (hashBad fun x ↦ PrunedMerkle r P x ∧ prunedDomain r below x)
                (gameRest (tableScheme rnd) adv ⟨act.1, P⟩ skAct))).run' act.2) := by
          intro sInact out rnd
          rw [prunedForestBelow_mergeSecrets, prunedHonestKeygen_mergeSecrets]
          refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans (.of_eq ?_)
          refine bind_congr fun act ↦ bind_congr fun below ↦ ?_
          have hagr := prunedSecretKey_mergeSecrets_agrees_active r P act.1 sAct sInact
            (fun s ↦ truncateHash (out s)) act.2
          dsimp only
          rw [gameRest_eq_of_agrees_active (tableScheme rnd)
            (fun _ he msg ↦ congrArg liftM (tableSign_eq_of_agrees_active hagr rnd he msg))
            adv hrange_adv ⟨act.1, P⟩]
        refine (EvalDistEq.bind_right _ fun sInact ↦
          EvalDistEq.bind_right _ fun out ↦
            EvalDistEq.bind_right _ fun rnd ↦ hrewrite sInact out rnd).trans ?_
        refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
        refine EvalDistEq.bind_right _ fun out ↦ ?_
        refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
        refine EvalDistEq.bind_right _ fun rnd ↦ ?_
        refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
        refine EvalDistEq.bind_right _ fun act ↦ .of_eq rfl
      rw [hsplit_dist.prEvent_eq (· = none)]
      have hinner : ∀ (param : HashOutput) (sAct : LeafIndex → ChainIndex → Digest)
          (out : ActiveSlot r → HashOutput) (rnd : RandomizerOutputs)
          (act : Digest × QueryCache HashSpec),
          let P := truncateHash param
          let skAct := prunedSecretKey r P act.1 sAct (fun s ↦ truncateHash (out s)) act.2
          Pr{let y ← (Concrete.sampleSecret >>= prunedForestBelow r P) >>= fun below ↦
              (simulateQ romImpl (stopBefore
                (hashBad fun x ↦ PrunedMerkle r P x ∧ prunedDomain r below x)
                (gameRest (tableScheme rnd) adv ⟨act.1, P⟩ skAct))).run' act.2}[y = none] ≤
            ((q + verifyHashCalls : ℕ) : ℝ≥0∞) / ((2 ^ 288 : ℕ) : ℝ≥0∞) := by
        intro param sAct out rnd act P skAct
        have hguess : ShapedGuessBound (Concrete.sampleSecret >>= prunedForestBelow r P)
            (fun x below ↦ PrunedMerkle r P x ∧ prunedDomain r below x)
            (PrunedMerkle r P) (1 / ((2 ^ 288 : ℕ) : ℝ≥0∞)) :=
          ⟨fun x ↦ by
              simpa only [and_comm] using prEvent_prunedDomain_merkle_le r P x,
            fun _ _ h ↦ h.1⟩
        have hprob_le := probOutput_stopBefore_le_expected hguess
          (gameRest (tableScheme rnd) adv ⟨act.1, P⟩ skAct) act.2
        have hdec_eq : (Concrete.sampleSecret >>= prunedForestBelow r P) >>= (fun below ↦
            (simulateQ romImpl (stopBefore
              (hashBad fun x ↦ PrunedMerkle r P x ∧ prunedDomain r below x)
              (gameRest (tableScheme rnd) adv ⟨act.1, P⟩ skAct))).run' act.2) =
            (Concrete.sampleSecret >>= prunedForestBelow r P) >>= (fun below ↦
            (simulateQ romImpl (@stopBefore Bool
              (hashBad fun x ↦ PrunedMerkle r P x ∧ prunedDomain r below x)
              (fun a ↦ @instDecidablePredDomainSumNatHashInputOracleWorldHashBad
                (fun x ↦ PrunedMerkle r P x ∧ prunedDomain r below x)
                (fun a ↦ Classical.propDecidable _) a)
              (gameRest (tableScheme rnd) adv ⟨act.1, P⟩ skAct))).run' act.2) := by
          refine bind_congr fun below ↦ congrArg (fun c ↦ (simulateQ romImpl c).run' act.2) ?_
          congr 1
        rw [hdec_eq]
        calc _ ≤ (1 / ((2 ^ 288 : ℕ) : ℝ≥0∞)) *
              expectedSimulatedQueryCount romImpl (hashBad (PrunedMerkle r P))
                (gameRest (tableScheme rnd) adv ⟨act.1, P⟩ skAct) act.2 := hprob_le
          _ ≤ (1 / ((2 ^ 288 : ℕ) : ℝ≥0∞)) * ((q + verifyHashCalls : ℕ) : ℝ≥0∞) :=
              mul_le_mul' le_rfl (gameRest_prunedMerkle_le r P q main hadv rnd ⟨act.1, P⟩ skAct act.2)
          _ = _ := by simp only [div_eq_mul_inv, one_mul, mul_comm]
      have hbind_le : ∀ {α β : Type} (mx : ProbComp α) (f : α → ProbComp β) (p : β → Prop)
          (c : ℝ≥0∞), (∀ a, Pr{let y ← f a}[p y] ≤ c) → Pr{let y ← mx >>= f}[p y] ≤ c := by
        intro α β mx f p c hf
        rw [OracleComp.prEvent_bind_eq_tsum]
        calc _ ≤ ∑' a, Pr{let x ← mx}[x = a] * c :=
              tsum_le_tsum fun a ↦ mul_le_mul' le_rfl (hf a)
          _ = c := by rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]
      exact hbind_le _ _ _ _ fun param ↦
        hbind_le _ _ _ _ fun sAct ↦
          hbind_le _ _ _ _ fun out ↦
            hbind_le _ _ _ _ fun rnd ↦
              hbind_le _ _ _ _ fun act ↦ hinner param sAct out rnd act
    -- Step 7: Combine `T1 + T2 + T3` with `FirstLaneHit.concreteScheme_pruned_security`!
    have hmodel := concreteScheme_pruned_security r q madv hown_madv hrange_madv hq
      (hashBad SeedShape) offTweakable_seedShape
    calc Pr{let res ← (leanXMSS.Transfer.romExperiment leanXMSS.HashSig.xofPrefix
            (schemeWithHash r) main)}[res.1 = true]
        ≤ T1 + T2 + T3 := htotal_le
      _ ≤ (Pr{let res ← (do
            let kr ← (simulateQ romImpl Concrete.scheme.keygen).run ∅
            (simulateQ romImpl (stopBefore (prunedHitPred r kr.1.1.parameter kr.2)
              (Seeded.gameRest Concrete.scheme madv kr.1.1 kr.1.2))).run' kr.2)}[
            res = none ∨ res = some true] +
          (∑' kr, Pr{let x ← (simulateQ romImpl Concrete.scheme.keygen).run ∅}[x = kr] *
            extraTerm (hashBad SeedShape) madv kr) / ((2 ^ 256 : ℕ) : ℝ≥0∞)) +
          (verifyHashCalls : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) +
          ((q + verifyHashCalls : ℕ) : ℝ≥0∞) / ((2 ^ 288 : ℕ) : ℝ≥0∞) := by
          have h12 : T1 + T2 ≤ _ := add_le_add hT1 hT2
          rw [← add_assoc] at h12
          exact add_le_add h12 hT3
      _ ≤ romAdversaryBound q :=
          add_le_add (add_le_add hmodel le_rfl) le_rfl
  · calc Pr{let res ← (leanXMSS.Transfer.romExperiment leanXMSS.HashSig.xofPrefix
            (schemeWithHash r) main)}[res.1 = true]
        ≤ 1 := prEvent_le_one _
      _ = ((2 ^ 144 : ℕ) : ℝ≥0∞) / ((2 ^ 144 : ℕ) : ℝ≥0∞) :=
          (ENNReal.div_self (by norm_num) (ENNReal.natCast_ne_top _)).symm
      _ ≤ ((2 * q + ownModelSlack : ℕ) : ℝ≥0∞) / ((2 ^ 144 : ℕ) : ℝ≥0∞) :=
          ENNReal.div_le_div (by exact_mod_cast (show 2 ^ 144 ≤ 2 * q + ownModelSlack by omega)) le_rfl
      _ ≤ ((2 * q + ownModelSlack : ℕ) : ℝ≥0∞) / ((2 ^ 144 : ℕ) : ℝ≥0∞) +
            (verifyHashCalls : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) := le_self_add
      _ ≤ romAdversaryBound q := le_self_add

/-! ## Section 5: Lifting to the random-permutation model and 143-bit bound -/

/-- **The pruned ROM theorem in the form of `RomBoundAdv`**. -/
theorem romBoundAdv (r : LeafRange) :
    leanXMSS.Transfer.RomBoundAdv leanXMSS.Generic.xofReadingOf.cut (schemeWithHash r)
      romAdversaryBound leanXMSS.Generic.lifetime :=
  fun q main hq _ ↦ pruned_rom_security r q main hq

open leanXMSS.Generic.Cost.KeyGenerationAndSigning leanXMSS.Generic.Cost.Verification in
/-- **The pruned RPM bound** at `q` adversary calls of `π`/`π⁻¹` and at most `lifetime` signing
requests. -/
noncomputable def rpmBound (q : ℕ) : ℝ≥0∞ :=
  romAdversaryBound q +
    ((keygenCost + (q + signCost * leanXMSS.Generic.lifetime) + verifyCost : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509

/-- **Pruned leanXMSS in the random-permutation model**: for every leaf range `r : LeafRange`,
an adversary with at most `q` calls of `π`/`π⁻¹` and `lifetime` signing requests forges with
probability at most `rpmBound q`. -/
theorem rpm_security (r : LeafRange) :
    leanXMSS.Transfer.SufCma.AdvantageAtMost (sufCmaScheme r) leanXMSS.Generic.lifetime rpmBound := by
  apply advantageAtMost_of_overPermutation r
  exact leanXMSS.Transfer.advantageAtMost_of_romBoundAdv leanXMSS.Generic.keccakReading
    leanXMSS.Generic.xofReadingOf (schemeWithHash r) (romBoundAdv r)
    (fun seed ↦ scheme_eq r ▸ sufCmaScheme_generateKeys_cost r seed)
    (fun sk req ↦ scheme_eq r ▸ sufCmaScheme_sign_cost r sk req)
    (fun pk f ↦ scheme_eq r ▸ sufCmaScheme_verify_cost r pk f)

open leanXMSS.Generic.Cost leanXMSS.Generic.Cost.KeyGenerationAndSigning
  leanXMSS.Generic.Cost.Verification in
private theorem permutationCalls_le (q : ℕ) :
    keygenCost + (q + signCost * leanXMSS.Generic.lifetime) + verifyCost ≤ q + 2 ^ 100 := by
  have : keygenCost + signCost * leanXMSS.Generic.lifetime + verifyCost ≤ 2 ^ 100 := by
    simp only [keygenCost, signCost, verifyCost, otsLeafCost, otsSignCost, openCost,
      otsSecretsCost, oneTimePublicKeyCost, treeNodeCost, treePathCost, thCost,
      leanXMSS.Generic.chainCount, leanXMSS.Generic.logLifetime, leanXMSS.Generic.lifetime,
      leanXMSS.Generic.randomizerAttemptLimit]
    norm_num
  omega

private theorem div_two_pow_eq (n k N : ℕ) (hk : k ≤ N) :
    (n : ℝ≥0∞) / ((2 ^ k : ℕ) : ℝ≥0∞) =
      ((n * 2 ^ (N - k) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow, show k + j - k = j by omega,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_assoc]
  congr 1
  rw [mul_comm ((2 : ℝ≥0∞)⁻¹ ^ k), ← mul_assoc, ← mul_pow,
    ENNReal.mul_inv_cancel two_ne_zero ofNat_ne_top, one_pow, one_mul]

set_option exponentiation.threshold 600 in
/-- **The pruned RPM bound below `2^143` calls**: at most `(2q + ownModelSlack + 1) · 2^-144`,
matching the exact 143-bit security level of the full-tree scheme! -/
theorem rpmBound_le_two (q : ℕ) (hq : q < 2 ^ 143) :
    rpmBound q ≤ ((2 * q + (ownModelSlack + 1) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 144 := by
  set Q := leanXMSS.Generic.Cost.KeyGenerationAndSigning.keygenCost +
    (q + leanXMSS.Generic.Cost.KeyGenerationAndSigning.signCost * leanXMSS.Generic.lifetime) +
    leanXMSS.Generic.Cost.Verification.verifyCost with hQdef
  have hQ : Q ≤ 2 ^ 143 + 2 ^ 100 := (permutationCalls_le q).trans (by omega)
  have hnat : (2 * q + ownModelSlack) * 2 ^ 365 + verifyHashCalls * 2 ^ 253 +
      (q + verifyHashCalls) * 2 ^ 221 + Q ^ 2 ≤
      (2 * q + (ownModelSlack + 1)) * 2 ^ 365 := by
    have hQ2 : Q ^ 2 ≤ (2 ^ 143 + 2 ^ 100) ^ 2 := Nat.pow_le_pow_left hQ 2
    have hnum : 103 * 2 ^ 253 + (2 ^ 143 + 103) * 2 ^ 221 + (2 ^ 143 + 2 ^ 100) ^ 2 ≤ 2 ^ 365 := by
      norm_num
    rw [verifyHashCalls_eq]
    clear_value Q
    nlinarith
  have hsq : ((Q : ℝ≥0∞)) ^ 2 / 2 ^ 509 = ((Q ^ 2 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 509 := by
    rw [div_eq_mul_inv, ENNReal.inv_pow, Nat.cast_pow]
  have hrhs : ((2 * q + (ownModelSlack + 1) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 144 =
      (((2 * q + (ownModelSlack + 1)) * 2 ^ (509 - 144) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 509 := by
    rw [← div_two_pow_eq _ 144 509 (by norm_num), div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.inv_pow]
  unfold rpmBound romAdversaryBound
  rw [← hQdef, hsq, hrhs, div_two_pow_eq _ 144 509 (by norm_num),
    div_two_pow_eq _ 256 509 (by norm_num), div_two_pow_eq _ 288 509 (by norm_num),
    ← add_mul, ← add_mul, ← add_mul]
  gcongr
  simp only [← Nat.cast_add]
  exact_mod_cast (by simpa using hnat)

end leanXMSS.Pruned
end

end
