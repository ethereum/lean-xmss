module

public import Proof.MultiUser.Unified.Oracle
public import Proof.MultiUser.Infrastructure.Eager

@[expose] public section

/-!
# Scheme algorithms under the unified oracle: evaluation, replay, trace

A scheme algorithm `prog : OracleComp SchemeHashSpec α` runs in the unified world as
`simulateQ uHash prog`: every hash call is one query of the unified oracle.

* `evalH` and `logH` unfold along `pure`, a hash call, and `bind` (`evalH_query_bind`,
  `logH_query_bind`, `evalH_bind`, `logH_bind`).
* `evalH_logH_congr`: two functions that agree on the inputs that `prog` queries under the first
  give `prog` the same value and the same queried inputs.
* `run_uHash_replay`: under the lazy random oracle `RandomOracleModel.impl D Rng`, a run of
  `simulateQ uHash prog` only adds to the cache, and from every cache that holds what the run left,
  `prog` returns the same value and leaves the cache as it is.
* `run_uHash_trace`: under a handler that keeps a log of the hash calls that it answered, the value
  of `prog` is its value `evalH H prog` under every function `H` that extends the final log, and the
  inputs that `prog` queries under such `H` are in the log.
-/

open OracleComp OracleSpec

namespace leanXMSS.MultiUser

open RandomOracleModel leanXMSS.Generic

variable {α β : Type}

/-! ## `evalH` and `logH`, step by step -/

@[simp] theorem evalH_pure (H : HashFun) (a : α) :
    evalH H (pure a : OracleComp SchemeHashSpec α) = a := by
  simp only [evalH, simulateQ_pure]
  rfl

theorem evalH_query_bind (H : HashFun) (t : SchemeHashSpec.Domain)
    (k : SchemeHashSpec.Range t → OracleComp SchemeHashSpec α) :
    evalH H (liftM (SchemeHashSpec.query t) >>= k) = evalH H (k (callAnswer t (H (callInput t)))) := by
  simp only [evalH, simulateQ_bind, simulateQ_spec_query]
  rfl

theorem evalH_bind (H : HashFun) (oa : OracleComp SchemeHashSpec α)
    (f : α → OracleComp SchemeHashSpec β) : evalH H (oa >>= f) = evalH H (f (evalH H oa)) := by
  simp only [evalH, simulateQ_bind]
  rfl

theorem evalH_map (H : HashFun) (oa : OracleComp SchemeHashSpec α) (f : α → β) :
    evalH H (f <$> oa) = f (evalH H oa) := by
  simp only [evalH, simulateQ_map]
  rfl

@[simp] theorem logH_pure (H : HashFun) (a : α) :
    logH H (pure a : OracleComp SchemeHashSpec α) = [] := by
  simp only [logH, simulateQ_pure]
  rfl

theorem logH_query_bind (H : HashFun) (t : SchemeHashSpec.Domain)
    (k : SchemeHashSpec.Range t → OracleComp SchemeHashSpec α) :
    logH H (liftM (SchemeHashSpec.query t) >>= k) =
      callInput t :: logH H (k (callAnswer t (H (callInput t)))) := by
  simp only [logH, simulateQ_bind, simulateQ_spec_query, QueryImpl.withLogging_apply,
    WriterT.run_bind', bind_pure_comp]
  rfl

/-- The log of a bind: the log of the first part, then that of the continuation at its value. -/
theorem logH_bind (H : HashFun) (oa : OracleComp SchemeHashSpec α)
    (f : α → OracleComp SchemeHashSpec β) :
    logH H (oa >>= f) = logH H oa ++ logH H (f (evalH H oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [bind_assoc, logH_query_bind, logH_query_bind, ih, evalH_query_bind]
    rfl

theorem logH_map (H : HashFun) (oa : OracleComp SchemeHashSpec α) (f : α → β) :
    logH H (f <$> oa) = logH H oa := by
  rw [map_eq_bind_pure_comp, logH_bind]
  simp

/-- **Two functions that agree on what is queried.** A scheme algorithm has the same value and
queries the same inputs under two functions that agree on the inputs that it queries under the
first. -/
theorem evalH_logH_congr (oa : OracleComp SchemeHashSpec α) {H H' : HashFun}
    (hH : ∀ x ∈ logH H oa, H' x = H x) : evalH H' oa = evalH H oa ∧ logH H' oa = logH H oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [logH_query_bind] at hH
    have hin : H' (callInput t) = H (callInput t) := hH _ List.mem_cons_self
    obtain ⟨hval, hlog⟩ := ih (callAnswer t (H (callInput t))) fun x hx =>
      hH x (List.mem_cons_of_mem _ hx)
    rw [evalH_query_bind, evalH_query_bind, logH_query_bind, logH_query_bind, hin]
    exact ⟨hval, congrArg _ hlog⟩

/-! ## Under the lazy random oracle -/

/-- A hash call of a scheme algorithm and its continuation, under the lazy random oracle. -/
theorem run_uHash_bind (t : SchemeHashSpec.Domain)
    (rest : SchemeHashSpec.Range t → OracleComp UWorld α) (c : Eager.Cache D Rng) :
    (simulateQ (impl D Rng) (uHash t >>= rest)).run c =
      (Eager.hashStep (callInput t)).run c >>= fun z =>
        (simulateQ (impl D Rng) (rest (callAnswer t z.1))).run z.2 := by
  simp only [uHash, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_map_left]
  rfl

/-- `simulateQ uHash` of a hash call and its continuation. -/
theorem simulateQ_uHash_query_bind (t : SchemeHashSpec.Domain)
    (k : SchemeHashSpec.Range t → OracleComp SchemeHashSpec α) :
    simulateQ uHash (liftM (SchemeHashSpec.query t) >>= k) =
      uHash t >>= fun u => simulateQ uHash (k u) := by
  rw [simulateQ_bind, simulateQ_spec_query]

/-- **A scheme algorithm, run again.** A run only adds to the cache, and from every cache that
holds what the run left the algorithm returns the same value and changes nothing. -/
theorem run_uHash_replay (prog : OracleComp SchemeHashSpec α) (c : Eager.Cache D Rng)
    (w : α × Eager.Cache D Rng)
    (hw : w ∈ support ((simulateQ (impl D Rng) (simulateQ uHash prog)).run c)) :
    c ≤ w.2 ∧ ∀ c', w.2 ≤ c' →
      (simulateQ (impl D Rng) (simulateQ uHash prog)).run c' = pure (w.1, c') := by
  induction prog using OracleComp.inductionOn generalizing c with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw ⊢
    subst hw
    exact ⟨le_rfl, fun c' _ => rfl⟩
  | query_bind t rest ih =>
    rw [simulateQ_uHash_query_bind] at hw ⊢
    rw [run_uHash_bind, Eager.hashStep_run] at hw
    have key : ∀ y : Rng, ∀ c₁ : Eager.Cache D Rng, c ≤ c₁ → c₁ (callInput t) = some y →
        w ∈ support ((simulateQ (impl D Rng)
          (simulateQ uHash (rest (callAnswer t y)))).run c₁) →
        c ≤ w.2 ∧ ∀ c', w.2 ≤ c' →
          (simulateQ (impl D Rng) (uHash t >>= fun u => simulateQ uHash (rest u))).run c' =
            pure (w.1, c') := by
      intro y c₁ hc hy hw'
      obtain ⟨hle, hrun⟩ := ih _ c₁ hw'
      refine ⟨hc.trans hle, fun c' hc' => ?_⟩
      rw [run_uHash_bind, Eager.hashStep_run, hc' (hle hy)]
      exact (pure_bind _ _).trans (hrun c' hc')
    rcases hc : c (callInput t) with _ | y
    · rw [hc] at hw
      simp only [support_bind, support_map, Set.mem_iUnion, Set.mem_image] at hw
      obtain ⟨z, ⟨y, -, rfl⟩, hw⟩ := hw
      exact key y _ (QueryCache.le_cacheQuery c hc) (QueryCache.cacheQuery_self c _ y) hw
    · rw [hc] at hw
      simp only [pure_bind] at hw
      exact key y c le_rfl hc hw

/-- **A scheme algorithm under a handler with a log.** `I` is kept by the hash calls, the log `ℓ`
only grows, and as long as the handler answers (`ok`) the answer of a hash call is logged. Then a
scheme algorithm keeps `I`, lets the log grow, and returns its value under every function that
extends the log at the end; under such a function it queries logged inputs only. -/
theorem run_uHash_trace {σ : Type} (prog : OracleComp SchemeHashSpec α)
    (impl : QueryImpl UWorld (StateT σ ProbComp)) (I : σ → Prop) (ℓ : σ → D → Option Rng)
    (ok : σ → Prop)
    (hstep : ∀ x s, I s → ∀ r ∈ support ((impl (.inr x)).run s),
      I r.2 ∧ (∀ x' y', ℓ s x' = some y' → ℓ r.2 x' = some y') ∧
        (ok r.2 → ok s ∧ ℓ r.2 x = some r.1))
    {s : σ} (hs : I s) {r : α × σ} (hr : r ∈ support ((simulateQ impl (simulateQ uHash prog)).run s)) :
    I r.2 ∧ (∀ x' y', ℓ s x' = some y' → ℓ r.2 x' = some y') ∧
      (ok r.2 → ok s ∧ ∀ H : HashFun, (∀ x' y', ℓ r.2 x' = some y' → H x' = y') →
        r.1 = evalH H prog ∧ ∀ x ∈ logH H prog, (ℓ r.2 x).isSome = true) := by
  induction prog using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨hs, fun _ _ h => h, fun hok => ⟨hok, fun H _ => ⟨by simp, by simp⟩⟩⟩
  | query_bind t rest ih =>
    rw [simulateQ_uHash_query_bind] at hr
    simp only [uHash, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_map_left,
      mem_support_bind_iff] at hr
    obtain ⟨r1, hr1, hr⟩ := hr
    obtain ⟨hI1, hmono1, hok1⟩ := hstep (callInput t) s hs r1 hr1
    obtain ⟨hI, hmono, hok⟩ := ih (callAnswer t r1.1) hI1 hr
    refine ⟨hI, fun x' y' hxy => hmono x' y' (hmono1 x' y' hxy), fun hokr => ?_⟩
    obtain ⟨hok1', hrest⟩ := hok hokr
    obtain ⟨hoks, hlog⟩ := hok1 hok1'
    refine ⟨hoks, fun H hH => ?_⟩
    have hHin : H (callInput t) = r1.1 := hH _ r1.1 (hmono _ r1.1 hlog)
    obtain ⟨hval, hlogs⟩ := hrest H hH
    rw [evalH_query_bind, logH_query_bind, hHin]
    refine ⟨hval, fun x' hx' => ?_⟩
    rcases List.mem_cons.mp hx' with rfl | hx'
    · rw [hmono _ _ hlog]
      rfl
    · exact hlogs x' hx'

end leanXMSS.MultiUser

end
