module

public import Proof.MultiUser.Infrastructure.Handlers

@[expose] public section

/-!
# Two games that agree while a budget holds

Two handlers answer the queries of one computation, in two monads. Each monad runs, from a state,
as a probabilistic computation (`Runner`). The states of the two runs are related, and the first
state carries a budget.

While the budget holds, every query is answered in one of two ways: either the answer of the
first handler exceeds the budget whatever happens, or the two answers are the two sides of one
joint experiment whose states are related again. Once the budget is exceeded it stays exceeded.

Then whatever is counted in the first game only while its budget holds, is counted in the
second game at least as often (`expectedValue_run_le_of_coupled`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser

/-- A way to run the computations of a monad from a state, as probabilistic computations. -/
structure Runner (m : Type → Type) [Monad m] (σ : Type) where
  /-- Run a computation from a state. -/
  run : {α : Type} → m α → σ → ProbComp (α × σ)
  run_pure : ∀ {α : Type} (a : α) (s : σ), run (pure a) s = pure (a, s)
  run_bind : ∀ {α β : Type} (x : m α) (f : α → m β) (s : σ),
    run (x >>= f) s = run x s >>= fun w => run (f w.1) w.2

variable {ι : Type} {spec : OracleSpec ι} {m m₁ m₂ : Type → Type} [Monad m] [LawfulMonad m]
  [Monad m₁] [LawfulMonad m₁] [Monad m₂] [LawfulMonad m₂] {σ σ₁ σ₂ α : Type}

/-- A query and its continuation, answered by a handler and run from a state. -/
theorem Runner.run_simulateQ_query_bind (D : Runner m σ) (h : QueryImpl spec m) (t : spec.Domain)
    (oa : spec.Range t → OracleComp spec α) (s : σ) :
    D.run (simulateQ h (liftM (spec.query t) >>= oa)) s =
      D.run (h t) s >>= fun w => D.run (simulateQ h (oa w.1)) w.2 := by
  rw [simulateQ_query_bind]
  exact D.run_bind (h t) (fun u => simulateQ h (oa u)) s

/-- A budget that no query restores is not restored by a run. -/
theorem Runner.not_ok_of_mem_support (D : Runner m σ) (h : QueryImpl spec m) (ok : σ → Prop)
    (hbad : ∀ t s, ¬ ok s → ∀ w ∈ support (D.run (h t) s), ¬ ok w.2)
    (oa : OracleComp spec α) (s : σ) (hs : ¬ ok s) :
    ∀ w ∈ support (D.run (simulateQ h oa) s), ¬ ok w.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x =>
    intro w hw
    rw [simulateQ_pure, D.run_pure, support_pure, Set.mem_singleton_iff] at hw
    rw [hw]
    exact hs
  | query_bind t oa ih =>
    intro w hw
    rw [D.run_simulateQ_query_bind, support_bind] at hw
    simp only [Set.mem_iUnion] at hw
    obtain ⟨u, hu, hw⟩ := hw
    exact ih u.1 u.2 (hbad t s hs u hu) w hw

/-- What is counted only while the budget holds is not counted from a state beyond the
budget. -/
theorem Runner.expectedValue_eq_zero (D : Runner m σ) (h : QueryImpl spec m) (ok : σ → Prop)
    (hbad : ∀ t s, ¬ ok s → ∀ w ∈ support (D.run (h t) s), ¬ ok w.2)
    (g : α × σ → ℝ≥0∞) (hg : ∀ w, ¬ ok w.2 → g w = 0)
    (oa : OracleComp spec α) (s : σ) (hs : ¬ ok s) :
    expectedValue (D.run (simulateQ h oa) s) g = 0 := by
  rw [expectedValue_congr_of_support (h := fun _ => 0) fun w hw =>
    hg w (D.not_ok_of_mem_support h ok hbad oa s hs w hw)]
  simp [expectedValue_def]

/-- **Two games that agree while a budget holds.** -/
theorem expectedValue_run_le_of_coupled (D₁ : Runner m₁ σ₁) (D₂ : Runner m₂ σ₂)
    (h₁ : QueryImpl spec m₁) (h₂ : QueryImpl spec m₂) (R : σ₁ → σ₂ → Prop) (ok : σ₁ → Prop)
    (hbad : ∀ t s, ¬ ok s → ∀ w ∈ support (D₁.run (h₁ t) s), ¬ ok w.2)
    (hstep : ∀ t s₁ s₂, R s₁ s₂ → ok s₁ →
      (∀ w ∈ support (D₁.run (h₁ t) s₁), ¬ ok w.2) ∨
      ∃ J : ProbComp (spec.Range t × σ₁ × σ₂),
        (∀ f : spec.Range t × σ₁ → ℝ≥0∞,
          expectedValue (D₁.run (h₁ t) s₁) f = expectedValue J fun j => f (j.1, j.2.1)) ∧
        (∀ f : spec.Range t × σ₂ → ℝ≥0∞,
          expectedValue (D₂.run (h₂ t) s₂) f = expectedValue J fun j => f (j.1, j.2.2)) ∧
        ∀ j ∈ support J, R j.2.1 j.2.2)
    (g₁ : α × σ₁ → ℝ≥0∞) (g₂ : α × σ₂ → ℝ≥0∞) (hg0 : ∀ w, ¬ ok w.2 → g₁ w = 0)
    (hg : ∀ a s₁ s₂, R s₁ s₂ → ok s₁ → g₁ (a, s₁) ≤ g₂ (a, s₂))
    (oa : OracleComp spec α) (s₁ : σ₁) (s₂ : σ₂) (hR : R s₁ s₂) :
    expectedValue (D₁.run (simulateQ h₁ oa) s₁) g₁ ≤
      expectedValue (D₂.run (simulateQ h₂ oa) s₂) g₂ := by
  induction oa using OracleComp.inductionOn generalizing s₁ s₂ with
  | pure x =>
    rw [simulateQ_pure, simulateQ_pure, D₁.run_pure, D₂.run_pure, expectedValue_pure,
      expectedValue_pure]
    by_cases hs : ok s₁
    · exact hg x s₁ s₂ hR hs
    · rw [hg0 (x, s₁) hs]
      exact bot_le
  | query_bind t oa ih =>
    by_cases hs : ok s₁
    · rw [D₁.run_simulateQ_query_bind, D₂.run_simulateQ_query_bind, expectedValue_bind,
        expectedValue_bind]
      rcases hstep t s₁ s₂ hR hs with hall | ⟨J, hJ₁, hJ₂, hJR⟩
      · refine le_trans (le_of_eq ?_) bot_le
        rw [expectedValue_congr_of_support (h := fun _ => 0) fun w hw =>
          D₁.expectedValue_eq_zero h₁ ok hbad g₁ hg0 (oa w.1) w.2 (hall w hw)]
        simp [expectedValue_def]
      · rw [hJ₁, hJ₂]
        exact expectedValue_mono_of_support fun j hj => ih j.1 j.2.1 j.2.2 (hJR j hj)
    · rw [D₁.expectedValue_eq_zero h₁ ok hbad g₁ hg0 _ s₁ hs]
      exact bot_le

end leanXMSS.MultiUser

end
