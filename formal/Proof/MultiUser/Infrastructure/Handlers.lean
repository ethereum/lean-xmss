module

public import Proof.MultiUser.Infrastructure.Potential
public import VCVio.OracleComp.SimSemantics.StateT.PreservesInv

@[expose] public section

/-!
# Handlers with state, stacked and compared

A handler answers the queries of a computation and keeps a state. Two facts about such handlers:

* a handler that itself queries other oracles, run with a handler for those, is one handler on
  the pair of states (`simulateQ_stack`);
* two handlers whose steps correspond under a map of states, from the states that satisfy an
  invariant, give corresponding runs (`expectedValue_simulateQ_map`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'} {σ τ σ₁ σ₂ α : Type}

/-- A handler with a state of its own that queries other oracles, with a handler for those
oracles: a handler on both states. -/
def stack (h : QueryImpl spec (StateT τ (OracleComp spec')))
    (impl' : QueryImpl spec' (StateT σ ProbComp)) : QueryImpl spec (StateT (τ × σ) ProbComp) :=
  fun t => StateT.mk fun z =>
    (fun r : (spec.Range t × τ) × σ => (r.1.1, (r.1.2, r.2))) <$>
      (simulateQ impl' ((h t).run z.1)).run z.2

/-- Running the outer handler and then the inner one is running the stacked handler. -/
theorem simulateQ_stack (h : QueryImpl spec (StateT τ (OracleComp spec')))
    (impl' : QueryImpl spec' (StateT σ ProbComp)) (oa : OracleComp spec α) (s : τ) (z : σ) :
    (simulateQ impl' ((simulateQ h oa).run s)).run z =
      (fun r : α × τ × σ => ((r.1, r.2.1), r.2.2)) <$> (simulateQ (stack h impl') oa).run (s, z) := by
  induction oa using OracleComp.inductionOn generalizing s z with
  | pure x => simp
  | query_bind t oa ih =>
    rw [simulateQ_run_query_bind]
    have hrun : (simulateQ h (liftM (spec.query t) >>= oa)).run s =
        (h t).run s >>= fun u => (simulateQ h (oa u.1)).run u.2 := by
      rw [simulateQ_query_bind, StateT.run_bind]
      rfl
    rw [hrun, simulateQ_bind, StateT.run_bind]
    simp only [stack, StateT.run_mk, bind_map_left, map_bind]
    exact bind_congr fun r => ih r.1.1 r.1.2 r.2

/-- **Handlers that correspond under a map of states.** If every step of the first handler, from
a state that satisfies the invariant, is the step of the second one from the image of the state,
then so is every run. -/
theorem expectedValue_simulateQ_map (h₁ : QueryImpl spec (StateT σ₁ ProbComp))
    (h₂ : QueryImpl spec (StateT σ₂ ProbComp)) (π : σ₁ → σ₂) (Inv : σ₁ → Prop)
    (hinv : QueryImpl.PreservesInv h₁ Inv)
    (hstep : ∀ t s, Inv s → ∀ f : spec.Range t × σ₂ → ℝ≥0∞,
      expectedValue ((h₁ t).run s) (fun z => f (z.1, π z.2)) =
        expectedValue ((h₂ t).run (π s)) f)
    (oa : OracleComp spec α) (s : σ₁) (hs : Inv s) (f : α × σ₂ → ℝ≥0∞) :
    expectedValue ((simulateQ h₁ oa).run s) (fun z => f (z.1, π z.2)) =
      expectedValue ((simulateQ h₂ oa).run (π s)) f := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t oa ih =>
    simp only [simulateQ_run_query_bind, expectedValue_bind]
    rw [← hstep t s hs fun z => expectedValue ((simulateQ h₂ (oa z.1)).run z.2) f]
    exact expectedValue_congr_of_support fun z hz => ih z.1 z.2 (hinv t s hs z hz)

/-- The same for the probability of an event. -/
theorem probEvent_simulateQ_map (h₁ : QueryImpl spec (StateT σ₁ ProbComp))
    (h₂ : QueryImpl spec (StateT σ₂ ProbComp)) (π : σ₁ → σ₂) (Inv : σ₁ → Prop)
    (hinv : QueryImpl.PreservesInv h₁ Inv)
    (hstep : ∀ t s, Inv s → ∀ f : spec.Range t × σ₂ → ℝ≥0∞,
      expectedValue ((h₁ t).run s) (fun z => f (z.1, π z.2)) =
        expectedValue ((h₂ t).run (π s)) f)
    (oa : OracleComp spec α) (s : σ₁) (hs : Inv s) (P : α × σ₂ → Prop) :
    Pr{let z ← (simulateQ h₁ oa).run s}[P (z.1, π z.2)] =
      Pr{let z ← (simulateQ h₂ oa).run (π s)}[P z] := by
  classical
  rw [← expectedValue_ite_one, ← expectedValue_ite_one]
  exact expectedValue_simulateQ_map h₁ h₂ π Inv hinv hstep oa s hs fun z => if P z then 1 else 0

end leanXMSS.MultiUser

end
