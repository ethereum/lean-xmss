module

public import Proof.MultiUser.Infrastructure.Expectation
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation

@[expose] public section

/-!
# Potentials along a simulation

A potential is a function of the game state that does not increase in expectation with any query.
Its value at the start then bounds the probability of every final event on which it is at
least 1.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser

variable {ι : Type} {spec : OracleSpec ι} {σ α : Type}

/-- A query and its continuation, simulated from a state. -/
theorem simulateQ_run_query_bind (impl : QueryImpl spec (StateT σ ProbComp)) (t : spec.Domain)
    (oa : spec.Range t → OracleComp spec α) (s : σ) :
    (simulateQ impl (liftM (spec.query t) >>= oa)).run s =
      (impl t).run s >>= fun z => (simulateQ impl (oa z.1)).run z.2 := by
  rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]

/-- A potential that no query increases in expectation is not increased by a whole run. -/
theorem expectedValue_simulateQ_le (impl : QueryImpl spec (StateT σ ProbComp)) (Φ : σ → ℝ≥0∞)
    (hstep : ∀ t s, expectedValue ((impl t).run s) (fun z => Φ z.2) ≤ Φ s)
    (oa : OracleComp spec α) (s : σ) :
    expectedValue ((simulateQ impl oa).run s) (fun z => Φ z.2) ≤ Φ s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t oa ih =>
    rw [simulateQ_run_query_bind]
    refine le_trans (le_of_eq ?_) ((expectedValue_mono ((impl t).run s)
      fun u => ih u.1 u.2).trans (hstep t s))
    exact expectedValue_bind ((impl t).run s) (fun u => (simulateQ impl (oa u.1)).run u.2) _

/-- The probability of a final event on which the potential is at least 1 is at most the
potential of the initial state. -/
theorem probEvent_simulateQ_le_potential (impl : QueryImpl spec (StateT σ ProbComp))
    (Φ : σ → ℝ≥0∞)
    (hstep : ∀ t s, expectedValue ((impl t).run s) (fun z => Φ z.2) ≤ Φ s)
    (P : α × σ → Prop) (hP : ∀ z, P z → 1 ≤ Φ z.2) (oa : OracleComp spec α) (s : σ) :
    Pr{let z ← (simulateQ impl oa).run s}[P z] ≤ Φ s := by
  classical
  refine le_trans ?_ (expectedValue_simulateQ_le impl Φ hstep oa s)
  rw [← expectedValue_ite_one]
  exact expectedValue_mono _ fun z => by split_ifs with hz <;> simp [hP z, hz]

end leanXMSS.MultiUser

end
