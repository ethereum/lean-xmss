module

public import Proof.MultiUser.Simulator.Exact
public import Proof.MultiUser.Simulator.Lazy

@[expose] public section

/-!
# From the labelled oracle to the lazy simulator

A program with access to the table, run with the oracle that answers every node by its label,
averaged over the table. If, with the simulator and a good table, the event `W` on its output
only happens when a guess at a hidden value was right or the event `P` on the state of the
simulator and of the table holds, then `W` is bounded by the bad tables, the probability of `P`
with the lazy simulator, and the expected cost of its guesses (`average_refImpl_le`). The lazy
simulator knows of the table only what was revealed.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser.Sim

open leanXMSS.MultiUser.Cover leanXMSS.MultiUser leanXMSS.MultiUser.RandomOracleModel
  leanXMSS.MultiUser.Hidden

variable {κ : Type} {R : κ → Type} {ι D Rng α : Type}
  [DecidableEq κ] [∀ c, DecidableEq (R c)] [Fintype κ] [∀ c, Fintype (R c)]
  [∀ c, Nonempty (R c)] [∀ c, SampleableType (R c)] [DecidableEq D] [SampleableType Rng]
  [∀ c, Inhabited (R c)]

omit [DecidableEq κ] [∀ c, DecidableEq (R c)] [Fintype κ] [∀ c, Fintype (R c)]
  [∀ c, Nonempty (R c)] [∀ c, SampleableType (R c)] [DecidableEq D] [SampleableType Rng]
  [∀ c, Inhabited (R c)] in
/-- Before any query the log of the simulator is consistent. -/
theorem consistent_init (G : Graph κ R ι D Rng) (T : ∀ c, R c) (hs : HState κ R D Rng) :
    Consistent G T State.init hs :=
  fun _ _ h => absurd h (by simp [State.init])

omit [Fintype κ] [∀ c, Nonempty (R c)] [∀ c, SampleableType (R c)] in
/-- The simulator with a table, as the simulator run with that table. -/
theorem run_tableSim_eq (G : Graph κ R ι D Rng) (T : ∀ c, R c) (X : Prog D Rng κ R α)
    (s : State D Rng) (hs : HState κ R D Rng) :
    (simulateQ (withTable (impl D Rng) T) ((simulateQ (handler G) X).run s)).run hs =
      (fun r : α × State D Rng × HState κ R D Rng => ((r.1, r.2.1), r.2.2)) <$>
        (simulateQ (tableSim G T) X).run (s, hs) :=
  simulateQ_stack (handler G) (withTable (impl D Rng) T) X s hs

omit [Fintype κ] [∀ c, Nonempty (R c)] in
/-- The lazy simulator, as the simulator run with the lazy table. -/
theorem run_lazySim_eq (G : Graph κ R ι D Rng) (X : Prog D Rng κ R α)
    (s : State D Rng) (hs : HState κ R D Rng) :
    (simulateQ (withLazy (impl D Rng)) ((simulateQ (handler G) X).run s)).run hs =
      (fun r : α × State D Rng × HState κ R D Rng => ((r.1, r.2.1), r.2.2)) <$>
        (simulateQ (lazySim G) X).run (s, hs) :=
  simulateQ_stack (handler G) (withLazy (impl D Rng)) X s hs

/-- **From the labelled oracle to the lazy simulator.** -/
theorem average_refImpl_le (G : Graph κ R ι D Rng) (Good : (∀ c, R c) → Prop)
    [DecidablePred Good] (hGood : ∀ T, Good T → Function.Injective (G.input T))
    (X : Prog D Rng κ R α) (W : α × Eager.Cache D Rng → Prop)
    (P : (α × State D Rng) × HState κ R D Rng → Prop) [DecidablePred W] [DecidablePred P]
    (hWP : ∀ T, Good T → ∀ w ∈ support ((simulateQ (tableSim G T) X).run
        (State.init, Hidden.State.init ∅)),
      W (w.1, w.2.2.base) → w.2.2.hit = true ∨ P ((w.1, w.2.1), w.2.2)) :
    average (fun T : ∀ c, R c =>
        if Good T then Pr{let w ← (simulateQ (refImpl G T) X).run ∅}[W w] else 1) ≤
      average (fun T : ∀ c, R c => if Good T then (0 : ℝ≥0∞) else 1) +
        expectedValue ((simulateQ (lazySim G) X).run (State.init, Hidden.State.init ∅))
          (fun w => (if P ((w.1, w.2.1), w.2.2) then 1 else 0) + w.2.2.cost) := by
  -- with the lazy table
  have hlazy := probEvent_tableImpl_le (κ := κ) (R := R) (impl D Rng) P
    ((simulateQ (handler G) X).run State.init) ∅
  rw [run_lazySim_eq, expectedValue_map] at hlazy
  refine le_trans ?_ (add_le_add_right hlazy _)
  rw [← average_add]
  refine average_mono fun T => ?_
  by_cases hT : Good T
  · rw [ite_eq_left hT, ite_eq_left hT, zero_add, run_tableSim_eq, prEvent_map]
    -- with the table `T` the simulator is the labelled oracle
    have hexact := expectedValue_tableSim (hGood T hT) X (State.init, Hidden.State.init ∅)
      (consistent_init G T _) (fun z => if W z then 1 else 0)
    rw [← expectedValue_ite_one]
    refine le_trans (le_of_eq hexact.symm) ?_
    rw [expectedValue_ite_one]
    exact prEvent_mono_of_support _ _ _ fun w hw hW => hWP T hT w hw hW
  · rw [ite_eq_right hT, ite_eq_right hT]
    exact le_add_right le_rfl

end leanXMSS.MultiUser.Sim

end
