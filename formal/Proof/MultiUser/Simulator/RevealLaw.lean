module

public import Proof.MultiUser.Simulator.Bound
public import Proof.MultiUser.Simulator.LazyReveal

@[expose] public section

/-!
# What a program that only reveals returns

A program that only reveals values of the table makes no guess, so with the lazy table it
returns what it returns with a uniform table: an event on what it returns holds with the lazy
table at most as often as among the tables (`expectedValue_lazySim_le_average`).

The comparison of the two tables (`Infrastructure/Hidden.lean`) bounds the table by the lazy
table and the cost of the guesses. Here there is no cost, and the bound is applied to the
complement of the event.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser.Sim

open leanXMSS.MultiUser.Cover leanXMSS.MultiUser leanXMSS.MultiUser.RandomOracleModel
  leanXMSS.MultiUser.Hidden

variable {κ : Type} {R : κ → Type} {ι D Rng α : Type}
  [DecidableEq κ] [∀ c, DecidableEq (R c)] [Fintype κ] [∀ c, Fintype (R c)]
  [∀ c, Nonempty (R c)] [∀ c, SampleableType (R c)] [DecidableEq D] [SampleableType Rng]
  [∀ c, Inhabited (R c)]

/-- **What a program that only reveals returns, with the lazy table.** If the program, with
every table, only reveals values and returns `v T`, and if with the lazy table it pays for no
guess, then an event on what it returns holds with the lazy table at most as often as for the
`v T` of a uniform table. -/
theorem expectedValue_lazySim_le_average (G : Graph κ R ι D Rng) (X : Prog D Rng κ R α)
    (v : (∀ c, R c) → α) (cs : (∀ c, R c) → List κ) (hX : ∀ T, RevealsT G T X (v T) (cs T))
    (hcost : ∀ w ∈ support ((simulateQ (lazySim G) X).run (State.init, Hidden.State.init ∅)),
      w.2.2.cost = 0)
    (Q : α → Prop) [DecidablePred Q] :
    expectedValue ((simulateQ (lazySim G) X).run (State.init, Hidden.State.init ∅))
        (fun w => if Q w.1 then (1 : ℝ≥0∞) else 0) ≤
      average (fun T : ∀ c, R c => if Q (v T) then (1 : ℝ≥0∞) else 0) := by
  have hlazy := probEvent_tableImpl_le (κ := κ) (R := R) (impl D Rng)
    (fun z : (α × State D Rng) × HState κ R D Rng => ¬ Q z.1.1)
    ((simulateQ (handler G) X).run State.init) ∅
  rw [run_lazySim_eq, expectedValue_map] at hlazy
  -- the complement of the event, with a table and with the lazy table
  have hnot : average (fun T : ∀ c, R c => if Q (v T) then (0 : ℝ≥0∞) else 1) ≤
      expectedValue ((simulateQ (lazySim G) X).run (State.init, Hidden.State.init ∅))
        (fun w => if Q w.1 then (0 : ℝ≥0∞) else 1) := by
    refine (average_mono fun T => ?_).trans (hlazy.trans (le_of_eq
      (expectedValue_congr_of_support fun w hw => ?_)))
    · rw [run_tableSim_eq, prEvent_map, hX T _]
      by_cases hQ : Q (v T)
      · rw [ite_eq_left hQ]
        exact zero_le
      · rw [ite_eq_right hQ]
        exact le_of_eq (by simp [hQ])
    · change (if ¬ Q w.1 then (1 : ℝ≥0∞) else 0) + w.2.2.cost = _
      rw [hcost w hw, add_zero]
      by_cases hQ : Q w.1 <;> simp [hQ]
  -- the event and its complement add up to one
  have hsumT : average (fun T : ∀ c, R c => if Q (v T) then (1 : ℝ≥0∞) else 0) +
      average (fun T : ∀ c, R c => if Q (v T) then (0 : ℝ≥0∞) else 1) = 1 := by
    refine (average_add _ _).symm.trans (Eq.trans (congrArg average (funext fun T => ?_))
      (average_const (α := ∀ c, R c) 1))
    by_cases hQ : Q (v T) <;> simp [hQ]
  have hsumL : expectedValue ((simulateQ (lazySim G) X).run (State.init, Hidden.State.init ∅))
        (fun w => if Q w.1 then (1 : ℝ≥0∞) else 0) +
      expectedValue ((simulateQ (lazySim G) X).run (State.init, Hidden.State.init ∅))
        (fun w => if Q w.1 then (0 : ℝ≥0∞) else 1) = 1 := by
    refine (expectedValue_add _ _ _).symm.trans (Eq.trans
      (congrArg (expectedValue _) (funext fun w => ?_)) (expectedValue_const _ 1))
    by_cases hQ : Q w.1 <;> simp [hQ]
  have hfin : average (fun T : ∀ c, R c => if Q (v T) then (0 : ℝ≥0∞) else 1) ≠ ⊤ :=
    ne_top_of_le_ne_top one_ne_top (le_of_le_of_eq le_add_self hsumT)
  exact (ENNReal.add_le_add_iff_right hfin).mp
    ((add_le_add le_rfl hnot).trans (hsumL.le.trans hsumT.ge))

end leanXMSS.MultiUser.Sim

end
