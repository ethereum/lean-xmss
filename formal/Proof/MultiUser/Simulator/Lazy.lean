module

public import Proof.MultiUser.Simulator.Table

@[expose] public section

/-!
# The simulator with the lazy table

With the lazy table a guess is answered from the revealed values: it is right only if its
coordinate was revealed with the guessed value. So the guesses of the simulator are again
functions of the state, and they change nothing but the cost: a list of claims costs what its
first claim costs that is not a revealed value. This file computes them, and the steps of the
simulator with the lazy table.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser.Sim

open leanXMSS.MultiUser.Cover leanXMSS.MultiUser leanXMSS.MultiUser.RandomOracleModel
  leanXMSS.MultiUser.Hidden

variable {κ : Type} {R : κ → Type} {ι D Rng σ α : Type}

/-- The state with a higher cost. -/
def addCost (c : ℝ≥0∞) (hs : Hidden.State κ R σ) : Hidden.State κ R σ :=
  { hs with cost := hs.cost + c }

@[simp] theorem addCost_base (c : ℝ≥0∞) (hs : Hidden.State κ R σ) :
    (addCost c hs).base = hs.base := rfl

@[simp] theorem addCost_known (c : ℝ≥0∞) (hs : Hidden.State κ R σ) :
    (addCost c hs).known = hs.known := rfl

@[simp] theorem addCost_hit (c : ℝ≥0∞) (hs : Hidden.State κ R σ) :
    (addCost c hs).hit = hs.hit := rfl

@[simp] theorem addCost_cost (c : ℝ≥0∞) (hs : Hidden.State κ R σ) :
    (addCost c hs).cost = hs.cost + c := rfl

@[simp] theorem addCost_zero (hs : Hidden.State κ R σ) : addCost 0 hs = hs := by
  cases hs; simp [addCost]

theorem addCost_addCost (a b : ℝ≥0∞) (hs : Hidden.State κ R σ) :
    addCost b (addCost a hs) = addCost (a + b) hs := by
  cases hs; simp [addCost, add_assoc]

section Guess

variable [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)]

/-- All claims are revealed values. -/
def AllKnown (known : ∀ c, Option (R c)) (claims : List (Claim κ R)) : Prop :=
  ∀ e ∈ claims, known e.1 = some e.2

instance (known : ∀ c, Option (R c)) (claims : List (Claim κ R)) :
    Decidable (AllKnown known claims) :=
  inferInstanceAs (Decidable (∀ e ∈ claims, known e.1 = some e.2))

/-- The cost of a guess: nothing if the coordinate was revealed. -/
noncomputable def guessCost (known : ∀ c, Option (R c)) (c : κ) : ℝ≥0∞ :=
  if (known c).isSome then 0 else 1 / Fintype.card (R c)

/-- The cost of guessing claims one by one: that of the first claim that is not a revealed
value. -/
noncomputable def failCost (known : ∀ c, Option (R c)) : List (Claim κ R) → ℝ≥0∞
  | [] => 0
  | e :: es => if known e.1 = some e.2 then failCost known es else guessCost known e.1

/-- The node that `findNode` finds with the lazy table: the first whose claims are all revealed
values. -/
def findL (known : ∀ c, Option (R c)) : List (ι × List (Claim κ R)) → Option ι
  | [] => none
  | bc :: rest => if AllKnown known bc.2 then some bc.1 else findL known rest

/-- The cost of `findNode` with the lazy table. -/
noncomputable def findCost (known : ∀ c, Option (R c)) : List (ι × List (Claim κ R)) → ℝ≥0∞
  | [] => 0
  | bc :: rest =>
    if AllKnown known bc.2 then 0 else failCost known bc.2 + findCost known rest

/-- The cost of `anyTarget` with the lazy table. -/
noncomputable def targetCost (known : ∀ c, Option (R c)) (targets : List (List (Claim κ R))) :
    ℝ≥0∞ :=
  (targets.map (failCost known)).sum

/-- Whether `anyTarget` finds a target with the lazy table: one whose claims are all revealed
values. -/
def anyL (known : ∀ c, Option (R c)) (targets : List (List (Claim κ R))) : Bool :=
  decide (∃ target ∈ targets, AllKnown known target)

omit [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)] in
theorem allKnown_cons (known : ∀ c, Option (R c)) (e : Claim κ R) (es : List (Claim κ R)) :
    AllKnown known (e :: es) ↔ known e.1 = some e.2 ∧ AllKnown known es := by
  simp [AllKnown]

/-- Claims that are all revealed values cost nothing. -/
theorem failCost_of_allKnown {known : ∀ c, Option (R c)} {claims : List (Claim κ R)}
    (h : AllKnown known claims) : failCost known claims = 0 := by
  induction claims with
  | nil => rfl
  | cons e es ih =>
    rw [allKnown_cons] at h
    rw [failCost, ite_eq_left h.1, ih h.2]

/-- Guessing claims costs at most one guess. -/
theorem failCost_le (known : ∀ c, Option (R c)) (claims : List (Claim κ R)) (bound : ℝ≥0∞)
    (h : ∀ e ∈ claims, 1 / (Fintype.card (R e.1) : ℝ≥0∞) ≤ bound) :
    failCost known claims ≤ bound := by
  induction claims with
  | nil => exact zero_le
  | cons e es ih =>
    rw [failCost]
    split
    · exact ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    · rw [guessCost]
      split
      · exact zero_le
      · exact h e (by simp)

end Guess

section Runs

variable [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)]
  [∀ c, SampleableType (R c)] [DecidableEq D] [SampleableType Rng]

theorem simulateQ_sample_lazy (n : ℕ) :
    simulateQ (withLazy (impl D Rng) (κ := κ) (R := R)) (sample n) =
      (liftBase (impl D Rng) (.inl n) : StateT (HState κ R D Rng) ProbComp _) :=
  simulateQ_spec_query _ _

theorem simulateQ_oracle_lazy (x : D) :
    simulateQ (withLazy (impl D Rng) (κ := κ) (R := R)) (oracle x) =
      (liftBase (impl D Rng) (.inr x) : StateT (HState κ R D Rng) ProbComp _) :=
  simulateQ_spec_query _ _

theorem simulateQ_reveal_lazy (c : κ) :
    simulateQ (withLazy (impl D Rng)) (reveal c) =
      (revealLazy c : StateT (HState κ R D Rng) ProbComp _) :=
  simulateQ_spec_query _ _

theorem simulateQ_guess_lazy (c : κ) (v : R c) :
    simulateQ (withLazy (impl D Rng)) (guess c v) =
      (guessLazy c v : StateT (HState κ R D Rng) ProbComp _) :=
  simulateQ_spec_query _ _

/-- A reveal with the lazy table: the revealed value, or a fresh one. -/
theorem run_reveal_lazy (c : κ) (hs : HState κ R D Rng) :
    (simulateQ (withLazy (impl D Rng)) (reveal c)).run hs =
      match hs.known c with
      | some r => pure (r, hs)
      | none =>
        (fun r => (r, { hs with known := Function.update hs.known c (some r) })) <$> ($ᵗ (R c)) := by
  rw [simulateQ_reveal_lazy]
  rfl

/-- A guess with the lazy table. -/
theorem run_guess_lazy (c : κ) (v : R c) (hs : HState κ R D Rng) :
    (simulateQ (withLazy (impl D Rng)) (guess c v)).run hs =
      pure (decide (hs.known c = some v), addCost (guessCost hs.known c) hs) := by
  rw [simulateQ_guess_lazy]
  change (match hs.known c with
    | some r => pure (decide (r = v), hs)
    | none => pure (false, { hs with cost := hs.cost + 1 / Fintype.card (R c) }) :
      ProbComp (Bool × HState κ R D Rng)) = _
  rcases hk : hs.known c with _ | r
  · simp [guessCost, hk, addCost]
  · simp [guessCost, hk]

theorem run_guessAll_lazy (claims : List (Claim κ R)) (hs : HState κ R D Rng) :
    (simulateQ (withLazy (impl D Rng)) (guessAll claims)).run hs =
      pure (decide (AllKnown hs.known claims), addCost (failCost hs.known claims) hs) := by
  induction claims with
  | nil => simp [guessAll, AllKnown, failCost]
  | cons e es ih =>
    simp only [guessAll, simulateQ_bind, StateT.run_bind, run_guess_lazy, pure_bind]
    by_cases h : hs.known e.1 = some e.2
    · have hcost : guessCost hs.known e.1 = 0 := by simp [guessCost, h]
      simp only [h, decide_true, ite_true, hcost, addCost_zero, ih, allKnown_cons, true_and,
        failCost]
    · simp [h, allKnown_cons, failCost]

theorem run_findNode_lazy (claims : List (ι × List (Claim κ R))) (hs : HState κ R D Rng) :
    (simulateQ (withLazy (impl D Rng)) (findNode claims)).run hs =
      pure (findL hs.known claims, addCost (findCost hs.known claims) hs) := by
  induction claims generalizing hs with
  | nil => simp [findNode, findL, findCost]
  | cons bc rest ih =>
    simp only [findNode, simulateQ_bind, StateT.run_bind, run_guessAll_lazy, pure_bind]
    by_cases h : AllKnown hs.known bc.2
    · simp [h, findL, findCost, failCost_of_allKnown h]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, ih, addCost_known, findL,
        findCost, addCost_addCost]

theorem run_anyTarget_lazy (targets : List (List (Claim κ R))) (hs : HState κ R D Rng) :
    (simulateQ (withLazy (impl D Rng)) (anyTarget targets)).run hs =
      pure (anyL hs.known targets, addCost (targetCost hs.known targets) hs) := by
  induction targets generalizing hs with
  | nil => simp [anyTarget, anyL, targetCost]
  | cons target rest ih =>
    simp only [anyTarget, simulateQ_bind, StateT.run_bind, run_guessAll_lazy, pure_bind, ih,
      simulateQ_pure, StateT.run_pure, addCost_known, addCost_addCost]
    simp [anyL, targetCost]

/-- What `readAll` returns with the lazy table: the costs and the random oracle are as before,
the revealed values stay, the coordinates that were read are revealed with the values that were
read, and nothing else changes. -/
theorem of_mem_support_readAll_lazy (cs : List κ) (g : ∀ c, R c) (hs : HState κ R D Rng)
    (z : (∀ c, R c) × HState κ R D Rng)
    (hz : z ∈ support ((simulateQ (withLazy (impl D Rng)) (readAll cs g)).run hs)) :
    z.2.base = hs.base ∧ z.2.hit = hs.hit ∧ z.2.cost = hs.cost ∧
      (∀ c r, hs.known c = some r → z.2.known c = some r) ∧
      (∀ c ∈ cs, z.2.known c = some (z.1 c)) ∧
      (∀ c, c ∉ cs → z.2.known c = hs.known c ∧ z.1 c = g c) := by
  induction cs generalizing g hs with
  | nil =>
    simp only [readAll, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    simp
  | cons c cs ih =>
    simp only [readAll, simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion,
      exists_prop] at hz
    obtain ⟨w, hw, hz⟩ := hz
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih _ _ hz
    -- the reveal of `c`
    have hstep : w.2.base = hs.base ∧ w.2.hit = hs.hit ∧ w.2.cost = hs.cost ∧
        (∀ d r, hs.known d = some r → w.2.known d = some r) ∧ w.2.known c = some w.1 ∧
        (∀ d, d ≠ c → w.2.known d = hs.known d) := by
      rw [run_reveal_lazy] at hw
      rcases hk : hs.known c with _ | r
      · rw [hk] at hw
        simp only [support_map, Set.mem_image] at hw
        obtain ⟨r, -, rfl⟩ := hw
        refine ⟨rfl, rfl, rfl, fun d r' hd => ?_, by simp, fun d hd => by simp [hd]⟩
        have hdc : d ≠ c := fun hdc => by subst hdc; simp [hk] at hd
        simpa [hdc] using hd
      · rw [hk] at hw
        simp only [support_pure, Set.mem_singleton_iff] at hw
        subst hw
        exact ⟨rfl, rfl, rfl, fun _ _ h => h, hk, fun _ _ => rfl⟩
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hstep
    refine ⟨h1.trans g1, h2.trans g2, h3.trans g3, fun d r hd => h4 d r (g4 d r hd), ?_, ?_⟩
    · intro d hd
      by_cases hmem : d ∈ cs
      · exact h5 d hmem
      · have hdc : d = c := by simpa [hmem] using hd
        subst hdc
        obtain ⟨hk, hg⟩ := h6 d hmem
        rw [hk, hg, Function.update_self, g5]
    · intro d hd
      have hdc : d ≠ c := fun h => hd (by simp [h])
      have hmem : d ∉ cs := fun h => hd (List.mem_cons_of_mem _ h)
      obtain ⟨hk, hg⟩ := h6 d hmem
      exact ⟨hk.trans (g6 d hdc), by rw [hg, Function.update_of_ne hdc]⟩

end Runs

/-! ## The steps of the simulator -/

section Steps

variable [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)]
  [∀ c, SampleableType (R c)] [DecidableEq D] [SampleableType Rng] [∀ c, Inhabited (R c)]

/-- The simulator with the lazy table. -/
noncomputable def lazySim (G : Graph κ R ι D Rng) :
    QueryImpl (World D Rng + Access κ R) (StateT (State D Rng × HState κ R D Rng) ProbComp) :=
  stack (handler G) (withLazy (impl D Rng))

variable (G : Graph κ R ι D Rng)

/-- A uniform sample with the lazy simulator. -/
noncomputable def lazySample (n : ℕ) :
    StateT (State D Rng × HState κ R D Rng) ProbComp (Fin (n + 1)) :=
  lazySim G (.inl (.inl n))

/-- A hash call with the lazy simulator. -/
noncomputable def lazyHash (x : D) : StateT (State D Rng × HState κ R D Rng) ProbComp Rng :=
  lazySim G (.inl (.inr x))

/-- A reveal with the lazy simulator. -/
noncomputable def lazyReveal (c : κ) : StateT (State D Rng × HState κ R D Rng) ProbComp (R c) :=
  lazySim G (.inr (.inl c))

/-- A guess with the lazy simulator. -/
noncomputable def lazyGuess (c : κ) (v : R c) :
    StateT (State D Rng × HState κ R D Rng) ProbComp Bool :=
  lazySim G (.inr (.inr ⟨c, v⟩))

theorem lazySample_run (n : ℕ) (z : State D Rng × HState κ R D Rng) :
    (lazySample G n).run z =
      (fun r => (r.1, z.1, { z.2 with base := r.2 })) <$> (Eager.sampleStep n).run z.2.base := by
  have h : (fun r : (Fin (n + 1) × State D Rng) × HState κ R D Rng => (r.1.1, r.1.2, r.2)) <$>
      (simulateQ (withLazy (impl D Rng))
        (sample n >>= fun r => (pure (r, z.1) : Prog D Rng κ R _))).run z.2 =
      (fun r => (r.1, z.1, { z.2 with base := r.2 })) <$>
        (Eager.sampleStep n).run z.2.base := by
    rw [simulateQ_bind, StateT.run_bind, simulateQ_sample_lazy]
    simp only [simulateQ_pure, StateT.run_pure, liftBase, StateT.run_mk, bind_pure_comp,
      Functor.map_map]
    rfl
  exact h

/-- A reveal: the revealed value, or a fresh one. -/
theorem lazyReveal_run (c : κ) (z : State D Rng × HState κ R D Rng) :
    (lazyReveal G c).run z =
      match z.2.known c with
      | some r => pure (r, z.1, z.2)
      | none => (fun r => (r, z.1, { z.2 with known := Function.update z.2.known c (some r) })) <$>
          ($ᵗ (R c)) := by
  have h : (fun r : (R c × State D Rng) × HState κ R D Rng => (r.1.1, r.1.2, r.2)) <$>
      (simulateQ (withLazy (impl D Rng))
        (reveal c >>= fun r => (pure (r, z.1) : Prog D Rng κ R _))).run z.2 =
      match z.2.known c with
      | some r => pure (r, z.1, z.2)
      | none => (fun r => (r, z.1, { z.2 with known := Function.update z.2.known c (some r) })) <$>
          ($ᵗ (R c)) := by
    rw [simulateQ_bind, StateT.run_bind, run_reveal_lazy]
    rcases z.2.known c with _ | r
    · simp only [simulateQ_pure, StateT.run_pure, bind_pure_comp, Functor.map_map]
    · simp only [simulateQ_pure, StateT.run_pure, pure_bind, map_pure]
  exact h

theorem lazyGuess_run (c : κ) (v : R c) (z : State D Rng × HState κ R D Rng) :
    (lazyGuess G c v).run z =
      pure (decide (z.2.known c = some v), z.1, addCost (guessCost z.2.known c) z.2) := by
  have h : (fun r : (Bool × State D Rng) × HState κ R D Rng => (r.1.1, r.1.2, r.2)) <$>
      (simulateQ (withLazy (impl D Rng))
        (guess c v >>= fun r => (pure (r, z.1) : Prog D Rng κ R _))).run z.2 =
      pure (decide (z.2.known c = some v), z.1, addCost (guessCost z.2.known c) z.2) := by
    rw [simulateQ_bind, StateT.run_bind, run_guess_lazy]
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, map_pure]
  exact h

/-- The answer and the state when the input is found to be the input of the node `b`, after the
label was read. -/
def hashNodeL (x : D) (s : State D Rng) (b : ι) (r : (∀ c, R c) × HState κ R D Rng) :
    Rng × State D Rng × HState κ R D Rng :=
  (G.label r.1 b, { s with log := Function.update s.log x (some (G.label r.1 b)) }, r.2)

/-- The answer and the state when the random oracle answers. -/
noncomputable def hashFreshL (x : D) (s : State D Rng) (hs : HState κ R D Rng)
    (r : Rng × Eager.Cache D Rng) : Rng × State D Rng × HState κ R D Rng :=
  (r.1, { log := Function.update s.log x (some r.1),
          flag := s.flag || anyL hs.known (G.targets x r.1) },
    addCost (findCost hs.known (G.claims x) + targetCost hs.known (G.targets x r.1))
      { hs with base := r.2 })

/-- A hash call with the lazy simulator: an input that was answered before has the same answer;
the input of a node whose claims are all revealed values is answered by its label, read from
the table; every other input by the random oracle. -/
theorem lazyHash_run (x : D) (s : State D Rng) (hs : HState κ R D Rng) :
    (lazyHash G x).run (s, hs) =
      match s.log x with
      | some y => pure (y, s, hs)
      | none =>
        match findL hs.known (G.claims x) with
        | some b => hashNodeL G x s b <$>
            (simulateQ (withLazy (impl D Rng)) (readAll (G.outs b) fun _ => default)).run
              (addCost (findCost hs.known (G.claims x)) hs)
        | none => hashFreshL G x s hs <$> (Eager.hashStep x).run hs.base := by
  change (fun r : (Rng × State D Rng) × HState κ R D Rng => (r.1.1, r.1.2, r.2)) <$>
      (simulateQ (withLazy (impl D Rng)) ((simHash G x).run s)).run hs = _
  simp only [simHash, StateT.run_mk]
  rcases hlog : s.log x with _ | y
  · simp only [simulateQ_bind, StateT.run_bind, run_findNode_lazy, pure_bind]
    rcases hfind : findL hs.known (G.claims x) with _ | b
    · simp only [simulateQ_bind, StateT.run_bind, simulateQ_oracle_lazy, liftBase,
        StateT.run_mk, bind_map_left]
      simp only [run_anyTarget_lazy, pure_bind, simulateQ_pure, StateT.run_pure]
      simp only [bind_pure_comp, Functor.map_map, addCost_base, addCost_known]
      refine congrArg (· <$> (Eager.hashStep x).run hs.base) (funext fun a => ?_)
      simp only [hashFreshL, addCost, add_assoc]
    · simp only [bind_pure_comp, simulateQ_map, StateT.run_map, Functor.map_map]
      rfl
  · simp only [simulateQ_pure, StateT.run_pure, map_pure]

end Steps

end leanXMSS.MultiUser.Sim

end
