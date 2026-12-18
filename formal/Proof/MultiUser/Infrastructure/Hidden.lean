module

public import Proof.MultiUser.Infrastructure.Product
public import Proof.MultiUser.Infrastructure.Potential

@[expose] public section

/-!
# A hidden table of uniform values

A table has one uniform value per coordinate; the values of different coordinates may have
different types. A computation has oracles of its own and two queries to the table: reveal the
value at a coordinate, or guess it. A guess at a coordinate `c` that was not revealed is right
with probability `1 / |R c|`, whatever the computation saw before.

So the table may be sampled lazily: a value is drawn when it is revealed, and a guess at a
coordinate that was not revealed is answered `false` and costs `1 / |R c|`. The probability that
a guess at a coordinate that was not revealed is right or that an event holds is at most the
probability of the event with the lazy table plus the expected cost (`probEvent_tableImpl_le`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser.Hidden

open leanXMSS.MultiUser.Cover leanXMSS.MultiUser

variable {κ' κ σ α : Type} {spec : OracleSpec κ'} {R : κ → Type}

/-- The queries to the table: reveal the value at a coordinate, or guess it. -/
@[reducible] def Access (κ : Type) (R : κ → Type) : OracleSpec (κ ⊕ (Σ c, R c)) :=
  fun t => Sum.elim R (fun _ => Bool) t

/-- The state of the other oracles, the values revealed so far, whether a guess at a coordinate
that was not revealed was right, and the cost of the guesses at such coordinates. -/
structure State (κ : Type) (R : κ → Type) (σ : Type) where
  base : σ
  known : ∀ c, Option (R c)
  hit : Bool
  cost : ℝ≥0∞

/-- Nothing is revealed and nothing was guessed. -/
def State.init (s : σ) : State κ R σ := ⟨s, fun _ => none, false, 0⟩

/-- The other oracles act on their own state. -/
def liftBase (impl : QueryImpl spec (StateT σ ProbComp)) :
    QueryImpl spec (StateT (State κ R σ) ProbComp) :=
  fun t => StateT.mk fun s => (fun z => (z.1, { s with base := z.2 })) <$> (impl t).run s.base

/-- Reveal a value of the table `table`. -/
def revealTable [DecidableEq κ] (table : ∀ c, R c) (c : κ) :
    StateT (State κ R σ) ProbComp (R c) :=
  StateT.mk fun s =>
    pure (table c, if (s.known c).isSome then s
      else { s with known := Function.update s.known c (some (table c)) })

/-- Guess a value of the table `table`. -/
noncomputable def guessTable [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)] (table : ∀ c, R c)
    (c : κ) (x : R c) : StateT (State κ R σ) ProbComp Bool :=
  StateT.mk fun s =>
    pure (decide (table c = x), if (s.known c).isSome then s
      else { s with cost := s.cost + 1 / Fintype.card (R c),
                    hit := s.hit || decide (table c = x) })

/-- The table `table` behind the two queries. -/
noncomputable def tableImpl [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)]
    (table : ∀ c, R c) : QueryImpl (Access κ R) (StateT (State κ R σ) ProbComp)
  | .inl c => revealTable table c
  | .inr ⟨c, x⟩ => guessTable table c x

/-- Reveal a value of the lazy table: draw it unless it was revealed before. -/
noncomputable def revealLazy [DecidableEq κ] [∀ c, SampleableType (R c)] (c : κ) :
    StateT (State κ R σ) ProbComp (R c) :=
  StateT.mk fun s =>
    match s.known c with
    | some r => pure (r, s)
    | none =>
      (fun r => (r, { s with known := Function.update s.known c (some r) })) <$> ($ᵗ (R c))

/-- Guess a value of the lazy table: `false` unless it was revealed. -/
noncomputable def guessLazy [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)] (c : κ) (x : R c) :
    StateT (State κ R σ) ProbComp Bool :=
  StateT.mk fun s =>
    match s.known c with
    | some r => pure (decide (r = x), s)
    | none => pure (false, { s with cost := s.cost + 1 / Fintype.card (R c) })

/-- The table sampled lazily: a value is drawn when it is revealed, and a guess at a coordinate
that was not revealed is answered `false`. -/
noncomputable def lazyImpl [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)]
    [∀ c, SampleableType (R c)] : QueryImpl (Access κ R) (StateT (State κ R σ) ProbComp)
  | .inl c => revealLazy c
  | .inr ⟨c, x⟩ => guessLazy c x

/-- The other oracles and the table `table`. -/
noncomputable def withTable [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)]
    (impl : QueryImpl spec (StateT σ ProbComp)) (table : ∀ c, R c) :
    QueryImpl (spec + Access κ R) (StateT (State κ R σ) ProbComp) :=
  (liftBase impl : QueryImpl spec (StateT (State κ R σ) ProbComp)) +
    (tableImpl table : QueryImpl (Access κ R) (StateT (State κ R σ) ProbComp))

/-- The other oracles and the lazy table. -/
noncomputable def withLazy [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)]
    [∀ c, SampleableType (R c)] (impl : QueryImpl spec (StateT σ ProbComp)) :
    QueryImpl (spec + Access κ R) (StateT (State κ R σ) ProbComp) :=
  (liftBase impl : QueryImpl spec (StateT (State κ R σ) ProbComp)) +
    (lazyImpl : QueryImpl (Access κ R) (StateT (State κ R σ) ProbComp))

/-- The table that has the revealed values, and the values of `g` elsewhere. -/
def overlay (known : ∀ c, Option (R c)) (g : ∀ c, R c) : ∀ c, R c :=
  fun c => (known c).getD (g c)

theorem overlay_of_some {known : ∀ c, Option (R c)} {c : κ} {r : R c} (h : known c = some r)
    (g : ∀ c, R c) : overlay known g c = r := by
  simp [overlay, h]

theorem overlay_of_none {known : ∀ c, Option (R c)} {c : κ} (h : known c = none)
    (g : ∀ c, R c) : overlay known g c = g c := by
  simp [overlay, h]

/-- Once a value is revealed, the value of `g` at its coordinate does not matter. -/
theorem overlay_update_update [DecidableEq κ] (known : ∀ c, Option (R c)) (c : κ) (r r' : R c)
    (g : ∀ c, R c) :
    overlay (Function.update known c (some r)) (Function.update g c r') =
      overlay (Function.update known c (some r)) g := by
  funext d
  by_cases hd : d = c
  · subst hd; simp [overlay]
  · simp [overlay, Function.update_of_ne hd]

/-- Revealing the value that `g` has anyway. -/
theorem overlay_update_self [DecidableEq κ] {known : ∀ c, Option (R c)} {c : κ}
    (h : known c = none) (g : ∀ c, R c) :
    overlay (Function.update known c (some (g c))) g = overlay known g := by
  funext d
  by_cases hd : d = c
  · subst hd; simp [overlay, h]
  · simp [overlay, Function.update_of_ne hd]

/-- A uniform table has a given value at a coordinate `c` with probability `1 / |R c|`. -/
theorem average_apply_eq [DecidableEq κ] [∀ c, DecidableEq (R c)] [Fintype κ]
    [∀ c, Fintype (R c)] [∀ c, Nonempty (R c)] (c : κ) (x : R c) :
    average (fun g : ∀ c, R c => if g c = x then (1 : ℝ≥0∞) else 0) =
      1 / Fintype.card (R c) := by
  rw [← average_average_update_pi c]
  have hconst : ∀ b : R c, average (fun g : ∀ c, R c =>
      if Function.update g c b c = x then (1 : ℝ≥0∞) else 0) = if b = x then 1 else 0 := by
    intro b
    simp only [Function.update_self]
    exact average_const _
  simp only [hconst]
  rw [average_indicator]
  simp [Finset.filter_eq']

/-- What an outcome is worth with the table: `1` if a guess at a coordinate that was not
revealed was right. -/
def tableValue (f : α × State κ R σ → ℝ≥0∞) (z : α × State κ R σ) : ℝ≥0∞ :=
  if z.2.hit then 1 else f z

/-- What an outcome is worth with the lazy table: its value and the cost of the guesses. -/
def lazyValue (f : α × State κ R σ → ℝ≥0∞) (z : α × State κ R σ) : ℝ≥0∞ :=
  f z + z.2.cost

theorem tableValue_le_one {f : α × State κ R σ → ℝ≥0∞} (hf : ∀ z, f z ≤ 1) (z : α × State κ R σ) :
    tableValue f z ≤ 1 := by
  unfold tableValue
  split
  · exact le_rfl
  · exact hf _

variable [DecidableEq κ] [∀ c, DecidableEq (R c)] [Fintype κ] [∀ c, Fintype (R c)]
  [∀ c, Nonempty (R c)] [∀ c, SampleableType (R c)]

section Steps

variable (impl : QueryImpl spec (StateT σ ProbComp)) (f : α × State κ R σ → ℝ≥0∞)

/-- The claim of the comparison for one computation. -/
def Dominated (oa : OracleComp (spec + Access κ R) α) : Prop :=
  ∀ s : State κ R σ, s.hit = false →
    average (fun g : ∀ c, R c => expectedValue
        ((simulateQ (withTable impl (overlay s.known g)) oa).run s) (tableValue f)) + s.cost ≤
      expectedValue ((simulateQ (withLazy impl) oa).run s) (lazyValue f)

omit [∀ c, Nonempty (R c)] in
/-- A query to the other oracles is the same step with both tables. -/
theorem step_base {β : Type} (step : StateT σ ProbComp β)
    (cont : β → OracleComp (spec + Access κ R) α) (ih : ∀ u, Dominated impl f (cont u))
    (s : State κ R σ) (hs : s.hit = false) :
    average (fun g : ∀ c, R c => expectedValue
        ((fun z : β × σ => (z.1, ({ s with base := z.2 } : State κ R σ))) <$> step.run s.base >>=
          fun z => (simulateQ (withTable impl (overlay s.known g)) (cont z.1)).run z.2)
        (tableValue f)) + s.cost ≤
      expectedValue
        ((fun z : β × σ => (z.1, ({ s with base := z.2 } : State κ R σ))) <$> step.run s.base >>=
          fun z => (simulateQ (withLazy impl) (cont z.1)).run z.2) (lazyValue f) := by
  simp only [expectedValue_bind, expectedValue_map]
  rw [average_expectedValue]
  refine le_trans (le_of_eq ?_)
    (expectedValue_mono (step.run s.base) fun z => ih z.1 { s with base := z.2 } hs)
  rw [expectedValue_add, expectedValue_const]

/-- A value is revealed: with the table it is uniform if it was not revealed before. -/
theorem step_reveal (c : κ) (cont : R c → OracleComp (spec + Access κ R) α)
    (ih : ∀ r, Dominated impl f (cont r)) (s : State κ R σ) (hs : s.hit = false) :
    average (fun g : ∀ c, R c => expectedValue
        ((revealTable (overlay s.known g) c).run s >>=
          fun z => (simulateQ (withTable impl (overlay s.known g)) (cont z.1)).run z.2)
        (tableValue f)) + s.cost ≤
      expectedValue ((revealLazy c).run s >>=
          fun z => (simulateQ (withLazy impl) (cont z.1)).run z.2) (lazyValue f) := by
  simp only [expectedValue_bind, revealTable, revealLazy, StateT.run_mk, expectedValue_pure]
  rcases hc : s.known c with _ | r
  · simp only [Option.isSome_none, Bool.false_eq_true, ite_false, overlay_of_none hc,
      expectedValue_map, expectedValue_uniformSample]
    rw [← average_average_update_pi c]
    refine le_trans (le_of_eq ?_) (average_mono fun r =>
      ih r { s with known := Function.update s.known c (some r) } hs)
    rw [average_add, average_const]
    congr 1
    refine congrArg _ (funext fun r => congrArg _ (funext fun g => ?_))
    simp only [Function.update_self]
    have hov : overlay s.known (Function.update g c r) =
        overlay (Function.update s.known c (some r)) g := by
      rw [← overlay_update_update s.known c r r g,
        ← overlay_update_self (g := Function.update g c r) hc, Function.update_self]
    rw [hov]
  · simp only [Option.isSome_some, ite_true, overlay_of_some hc, expectedValue_pure]
    exact ih r s hs

/-- A value is guessed: if it was not revealed, the guess is right with probability
`1 / |R c|`. -/
theorem step_guess (hf : ∀ z, f z ≤ 1) (c : κ) (x : R c)
    (cont : Bool → OracleComp (spec + Access κ R) α) (ih : ∀ b, Dominated impl f (cont b))
    (s : State κ R σ) (hs : s.hit = false) :
    average (fun g : ∀ c, R c => expectedValue
        ((guessTable (overlay s.known g) c x).run s >>=
          fun z => (simulateQ (withTable impl (overlay s.known g)) (cont z.1)).run z.2)
        (tableValue f)) + s.cost ≤
      expectedValue ((guessLazy c x).run s >>=
          fun z => (simulateQ (withLazy impl) (cont z.1)).run z.2) (lazyValue f) := by
  simp only [expectedValue_bind, guessTable, guessLazy, StateT.run_mk, expectedValue_pure]
  rcases hc : s.known c with _ | r
  · simp only [Option.isSome_none, Bool.false_eq_true, ite_false, overlay_of_none hc,
      expectedValue_pure]
    have key := ih false { s with cost := s.cost + 1 / Fintype.card (R c) } hs
    simp only at key
    refine le_trans ?_ key
    refine le_trans (add_le_add_left (average_mono (g := fun g : ∀ c, R c =>
      (if g c = x then (1 : ℝ≥0∞) else 0) + expectedValue
        ((simulateQ (withTable impl (overlay s.known g)) (cont false)).run
          { s with cost := s.cost + 1 / Fintype.card (R c) }) (tableValue f)) fun g => ?_) _) ?_
    · by_cases hg : g c = x
      · rw [ite_eq_left hg]
        exact le_add_right (expectedValue_le_of_le _ (tableValue_le_one hf))
      · rw [ite_eq_right hg, zero_add]
        simp only [decide_eq_false hg, Bool.or_false]
        exact le_rfl
    · rw [average_add, average_apply_eq]
      exact le_of_eq (by ac_rfl)
  · simp only [Option.isSome_some, ite_true, overlay_of_some hc, expectedValue_pure]
    exact ih (decide (r = x)) s hs

end Steps

/-- **A table of uniform values against the lazy table**, from any state in which no guess was
right: the values that were not revealed are uniform. -/
theorem average_tableImpl_le (impl : QueryImpl spec (StateT σ ProbComp))
    (f : α × State κ R σ → ℝ≥0∞) (hf : ∀ z, f z ≤ 1) (oa : OracleComp (spec + Access κ R) α) : Dominated impl f oa := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro s hs
    simp only [simulateQ_pure, StateT.run_pure, expectedValue_pure, tableValue, hs, lazyValue,
      Bool.false_eq_true, ite_false]
    rw [average_const]
  | query_bind t oa ih =>
    intro s hs
    simp only [simulateQ_run_query_bind]
    rcases t with t | c | ⟨c, x⟩
    · exact step_base impl f (impl t) (fun u => oa u) (fun u => ih u) s hs
    · exact step_reveal impl f c (fun r => oa r) (fun r => ih r) s hs
    · exact step_guess impl f hf c x (fun b => oa b) (fun b => ih b) s hs

/-- From the start: the value with a uniform table, a right guess at a coordinate that was not
revealed counting as `1`, is at most the value with the lazy table plus the cost. -/
theorem expectedValue_tableImpl_le (impl : QueryImpl spec (StateT σ ProbComp))
    (f : α × State κ R σ → ℝ≥0∞) (hf : ∀ z, f z ≤ 1) (oa : OracleComp (spec + Access κ R) α) (s : σ) :
    average (fun g : ∀ c, R c => expectedValue
        ((simulateQ (withTable impl g) oa).run (State.init s)) (tableValue f)) ≤
      expectedValue ((simulateQ (withLazy impl) oa).run (State.init (κ := κ) (R := R) s))
        (lazyValue f) := by
  have key := average_tableImpl_le (κ := κ) (R := R) impl f hf oa (State.init s) rfl
  have hov : ∀ g : ∀ c, R c, overlay (fun _ => none) g = g := fun g => rfl
  simp only [State.init, add_zero, hov] at key
  exact key

/-- **A hidden table of uniform values.** The probability that a guess at a coordinate that was
not revealed is right or that an event holds is at most the probability of the event with the
lazy table, plus the expected cost of the guesses at coordinates that were not revealed. The
event may depend on the values that were revealed. -/
theorem probEvent_tableImpl_le (impl : QueryImpl spec (StateT σ ProbComp))
    (P : α × State κ R σ → Prop) [DecidablePred P] (oa : OracleComp (spec + Access κ R) α)
    (s : σ) :
    average (fun g : ∀ c, R c =>
        Pr{let z ← (simulateQ (withTable impl g) oa).run (State.init s)}[z.2.hit = true ∨ P z]) ≤
      expectedValue ((simulateQ (withLazy impl) oa).run (State.init (κ := κ) (R := R) s))
        (fun z => (if P z then 1 else 0) + z.2.cost) := by
  have key := expectedValue_tableImpl_le (κ := κ) (R := R) impl
    (fun z => if P z then (1 : ℝ≥0∞) else 0) (fun z => by split <;> simp) oa s
  refine le_trans (average_mono fun g => le_of_eq ?_) key
  rw [← expectedValue_ite_one]
  refine congrArg _ (funext fun z => ?_)
  unfold tableValue
  by_cases hh : z.2.hit = true
  · simp [hh]
  · simp [hh]

end leanXMSS.MultiUser.Hidden

end
