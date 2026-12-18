module

public import Proof.MultiUser.Simulator.Basic

@[expose] public section

/-!
# The simulator with a fixed table

With a fixed table every guess and every reveal has one outcome, so the programs of the
simulator are functions of the state. This file computes them.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser.Sim

open leanXMSS.MultiUser.Cover leanXMSS.MultiUser leanXMSS.MultiUser.RandomOracleModel
  leanXMSS.MultiUser.Hidden

variable {κ : Type} {R : κ → Type} {ι D Rng σ α : Type}

/-- The state of the table and of the random oracle. -/
abbrev HState (κ : Type) (R : κ → Type) (D Rng : Type) := Hidden.State κ R (Eager.Cache D Rng)

section Guess

variable [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)]

/-- The state after a guess. -/
noncomputable def guessStepT (T : ∀ c, R c) (e : Claim κ R) (hs : Hidden.State κ R σ) :
    Hidden.State κ R σ :=
  if (hs.known e.1).isSome then hs
  else { hs with cost := hs.cost + 1 / Fintype.card (R e.1),
                 hit := hs.hit || decide (T e.1 = e.2) }

/-- `guessAll` with the table `T`. -/
noncomputable def guessAllT (T : ∀ c, R c) :
    List (Claim κ R) → Hidden.State κ R σ → Bool × Hidden.State κ R σ
  | [], hs => (true, hs)
  | e :: es, hs =>
    if T e.1 = e.2 then guessAllT T es (guessStepT T e hs) else (false, guessStepT T e hs)

/-- `findNode` with the table `T`. -/
noncomputable def findNodeT (T : ∀ c, R c) :
    List (ι × List (Claim κ R)) → Hidden.State κ R σ → Option ι × Hidden.State κ R σ
  | [], hs => (none, hs)
  | bc :: rest, hs =>
    if (guessAllT T bc.2 hs).1 then (some bc.1, (guessAllT T bc.2 hs).2)
    else findNodeT T rest (guessAllT T bc.2 hs).2

/-- `anyTarget` with the table `T`. -/
noncomputable def anyTargetT (T : ∀ c, R c) :
    List (List (Claim κ R)) → Hidden.State κ R σ → Bool × Hidden.State κ R σ
  | [], hs => (false, hs)
  | target :: rest, hs =>
    ((guessAllT T target hs).1 || (anyTargetT T rest (guessAllT T target hs).2).1,
      (anyTargetT T rest (guessAllT T target hs).2).2)

variable (T : ∀ c, R c)

@[simp] theorem guessStepT_base (e : Claim κ R) (hs : Hidden.State κ R σ) :
    (guessStepT T e hs).base = hs.base := by
  unfold guessStepT; split <;> rfl

@[simp] theorem guessStepT_known (e : Claim κ R) (hs : Hidden.State κ R σ) :
    (guessStepT T e hs).known = hs.known := by
  unfold guessStepT; split <;> rfl

theorem guessStepT_hit_of_hit (e : Claim κ R) {hs : Hidden.State κ R σ} (h : hs.hit = true) :
    (guessStepT T e hs).hit = true := by
  unfold guessStepT; split <;> simp [h]

/-- A right guess is a hit, or its coordinate was revealed. -/
theorem guessStepT_hit_or_known {e : Claim κ R} (he : T e.1 = e.2) (hs : Hidden.State κ R σ) :
    (guessStepT T e hs).hit = true ∨ (hs.known e.1).isSome = true := by
  unfold guessStepT
  split
  · exact Or.inr ‹_›
  · exact Or.inl (by simp [he])

/-! ### `guessAll` -/

theorem guessAllT_fst (claims : List (Claim κ R)) (hs : Hidden.State κ R σ) :
    (guessAllT T claims hs).1 = true ↔ Holds T claims := by
  induction claims generalizing hs with
  | nil => simp [guessAllT, Holds]
  | cons e es ih =>
    unfold guessAllT
    by_cases h : T e.1 = e.2
    · rw [ite_eq_left h, ih]
      simp [Holds, h]
    · rw [ite_eq_right h]
      simp [Holds, h]

@[simp] theorem guessAllT_base (claims : List (Claim κ R)) (hs : Hidden.State κ R σ) :
    (guessAllT T claims hs).2.base = hs.base := by
  induction claims generalizing hs with
  | nil => rfl
  | cons e es ih => unfold guessAllT; split <;> simp [ih]

@[simp] theorem guessAllT_known (claims : List (Claim κ R)) (hs : Hidden.State κ R σ) :
    (guessAllT T claims hs).2.known = hs.known := by
  induction claims generalizing hs with
  | nil => rfl
  | cons e es ih => unfold guessAllT; split <;> simp [ih]

theorem guessAllT_hit_of_hit (claims : List (Claim κ R)) {hs : Hidden.State κ R σ}
    (h : hs.hit = true) : (guessAllT T claims hs).2.hit = true := by
  induction claims generalizing hs with
  | nil => exact h
  | cons e es ih =>
    unfold guessAllT
    split
    · exact ih (guessStepT_hit_of_hit T e h)
    · exact guessStepT_hit_of_hit T e h

/-- If all claims are right, a guess was a hit or every coordinate was revealed. -/
theorem guessAllT_hit_or_known {claims : List (Claim κ R)} (h : Holds T claims)
    (hs : Hidden.State κ R σ) :
    (guessAllT T claims hs).2.hit = true ∨ ∀ e ∈ claims, (hs.known e.1).isSome = true := by
  induction claims generalizing hs with
  | nil => exact Or.inr fun e he => absurd he (by simp)
  | cons e es ih =>
    have he : T e.1 = e.2 := h e (by simp)
    have hes : Holds T es := fun e' he' => h e' (by simp [he'])
    unfold guessAllT
    rw [ite_eq_left he]
    rcases guessStepT_hit_or_known T he hs with hhit | hknown
    · exact Or.inl (guessAllT_hit_of_hit T es hhit)
    · rcases ih hes (guessStepT T e hs) with hhit | hrest
      · exact Or.inl hhit
      · refine Or.inr fun e' he' => ?_
        rcases List.mem_cons.mp he' with rfl | he'
        · exact hknown
        · simpa using hrest e' he'

/-! ### `findNode` -/

@[simp] theorem findNodeT_base (claims : List (ι × List (Claim κ R)))
    (hs : Hidden.State κ R σ) : (findNodeT T claims hs).2.base = hs.base := by
  induction claims generalizing hs with
  | nil => rfl
  | cons bc rest ih => unfold findNodeT; split <;> simp [ih]

@[simp] theorem findNodeT_known (claims : List (ι × List (Claim κ R)))
    (hs : Hidden.State κ R σ) : (findNodeT T claims hs).2.known = hs.known := by
  induction claims generalizing hs with
  | nil => rfl
  | cons bc rest ih => unfold findNodeT; split <;> simp [ih]

theorem findNodeT_hit_of_hit (claims : List (ι × List (Claim κ R))) {hs : Hidden.State κ R σ}
    (h : hs.hit = true) : (findNodeT T claims hs).2.hit = true := by
  induction claims generalizing hs with
  | nil => exact h
  | cons bc rest ih =>
    unfold findNodeT
    split
    · exact guessAllT_hit_of_hit T bc.2 h
    · exact ih (guessAllT_hit_of_hit T bc.2 h)

/-- The node that is found has claims that are all right; a guess was a hit or every
coordinate of these claims was revealed. -/
theorem findNodeT_some {claims : List (ι × List (Claim κ R))} {hs : Hidden.State κ R σ} {b : ι}
    (h : (findNodeT T claims hs).1 = some b) :
    ∃ cl, (b, cl) ∈ claims ∧ Holds T cl ∧
      ((findNodeT T claims hs).2.hit = true ∨ ∀ e ∈ cl, (hs.known e.1).isSome = true) := by
  induction claims generalizing hs with
  | nil => simp [findNodeT] at h
  | cons bc rest ih =>
    unfold findNodeT at h ⊢
    by_cases hg : (guessAllT T bc.2 hs).1 = true
    · rw [ite_eq_left hg] at h ⊢
      have hb : bc.1 = b := Option.some.inj h
      have hholds : Holds T bc.2 := (guessAllT_fst T bc.2 hs).mp hg
      exact ⟨bc.2, by simp [← hb], hholds, guessAllT_hit_or_known T hholds hs⟩
    · rw [ite_eq_right hg] at h ⊢
      obtain ⟨cl, hmem, hholds, hrest⟩ := ih h
      exact ⟨cl, List.mem_cons_of_mem _ hmem, hholds, by simpa using hrest⟩

/-- If no node is found, no node has claims that are all right. -/
theorem findNodeT_none {claims : List (ι × List (Claim κ R))} {hs : Hidden.State κ R σ}
    (h : (findNodeT T claims hs).1 = none) : ∀ bc ∈ claims, ¬Holds T bc.2 := by
  induction claims generalizing hs with
  | nil => exact fun bc hbc => absurd hbc (by simp)
  | cons bc rest ih =>
    unfold findNodeT at h
    by_cases hg : (guessAllT T bc.2 hs).1 = true
    · rw [ite_eq_left hg] at h
      exact absurd h (by simp)
    · rw [ite_eq_right hg] at h
      intro bc' hbc'
      rcases List.mem_cons.mp hbc' with rfl | hbc'
      · exact fun hholds => hg ((guessAllT_fst T _ hs).mpr hholds)
      · exact ih h bc' hbc'

/-! ### `anyTarget` -/

theorem anyTargetT_fst (targets : List (List (Claim κ R))) (hs : Hidden.State κ R σ) :
    (anyTargetT T targets hs).1 = true ↔ ∃ target ∈ targets, Holds T target := by
  induction targets generalizing hs with
  | nil => simp [anyTargetT]
  | cons target rest ih =>
    unfold anyTargetT
    simp only [Bool.or_eq_true, guessAllT_fst, ih, List.exists_mem_cons_iff]

@[simp] theorem anyTargetT_base (targets : List (List (Claim κ R))) (hs : Hidden.State κ R σ) :
    (anyTargetT T targets hs).2.base = hs.base := by
  induction targets generalizing hs with
  | nil => rfl
  | cons target rest ih => unfold anyTargetT; simp [ih]

@[simp] theorem anyTargetT_known (targets : List (List (Claim κ R)))
    (hs : Hidden.State κ R σ) : (anyTargetT T targets hs).2.known = hs.known := by
  induction targets generalizing hs with
  | nil => rfl
  | cons target rest ih => unfold anyTargetT; simp [ih]

theorem anyTargetT_hit_of_hit (targets : List (List (Claim κ R))) {hs : Hidden.State κ R σ}
    (h : hs.hit = true) : (anyTargetT T targets hs).2.hit = true := by
  induction targets generalizing hs with
  | nil => exact h
  | cons target rest ih =>
    unfold anyTargetT
    exact ih (guessAllT_hit_of_hit T target h)

end Guess

section Reveal

variable [DecidableEq κ]

/-- The state after a reveal. -/
def revealStepT (T : ∀ c, R c) (c : κ) (hs : Hidden.State κ R σ) : Hidden.State κ R σ :=
  if (hs.known c).isSome then hs else { hs with known := Function.update hs.known c (some (T c)) }

/-- `readAll` with the table `T`. -/
def readAllT (T : ∀ c, R c) :
    List κ → (∀ c, R c) → Hidden.State κ R σ → (∀ c, R c) × Hidden.State κ R σ
  | [], g, hs => (g, hs)
  | c :: cs, g, hs => readAllT T cs (Function.update g c (T c)) (revealStepT T c hs)

variable (T : ∀ c, R c)

@[simp] theorem revealStepT_base (c : κ) (hs : Hidden.State κ R σ) :
    (revealStepT T c hs).base = hs.base := by
  unfold revealStepT; split <;> rfl

@[simp] theorem revealStepT_hit (c : κ) (hs : Hidden.State κ R σ) :
    (revealStepT T c hs).hit = hs.hit := by
  unfold revealStepT; split <;> rfl

@[simp] theorem revealStepT_cost (c : κ) (hs : Hidden.State κ R σ) :
    (revealStepT T c hs).cost = hs.cost := by
  unfold revealStepT; split <;> rfl

/-- After a reveal, the coordinates without a value are the others that had none. -/
theorem revealStepT_known_eq_none (c d : κ) (hs : Hidden.State κ R σ) :
    (revealStepT T c hs).known d = none ↔ hs.known d = none ∧ d ≠ c := by
  unfold revealStepT
  split
  · rename_i h
    constructor
    · intro hd
      refine ⟨hd, fun hdc => ?_⟩
      subst hdc
      simp [hd] at h
    · exact fun hd => hd.1
  · by_cases hdc : d = c
    · subst hdc; simp
    · simp [hdc]

/-! ### `readAll` -/

/-- The values that were read are those of the table. -/
theorem readAllT_fst_of_mem {cs : List κ} {c : κ} (hc : c ∈ cs) (g : ∀ c, R c)
    (hs : Hidden.State κ R σ) : (readAllT T cs g hs).1 c = T c := by
  induction cs generalizing g hs with
  | nil => simp at hc
  | cons d cs ih =>
    unfold readAllT
    by_cases hmem : c ∈ cs
    · exact ih hmem _ _
    · have hcd : c = d := by simpa [hmem] using hc
      subst hcd
      have hkeep : ∀ (cs : List κ) (g : ∀ c, R c) (hs : Hidden.State κ R σ), c ∉ cs →
          (readAllT T cs g hs).1 c = g c := by
        intro cs
        induction cs with
        | nil => intro g hs _; rfl
        | cons d cs ih' =>
          intro g hs hnot
          unfold readAllT
          rw [ih' _ _ fun h => hnot (List.mem_cons_of_mem _ h),
            Function.update_of_ne fun h => hnot (by simp [h])]
      rw [hkeep cs _ _ hmem, Function.update_self]

@[simp] theorem readAllT_base (cs : List κ) (g : ∀ c, R c) (hs : Hidden.State κ R σ) :
    (readAllT T cs g hs).2.base = hs.base := by
  induction cs generalizing g hs with
  | nil => rfl
  | cons c cs ih => unfold readAllT; simp [ih]

@[simp] theorem readAllT_hit (cs : List κ) (g : ∀ c, R c) (hs : Hidden.State κ R σ) :
    (readAllT T cs g hs).2.hit = hs.hit := by
  induction cs generalizing g hs with
  | nil => rfl
  | cons c cs ih => unfold readAllT; simp [ih]

/-- After reading, the coordinates without a value are those that had none and were not read. -/
theorem readAllT_known_eq_none (cs : List κ) (g : ∀ c, R c) (hs : Hidden.State κ R σ) (d : κ) :
    (readAllT T cs g hs).2.known d = none ↔ hs.known d = none ∧ d ∉ cs := by
  induction cs generalizing g hs with
  | nil => simp [readAllT]
  | cons c cs ih =>
    unfold readAllT
    rw [ih, revealStepT_known_eq_none]
    simp only [List.mem_cons, not_or]
    tauto

end Reveal

section Runs

variable [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)] [DecidableEq D]
  [SampleableType Rng]

theorem simulateQ_sample_table (T : ∀ c, R c) (n : ℕ) :
    simulateQ (withTable (impl D Rng) T) (sample n) =
      (liftBase (impl D Rng) (.inl n) : StateT (HState κ R D Rng) ProbComp _) :=
  simulateQ_spec_query _ _

theorem simulateQ_oracle_table (T : ∀ c, R c) (x : D) :
    simulateQ (withTable (impl D Rng) T) (oracle x) =
      (liftBase (impl D Rng) (.inr x) : StateT (HState κ R D Rng) ProbComp _) :=
  simulateQ_spec_query _ _

theorem simulateQ_reveal_table (T : ∀ c, R c) (c : κ) :
    simulateQ (withTable (impl D Rng) T) (reveal c) =
      (revealTable T c : StateT (HState κ R D Rng) ProbComp _) :=
  simulateQ_spec_query _ _

theorem simulateQ_guess_table (T : ∀ c, R c) (c : κ) (v : R c) :
    simulateQ (withTable (impl D Rng) T) (guess c v) =
      (guessTable T c v : StateT (HState κ R D Rng) ProbComp _) :=
  simulateQ_spec_query _ _

theorem run_guess_table (T : ∀ c, R c) (c : κ) (v : R c) (hs : HState κ R D Rng) :
    (simulateQ (withTable (impl D Rng) T) (guess c v)).run hs =
      pure (decide (T c = v), guessStepT T ⟨c, v⟩ hs) := by
  rw [simulateQ_guess_table]
  rfl

theorem run_reveal_table (T : ∀ c, R c) (c : κ) (hs : HState κ R D Rng) :
    (simulateQ (withTable (impl D Rng) T) (reveal c)).run hs =
      pure (T c, revealStepT T c hs) := by
  rw [simulateQ_reveal_table]
  rfl

theorem run_guessAll_table (T : ∀ c, R c) (claims : List (Claim κ R)) (hs : HState κ R D Rng) :
    (simulateQ (withTable (impl D Rng) T) (guessAll claims)).run hs =
      pure (guessAllT T claims hs) := by
  induction claims generalizing hs with
  | nil => simp [guessAll, guessAllT]
  | cons e es ih =>
    simp only [guessAll, guessAllT, simulateQ_bind, StateT.run_bind, run_guess_table, pure_bind]
    by_cases h : T e.1 = e.2
    · simp only [h, decide_true, ite_true]
      exact ih _
    · simp [h]

theorem run_findNode_table (T : ∀ c, R c) (claims : List (ι × List (Claim κ R)))
    (hs : HState κ R D Rng) :
    (simulateQ (withTable (impl D Rng) T) (findNode claims)).run hs =
      pure (findNodeT T claims hs) := by
  induction claims generalizing hs with
  | nil => simp [findNode, findNodeT]
  | cons bc rest ih =>
    simp only [findNode, findNodeT, simulateQ_bind, StateT.run_bind, run_guessAll_table,
      pure_bind]
    by_cases h : (guessAllT T bc.2 hs).1 = true
    · simp [h]
    · simp only [h]
      exact ih _

theorem run_anyTarget_table (T : ∀ c, R c) (targets : List (List (Claim κ R)))
    (hs : HState κ R D Rng) :
    (simulateQ (withTable (impl D Rng) T) (anyTarget targets)).run hs =
      pure (anyTargetT T targets hs) := by
  induction targets generalizing hs with
  | nil => simp [anyTarget, anyTargetT]
  | cons target rest ih =>
    simp only [anyTarget, anyTargetT, simulateQ_bind, StateT.run_bind, run_guessAll_table,
      pure_bind, ih, simulateQ_pure, StateT.run_pure]

theorem run_readAll_table (T : ∀ c, R c) (cs : List κ) (g : ∀ c, R c) (hs : HState κ R D Rng) :
    (simulateQ (withTable (impl D Rng) T) (readAll cs g)).run hs =
      pure (readAllT T cs g hs) := by
  induction cs generalizing g hs with
  | nil => simp [readAll, readAllT]
  | cons c cs ih =>
    simp only [readAll, readAllT, simulateQ_bind, StateT.run_bind, run_reveal_table, pure_bind]
    exact ih _ _

end Runs

end leanXMSS.MultiUser.Sim

end
