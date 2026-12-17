module

public import Proof.MultiUser.Simulator.Table

@[expose] public section

/-!
# The simulator with a fixed table is the labelled oracle

With a fixed table under which different nodes hash different inputs, the simulator answers as
the oracle does that answers the input of every node by its label and every other input lazily
(`expectedValue_tableSim`). The guesses change nothing but the accounting.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser.Sim

open leanXMSS.MultiUser.Cover leanXMSS.MultiUser leanXMSS.MultiUser.RandomOracleModel
  leanXMSS.MultiUser.Hidden

variable {κ : Type} {R : κ → Type} {ι D Rng α : Type}
  [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)] [DecidableEq D]
  [SampleableType Rng] [∀ c, Inhabited (R c)]

/-- The simulator with the table `T`. -/
noncomputable def tableSim (G : Graph κ R ι D Rng) (T : ∀ c, R c) :
    QueryImpl (World D Rng + Access κ R) (StateT (State D Rng × HState κ R D Rng) ProbComp) :=
  stack (handler G) (withTable (impl D Rng) T)

open scoped Classical in
/-- The labelled oracle: the input of every node is answered by its label, every other input
lazily, and the queries to the table by the table. -/
noncomputable def refImpl (G : Graph κ R ι D Rng) (T : ∀ c, R c) :
    QueryImpl (World D Rng + Access κ R) (StateT (Eager.Cache D Rng) ProbComp)
  | .inl (.inl n) => Eager.sampleStep n
  | .inl (.inr x) =>
    if h : ∃ b, G.input T b = x then pure (G.label T h.choose) else Eager.hashStep x
  | .inr (.inl c) => pure (T c)
  | .inr (.inr ⟨c, v⟩) => pure (decide (T c = v))

variable (G : Graph κ R ι D Rng) (T : ∀ c, R c)

/-! ## The steps of the simulator -/

/-- The answer and the state when the input is the input of the node `b`. -/
noncomputable def hashNodeT (x : D) (s : State D Rng) (hs : HState κ R D Rng) (b : ι) :
    Rng × State D Rng × HState κ R D Rng :=
  (G.label (readAllT T (G.outs b) (fun _ => default) (findNodeT T (G.claims x) hs).2).1 b,
    { s with log := Function.update s.log x (some
        (G.label (readAllT T (G.outs b) (fun _ => default) (findNodeT T (G.claims x) hs).2).1 b)) },
    (readAllT T (G.outs b) (fun _ => default) (findNodeT T (G.claims x) hs).2).2)

/-- The answer and the state when the random oracle answers. -/
noncomputable def hashFreshT (x : D) (s : State D Rng) (hs : HState κ R D Rng)
    (r : Rng × Eager.Cache D Rng) : Rng × State D Rng × HState κ R D Rng :=
  (r.1, { log := Function.update s.log x (some r.1),
          flag := s.flag || (anyTargetT T (G.targets x r.1)
            { (findNodeT T (G.claims x) hs).2 with base := r.2 }).1 },
    (anyTargetT T (G.targets x r.1) { (findNodeT T (G.claims x) hs).2 with base := r.2 }).2)

/-- A uniform sample with the simulator. -/
noncomputable def sampleSim (n : ℕ) :
    StateT (State D Rng × HState κ R D Rng) ProbComp (Fin (n + 1)) :=
  tableSim G T (.inl (.inl n))

/-- A hash call with the simulator. -/
noncomputable def hashSim (x : D) : StateT (State D Rng × HState κ R D Rng) ProbComp Rng :=
  tableSim G T (.inl (.inr x))

/-- A reveal with the simulator. -/
noncomputable def revealSim (c : κ) : StateT (State D Rng × HState κ R D Rng) ProbComp (R c) :=
  tableSim G T (.inr (.inl c))

/-- A guess with the simulator. -/
noncomputable def guessSim (c : κ) (v : R c) :
    StateT (State D Rng × HState κ R D Rng) ProbComp Bool :=
  tableSim G T (.inr (.inr ⟨c, v⟩))

theorem sampleSim_run (n : ℕ) (z : State D Rng × HState κ R D Rng) :
    (sampleSim G T n).run z =
      (fun r => (r.1, z.1, { z.2 with base := r.2 })) <$> (Eager.sampleStep n).run z.2.base := by
  have h : (fun r : (Fin (n + 1) × State D Rng) × HState κ R D Rng => (r.1.1, r.1.2, r.2)) <$>
      (simulateQ (withTable (impl D Rng) T)
        (sample n >>= fun r => (pure (r, z.1) : Prog D Rng κ R _))).run z.2 =
      (fun r => (r.1, z.1, { z.2 with base := r.2 })) <$>
        (Eager.sampleStep n).run z.2.base := by
    rw [simulateQ_bind, StateT.run_bind, simulateQ_sample_table]
    simp only [simulateQ_pure, StateT.run_pure, liftBase, StateT.run_mk, bind_pure_comp,
      Functor.map_map]
    rfl
  exact h

theorem revealSim_run (c : κ) (z : State D Rng × HState κ R D Rng) :
    (revealSim G T c).run z = pure (T c, z.1, revealStepT T c z.2) := by
  have h : (fun r : (R c × State D Rng) × HState κ R D Rng => (r.1.1, r.1.2, r.2)) <$>
      (simulateQ (withTable (impl D Rng) T)
        (reveal c >>= fun r => (pure (r, z.1) : Prog D Rng κ R _))).run z.2 =
      pure (T c, z.1, revealStepT T c z.2) := by
    rw [simulateQ_bind, StateT.run_bind, run_reveal_table]
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, map_pure]
  exact h

theorem guessSim_run (c : κ) (v : R c) (z : State D Rng × HState κ R D Rng) :
    (guessSim G T c v).run z = pure (decide (T c = v), z.1, guessStepT T ⟨c, v⟩ z.2) := by
  have h : (fun r : (Bool × State D Rng) × HState κ R D Rng => (r.1.1, r.1.2, r.2)) <$>
      (simulateQ (withTable (impl D Rng) T)
        (guess c v >>= fun r => (pure (r, z.1) : Prog D Rng κ R _))).run z.2 =
      pure (decide (T c = v), z.1, guessStepT T ⟨c, v⟩ z.2) := by
    rw [simulateQ_bind, StateT.run_bind, run_guess_table]
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, map_pure]
  exact h

theorem hashSim_run (x : D) (s : State D Rng) (hs : HState κ R D Rng) :
    (hashSim G T x).run (s, hs) =
      match s.log x with
      | some y => pure (y, s, hs)
      | none =>
        match (findNodeT T (G.claims x) hs).1 with
        | some b => pure (hashNodeT G T x s hs b)
        | none => hashFreshT G T x s hs <$> (Eager.hashStep x).run hs.base := by
  change (fun r : (Rng × State D Rng) × HState κ R D Rng => (r.1.1, r.1.2, r.2)) <$>
      (simulateQ (withTable (impl D Rng) T) ((simHash G x).run s)).run hs = _
  simp only [simHash, StateT.run_mk]
  rcases hlog : s.log x with _ | y
  · simp only [simulateQ_bind, StateT.run_bind, run_findNode_table, pure_bind]
    rcases hfind : (findNodeT T (G.claims x) hs).1 with _ | b
    · simp only [simulateQ_bind, StateT.run_bind, simulateQ_oracle_table, liftBase,
        StateT.run_mk, bind_map_left]
      simp only [run_anyTarget_table, pure_bind, simulateQ_pure, StateT.run_pure]
      simp only [bind_pure_comp, Functor.map_map, findNodeT_base]
      rfl
    · simp only [simulateQ_bind, StateT.run_bind, run_readAll_table, simulateQ_pure,
        StateT.run_pure, pure_bind, map_pure, hashNodeT]
  · simp only [simulateQ_pure, StateT.run_pure, map_pure]

/-! ## The simulator against the labelled oracle -/

omit [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)] [∀ c, Inhabited (R c)] in
/-- A hash call caches its answer and nothing else. -/
theorem hashStep_support {x : D} {c : Eager.Cache D Rng} {r : Rng × Eager.Cache D Rng}
    (hr : r ∈ support ((Eager.hashStep x).run c)) :
    r.2 x = some r.1 ∧ ∀ x', x' ≠ x → r.2 x' = c x' := by
  rw [Eager.hashStep_run] at hr
  rcases hc : c x with _ | u
  · rw [hc] at hr
    simp only [support_map, Set.mem_image] at hr
    obtain ⟨u, -, rfl⟩ := hr
    exact ⟨QueryCache.cacheQuery_self _ _ _, fun x' hx' => QueryCache.cacheQuery_of_ne _ _ hx'⟩
  · rw [hc] at hr
    simp only [support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨hc, fun _ _ => rfl⟩

/-- The answers that the simulator logged are those of the labelled oracle. -/
def Consistent (s : State D Rng) (hs : HState κ R D Rng) : Prop :=
  ∀ x y, s.log x = some y →
    (∀ b, G.input T b = x → y = G.label T b) ∧ ((¬∃ b, G.input T b = x) → hs.base x = some y)

variable {G T}

omit [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)] [DecidableEq D]
  [SampleableType Rng] [∀ c, Inhabited (R c)] in
theorem Consistent.of_base_eq {s : State D Rng} {hs hs' : HState κ R D Rng}
    (h : Consistent G T s hs) (hbase : hs'.base = hs.base) : Consistent G T s hs' :=
  fun x y hxy => ⟨(h x y hxy).1, fun hx => by rw [hbase]; exact (h x y hxy).2 hx⟩

omit [DecidableEq κ] [DecidableEq D] [SampleableType Rng] [∀ c, Inhabited (R c)] in
/-- The node that the simulator finds for a hash input is the node with this input. -/
theorem input_of_findNodeT {x : D} {hs : HState κ R D Rng} {b : ι}
    (h : (findNodeT T (G.claims x) hs).1 = some b) : G.input T b = x := by
  obtain ⟨cl, hmem, hholds, -⟩ := findNodeT_some T h
  exact (G.claims_spec T x b).mpr ⟨cl, hmem, hholds⟩

omit [DecidableEq κ] [DecidableEq D] [SampleableType Rng] [∀ c, Inhabited (R c)] in
/-- If the simulator finds no node for a hash input, it is the input of no node. -/
theorem not_input_of_findNodeT {x : D} {hs : HState κ R D Rng}
    (h : (findNodeT T (G.claims x) hs).1 = none) : ¬∃ b, G.input T b = x := by
  rintro ⟨b, hb⟩
  obtain ⟨cl, hmem, hholds⟩ := (G.claims_spec T x b).mp hb
  exact findNodeT_none T h (b, cl) hmem hholds

omit [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)] [DecidableEq D] [SampleableType Rng]
  [∀ c, Inhabited (R c)] in
/-- The label that the simulator reads for a node is its label. -/
theorem label_readAllT (b : ι) (g : ∀ c, R c) (hs : HState κ R D Rng) :
    G.label (readAllT T (G.outs b) g hs).1 b = G.label T b :=
  G.label_congr _ _ b fun _ hc => readAllT_fst_of_mem T hc g hs

omit [SampleableType Rng] in
theorem consistent_hashNodeT (hT : Function.Injective (G.input T)) {x : D} {s : State D Rng}
    {hs : HState κ R D Rng} (h : Consistent G T s hs) {b : ι}
    (hfind : (findNodeT T (G.claims x) hs).1 = some b) :
    Consistent G T (hashNodeT G T x s hs b).2.1 (hashNodeT G T x s hs b).2.2 := by
  have hb := input_of_findNodeT hfind
  intro x' y' hxy
  simp only [hashNodeT] at hxy ⊢
  by_cases hx : x' = x
  · subst hx
    rw [Function.update_self, Option.some.injEq] at hxy
    subst hxy
    refine ⟨fun b' hb' => ?_, fun hno => absurd ⟨b, hb⟩ hno⟩
    rw [label_readAllT, hT (hb'.trans hb.symm)]
  · rw [Function.update_of_ne hx] at hxy
    refine ⟨(h x' y' hxy).1, fun hno => ?_⟩
    simpa using (h x' y' hxy).2 hno

omit [DecidableEq κ] [∀ c, Inhabited (R c)] in
theorem consistent_hashFreshT {x : D} {s : State D Rng} {hs : HState κ R D Rng}
    (h : Consistent G T s hs) (hlog : s.log x = none)
    (hfind : (findNodeT T (G.claims x) hs).1 = none) {r : Rng × Eager.Cache D Rng}
    (hr : r ∈ support ((Eager.hashStep x).run hs.base)) :
    Consistent G T (hashFreshT G T x s hs r).2.1 (hashFreshT G T x s hs r).2.2 := by
  obtain ⟨hself, hother⟩ := hashStep_support hr
  intro x' y' hxy
  simp only [hashFreshT] at hxy ⊢
  by_cases hx : x' = x
  · subst hx
    rw [Function.update_self, Option.some.injEq] at hxy
    subst hxy
    exact ⟨fun b hb => absurd ⟨b, hb⟩ (not_input_of_findNodeT hfind), fun _ => by simpa using hself⟩
  · rw [Function.update_of_ne hx] at hxy
    refine ⟨(h x' y' hxy).1, fun hno => ?_⟩
    have := (h x' y' hxy).2 hno
    simpa [hother x' hx] using this

theorem consistent_of_mem_sampleSim {n : ℕ} {z : State D Rng × HState κ R D Rng}
    (hz : Consistent G T z.1 z.2) {w : Fin (n + 1) × State D Rng × HState κ R D Rng}
    (hw : w ∈ support ((sampleSim G T n).run z)) : Consistent G T w.2.1 w.2.2 := by
  rw [sampleSim_run] at hw
  simp only [support_map, Set.mem_image] at hw
  obtain ⟨r, hr, rfl⟩ := hw
  rw [Eager.sampleStep_run] at hr
  simp only [support_map, Set.mem_image] at hr
  obtain ⟨u, -, rfl⟩ := hr
  exact hz

theorem consistent_of_mem_hashSim (hT : Function.Injective (G.input T)) {x : D}
    {z : State D Rng × HState κ R D Rng} (hz : Consistent G T z.1 z.2)
    {w : Rng × State D Rng × HState κ R D Rng} (hw : w ∈ support ((hashSim G T x).run z)) :
    Consistent G T w.2.1 w.2.2 := by
  obtain ⟨s, hs⟩ := z
  rw [hashSim_run] at hw
  rcases hlog : s.log x with _ | y
  · rw [hlog] at hw
    rcases hfind : (findNodeT T (G.claims x) hs).1 with _ | b
    · rw [hfind] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, hr, rfl⟩ := hw
      exact consistent_hashFreshT hz hlog hfind hr
    · rw [hfind] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact consistent_hashNodeT hT hz hfind
  · rw [hlog] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact hz

theorem consistent_of_mem_revealSim {c : κ} {z : State D Rng × HState κ R D Rng}
    (hz : Consistent G T z.1 z.2) {w : R c × State D Rng × HState κ R D Rng}
    (hw : w ∈ support ((revealSim G T c).run z)) : Consistent G T w.2.1 w.2.2 := by
  rw [revealSim_run] at hw
  simp only [support_pure, Set.mem_singleton_iff] at hw
  subst hw
  exact hz.of_base_eq (revealStepT_base T c z.2)

theorem consistent_of_mem_guessSim {c : κ} {v : R c} {z : State D Rng × HState κ R D Rng}
    (hz : Consistent G T z.1 z.2) {w : Bool × State D Rng × HState κ R D Rng}
    (hw : w ∈ support ((guessSim G T c v).run z)) : Consistent G T w.2.1 w.2.2 := by
  rw [guessSim_run] at hw
  simp only [support_pure, Set.mem_singleton_iff] at hw
  subst hw
  exact hz.of_base_eq (guessStepT_base T ⟨c, v⟩ z.2)

/-- Every step of the simulator keeps its log consistent. -/
theorem preservesInv_tableSim (hT : Function.Injective (G.input T)) :
    QueryImpl.PreservesInv (tableSim G T) fun z => Consistent G T z.1 z.2 := by
  rintro ((n | x) | c | ⟨c, v⟩) z hz w hw
  · exact consistent_of_mem_sampleSim hz hw
  · exact consistent_of_mem_hashSim hT hz hw
  · exact consistent_of_mem_revealSim hz hw
  · exact consistent_of_mem_guessSim hz hw

section Steps

theorem step_sample (n : ℕ) (z : State D Rng × HState κ R D Rng)
    (f : Fin (n + 1) × Eager.Cache D Rng → ℝ≥0∞) :
    expectedValue ((sampleSim G T n).run z) (fun w => f (w.1, w.2.2.base)) =
      expectedValue ((Eager.sampleStep n).run z.2.base) f := by
  rw [sampleSim_run, expectedValue_map]

theorem step_reveal (c : κ) (z : State D Rng × HState κ R D Rng)
    (f : R c × Eager.Cache D Rng → ℝ≥0∞) :
    expectedValue ((revealSim G T c).run z) (fun w => f (w.1, w.2.2.base)) =
      expectedValue ((pure (T c) : StateT (Eager.Cache D Rng) ProbComp (R c)).run z.2.base) f := by
  rw [revealSim_run, StateT.run_pure, expectedValue_pure, expectedValue_pure, revealStepT_base]

theorem step_guess (c : κ) (v : R c) (z : State D Rng × HState κ R D Rng)
    (f : Bool × Eager.Cache D Rng → ℝ≥0∞) :
    expectedValue ((guessSim G T c v).run z) (fun w => f (w.1, w.2.2.base)) =
      expectedValue ((pure (decide (T c = v)) :
        StateT (Eager.Cache D Rng) ProbComp Bool).run z.2.base) f := by
  rw [guessSim_run, StateT.run_pure, expectedValue_pure, expectedValue_pure, guessStepT_base]

open scoped Classical in
theorem step_hash (hT : Function.Injective (G.input T)) (x : D)
    (z : State D Rng × HState κ R D Rng) (hz : Consistent G T z.1 z.2)
    (f : Rng × Eager.Cache D Rng → ℝ≥0∞) :
    expectedValue ((hashSim G T x).run z) (fun w => f (w.1, w.2.2.base)) =
      expectedValue ((if h : ∃ b, G.input T b = x then pure (G.label T h.choose)
        else Eager.hashStep x : StateT (Eager.Cache D Rng) ProbComp Rng).run z.2.base) f := by
  obtain ⟨s, hs⟩ := z
  rw [hashSim_run]
  rcases hlog : s.log x with _ | y
  · rcases hfind : (findNodeT T (G.claims x) hs).1 with _ | b
    · rw [dite_eq_right (not_input_of_findNodeT hfind), expectedValue_map]
      simp only [hashFreshT, anyTargetT_base]
    · have hb := input_of_findNodeT hfind
      have h : ∃ b, G.input T b = x := ⟨b, hb⟩
      rw [dite_eq_left h, hT (h.choose_spec.trans hb.symm)]
      simp only [expectedValue_pure, StateT.run_pure, hashNodeT, label_readAllT, readAllT_base,
        findNodeT_base]
  · obtain ⟨hnode, hlazy⟩ := hz x y hlog
    by_cases h : ∃ b, G.input T b = x
    · rw [dite_eq_left h, ← hnode _ h.choose_spec]
      simp only [expectedValue_pure, StateT.run_pure]
    · rw [dite_eq_right h, Eager.hashStep_run]
      have hc : hs.base x = some y := hlazy h
      simp only [hc, expectedValue_pure]

end Steps

/-- **The simulator with a fixed table is the labelled oracle.** Under a table that makes
different nodes hash different inputs, a program has the same outputs and the same cache of the
random oracle with the simulator as with the labelled oracle. -/
theorem expectedValue_tableSim (hT : Function.Injective (G.input T)) (X : Prog D Rng κ R α)
    (z : State D Rng × HState κ R D Rng) (hz : Consistent G T z.1 z.2)
    (f : α × Eager.Cache D Rng → ℝ≥0∞) :
    expectedValue ((simulateQ (tableSim G T) X).run z) (fun w => f (w.1, w.2.2.base)) =
      expectedValue ((simulateQ (refImpl G T) X).run z.2.base) f := by
  refine expectedValue_simulateQ_map (tableSim G T) (refImpl G T) (fun z => z.2.base)
    (fun z => Consistent G T z.1 z.2) (preservesInv_tableSim hT) ?_ X z hz f
  rintro ((n | x) | c | ⟨c, v⟩) z hz f
  · exact step_sample n z f
  · exact step_hash hT x z hz f
  · exact step_reveal c z f
  · exact step_guess c v z f

end leanXMSS.MultiUser.Sim

end
