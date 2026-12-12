module

public import Proof.MultiUser.Simulator.Lazy

@[expose] public section

/-!
# The steps of the lazy simulator, in expectation

With the lazy table the simulator asks the random oracle only for inputs that it logs (`Fresh`).
So the answer to an input that is not logged and is the input of no node with revealed claims is
uniform, and a reveal of a coordinate that was not revealed is uniform: the expectation of such a
step is an average.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser.Sim

open leanXMSS.MultiUser.Cover leanXMSS.MultiUser leanXMSS.MultiUser.RandomOracleModel
  leanXMSS.MultiUser.Hidden

variable {κ : Type} {R : κ → Type} {ι D Rng : Type}

/-- The random oracle was asked for logged inputs only. -/
def Fresh [DecidableEq D] (z : State D Rng × HState κ R D Rng) : Prop :=
  ∀ x, z.1.log x = none → z.2.base x = none

variable [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)]
  [∀ c, SampleableType (R c)] [DecidableEq D] [SampleableType Rng] [∀ c, Inhabited (R c)]

omit [DecidableEq κ] [∀ c, DecidableEq (R c)] [∀ c, Fintype (R c)] [∀ c, SampleableType (R c)]
  [SampleableType Rng] [∀ c, Inhabited (R c)] in
theorem fresh_init :
    Fresh ((State.init : State D Rng), (Hidden.State.init ∅ : HState κ R D Rng)) :=
  fun _ _ => rfl

variable (G : Graph κ R ι D Rng)

/-! ## Hash calls -/

/-- A hash call for an input that was not answered, is the input of no node with revealed
claims, and was not asked of the random oracle: a uniform answer. -/
theorem lazyHash_run_fresh {x : D} {s : State D Rng} {hs : HState κ R D Rng}
    (hlog : s.log x = none) (hfind : findL hs.known (G.claims x) = none)
    (hbase : hs.base x = none) :
    (lazyHash G x).run (s, hs) =
      (fun y => hashFreshL G x s hs (y, hs.base.cacheQuery x y)) <$> ($ᵗ Rng) := by
  rw [lazyHash_run, hlog]
  dsimp only
  rw [hfind]
  dsimp only
  rw [Eager.hashStep_run, hbase]
  dsimp only
  rw [Functor.map_map]

theorem expectedValue_lazyHash_fresh [Fintype Rng] {x : D} {s : State D Rng}
    {hs : HState κ R D Rng} (hlog : s.log x = none)
    (hfind : findL hs.known (G.claims x) = none) (hbase : hs.base x = none)
    (f : Rng × State D Rng × HState κ R D Rng → ℝ≥0∞) :
    expectedValue ((lazyHash G x).run (s, hs)) f =
      average fun y => f (hashFreshL G x s hs (y, hs.base.cacheQuery x y)) := by
  rw [lazyHash_run_fresh G hlog hfind hbase, expectedValue_map, expectedValue_uniformSample]

/-- A hash call for an input that was answered: the same answer. -/
theorem lazyHash_run_logged {x : D} {s : State D Rng} {hs : HState κ R D Rng} {y : Rng}
    (hlog : s.log x = some y) : (lazyHash G x).run (s, hs) = pure (y, s, hs) := by
  rw [lazyHash_run, hlog]

/-- A hash call keeps the random oracle asked for logged inputs only. -/
theorem fresh_of_mem_lazyHash {x : D} {z : State D Rng × HState κ R D Rng} (hz : Fresh z)
    {w : Rng × State D Rng × HState κ R D Rng} (hw : w ∈ support ((lazyHash G x).run z)) :
    Fresh w.2 := by
  obtain ⟨s, hs⟩ := z
  rw [lazyHash_run] at hw
  rcases hlog : s.log x with _ | y
  · rw [hlog] at hw
    rcases hfind : findL hs.known (G.claims x) with _ | b
    · rw [hfind] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, hr, rfl⟩ := hw
      have hr2 : ∀ x', x' ≠ x → r.2 x' = hs.base x' := by
        intro x' hx'
        rw [Eager.hashStep_run] at hr
        rcases hb : hs.base x with _ | u
        · rw [hb] at hr
          simp only [support_map, Set.mem_image] at hr
          obtain ⟨u, -, rfl⟩ := hr
          exact QueryCache.cacheQuery_of_ne _ _ hx'
        · rw [hb] at hr
          simp only [support_pure, Set.mem_singleton_iff] at hr
          rw [hr]
      intro x' hx'
      have hne : x' ≠ x := fun h => by
        subst h
        simp [hashFreshL] at hx'
      have hx'' : s.log x' = none := by
        simpa [hashFreshL, Function.update_of_ne hne] using hx'
      change r.2 x' = none
      rw [hr2 x' hne]
      exact hz x' hx''
    · rw [hfind] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, hr, rfl⟩ := hw
      obtain ⟨hbase, -⟩ := of_mem_support_readAll_lazy _ _ _ r hr
      intro x' hx'
      have hne : x' ≠ x := fun h => by
        subst h
        simp [hashNodeL] at hx'
      have hx'' : s.log x' = none := by
        simpa [hashNodeL, Function.update_of_ne hne] using hx'
      change r.2.base x' = none
      rw [hbase]
      exact hz x' hx''
  · rw [hlog] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact hz

/-! ## Samples, reveals and guesses -/

theorem fresh_of_mem_lazySample {n : ℕ} {z : State D Rng × HState κ R D Rng} (hz : Fresh z)
    {w : Fin (n + 1) × State D Rng × HState κ R D Rng}
    (hw : w ∈ support ((lazySample G n).run z)) : Fresh w.2 := by
  rw [lazySample_run, Eager.sampleStep_run] at hw
  simp only [Functor.map_map, support_map, Set.mem_image] at hw
  obtain ⟨u, -, rfl⟩ := hw
  exact hz

/-- A reveal of a coordinate that was not revealed: a uniform value. -/
theorem expectedValue_lazyReveal_none {c : κ} {z : State D Rng × HState κ R D Rng}
    (hc : z.2.known c = none) (f : R c × State D Rng × HState κ R D Rng → ℝ≥0∞) :
    expectedValue ((lazyReveal G c).run z) f =
      average fun r => f (r, z.1, { z.2 with known := Function.update z.2.known c (some r) }) := by
  rw [lazyReveal_run, hc]
  dsimp only
  rw [expectedValue_map, expectedValue_uniformSample]

/-- A reveal of a coordinate that was revealed: its value. -/
theorem lazyReveal_run_some {c : κ} {z : State D Rng × HState κ R D Rng} {r : R c}
    (hc : z.2.known c = some r) : (lazyReveal G c).run z = pure (r, z.1, z.2) := by
  rw [lazyReveal_run, hc]

/-- What a reveal returns: the log, the random oracle and the costs are as before, the
coordinate is revealed with the value that is returned, and nothing else changes. -/
theorem of_mem_support_lazyReveal {c : κ} {z : State D Rng × HState κ R D Rng}
    {w : R c × State D Rng × HState κ R D Rng} (hw : w ∈ support ((lazyReveal G c).run z)) :
    w.2.1 = z.1 ∧ w.2.2.base = z.2.base ∧ w.2.2.hit = z.2.hit ∧ w.2.2.cost = z.2.cost ∧
      w.2.2.known c = some w.1 ∧ (∀ d, d ≠ c → w.2.2.known d = z.2.known d) ∧
      (∀ r, z.2.known c = some r → w.1 = r) := by
  rw [lazyReveal_run] at hw
  rcases hk : z.2.known c with _ | r
  · rw [hk] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨r, -, rfl⟩ := hw
    exact ⟨rfl, rfl, rfl, rfl, by simp, fun d hd => by simp [hd], fun r hr => by simp at hr⟩
  · rw [hk] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨rfl, rfl, rfl, rfl, hk, fun _ _ => rfl, fun r' hr' => Option.some.inj hr'⟩

theorem fresh_of_mem_lazyReveal {c : κ} {z : State D Rng × HState κ R D Rng} (hz : Fresh z)
    {w : R c × State D Rng × HState κ R D Rng} (hw : w ∈ support ((lazyReveal G c).run z)) :
    Fresh w.2 := by
  obtain ⟨h1, h2, -⟩ := of_mem_support_lazyReveal G hw
  intro x hx
  rw [h2]
  exact hz x (by rwa [h1] at hx)

theorem fresh_of_mem_lazyGuess {c : κ} {v : R c} {z : State D Rng × HState κ R D Rng}
    (hz : Fresh z) {w : Bool × State D Rng × HState κ R D Rng}
    (hw : w ∈ support ((lazyGuess G c v).run z)) : Fresh w.2 := by
  rw [lazyGuess_run] at hw
  simp only [support_pure, Set.mem_singleton_iff] at hw
  subst hw
  exact hz

end leanXMSS.MultiUser.Sim

end
