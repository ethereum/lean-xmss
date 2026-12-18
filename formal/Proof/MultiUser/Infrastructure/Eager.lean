module

public import Proof.MultiUser.Infrastructure.RandomOracleModel
public import Proof.MultiUser.Infrastructure.Product
public import Proof.MultiUser.Infrastructure.Potential

@[expose] public section

/-!
# Sampling part of the random oracle in advance

The lazy random oracle samples the answer to an input when it is first asked. For a finite set
`P` of inputs the answers may as well be drawn before the run, as one uniform table: the output
of a computation has the same distribution (`expectedValue_run_eq_average_eager`). The inputs
outside `P` stay lazy, so `P` can be a finite part of an infinite domain.

The idea is that of `Common/Eager.lean` in the proofs of leanVM.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser.Eager

open leanXMSS.MultiUser.Cover leanXMSS.MultiUser leanXMSS.MultiUser.RandomOracleModel

variable {D R α : Type} [DecidableEq D] [SampleableType R]

/-- The cache of the lazy random oracle. -/
abbrev Cache (D R : Type) := QueryCache (HashSpec D R)

/-- A uniform sample in the random-oracle world. -/
noncomputable def sampleStep (n : ℕ) : StateT (Cache D R) ProbComp (Fin (n + 1)) :=
  impl D R (.inl n)

/-- A hash call to the lazy random oracle. -/
noncomputable def hashStep (x : D) : StateT (Cache D R) ProbComp R :=
  impl D R (.inr x)

/-- A uniform sample leaves the cache as it is. -/
theorem sampleStep_run (n : ℕ) (c : Cache D R) :
    (sampleStep n).run c = (fun u => (u, c)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) :=
  roSim.run_apply_inl _ n c

/-- A hash call returns the cached answer, or draws one and caches it. -/
theorem hashStep_run (x : D) (c : Cache D R) :
    (hashStep x).run c =
      match c x with
      | some u => pure (u, c)
      | none => (fun u => (u, c.cacheQuery x u)) <$> ($ᵗ R) := by
  have h := randomOracle.run_eq (spec₀ := HashSpec D R) x c
  rcases hc : c x with _ | u
  · rw [hc] at h
    rw [map_eq_bind_pure_comp]
    exact h
  · rw [hc] at h
    exact h

variable (P : D → Prop) [DecidablePred P]

/-- A hash call when the answers on `P` are those of `table`. -/
noncomputable def hashEager (table : {x // P x} → R) (x : D) : StateT (Cache D R) ProbComp R :=
  if h : P x then pure (table ⟨x, h⟩) else hashStep x

/-- The random oracle with its answers on `P` drawn in advance, as `table`: the other inputs are
answered lazily. -/
noncomputable def eagerImpl (table : {x // P x} → R) :
    QueryImpl (World D R) (StateT (Cache D R) ProbComp)
  | .inl n => sampleStep n
  | .inr x => hashEager P table x

/-- The table that has the cached answers, and the answers of `g` elsewhere. -/
def overlay (c : Cache D R) (g : {x // P x} → R) : {x // P x} → R :=
  fun a => (c a.1).getD (g a)

omit [SampleableType R] [DecidablePred P] in
/-- Caching an answer of `g` on `P` and overwriting it in `g` is the same table. -/
theorem overlay_update {c : Cache D R} {x : D} (hx : P x) (hc : c x = none) (u : R)
    (g : {x // P x} → R) :
    overlay P c (Function.update g ⟨x, hx⟩ u) = overlay P (c.cacheQuery x u) g := by
  funext a
  by_cases ha : a = ⟨x, hx⟩
  · subst ha
    simp [overlay, hc]
  · have hne : a.1 ≠ x := fun h => ha (Subtype.ext h)
    simp [overlay, Function.update_of_ne ha, QueryCache.cacheQuery_of_ne _ _ hne]

omit [SampleableType R] [DecidablePred P] in
/-- Caching an answer outside `P` does not change the table. -/
theorem overlay_cacheQuery_of_not {x : D} (hx : ¬P x) (c : Cache D R) (u : R)
    (g : {x // P x} → R) : overlay P (c.cacheQuery x u) g = overlay P c g := by
  funext a
  have hne : a.1 ≠ x := fun h => hx (h ▸ a.2)
  simp [overlay, QueryCache.cacheQuery_of_ne _ _ hne]

variable [Fintype {x // P x}] [Fintype R] [Nonempty R]

section Steps

variable (f : α → ℝ≥0∞)

/-- The claim for one computation: from caches that agree outside `P`, the lazy oracle and the
table that extends the cache of the lazy oracle give the same expectation. -/
def Agree (oa : OracleComp (World D R) α) : Prop :=
  ∀ c c' : Cache D R, (∀ y, ¬P y → c' y = c y) →
    expectedValue ((simulateQ (impl D R) oa).run c) (fun z => f z.1) =
      average fun g : {x // P x} → R =>
        expectedValue ((simulateQ (eagerImpl P (overlay P c g)) oa).run c') (fun z => f z.1)

omit [Nonempty R] in
theorem step_sample (n : ℕ) (cont : Fin (n + 1) → OracleComp (World D R) α)
    (ih : ∀ u, Agree P f (cont u)) (c c' : Cache D R) (h : ∀ y, ¬P y → c' y = c y) :
    expectedValue ((sampleStep n).run c >>= fun z => (simulateQ (impl D R) (cont z.1)).run z.2)
        (fun z => f z.1) =
      average fun g : {x // P x} → R => expectedValue ((sampleStep n).run c' >>= fun z =>
        (simulateQ (eagerImpl P (overlay P c g)) (cont z.1)).run z.2) (fun z => f z.1) := by
  simp only [sampleStep_run, expectedValue_bind, expectedValue_map]
  rw [average_expectedValue]
  exact congrArg _ (funext fun u => ih u c c' h)

theorem step_hash (x : D) (cont : R → OracleComp (World D R) α) (ih : ∀ u, Agree P f (cont u))
    (c c' : Cache D R) (h : ∀ y, ¬P y → c' y = c y) :
    expectedValue ((hashStep x).run c >>= fun z => (simulateQ (impl D R) (cont z.1)).run z.2)
        (fun z => f z.1) =
      average fun g : {x // P x} → R => expectedValue ((hashEager P (overlay P c g) x).run c' >>=
        fun z => (simulateQ (eagerImpl P (overlay P c g)) (cont z.1)).run z.2)
        (fun z => f z.1) := by
  by_cases hx : P x
  · -- an input in `P`: the table answers
    simp only [hashEager, dite_eq_left hx, hashStep_run, expectedValue_bind, StateT.run_pure,
      expectedValue_pure]
    rcases hc : c x with _ | u
    · simp only [expectedValue_map, expectedValue_uniformSample]
      have hov : ∀ g : {x // P x} → R, overlay P c g ⟨x, hx⟩ = g ⟨x, hx⟩ := fun g => by
        simp [overlay, hc]
      simp only [hov]
      rw [← average_average_update (α := {x // P x}) (β := R) ⟨x, hx⟩]
      refine congrArg _ (funext fun u => ?_)
      simp only [Function.update_self, overlay_update P hx hc]
      exact ih u (c.cacheQuery x u) c' fun y hy => by
        rw [h y hy, QueryCache.cacheQuery_of_ne _ _ (fun hyx : y = x => hy (hyx.symm ▸ hx))]
    · have hov : ∀ g : {x // P x} → R, overlay P c g ⟨x, hx⟩ = u := fun g => by
        simp [overlay, hc]
      simp only [expectedValue_pure, hov]
      exact ih u c c' h
  · -- an input outside `P`: lazy on both sides
    simp only [hashEager, dite_eq_right hx, hashStep_run, expectedValue_bind, h x hx]
    rcases hc : c x with _ | u
    · simp only [expectedValue_map, expectedValue_uniformSample]
      rw [average_comm]
      refine congrArg _ (funext fun u => ?_)
      have key := ih u (c.cacheQuery x u) (c'.cacheQuery x u) fun y hy => by
        by_cases hyx : y = x
        · subst hyx; simp
        · rw [QueryCache.cacheQuery_of_ne _ _ hyx, QueryCache.cacheQuery_of_ne _ _ hyx, h y hy]
      simp only [overlay_cacheQuery_of_not P hx] at key
      exact key
    · simp only [expectedValue_pure]
      exact ih u c c' h

end Steps

/-- From caches that agree outside `P`, the lazy oracle and the table that extends its cache
give the same expectation. -/
theorem agree (f : α → ℝ≥0∞) (oa : OracleComp (World D R) α) : Agree P f oa := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro c c' _
    simp only [simulateQ_pure, StateT.run_pure, expectedValue_pure]
    rw [average_const]
  | query_bind t oa ih =>
    intro c c' h
    simp only [simulateQ_run_query_bind]
    rcases t with n | x
    · exact step_sample P f n (fun u => oa u) (fun u => ih u) c c' h
    · exact step_hash P f x (fun u => oa u) (fun u => ih u) c c' h

/-- **Sampling part of the random oracle in advance.** From the empty cache, the lazy oracle and
the oracle whose answers on `P` are a uniform table give the same expectation. -/
theorem expectedValue_run_eq_average_eager (f : α → ℝ≥0∞) (oa : OracleComp (World D R) α) :
    expectedValue ((simulateQ (impl D R) oa).run ∅) (fun z => f z.1) =
      average fun g : {x // P x} → R =>
        expectedValue ((simulateQ (eagerImpl P g) oa).run ∅) (fun z => f z.1) := by
  have h := agree P f oa ∅ ∅ fun _ _ => rfl
  have hov : ∀ g : {x // P x} → R, overlay P (∅ : Cache D R) g = g := fun g => rfl
  simpa only [hov] using h

end leanXMSS.MultiUser.Eager

end
