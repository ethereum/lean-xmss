module

public import Proof.MultiUser.Unified.Replay
public import Proof.MultiUser.Infrastructure.Program
public import Proof.MultiUser.Product
public import Proof.Generic.OverPermutation
public import Proof.Transfer.Signature

@[expose] public section

/-!
# The two lazy random oracles of the experiment are the unified oracle

`romExperiment` answers Keccak-256 and SHAKE256 with two independent lazy random oracles
(`Transfer.RoSpec`). `splitImpl` answers their queries with the unified oracle: a Keccak-256 query
on `x` reads the first component of the answer to `.inl x`, a SHAKE256 query on `x` the second
component of the answer to `.inr x`.
-/

open OracleComp OracleSpec

namespace leanXMSS.MultiUser

open RandomOracleModel Transfer leanXMSS.HashSig leanXMSS.Generic
  leanXMSS.Generic.RandomPermutationModel

variable {α : Type}

/-- The world of the random-oracle experiment: private uniform sampling, Keccak-256 and SHAKE256 as
two random oracles. -/
abbrev SWorld := Transfer.World HashOutput XofOutput

/-- The queries of the two-oracle world answered with the unified oracle: samples as they are, a
Keccak-256 query by the first component of the answer at `.inl x`, a SHAKE256 query by the second
component of the answer at `.inr x`. -/
def splitImpl : QueryImpl SWorld (OracleComp UWorld)
  | .inl n => liftM (UWorld.query (.inl n))
  | .inr (.inl x) => Prod.fst <$> (liftM (UWorld.query (.inr (.inl x))) : OracleComp UWorld Rng)
  | .inr (.inr x) => Prod.snd <$> (liftM (UWorld.query (.inr (.inr x))) : OracleComp UWorld Rng)

/-- The cache of the two oracles is the projection of the cache of the unified oracle. -/
def CacheRel (c₁ : (RoSpec HashOutput XofOutput).QueryCache) (c : Eager.Cache D Rng) : Prop :=
  (∀ x, c₁ (.inl x) = (c (.inl x)).map Prod.fst) ∧ ∀ x, c₁ (.inr x) = (c (.inr x)).map Prod.snd

theorem cacheRel_empty : CacheRel ∅ ∅ :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem CacheRel.cacheQuery_inl {c₁ : (RoSpec HashOutput XofOutput).QueryCache}
    {c : Eager.Cache D Rng} (h : CacheRel c₁ c) (x : HashSig.HashInput) (y : Rng) :
    CacheRel (c₁.cacheQuery (.inl x) y.1) (c.cacheQuery (.inl x) y) := by
  constructor
  · intro x'
    by_cases hx : x' = x
    · subst hx
      rw [QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
      rfl
    · have hne : (Sum.inl x' : HashSig.HashInput ⊕ HashSig.HashInput) ≠ .inl x :=
        fun h => hx (Sum.inl_injective h)
      rw [QueryCache.cacheQuery_of_ne _ _ hne, QueryCache.cacheQuery_of_ne _ _ hne]
      exact h.1 x'
  · intro x'
    have hne : (Sum.inr x' : HashSig.HashInput ⊕ HashSig.HashInput) ≠ .inl x := Sum.inr_ne_inl
    rw [QueryCache.cacheQuery_of_ne _ _ hne, QueryCache.cacheQuery_of_ne _ _ hne]
    exact h.2 x'

theorem CacheRel.cacheQuery_inr {c₁ : (RoSpec HashOutput XofOutput).QueryCache}
    {c : Eager.Cache D Rng} (h : CacheRel c₁ c) (x : HashSig.HashInput) (y : Rng) :
    CacheRel (c₁.cacheQuery (.inr x) y.2) (c.cacheQuery (.inr x) y) := by
  constructor
  · intro x'
    have hne : (Sum.inl x' : HashSig.HashInput ⊕ HashSig.HashInput) ≠ .inr x := Sum.inl_ne_inr
    rw [QueryCache.cacheQuery_of_ne _ _ hne, QueryCache.cacheQuery_of_ne _ _ hne]
    exact h.1 x'
  · intro x'
    by_cases hx : x' = x
    · subst hx
      rw [QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
      rfl
    · have hne : (Sum.inr x' : HashSig.HashInput ⊕ HashSig.HashInput) ≠ .inr x :=
        fun h => hx (Sum.inr_injective h)
      rw [QueryCache.cacheQuery_of_ne _ _ hne, QueryCache.cacheQuery_of_ne _ _ hne]
      exact h.2 x'

/-- A uniform pair read in its first component is a uniform first component. -/
theorem uniform_fst_evalDistEq {γ : Type} (F : HashOutput → ProbComp γ) :
    (($ᵗ Rng) >>= fun y => F y.1) =ᵈ (($ᵗ HashOutput) >>= F) := by
  refine (uniform_pair_evalDistEq (Equiv.refl Rng) fun y => F y.1).symm.trans ?_
  exact EvalDistEq.bind_right _ fun a => EvalDistEq.bind_const ($ᵗ XofOutput) (F a)

/-- A uniform pair read in its second component is a uniform second component. -/
theorem uniform_snd_evalDistEq {γ : Type} (F : XofOutput → ProbComp γ) :
    (($ᵗ Rng) >>= fun y => F y.2) =ᵈ (($ᵗ XofOutput) >>= F) := by
  refine (uniform_pair_evalDistEq (Equiv.refl Rng) fun y => F y.2).symm.trans ?_
  exact EvalDistEq.bind_const ($ᵗ HashOutput) (($ᵗ XofOutput) >>= F)

/-- **Two lazy oracles, one lazy oracle.** From caches in `CacheRel`, a computation of the
two-oracle world has the same output distribution under the two lazy oracles and, through
`splitImpl`, under the unified lazy oracle. -/
theorem run'_romImpl_evalDistEq (oa : OracleComp SWorld α) :
    ∀ {c₁ : (RoSpec HashOutput XofOutput).QueryCache} {c : Eager.Cache D Rng}, CacheRel c₁ c →
      (simulateQ (RoSpec HashOutput XofOutput).romImpl oa).run' c₁ =ᵈ
        (simulateQ (impl D Rng) (simulateQ splitImpl oa)).run' c := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro c₁ c _; simp only [simulateQ_pure]; exact EvalDistEq.rfl
  | query_bind t k ih =>
    intro c₁ c h
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
    rcases t with n | x | x
    · rw [roSim.run_apply_inl]
      change _ =ᵈ ((Eager.sampleStep n).run c >>= _)
      rw [Eager.sampleStep_run]
      simp only [bind_map_left]
      exact EvalDistEq.bind_right _ fun u => ih u h
    · rw [romImpl_inr_run]
      change _ =ᵈ ((Prod.fst <$> (D →ₒ Rng).romImpl (.inr (.inl x))).run c >>= _)
      rw [StateT.run_map, romImpl_inr_run]
      rcases hc : c (.inl x) with _ | y
      · have hc₁ : c₁ (.inl x) = none := by rw [h.1 x, hc]; rfl
        rw [roStep_of_none hc₁, roStep_of_none hc, map_bind]
        simp only [bind_assoc, pure_bind, map_pure]
        exact (uniform_fst_evalDistEq _).symm.trans
          (EvalDistEq.bind_right _ fun y => ih y.1 (h.cacheQuery_inl x y))
      · have hc₁ : c₁ (.inl x) = some y.1 := by rw [h.1 x, hc]; rfl
        rw [roStep_of_some hc₁, roStep_of_some hc, map_pure, pure_bind, pure_bind]
        exact ih y.1 h
    · rw [romImpl_inr_run]
      change _ =ᵈ ((Prod.snd <$> (D →ₒ Rng).romImpl (.inr (.inr x))).run c >>= _)
      rw [StateT.run_map, romImpl_inr_run]
      rcases hc : c (.inr x) with _ | y
      · have hc₁ : c₁ (.inr x) = none := by rw [h.2 x, hc]; rfl
        rw [roStep_of_none hc₁, roStep_of_none hc, map_bind]
        simp only [bind_assoc, pure_bind, map_pure]
        exact (uniform_snd_evalDistEq _).symm.trans
          (EvalDistEq.bind_right _ fun y => ih y.2 (h.cacheQuery_inr x y))
      · have hc₁ : c₁ (.inr x) = some y.2 := by rw [h.2 x, hc]; rfl
        rw [roStep_of_some hc₁, roStep_of_some hc, map_pure, pure_bind, pure_bind]
        exact ih y.2 h

/-- From empty caches. -/
theorem romImpl_evalDistEq_unified (oa : OracleComp SWorld α) :
    (simulateQ (RoSpec HashOutput XofOutput).romImpl oa).run' ∅ =ᵈ
      RandomOracleModel.run (simulateQ splitImpl oa) :=
  run'_romImpl_evalDistEq oa cacheRel_empty

/-- Through `splitImpl`, the scheme's hash calls of the two-oracle world are `uHash`. -/
theorem simulateQ_splitImpl_hashW (X : OracleComp SchemeHashSpec α) :
    simulateQ splitImpl (simulateQ (hashW xofPrefix) X) = simulateQ uHash X := by
  rw [simulateQ_comp]
  refine congrArg (fun h => simulateQ h X) (funext fun t => ?_)
  rcases t with x | ⟨x, read⟩
  · exact simulateQ_spec_query _ _
  · change simulateQ splitImpl (xofPrefix read <$> liftM _) = _
    rw [simulateQ_map, simulateQ_spec_query]
    change xofPrefix read <$> (Prod.snd <$> _) = _
    rw [Functor.map_map]
    rfl

/-- Through `splitImpl`, a lifted probabilistic computation stays one. -/
theorem simulateQ_splitImpl_liftM (p : ProbComp α) :
    simulateQ splitImpl (liftM p : OracleComp SWorld α) = liftM p :=
  simulateQ_liftM_of_coins splitImpl (fun _ => rfl) p

/-- **The experiment of `N` users in the unified oracle.** The experiment of `N` users of
`schemeWithHash` is won with the probability that its game, run through `splitImpl`, is won under
the unified lazy oracle. -/
theorem prob_romExperiment_eq_unified [Pruning] {N : ℕ}
    (main : (Fin N → PublicKey) →
      OracleComp (SWorld + ((Fin N × SigningRequest) →ₒ Option Signature)) (Fin N × Forgery)) :
    Pr{let r ← romExperiment xofPrefix (schemeWithHash.users N) main}[r.1 = true] =
      Pr{let b ← RandomOracleModel.run
          (simulateQ splitImpl (romGame xofPrefix (schemeWithHash.users N) main))}[b = true] := by
  rw [prob_romExperiment]
  exact (romImpl_evalDistEq_unified _).prEvent_eq _

end leanXMSS.MultiUser

end
