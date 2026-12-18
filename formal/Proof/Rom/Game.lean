module

public import Proof.Scheme.Game
public import Proof.Scheme.Basic
public import VCVio.OracleComp.QueryTracking.WriterCost

set_option linter.constructorNameAsVariable false

/-!
# leanXMSS security statement, and its game with one random oracle

Strong unforgeability under chosen-message attacks (SUF-CMA) in the classical random-oracle model,
for the hash-query scheme (`Proof/Generic/WithHash.lean`) over the whole tree (`fullTree`, the pruning
`b = 32`): Keccak-256 and SHAKE256 two independent random oracles (`Transfer.romExperiment`). The adversary picks each request's leaf index and may not
reuse one: the scheme is stateful.

The model has one random oracle with long answers. Keccak-256 of `x` is the low 256 bits of its
answer at `0 :: x`, SHAKE256 of `y` its answer at `1 :: y` (`tagImpl`); the two games have one
distribution (`forgeAdvantage_eq_tagged`), the inputs of the two tags being apart.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Generic

open leanXMSS.HashSig

@[expose] public section

/-- The whole tree, `2^32` leaves: the pruning of the one-key proof of `Proof/Rom` and
`Proof/SeedGame` (`Spec.pruning (Fin.last 32)`). -/
@[reducible] def fullTree : Pruning := ⟨logLifetime, le_rfl⟩

attribute [local instance] fullTree

/-- Over the whole tree no leaf is a surrogate. -/
theorem fullTree_not_surrogate_zero (j : ℕ) : ¬(keptHeight = 0 ∧ j = 1) :=
  fun h ↦ absurd h.1 (by decide)

/-- Over the whole tree no node below the root is a surrogate: the root's level has one node. -/
theorem fullTree_not_surrogate_succ {level j : ℕ} (hj : j < 2 ^ (32 - (level + 1))) :
    ¬(keptHeight ≤ level + 1 ∧ j = 1) := by
  rintro ⟨h, rfl⟩
  have h32 : (keptHeight : ℕ) = 32 := rfl
  rw [show 32 - (level + 1) = 0 by omega] at hj
  omega

/-- Over the whole tree the signer refuses no leaf index. -/
theorem fullTree_not_pruned (index : LeafIndex) : ¬(2 ^ keptHeight ≤ index.val) :=
  Nat.not_le.mpr index.isLt

namespace Security

/-- A probabilistic adaptive adversary with private randomness and access to the two hashes and
signing. -/
structure Adversary where
  main : PublicKey → OracleComp (OracleWorld + SigningOracleSpec) Forgery

/-- The probability of a successful forgery, Keccak-256 and SHAKE256 two random oracles. -/
noncomputable def forgeAdvantage (adversary : Adversary) : ℝ≥0∞ :=
  Pr{let r ← (Transfer.romExperiment xofPrefix RandomPermutationModel.schemeWithHash
    adversary.main)}[r.1 = true]

/-- The adversary's own hash calls, of either hash: at most `q` on every path. The signing oracle's
calls, key generation's and the final verification's are not the adversary's. -/
def AdversaryHashQueryBound (adversary : Adversary) (q : Nat) : Prop :=
  ∀ pk, IsQueryBoundP (adversary.main pk) (fun input => input matches .inl (.inr _)) q

end Security

end

end leanXMSS.Generic

namespace leanXMSS.Security.Bridge

@[expose] public section

attribute [local instance] leanXMSS.Generic.fullTree

/-! ## Two hashes in one oracle -/

theorem hashOutputBits_xof : hashOutputBits = 8 * leanXMSS.HashSig.xofBytes := by
  unfold hashOutputBits leanXMSS.HashSig.xofBytes
  rfl

theorem keccakBits_le : 256 ≤ hashOutputBits := by
  unfold hashOutputBits
  decide

/-- The tag of SHAKE256's inputs in the one oracle. -/
def xofTag : HashInput := [1]

/-- Keccak-256's answer: the low 256 bits of the oracle's. -/
def keccakAnswer (output : HashOutput) : leanXMSS.HashSig.HashOutput :=
  output.extractLsb' 0 256

/-- SHAKE256's answer: all of the oracle's. -/
def xofAnswer (output : HashOutput) : leanXMSS.HashSig.XofOutput :=
  output.cast hashOutputBits_xof

theorem xofAnswer_bijective : Function.Bijective xofAnswer :=
  ⟨fun a b h => by simpa [xofAnswer] using congrArg (BitVec.cast hashOutputBits_xof.symm) h,
    fun y => ⟨y.cast hashOutputBits_xof.symm, by simp [xofAnswer]⟩⟩

/-- A bit vector as its bits above `k` and its low `k` bits. -/
def lowSplit (n k : Nat) (hk : k ≤ n) : BitVec n ≃ BitVec (n - k) × BitVec k where
  toFun w := (w.extractLsb' k (n - k), w.extractLsb' 0 k)
  invFun p := (p.1 ++ p.2).cast (by omega)
  left_inv w := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h : i < k
    · simp [h]
    · have : i - k < n - k := by omega
      simp [h, this, show k + (i - k) = i by omega]
  right_inv p := by
    obtain ⟨a, b⟩ := p
    refine Prod.ext (BitVec.eq_of_getLsbD_eq fun i hi => ?_) (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
    · simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
      simp [hi, show ¬k + i < k by omega]
    · simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
      simp [hi]

/-- The low bits of a uniform bit vector are uniform. -/
theorem evalDist_lowBits (n k : Nat) (hk : k ≤ n) :
    ((fun w : BitVec n => w.extractLsb' 0 k) <$> ($ᵗ BitVec n)) =ᵈ ($ᵗ BitVec k) := by
  have h := SampleableType.map_uniformSample_evalDistEq_of_bijective (α := BitVec n)
    (lowSplit n k hk).bijective
  calc ((fun w : BitVec n => w.extractLsb' 0 k) <$> ($ᵗ BitVec n))
      = Prod.snd <$> ((lowSplit n k hk) <$> ($ᵗ BitVec n)) := by
        simp only [Functor.map_map]
        rfl
    _ =ᵈ Prod.snd <$> ($ᵗ (BitVec (n - k) × BitVec k)) := h.map Prod.snd
    _ =ᵈ ($ᵗ BitVec k) := by
        rw [SampleableType.uniformSample_prod_eq_bind]
        simp only [map_bind, map_pure, bind_pure]
        exact OracleComp.EvalDistEq.bind_const ($ᵗ BitVec (n - k)) ($ᵗ BitVec k)

theorem evalDist_keccakAnswer :
    (keccakAnswer <$> ($ᵗ HashOutput)) =ᵈ ($ᵗ leanXMSS.HashSig.HashOutput) :=
  evalDist_lowBits hashOutputBits 256 keccakBits_le

theorem evalDist_xofAnswer :
    (xofAnswer <$> ($ᵗ HashOutput)) =ᵈ ($ᵗ leanXMSS.HashSig.XofOutput) :=
  SampleableType.map_uniformSample_evalDistEq_of_bijective xofAnswer_bijective

/-- The statement's oracles in the model's: Keccak-256 at `0 :: x`, SHAKE256 at `1 :: y`. -/
noncomputable def tagImpl : QueryImpl leanXMSS.Generic.OracleWorld (OracleComp OracleWorld)
  | .inl n => liftM (OracleWorld.query (.inl n))
  | .inr (.inl x) => keccakAnswer <$> liftM (OracleWorld.query (.inr (keccakTag ++ x)))
  | .inr (.inr y) => xofAnswer <$> liftM (OracleWorld.query (.inr (xofTag ++ y)))

/-- The scheme's hash calls in the model's oracle: SHAKE256 read as the call reads it. -/
noncomputable def tagHash : QueryImpl leanXMSS.Generic.SchemeHashSpec (OracleComp HashSpec)
  | .inl x => keccakAnswer <$> Concrete.oracleHash (keccakTag ++ x)
  | .inr (y, read) => (fun output => leanXMSS.HashSig.xofPrefix read (xofAnswer output)) <$>
      Concrete.oracleHash (xofTag ++ y)

/-- The statement's game, in the model's oracle. -/
noncomputable def taggedGame (adversary : leanXMSS.Generic.Security.Adversary) :
    OracleComp OracleWorld Bool :=
  simulateQ tagImpl (Transfer.romGame leanXMSS.HashSig.xofPrefix
    leanXMSS.Generic.RandomPermutationModel.schemeWithHash adversary.main)

/-! ## The one oracle is the two -/

/-- The two oracles' cache that the one oracle's stands for. -/
def twoCache (c : QueryCache HashSpec) :
    QueryCache (Transfer.RoSpec leanXMSS.HashSig.HashOutput leanXMSS.HashSig.XofOutput) :=
  QueryCache.ofFn fun t =>
    match t with
    | .inl x => keccakAnswer <$> c (keccakTag ++ x)
    | .inr y => xofAnswer <$> c (xofTag ++ y)

theorem keccak_ne_xof (x y : HashInput) : keccakTag ++ x ≠ xofTag ++ y := by
  simp [keccakTag, xofTag]

theorem twoCache_keccak (c : QueryCache HashSpec) (x : HashInput) (w : HashOutput) :
    twoCache (c.cacheQuery (keccakTag ++ x) w) = (twoCache c).cacheQuery (.inl x) (keccakAnswer w) := by
  refine QueryCache.ext fun t => ?_
  rcases t with x' | y
  · by_cases h : x' = x
    · subst h
      simp [twoCache]
    · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using h)]
      simp [twoCache, QueryCache.cacheQuery_of_ne _ _ (show keccakTag ++ x' ≠ keccakTag ++ x by
        simpa [keccakTag] using h)]
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
    simp [twoCache, QueryCache.cacheQuery_of_ne _ _ (keccak_ne_xof x y).symm]

theorem twoCache_xof (c : QueryCache HashSpec) (y : HashInput) (w : HashOutput) :
    twoCache (c.cacheQuery (xofTag ++ y) w) = (twoCache c).cacheQuery (.inr y) (xofAnswer w) := by
  refine QueryCache.ext fun t => ?_
  rcases t with x | y'
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
    simp [twoCache, QueryCache.cacheQuery_of_ne _ _ (keccak_ne_xof x y)]
  · by_cases h : y' = y
    · subst h
      simp [twoCache]
    · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using h)]
      simp [twoCache, QueryCache.cacheQuery_of_ne _ _ (show xofTag ++ y' ≠ xofTag ++ y by
        simpa [xofTag] using h)]

theorem twoCache_empty : twoCache ∅ = ∅ := by
  refine QueryCache.ext fun t => ?_
  rcases t with x | y <;> rfl

open Transfer in
/-- One step of the one oracle, its cache projected, is a step of the two. -/
theorem tagStep (t : leanXMSS.Generic.OracleWorld.Domain) (c : QueryCache HashSpec) :
    Prod.map id twoCache <$> ((romImpl ∘ₛ tagImpl) t).run c =ᵈ
      (((RoSpec leanXMSS.HashSig.HashOutput leanXMSS.HashSig.XofOutput).romImpl) t).run
        (twoCache c) := by
  rw [QueryImpl.apply_compose]
  change Prod.map id twoCache <$> ((simulateQ HashSpec.romImpl (tagImpl t)).run c) =ᵈ _
  rcases t with n | x | y
  · simp only [tagImpl, simulateQ_spec_query]
    rw [roSim.run_apply_inl, roSim.run_apply_inl, Functor.map_map]
    exact EvalDistEq.rfl
  · simp only [tagImpl, simulateQ_map, simulateQ_spec_query, StateT.run_map]
    erw [Transfer.romImpl_inr_run, Transfer.romImpl_inr_run]
    rcases hc : c (keccakTag ++ x) with _ | w
    · have h2 : twoCache c (.inl x) = none := by simp [twoCache, hc]
      rw [roStep_of_none hc, roStep_of_none h2]
      simp only [map_bind, map_pure, Prod.map_apply, id_eq, twoCache_keccak]
      rw [← bind_map_left (f := keccakAnswer)
        (g := fun a => (pure (a, (twoCache c).cacheQuery (.inl x) a) : ProbComp _))]
      exact EvalDistEq.bind_left evalDist_keccakAnswer _
    · have h2 : twoCache c (.inl x) = some (keccakAnswer w) := by simp [twoCache, hc]
      rw [roStep_of_some hc, roStep_of_some h2]
      simp only [map_pure, Prod.map_apply, id_eq]
      exact EvalDistEq.rfl
  · simp only [tagImpl, simulateQ_map, simulateQ_spec_query, StateT.run_map]
    erw [Transfer.romImpl_inr_run, Transfer.romImpl_inr_run]
    rcases hc : c (xofTag ++ y) with _ | w
    · have h2 : twoCache c (.inr y) = none := by simp [twoCache, hc]
      rw [roStep_of_none hc, roStep_of_none h2]
      simp only [map_bind, map_pure, Prod.map_apply, id_eq, twoCache_xof]
      rw [← bind_map_left (f := xofAnswer)
        (g := fun a => (pure (a, (twoCache c).cacheQuery (.inr y) a) : ProbComp _))]
      exact EvalDistEq.bind_left evalDist_xofAnswer _
    · have h2 : twoCache c (.inr y) = some (xofAnswer w) := by simp [twoCache, hc]
      rw [roStep_of_some hc, roStep_of_some h2]
      simp only [map_pure, Prod.map_apply, id_eq]
      exact EvalDistEq.rfl

theorem fst_run'_withAddCost {ι σ α : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (cost : spec.Domain → ℕ) (oa : OracleComp spec α)
    (s : σ) :
    Prod.fst <$> (simulateQ (impl.withAddCost cost) oa).run.run' s = (simulateQ impl oa).run' s := by
  rw [← QueryImpl.fst_map_run_simulateQ_withAddCost impl cost oa]
  simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- **The statement's two oracles are the model's one**: the forgery probability is the tagged
game's in the model's random oracle. -/
theorem forgeAdvantage_eq_tagged (adversary : leanXMSS.Generic.Security.Adversary) :
    leanXMSS.Generic.Security.forgeAdvantage adversary =
      Pr{let x ← (simulateQ romImpl (taggedGame adversary)).run' ∅}[x = true] := by
  unfold leanXMSS.Generic.Security.forgeAdvantage Transfer.romExperiment taggedGame
  set G := Transfer.romGame leanXMSS.HashSig.xofPrefix
    leanXMSS.Generic.RandomPermutationModel.schemeWithHash adversary.main
  refine (prEvent_map _ Prod.fst (· = true)).symm.trans ?_
  have h1 : (Prod.fst <$> (simulateQ (Transfer.countedImpl leanXMSS.HashSig.HashOutput
      leanXMSS.HashSig.XofOutput) G).run.run' ∅) =
      (simulateQ (Transfer.RoSpec leanXMSS.HashSig.HashOutput
        leanXMSS.HashSig.XofOutput).romImpl G).run' ∅ :=
    fst_run'_withAddCost _ _ G ∅
  erw [h1]
  have h2 := Transfer.run'_simulateQ_evalDistEq_of_inv (romImpl ∘ₛ tagImpl)
    (Transfer.RoSpec leanXMSS.HashSig.HashOutput leanXMSS.HashSig.XofOutput).romImpl
    (fun _ => True) twoCache (fun _ _ _ _ _ => trivial) (fun t s _ => tagStep t s) G ∅ trivial
  rw [twoCache_empty, QueryImpl.simulateQ_compose] at h2
  exact (h2.prEvent_eq _).symm

end

end leanXMSS.Security.Bridge
