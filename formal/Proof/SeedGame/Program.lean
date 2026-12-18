module

public import Proof.SeedGame.Basic

set_option linter.constructorNameAsVariable false

section

@[expose] public section

/-!
# The programmed derivation cache

Answering every derivation of a seed up front is one uniform draw of a derivation table, recorded in
`progCache`: the keys' answer, which gives `P` and `SK.prf`, the chain starts of every one-time key
and the randomizer base of every request. The cache holds only inputs naming `S` or `SK.prf`, and
no tweakable input.
-/

open OracleComp OracleSpec

attribute [local instance] leanXMSS.Generic.fullTree

namespace leanXMSS.Security.Bridge

open Seeded DeterministicSigning

/-! ## Reading the keys and the chain starts -/

set_option exponentiation.threshold 20000 in
theorem xofPrefix_chains (x : leanXMSS.HashSig.XofOutput) :
    leanXMSS.HashSig.xofPrefix .chains x = x :=
  BitVec.eq_of_toNat_eq (by rw [leanXMSS.Generic.xofPrefix_toNat]; exact Nat.mod_eq_of_lt (x.isLt))

theorem secretOf_chains (w : HashOutput) (i : Nat) :
    leanXMSS.HashSig.secretOf i (leanXMSS.HashSig.xofPrefix .chains (xofAnswer w)) =
      w.extractLsb' (160 * i) 160 := by
  rw [xofPrefix_chains]
  apply BitVec.eq_of_toNat_eq
  simp [leanXMSS.HashSig.secretOf, xofAnswer, BitVec.extractLsb'_toNat, leanXMSS.HashSig.digestBits]

theorem keyParameter_keys (w : HashOutput) :
    leanXMSS.Generic.keyParameter (leanXMSS.HashSig.xofPrefix .keys (xofAnswer w)) = truncateHash w := by
  apply BitVec.eq_of_toNat_eq
  show ((leanXMSS.HashSig.xofPrefix .keys (xofAnswer w)).extractLsb' 0 160).toNat =
    (w.extractLsb' 0 160).toNat
  simp only [BitVec.extractLsb'_toNat,
    leanXMSS.Generic.xofPrefix_toNat, xofAnswer, BitVec.toNat_cast, Nat.shiftRight_zero]
  rw [show 8 * leanXMSS.HashSig.XofRead.keys.bytes = 160 + 256 from rfl, pow_add,
    Nat.mod_mul_right_mod]

theorem keyPrf_keys (w : HashOutput) :
    leanXMSS.Generic.keyPrf (leanXMSS.HashSig.xofPrefix .keys (xofAnswer w)) = w.extractLsb' 160 256 := by
  apply BitVec.eq_of_toNat_eq
  simp only [leanXMSS.Generic.keyPrf, BitVec.extractLsb'_toNat,
    leanXMSS.Generic.xofPrefix_toNat, xofAnswer, BitVec.toNat_cast, Nat.shiftRight_eq_div_pow]
  rw [show 8 * leanXMSS.HashSig.XofRead.keys.bytes = leanXMSS.HashSig.digestBits + 256 from rfl, pow_add,
    Nat.mod_mul_right_div_self, Nat.mod_mod]
  rfl

noncomputable opaque otsSampleable : SampleableType (LeafIndex → HashOutput) :=
  SampleableType.ofFintype (LeafIndex → HashOutput)

noncomputable def sampleOts : ProbComp (LeafIndex → HashOutput) :=
  @uniformSample _ otsSampleable

/-- `P`, the first 20 bytes of a keys' answer. -/
def keysParameter (param : HashOutput) : PublicParameter := truncateHash param

/-- `SK.prf`, its next 32 bytes. -/
def keysPrf (param : HashOutput) : PrfKey := param.extractLsb' 160 256

/-- The parameter a derivation table fixes. -/
def Derivations.parameter (d : Derivations) : PublicParameter := keysParameter d.param

/-- The randomizer's secret a derivation table fixes. -/
def Derivations.prf (d : Derivations) : PrfKey := keysPrf d.param

def keysCache (seed : MasterSeed) (param : HashOutput) : QueryCache HashSpec :=
  (∅ : QueryCache HashSpec).cacheQuery (keysInput seed) param

noncomputable def otsCache (seed : MasterSeed) (d : Derivations) : QueryCache HashSpec :=
  cacheTable (keysCache seed d.param) (otsInput d.parameter seed) d.ots

/-- Every derivation of `seed`, answered by `d`. -/
noncomputable def progCache (seed : MasterSeed) (d : Derivations) : QueryCache HashSpec :=
  cacheTable (otsCache seed d) (rndInput d.parameter d.prf) d.rnd

/-! ## Entries -/

theorem keysCache_of_ne {seed : MasterSeed} {param : HashOutput} {x : HashInput}
    (hx : x ≠ keysInput seed) : keysCache seed param x = none := by
  rw [keysCache, QueryCache.cacheQuery_of_ne _ _ hx]
  rfl

theorem otsCache_of_not {seed : MasterSeed} {d : Derivations} {x : HashInput}
    (hp : x ≠ keysInput seed) (hb : ∀ key, x ≠ otsInput d.parameter seed key) :
    otsCache seed d x = none := by
  rw [otsCache, cacheTable_apply_of_not_mem _ _ _ _ hb, keysCache_of_ne hp]

theorem progCache_of_not {seed : MasterSeed} {d : Derivations} {x : HashInput}
    (hp : x ≠ keysInput seed) (hb : ∀ key, x ≠ otsInput d.parameter seed key)
    (hr : ∀ request, x ≠ rndInput d.parameter d.prf request) : progCache seed d x = none := by
  rw [progCache, cacheTable_apply_of_not_mem _ _ _ _ hr, otsCache_of_not hp hb]

theorem progCache_keys (seed : MasterSeed) (d : Derivations) :
    progCache seed d (keysInput seed) = some d.param := by
  rw [progCache, cacheTable_apply_of_not_mem _ _ _ _ fun request h =>
      rnd_ne_keys d.parameter d.prf seed request h.symm,
    otsCache, cacheTable_apply_of_not_mem _ _ _ _ fun key h =>
      otsInput_ne_keys d.parameter seed seed key h.symm,
    keysCache, QueryCache.cacheQuery_self]

theorem progCache_ots (seed : MasterSeed) (d : Derivations) (key : LeafIndex) :
    progCache seed d (otsInput d.parameter seed key) = some (d.ots key) := by
  rw [progCache, cacheTable_apply_of_not_mem _ _ _ _ fun request h =>
      rnd_ne_ots d.parameter d.parameter d.prf seed request key h.symm,
    otsCache, cacheTable_apply _ _ (otsInput_injective _ _)]

theorem progCache_rnd (seed : MasterSeed) (d : Derivations) (request : SignRequest) :
    progCache seed d (rndInput d.parameter d.prf request) = some (d.rnd request) := by
  rw [progCache, cacheTable_apply _ _ (rndInput_injective _ _)]

theorem progCache_tweakable {seed : MasterSeed} {d : Derivations} {x : HashInput}
    (hx : Tweakable x) : progCache seed d x = none :=
  progCache_of_not (fun h => keysInput_not_tweakable seed (h ▸ hx))
    (fun key h => otsInput_not_tweakable _ seed key (h ▸ hx))
    (fun request h => rndInput_not_tweakable _ _ request (h ▸ hx))

/-- Every programmed entry names the seed or the randomizer's secret. -/
theorem hit_of_progCache {seed : MasterSeed} {d : Derivations} {x : HashInput}
    (hx : progCache seed d x ≠ none) : SeedHit x seed ∨ PrfHit x d.prf := by
  by_contra hhit
  apply hx
  exact progCache_of_not (fun h => hhit (.inl (h ▸ keysInput_seedHit seed)))
    (fun key h => hhit (.inl (h ▸ otsInput_seedHit _ seed key)))
    (fun request h => hhit (.inr (h ▸ rndInput_prfHit _ _ request)))

theorem agreeOutside_overlay_progCache (seed : MasterSeed) (d : Derivations)
    (cache : QueryCache HashSpec) :
    AgreeOutside (fun input => SeedHit input seed ∨ PrfHit input d.prf)
      (overlay (progCache seed d) cache) cache := by
  intro x hx
  by_cases h : progCache seed d x = none
  · exact overlay_of_none h
  · exact absurd (hit_of_progCache h) hx

/-! ## Presampling -/

/-- Query every derivation of `seed`. -/
noncomputable def programDerivations (seed : MasterSeed) : OracleComp HashSpec Derivations := do
  let param ← Concrete.oracleHash (keysInput seed)
  let ots ← queryTable (otsInput (keysParameter param) seed)
  let rnd ← queryTable (rndInput (keysParameter param) (keysPrf param))
  return ⟨param, ots, rnd⟩

/-- A uniform derivation table. -/
noncomputable def drawDerivations : ProbComp Derivations := do
  let param ← $ᵗ HashOutput
  let ots ← sampleOts
  let rnd ← sampleRandomizerOutputs
  pure ⟨param, ots, rnd⟩

theorem evalDist_run_bind_of {α β σ : Type} {c : OracleComp HashSpec α}
    {cache : QueryCache HashSpec} {sampler : ProbComp σ} {g : σ → α × QueryCache HashSpec}
    (h : ((simulateQ randomOracle c).run cache) =ᵈ (g <$> sampler))
    (k : α → OracleComp HashSpec β) :
    ((simulateQ randomOracle (c >>= k)).run cache) =ᵈ
      (sampler >>= fun s => (simulateQ randomOracle (k (g s).1)).run (g s).2) := by
  rw [simulateQ_bind, StateT.run_bind]
  exact (h.bind_left _).trans (.of_eq (bind_map_left _ _ _))

/-- Answering the derivations one by one is drawing the table at once. -/
theorem evalDist_programDerivations (seed : MasterSeed) :
    ((simulateQ randomOracle (programDerivations seed)).run ∅) =ᵈ
      (do
        let param ← $ᵗ HashOutput
        let ots ← sampleOts
        let rnd ← sampleRandomizerOutputs
        pure ((⟨param, ots, rnd⟩ : Derivations), progCache seed ⟨param, ots, rnd⟩)) := by
  unfold programDerivations
  have hparam : ((simulateQ randomOracle (Concrete.oracleHash (keysInput seed) :
      OracleComp HashSpec HashOutput)).run ∅) =ᵈ
        ((fun param => (param, keysCache seed param)) <$> ($ᵗ HashOutput)) := by
    unfold Concrete.oracleHash
    rw [HasQuery.instOfMonadLift_query, simulateQ_spec_query,
      QueryImpl.withCaching_run_none _ (QueryCache.empty_apply _)]
    rfl
  refine (evalDist_run_bind_of hparam _).trans ?_
  apply EvalDistEq.bind_right
  intro param
  dsimp only
  refine (evalDist_run_bind_of (evalQ_fresh_ots seed param) _).trans ?_
  apply EvalDistEq.bind_right
  intro ots
  dsimp only
  refine (evalDist_run_bind_of (evalQ_fresh_rnd seed param ots) _).trans ?_
  apply EvalDistEq.bind_right
  intro rnd
  rw [simulateQ_pure, StateT.run_pure]
  unfold progCache otsCache Derivations.parameter Derivations.prf
  dsimp only
  exact EvalDistEq.rfl
where
  evalQ_fresh_ots (seed : MasterSeed) (param : HashOutput) :
      ((simulateQ randomOracle (queryTable (otsInput (keysParameter param) seed))).run
        (keysCache seed param)) =ᵈ
      ((fun ots => (ots, cacheTable (keysCache seed param)
        (otsInput (keysParameter param) seed) ots)) <$> sampleOts) :=
    letI := otsSampleable
    evalDist_queryTable_fresh _ (otsInput_injective _ _) _
      fun key => keysCache_of_ne (otsInput_ne_keys (keysParameter param) seed seed key)
  evalQ_fresh_rnd (seed : MasterSeed) (param : HashOutput) (ots : LeafIndex → HashOutput) :
      ((simulateQ randomOracle (queryTable (rndInput (keysParameter param) (keysPrf param)))).run
        (cacheTable (keysCache seed param) (otsInput (keysParameter param) seed) ots)) =ᵈ
      ((fun rnd => (rnd, cacheTable (cacheTable (keysCache seed param)
        (otsInput (keysParameter param) seed) ots) (rndInput (keysParameter param) (keysPrf param))
          rnd)) <$> sampleRandomizerOutputs) :=
    letI := randomizerOutputsSampleableType
    evalDist_queryTable_fresh _ (rndInput_injective _ _) _ fun request => by
      rw [cacheTable_apply_of_not_mem _ _ _ _ fun key =>
          rnd_ne_ots (keysParameter param) (keysParameter param) (keysPrf param) seed request key,
        keysCache_of_ne (rnd_ne_keys (keysParameter param) (keysPrf param) seed request)]

theorem evalDist_programDerivations_draw (seed : MasterSeed) {α : Type}
    (k : Derivations × QueryCache HashSpec → ProbComp α) :
    ((simulateQ randomOracle (programDerivations seed)).run ∅ >>= k) =ᵈ
      (drawDerivations >>= fun d => k (d, progCache seed d)) := by
  refine ((evalDist_programDerivations seed).bind_left k).trans (.of_eq ?_)
  unfold drawDerivations
  simp only [bind_assoc, pure_bind]

end leanXMSS.Security.Bridge
end

end
