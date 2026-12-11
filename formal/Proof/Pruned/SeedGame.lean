module

public import Proof.Pruned.Generic
public import Proof.SeedGame.Count

set_option linter.constructorNameAsVariable false

section

@[expose] public section

/-!
# The pruned seed-derivation game

Presampling every secret derivation of the pruned scheme for leaf range `r` — `keysInputRange r`,
every one-time key's `otsInput`, every active boundary `surrogateInput` (`ActiveSlot r`), and every
request's `rndInput` — erases the real pruned ROM game to the model's `tableScheme` game over the
active-tree cache with the programmed derivations laid on top (`evalDist_prunedRomGame`). All
programmed derivation inputs satisfy `SeedsHit` (hence `SeedShape`) and are off `Tweakable`.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Pruned

open leanXMSS.Spec (LeafRange)
open leanXMSS.Security leanXMSS.Security.Seeded leanXMSS.Security.Bridge
open DeterministicSigning

/-! ## Active surrogate slots and pruned derivation tables -/

/-- An active boundary surrogate slot for leaf range `r`. -/
abbrev ActiveSlot (r : LeafRange) := { slot : SurrogateSlot // slotActive r slot }

/-- Every secret derivation answer of the pruned scheme for range `r`. -/
structure PrunedDerivations (r : LeafRange) where
  param : HashOutput
  ots : LeafIndex → HashOutput
  surrogates : ActiveSlot r → HashOutput
  rnd : RandomizerOutputs

/-- The public parameter `P` of a pruned derivation table. -/
def PrunedDerivations.parameter {r : LeafRange} (d : PrunedDerivations r) : PublicParameter :=
  keysParameter d.param

/-- The randomizer PRF key `SK.prf` of a pruned derivation table. -/
def PrunedDerivations.prf {r : LeafRange} (d : PrunedDerivations r) : PrfKey :=
  keysPrf d.param

/-- The chain starts of a pruned derivation table. -/
def PrunedDerivations.secret {r : LeafRange} (d : PrunedDerivations r) :
    LeafIndex → ChainIndex → Digest :=
  fun index chain ↦
    leanXMSS.HashSig.secretOf chain.val (leanXMSS.HashSig.xofPrefix .chains (xofAnswer (d.ots index)))

/-- The truncated 18-byte surrogate digest of an active slot. -/
def PrunedDerivations.surrDigest {r : LeafRange} (d : PrunedDerivations r) :
    ActiveSlot r → Digest :=
  fun s ↦ truncateHash (d.surrogates s)

/-- Replace the keys' residual while keeping `P`, `ots`, `surrogates`, and `rnd` fixed. -/
def PrunedDerivations.withResidual {r : LeafRange} (d : PrunedDerivations r)
    (residual : Residual) : PrunedDerivations r :=
  { d with param := Rom.joinDigest residual d.parameter }

@[simp] theorem PrunedDerivations.withResidual_parameter {r : LeafRange} (d : PrunedDerivations r)
    (residual : Residual) : (d.withResidual residual).parameter = d.parameter :=
  congrArg Prod.snd (Rom.hashOutputEquivDigestPair.apply_symm_apply (residual, d.parameter))

@[simp] theorem PrunedDerivations.withResidual_ots {r : LeafRange} (d : PrunedDerivations r)
    (residual : Residual) : (d.withResidual residual).ots = d.ots := rfl

@[simp] theorem PrunedDerivations.withResidual_surrogates {r : LeafRange} (d : PrunedDerivations r)
    (residual : Residual) : (d.withResidual residual).surrogates = d.surrogates := rfl

@[simp] theorem PrunedDerivations.withResidual_rnd {r : LeafRange} (d : PrunedDerivations r)
    (residual : Residual) : (d.withResidual residual).rnd = d.rnd := rfl

@[simp] theorem PrunedDerivations.withResidual_secret {r : LeafRange} (d : PrunedDerivations r)
    (residual : Residual) : (d.withResidual residual).secret = d.secret := rfl

@[simp] theorem PrunedDerivations.withResidual_surrDigest {r : LeafRange} (d : PrunedDerivations r)
    (residual : Residual) : (d.withResidual residual).surrDigest = d.surrDigest := rfl

theorem PrunedDerivations.withResidual_prf {r : LeafRange} (d : PrunedDerivations r)
    (residual : Residual) : (d.withResidual residual).prf = prfOfResidual residual :=
  keysPrf_join residual d.parameter

/-! ## Tagged derivation inputs and disjointness -/

/-- Tagged keys derivation input for range `r`. -/
def keysInputR (r : LeafRange) (seed : MasterSeed) : HashInput :=
  xofTag ++ keysInputRange r seed

/-- Tagged surrogate derivation input for an active slot of range `r`. -/
def surrInput (r : LeafRange) (parameter : PublicParameter) (seed : MasterSeed)
    (s : ActiveSlot r) : HashInput :=
  xofTag ++ surrogateInput parameter s.val.1.val (slotNode r s.val) seed

theorem keysInputR_eq (r : LeafRange) (seed : MasterSeed) :
    keysInputR r seed = (xofTag ++ keysTagRange r ++
      leanXMSS.Generic.addressBytes (leanXMSS.Generic.addressFields 9 0 0 0)) ++ bytesLE 32 seed := by
  simp only [keysInputR, keysInputRange, List.append_assoc]
  rfl

theorem surrInput_eq (r : LeafRange) (parameter : PublicParameter) (seed : MasterSeed)
    (s : ActiveSlot r) :
    surrInput r parameter seed s = (xofTag ++ bytesLE 18 parameter ++
      leanXMSS.Generic.addressBytes (leanXMSS.Generic.addressFields 8 0 s.val.1.val (slotNode r s.val))) ++
        bytesLE 32 seed := by
  simp only [surrInput, surrogateInput, leanXMSS.Generic.thInput, leanXMSS.HashSig.hasherInput,
    List.append_assoc]
  rfl

theorem length_keysInputR (r : LeafRange) (seed : MasterSeed) : (keysInputR r seed).length = 73 := by
  rw [keysInputR_eq]
  simp only [List.length_append, length_addressBytes, length_keysTagRange, length_bytesLE]
  rfl

theorem length_surrInput (r : LeafRange) (parameter : PublicParameter) (seed : MasterSeed)
    (s : ActiveSlot r) : (surrInput r parameter seed s).length = 73 := by
  rw [surrInput_eq]
  simp only [List.length_append, length_addressBytes, length_bytesLE]
  rfl

theorem keysInputR_not_tweakable (r : LeafRange) (seed : MasterSeed) :
    ¬Tweakable (keysInputR r seed) :=
  not_tweakable_of_length (.inl (length_keysInputR r seed))

theorem surrInput_not_tweakable (r : LeafRange) (parameter : PublicParameter) (seed : MasterSeed)
    (s : ActiveSlot r) : ¬Tweakable (surrInput r parameter seed s) :=
  not_tweakable_of_length (.inl (length_surrInput r parameter seed s))

theorem keysInputR_seedHit (r : LeafRange) (seed : MasterSeed) :
    SeedHit (keysInputR r seed) seed := by
  refine ⟨length_keysInputR r seed, ?_⟩
  rw [keysInputR_eq, List.drop_append_of_le_length]
  · simp [xofTag, length_keysTagRange, length_addressBytes]
  · simp [xofTag, length_keysTagRange, length_addressBytes]

theorem surrInput_seedHit (r : LeafRange) (parameter : PublicParameter) (seed : MasterSeed)
    (s : ActiveSlot r) : SeedHit (surrInput r parameter seed s) seed := by
  refine ⟨length_surrInput r parameter seed s, ?_⟩
  rw [surrInput_eq, List.drop_append_of_le_length]
  · simp [xofTag, length_addressBytes]
  · simp [xofTag, length_addressBytes]

theorem otsInput_ne_keysR (r : LeafRange) (parameter : PublicParameter) (seed seed' : MasterSeed)
    (key : LeafIndex) : otsInput parameter seed key ≠ keysInputR r seed' := by
  intro h
  rw [otsInput_eq, keysInputR_eq] at h
  have h1 := (List.append_inj h (by simp [length_addressBytes, length_keysTagRange])).1
  have h2 := (List.append_inj' h1 (by simp [length_addressBytes])).2
  rw [addressBytes_eq, addressBytes_eq] at h2
  have h3 : BitVec.ofNat 8 5 = BitVec.ofNat 8 9 := congrArg TweakFields.type (fieldBytes_injective h2)
  exact absurd h3 (by decide)

theorem surrInput_ne_keysR (r : LeafRange) (parameter : PublicParameter) (seed seed' : MasterSeed)
    (s : ActiveSlot r) : surrInput r parameter seed s ≠ keysInputR r seed' := by
  intro h
  rw [surrInput_eq, keysInputR_eq] at h
  have h1 := (List.append_inj h (by simp [length_addressBytes, length_keysTagRange])).1
  have h2 := (List.append_inj' h1 (by simp [length_addressBytes])).2
  rw [addressBytes_eq, addressBytes_eq] at h2
  have h3 : BitVec.ofNat 8 8 = BitVec.ofNat 8 9 := congrArg TweakFields.type (fieldBytes_injective h2)
  exact absurd h3 (by decide)

theorem surrInput_ne_ots (r : LeafRange) (parameter parameter' : PublicParameter)
    (seed seed' : MasterSeed) (s : ActiveSlot r) (key : LeafIndex) :
    surrInput r parameter seed s ≠ otsInput parameter' seed' key := by
  intro h
  rw [surrInput_eq, otsInput_eq] at h
  have h1 := (List.append_inj h (by simp [length_addressBytes])).1
  have h2 := (List.append_inj' h1 (by simp [length_addressBytes])).2
  rw [addressBytes_eq, addressBytes_eq] at h2
  have h3 : BitVec.ofNat 8 8 = BitVec.ofNat 8 5 := congrArg TweakFields.type (fieldBytes_injective h2)
  exact absurd h3 (by decide)

theorem surrInput_injective (r : LeafRange) (parameter : PublicParameter) (seed : MasterSeed) :
    Function.Injective (surrInput r parameter seed) := by
  intro s₁ s₂ h
  rw [surrInput_eq, surrInput_eq] at h
  have h1 := (List.append_inj h (by simp [length_addressBytes])).1
  have h2 := (List.append_inj' h1 (by simp [length_addressBytes])).2
  rw [addressBytes_eq, addressBytes_eq] at h2
  have hf := fieldBytes_injective h2
  have hlvl : s₁.val.1.val = s₂.val.1.val :=
    ofNat_inj (lt_trans s₁.val.1.isLt (by decide)) (lt_trans s₂.val.1.isLt (by decide))
      (congrArg TweakFields.word2 hf)
  have hnd : slotNode r s₁.val = slotNode r s₂.val :=
    ofNat_inj (slotNode_lt_lifetime s₁.property) (slotNode_lt_lifetime s₂.property)
      (congrArg TweakFields.word3 hf)
  exact Subtype.ext (slot_inj_of_active s₁.property s₂.property (Fin.ext hlvl) hnd)

theorem rnd_ne_keysR (r : LeafRange) (parameter : PublicParameter) (prf : PrfKey) (seed : MasterSeed)
    (request : SignRequest) : rndInput parameter prf request ≠ keysInputR r seed :=
  rndInput_ne_xof parameter prf request _

theorem rnd_ne_surr (r : LeafRange) (parameter parameter' : PublicParameter) (prf : PrfKey)
    (seed : MasterSeed) (request : SignRequest) (s : ActiveSlot r) :
    rndInput parameter prf request ≠ surrInput r parameter' seed s :=
  rndInput_ne_xof parameter prf request _

/-! ## Programmed cache and presampling -/

theorem secretOf_surrogate (w : HashOutput) :
    leanXMSS.HashSig.secretOf 0 (leanXMSS.HashSig.xofPrefix .surrogate (xofAnswer w)) =
      truncateHash w := by
  apply BitVec.eq_of_toNat_eq
  show ((leanXMSS.HashSig.xofPrefix .surrogate (xofAnswer w)).extractLsb' 0 144).toNat =
    (w.extractLsb' 0 144).toNat
  simp only [BitVec.extractLsb'_toNat, leanXMSS.Generic.xofPrefix_toNat, xofAnswer,
    BitVec.toNat_cast, Nat.shiftRight_zero]
  rw [show 8 * leanXMSS.HashSig.XofRead.surrogate.bytes = 144 from rfl, Nat.mod_mod]

noncomputable opaque surrSampleable (r : LeafRange) : SampleableType (ActiveSlot r → HashOutput) :=
  SampleableType.ofFintype (ActiveSlot r → HashOutput)

noncomputable def sampleSurr (r : LeafRange) : ProbComp (ActiveSlot r → HashOutput) :=
  @uniformSample _ (surrSampleable r)

def keysCacheR (r : LeafRange) (seed : MasterSeed) (param : HashOutput) : QueryCache HashSpec :=
  (∅ : QueryCache HashSpec).cacheQuery (keysInputR r seed) param

noncomputable def otsCacheR (r : LeafRange) (seed : MasterSeed) (d : PrunedDerivations r) :
    QueryCache HashSpec :=
  cacheTable (keysCacheR r seed d.param) (otsInput d.parameter seed) d.ots

noncomputable def surrCacheR (r : LeafRange) (seed : MasterSeed) (d : PrunedDerivations r) :
    QueryCache HashSpec :=
  cacheTable (otsCacheR r seed d) (surrInput r d.parameter seed) d.surrogates

/-- Every derivation of `seed` for range `r`, answered by `d`. -/
noncomputable def progCachePruned (r : LeafRange) (seed : MasterSeed) (d : PrunedDerivations r) :
    QueryCache HashSpec :=
  cacheTable (surrCacheR r seed d) (rndInput d.parameter d.prf) d.rnd

theorem keysCacheR_of_ne {r : LeafRange} {seed : MasterSeed} {param : HashOutput} {x : HashInput}
    (hx : x ≠ keysInputR r seed) : keysCacheR r seed param x = none := by
  rw [keysCacheR, QueryCache.cacheQuery_of_ne _ _ hx]
  rfl

theorem otsCacheR_of_not {r : LeafRange} {seed : MasterSeed} {d : PrunedDerivations r}
    {x : HashInput} (hp : x ≠ keysInputR r seed) (hb : ∀ key, x ≠ otsInput d.parameter seed key) :
    otsCacheR r seed d x = none := by
  rw [otsCacheR, cacheTable_apply_of_not_mem _ _ _ _ hb, keysCacheR_of_ne hp]

theorem surrCacheR_of_not {r : LeafRange} {seed : MasterSeed} {d : PrunedDerivations r}
    {x : HashInput} (hp : x ≠ keysInputR r seed) (hb : ∀ key, x ≠ otsInput d.parameter seed key)
    (hs : ∀ s, x ≠ surrInput r d.parameter seed s) : surrCacheR r seed d x = none := by
  rw [surrCacheR, cacheTable_apply_of_not_mem _ _ _ _ hs, otsCacheR_of_not hp hb]

theorem progCachePruned_of_not {r : LeafRange} {seed : MasterSeed} {d : PrunedDerivations r}
    {x : HashInput} (hp : x ≠ keysInputR r seed) (hb : ∀ key, x ≠ otsInput d.parameter seed key)
    (hs : ∀ s, x ≠ surrInput r d.parameter seed s)
    (hr : ∀ request, x ≠ rndInput d.parameter d.prf request) :
    progCachePruned r seed d x = none := by
  rw [progCachePruned, cacheTable_apply_of_not_mem _ _ _ _ hr, surrCacheR_of_not hp hb hs]

theorem progCachePruned_keys (r : LeafRange) (seed : MasterSeed) (d : PrunedDerivations r) :
    progCachePruned r seed d (keysInputR r seed) = some d.param := by
  rw [progCachePruned, cacheTable_apply_of_not_mem _ _ _ _ fun req h ↦
      rnd_ne_keysR r d.parameter d.prf seed req h.symm,
    surrCacheR, cacheTable_apply_of_not_mem _ _ _ _ fun s h ↦
      surrInput_ne_keysR r d.parameter seed seed s h.symm,
    otsCacheR, cacheTable_apply_of_not_mem _ _ _ _ fun key h ↦
      otsInput_ne_keysR r d.parameter seed seed key h.symm,
    keysCacheR, QueryCache.cacheQuery_self]

theorem progCachePruned_ots (r : LeafRange) (seed : MasterSeed) (d : PrunedDerivations r)
    (key : LeafIndex) :
    progCachePruned r seed d (otsInput d.parameter seed key) = some (d.ots key) := by
  rw [progCachePruned, cacheTable_apply_of_not_mem _ _ _ _ fun req h ↦
      rnd_ne_ots d.parameter d.parameter d.prf seed req key h.symm,
    surrCacheR, cacheTable_apply_of_not_mem _ _ _ _ fun s h ↦
      surrInput_ne_ots r d.parameter d.parameter seed seed s key h.symm,
    otsCacheR, cacheTable_apply _ _ (otsInput_injective _ _)]

theorem progCachePruned_surr (r : LeafRange) (seed : MasterSeed) (d : PrunedDerivations r)
    (s : ActiveSlot r) :
    progCachePruned r seed d (surrInput r d.parameter seed s) = some (d.surrogates s) := by
  rw [progCachePruned, cacheTable_apply_of_not_mem _ _ _ _ fun req h ↦
      rnd_ne_surr r d.parameter d.parameter d.prf seed req s h.symm,
    surrCacheR, cacheTable_apply _ _ (surrInput_injective r _ _)]

theorem progCachePruned_rnd (r : LeafRange) (seed : MasterSeed) (d : PrunedDerivations r)
    (request : SignRequest) :
    progCachePruned r seed d (rndInput d.parameter d.prf request) = some (d.rnd request) := by
  rw [progCachePruned, cacheTable_apply _ _ (rndInput_injective _ _)]

theorem progCachePruned_tweakable {r : LeafRange} {seed : MasterSeed} {d : PrunedDerivations r}
    {x : HashInput} (hx : Tweakable x) : progCachePruned r seed d x = none :=
  progCachePruned_of_not
    (fun h ↦ keysInputR_not_tweakable r seed (h ▸ hx))
    (fun key h ↦ otsInput_not_tweakable _ seed key (h ▸ hx))
    (fun s h ↦ surrInput_not_tweakable r _ seed s (h ▸ hx))
    (fun req h ↦ rndInput_not_tweakable _ _ req (h ▸ hx))

theorem hit_of_progCachePruned {r : LeafRange} {seed : MasterSeed} {d : PrunedDerivations r}
    {x : HashInput} (hx : progCachePruned r seed d x ≠ none) :
    SeedHit x seed ∨ PrfHit x d.prf := by
  by_contra hhit
  apply hx
  exact progCachePruned_of_not
    (fun h ↦ hhit (.inl (h ▸ keysInputR_seedHit r seed)))
    (fun key h ↦ hhit (.inl (h ▸ otsInput_seedHit _ seed key)))
    (fun s h ↦ hhit (.inl (h ▸ surrInput_seedHit r _ seed s)))
    (fun req h ↦ hhit (.inr (h ▸ rndInput_prfHit _ _ req)))

theorem agreeOutside_overlay_progCachePruned (r : LeafRange) (seed : MasterSeed)
    (d : PrunedDerivations r) (cache : QueryCache HashSpec) :
    AgreeOutside (fun input ↦ SeedHit input seed ∨ PrfHit input d.prf)
      (overlay (progCachePruned r seed d) cache) cache := by
  intro x hx
  by_cases h : progCachePruned r seed d x = none
  · exact overlay_of_none h
  · exact absurd (hit_of_progCachePruned h) hx

theorem agreeOutside_pruned_seeds (r : LeafRange) (d : PrunedDerivations r)
    (cache : QueryCache HashSpec) (seeds : MasterSeed × Residual) :
    AgreeOutside (fun input ↦ SeedsHit input seeds)
      (overlay (progCachePruned r seeds.1 (d.withResidual seeds.2)) cache) cache := by
  have h := agreeOutside_overlay_progCachePruned r seeds.1 (d.withResidual seeds.2) cache
  rw [PrunedDerivations.withResidual_prf] at h
  exact h

/-- Query every secret derivation of `seed` for range `r`. -/
noncomputable def programPrunedDerivations (r : LeafRange) (seed : MasterSeed) :
    OracleComp HashSpec (PrunedDerivations r) := do
  let param ← Concrete.oracleHash (keysInputR r seed)
  let ots ← queryTable (otsInput (keysParameter param) seed)
  let surr ← queryTable (surrInput r (keysParameter param) seed)
  let rnd ← queryTable (rndInput (keysParameter param) (keysPrf param))
  return ⟨param, ots, surr, rnd⟩

/-- Draw a uniform pruned derivation table for range `r`. -/
noncomputable def drawPrunedDerivations (r : LeafRange) : ProbComp (PrunedDerivations r) := do
  let param ← $ᵗ HashOutput
  let ots ← sampleOts
  let surr ← sampleSurr r
  let rnd ← sampleRandomizerOutputs
  pure ⟨param, ots, surr, rnd⟩

set_option linter.style.haveILetI false in
private theorem evalQ_fresh_ots_pruned (r : LeafRange) (seed : MasterSeed) (param : HashOutput) :
    ((simulateQ randomOracle (queryTable (otsInput (keysParameter param) seed))).run
      (keysCacheR r seed param)) =ᵈ
    ((fun ots ↦ (ots, cacheTable (keysCacheR r seed param) (otsInput (keysParameter param) seed) ots)) <$>
      sampleOts) :=
  letI := otsSampleable
  evalDist_queryTable_fresh _ (otsInput_injective _ _) _
    (fun key ↦ keysCacheR_of_ne (otsInput_ne_keysR r _ _ _ key))

set_option linter.style.haveILetI false in
private theorem evalQ_fresh_surr_pruned (r : LeafRange) (seed : MasterSeed) (param : HashOutput)
    (ots : LeafIndex → HashOutput) :
    ((simulateQ randomOracle (queryTable (surrInput r (keysParameter param) seed))).run
      (cacheTable (keysCacheR r seed param) (otsInput (keysParameter param) seed) ots)) =ᵈ
    ((fun surr ↦ (surr, cacheTable (cacheTable (keysCacheR r seed param)
      (otsInput (keysParameter param) seed) ots) (surrInput r (keysParameter param) seed) surr)) <$>
      sampleSurr r) :=
  letI := surrSampleable r
  evalDist_queryTable_fresh _ (surrInput_injective r _ _) _ fun s ↦ by
    rw [cacheTable_apply_of_not_mem _ _ _ _ fun key ↦
        surrInput_ne_ots r (keysParameter param) (keysParameter param) seed seed s key,
      keysCacheR_of_ne (surrInput_ne_keysR r (keysParameter param) seed seed s)]

set_option linter.style.haveILetI false in
private theorem evalQ_fresh_rnd_pruned (r : LeafRange) (seed : MasterSeed) (param : HashOutput)
    (ots : LeafIndex → HashOutput) (surr : ActiveSlot r → HashOutput) :
    ((simulateQ randomOracle (queryTable (rndInput (keysParameter param) (keysPrf param)))).run
      (cacheTable (cacheTable (keysCacheR r seed param) (otsInput (keysParameter param) seed) ots)
        (surrInput r (keysParameter param) seed) surr)) =ᵈ
    ((fun rnd ↦ (rnd, cacheTable (cacheTable (cacheTable (keysCacheR r seed param)
      (otsInput (keysParameter param) seed) ots) (surrInput r (keysParameter param) seed) surr)
        (rndInput (keysParameter param) (keysPrf param)) rnd)) <$>
      sampleRandomizerOutputs) :=
  letI := randomizerOutputsSampleableType
  evalDist_queryTable_fresh _ (rndInput_injective _ _) _ fun req ↦ by
    rw [cacheTable_apply_of_not_mem _ _ _ _ fun s ↦
        rnd_ne_surr r (keysParameter param) (keysParameter param) (keysPrf param) seed req s,
      cacheTable_apply_of_not_mem _ _ _ _ fun key ↦
        rnd_ne_ots (keysParameter param) (keysParameter param) (keysPrf param) seed req key,
      keysCacheR_of_ne (rnd_ne_keysR r (keysParameter param) (keysPrf param) seed req)]

theorem evalDist_programPrunedDerivations (r : LeafRange) (seed : MasterSeed) :
    ((simulateQ randomOracle (programPrunedDerivations r seed)).run ∅) =ᵈ
      (do
        let d ← drawPrunedDerivations r
        pure (d, progCachePruned r seed d)) := by
  have hraw : ((simulateQ randomOracle (programPrunedDerivations r seed)).run ∅) =ᵈ
      (do
        let param ← $ᵗ HashOutput
        let ots ← sampleOts
        let surr ← sampleSurr r
        let rnd ← sampleRandomizerOutputs
        pure ((⟨param, ots, surr, rnd⟩ : PrunedDerivations r),
          progCachePruned r seed ⟨param, ots, surr, rnd⟩)) := by
    unfold programPrunedDerivations
    have hparam : ((simulateQ randomOracle (Concrete.oracleHash (keysInputR r seed) :
        OracleComp HashSpec HashOutput)).run ∅) =ᵈ
        ((fun param ↦ (param, keysCacheR r seed param)) <$> ($ᵗ HashOutput : ProbComp HashOutput)) := by
      unfold Concrete.oracleHash
      rw [HasQuery.instOfMonadLift_query, simulateQ_spec_query,
        QueryImpl.withCaching_run_none _ (QueryCache.empty_apply _)]
      rfl
    refine (evalDist_run_bind_of hparam _).trans ?_
    apply EvalDistEq.bind_right
    intro param
    dsimp only
    refine (evalDist_run_bind_of (evalQ_fresh_ots_pruned r seed param) _).trans ?_
    apply EvalDistEq.bind_right
    intro ots
    dsimp only
    refine (evalDist_run_bind_of (evalQ_fresh_surr_pruned r seed param ots) _).trans ?_
    apply EvalDistEq.bind_right
    intro surr
    dsimp only
    refine (evalDist_run_bind_of (evalQ_fresh_rnd_pruned r seed param ots surr) _).trans ?_
    apply EvalDistEq.bind_right
    intro rnd
    rw [simulateQ_pure, StateT.run_pure]
    unfold progCachePruned surrCacheR otsCacheR PrunedDerivations.parameter PrunedDerivations.prf
    dsimp only
    exact EvalDistEq.rfl
  refine hraw.trans (.of_eq ?_)
  unfold drawPrunedDerivations
  simp only [bind_assoc, pure_bind]

theorem evalDist_drawPrunedDerivations_residual (r : LeafRange) {α : Type}
    (k : PrunedDerivations r → ProbComp α) :
    (drawPrunedDerivations r >>= k) =ᵈ
      (drawPrunedDerivations r >>= fun d ↦ ($ᵗ Residual) >>= fun residual ↦
        k (d.withResidual residual)) := by
  unfold drawPrunedDerivations
  simp only [bind_assoc, pure_bind]
  have hswap : ∀ param : HashOutput,
      (sampleOts >>= fun ots ↦ sampleSurr r >>= fun surr ↦ sampleRandomizerOutputs >>= fun rnd ↦
        ($ᵗ Residual) >>= fun residual ↦
          k ((⟨param, ots, surr, rnd⟩ : PrunedDerivations r).withResidual residual)) =ᵈ
      (($ᵗ Residual) >>= fun residual ↦ sampleOts >>= fun ots ↦ sampleSurr r >>= fun surr ↦
        sampleRandomizerOutputs >>= fun rnd ↦
          k ⟨Rom.joinDigest residual (truncateHash param), ots, surr, rnd⟩) := by
    intro param
    refine (EvalDistEq.bind_right _ fun ots ↦
      (EvalDistEq.bind_right _ fun surr ↦ OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans
        (OracleComp.EvalDistEq.bind_bind_swap _ _ _)).trans ?_
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_right _ hswap).symm
  set K : HashOutput → ProbComp α := fun param ↦
    sampleOts >>= fun ots ↦ sampleSurr r >>= fun surr ↦ sampleRandomizerOutputs >>= fun rnd ↦
      k ⟨param, ots, surr, rnd⟩
  change (($ᵗ HashOutput) >>= K) =ᵈ
    (($ᵗ HashOutput) >>= fun param ↦ ($ᵗ Residual) >>= fun residual ↦
      K (Rom.joinDigest residual (truncateHash param)))
  have h1 := Rom.evalDist_sampledHashOutputWithDigest_bind_eq_uniform_bind (fun p ↦ K p.2)
  refine h1.symm.trans ?_
  unfold Rom.sampledHashOutputWithDigest Rom.sampleHashOutputWithDigest
  simp only [bind_assoc, pure_bind, bind_map_left]
  have h2 : (($ᵗ Digest) >>= fun low ↦ ($ᵗ Residual) >>= fun high ↦
      K (Rom.hashOutputEquivDigestPair.symm (high, low))) =ᵈ
      ((truncateHash <$> ($ᵗ HashOutput)) >>= fun low ↦ ($ᵗ Residual) >>= fun high ↦
        K (Rom.hashOutputEquivDigestPair.symm (high, low))) :=
    EvalDistEq.bind_left Rom.evalDist_truncate_uniformHashOutput.symm _
  refine h2.trans (.of_eq ?_)
  rw [bind_map_left]
  rfl

/-! ## The pruned honest tree computation -/

set_option backward.isDefEq.respectTransparency false

/-- Node `(level, node)` of the pruned model tree for range `r`, using active leaves from `secret`
and maximal pruned boundary nodes from `surrogates`. -/
def prunedTreeNode (r : LeafRange) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (surrogates : ActiveSlot r → Digest) :
    Nat → Nat → OracleComp HashSpec Digest
  | 0, node =>
      if ActiveNode r 0 node then
        Concrete.treeNode parameter secret 0 (Concrete.merkleNodeOfNat node)
      else
        match h : surrogateSlot? r 0 node with
        | some slot => pure (surrogates ⟨slot, ((surrogateSlot?_eq_some_iff r 0 node slot).1 h).1⟩)
        | none => pure 0
  | level + 1, node =>
      if ActiveNode r (level + 1) node then do
        let left ← prunedTreeNode r parameter secret surrogates level (2 * node)
        let right ← prunedTreeNode r parameter secret surrogates level (2 * node + 1)
        if h : level < treeHeight then
          Concrete.nodeHash parameter ⟨level, h⟩ (Concrete.merkleNodeOfNat node) left right
        else pure 0
      else
        match h : surrogateSlot? r (level + 1) node with
        | some slot =>
            pure (surrogates ⟨slot, ((surrogateSlot?_eq_some_iff r (level + 1) node slot).1 h).1⟩)
        | none => pure 0

/-- The pruned honest key generation over a parameter, chain starts, and boundary surrogates. -/
def prunedHonestKeygen (r : LeafRange) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (surrogates : ActiveSlot r → Digest) :
    OracleComp HashSpec Digest :=
  prunedTreeNode r parameter secret surrogates treeHeight 0

/-- The pruned honest run of a derivation table. -/
def prunedHonestRun {r : LeafRange} (d : PrunedDerivations r) : OracleComp HashSpec Digest :=
  prunedHonestKeygen r d.parameter d.secret d.surrDigest

theorem prunedTreeNode_tweakable (r : LeafRange) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (surrogates : ActiveSlot r → Digest) :
    ∀ level node, OnlyQueries Tweakable (prunedTreeNode r parameter secret surrogates level node)
  | 0, node => by
      unfold prunedTreeNode
      split_ifs
      · exact treeNode_tweakable parameter secret 0 _
      · split <;> exact .pure _
  | level + 1, node => by
      unfold prunedTreeNode
      by_cases hact : ActiveNode r (level + 1) node
      · rw [ite_eq_left hact]
        refine (prunedTreeNode_tweakable r parameter secret surrogates level (2 * node)).bind
          fun _ ↦ (prunedTreeNode_tweakable r parameter secret surrogates level (2 * node + 1)).bind
            fun _ ↦ ?_
        by_cases hlt : level < treeHeight
        · rw [dite_eq_left hlt]
          exact tweakableHash_tweakable _ _ _ (.inr (.inl (length_nodePayload _ _)))
        · rw [dite_eq_right hlt]
          exact .pure _
      · rw [ite_eq_right hact]
        split <;> exact .pure _

theorem prunedHonestRun_tweakable {r : LeafRange} (d : PrunedDerivations r) :
    OnlyQueries Tweakable (prunedHonestRun d) :=
  prunedTreeNode_tweakable r d.parameter d.secret d.surrDigest treeHeight 0

/-- The model `SecretKey` built from a pruned honest key generation cache. -/
noncomputable def prunedSecretKey (r : LeafRange) (parameter : PublicParameter) (root : Digest)
    (secret : LeafIndex → ChainIndex → Digest) (surrogates : ActiveSlot r → Digest)
    (cache : QueryCache HashSpec) : Security.SecretKey where
  parameter := parameter
  root := root
  chainStart := secret
  chainValue leafIndex chain digit :=
    evalWithAnswerFn (Concrete.replayHash cache)
      (Concrete.chainWalk parameter leafIndex chain 0 digit.val (secret leafIndex chain))
  treeValue height node :=
    evalWithAnswerFn (Concrete.replayHash cache)
      (prunedTreeNode r parameter secret surrogates height.val node.val)

def prunedModelPublicKey {r : LeafRange} (d : PrunedDerivations r)
    (result : Digest × QueryLog HashSpec) : PublicKey :=
  ⟨result.1, d.parameter⟩

noncomputable def prunedModelSecretKey (r : LeafRange) (d : PrunedDerivations r)
    (result : Digest × QueryLog HashSpec) : Security.SecretKey :=
  prunedSecretKey r d.parameter result.1 d.secret d.surrDigest (hashCacheOfLog result.2)

theorem prunedHonestRun_withResidual {r : LeafRange} (d : PrunedDerivations r)
    (residual : Residual) : prunedHonestRun (d.withResidual residual) = prunedHonestRun d := by
  simp only [prunedHonestRun, PrunedDerivations.withResidual_parameter,
    PrunedDerivations.withResidual_secret, PrunedDerivations.withResidual_surrDigest]

theorem prunedModelPublicKey_withResidual {r : LeafRange} (d : PrunedDerivations r)
    (residual : Residual) (result : Digest × QueryLog HashSpec) :
    prunedModelPublicKey (d.withResidual residual) result = prunedModelPublicKey d result := by
  simp only [prunedModelPublicKey, PrunedDerivations.withResidual_parameter]

theorem prunedModelSecretKey_withResidual (r : LeafRange) (d : PrunedDerivations r)
    (residual : Residual) (result : Digest × QueryLog HashSpec) :
    prunedModelSecretKey r (d.withResidual residual) result = prunedModelSecretKey r d result := by
  simp only [prunedModelSecretKey, PrunedDerivations.withResidual_parameter,
    PrunedDerivations.withResidual_secret, PrunedDerivations.withResidual_surrDigest]

/-! ## Erasing the pruned scheme's derivations -/

structure PrunedPrepared (r : LeafRange) (seed : MasterSeed) (d : PrunedDerivations r)
    (result : Digest × QueryLog HashSpec) (cache : QueryCache HashSpec) : Prop where
  resolves : Resolves cache (prunedHonestRun d) result.1
  prog_le : progCachePruned r seed d ≤ cache
  log_agree : ∀ x, Tweakable x → hashCacheOfLog result.2 x = cache x

theorem prunedPrepared_of_mem (r : LeafRange) (seed : MasterSeed) (d : PrunedDerivations r)
    (result : Digest × QueryLog HashSpec) (cache : QueryCache HashSpec)
    (hmem : (result, cache) ∈ support
      ((simulateQ randomOracle (prunedHonestRun d).withQueryLog).run (progCachePruned r seed d))) :
    PrunedPrepared r seed d result cache where
  resolves := by
    have h : (result.1, cache) ∈
        support ((simulateQ randomOracle (prunedHonestRun d)).run (progCachePruned r seed d)) := by
      rw [← withQueryLog_run_forget, support_map]
      exact ⟨(result, cache), hmem, rfl⟩
    exact (resolves_and_le_of_run _ _ _ h).1
  prog_le := by
    have h : (result.1, cache) ∈
        support ((simulateQ randomOracle (prunedHonestRun d)).run (progCachePruned r seed d)) := by
      rw [← withQueryLog_run_forget, support_map]
      exact ⟨(result, cache), hmem, rfl⟩
    exact (resolves_and_le_of_run _ _ _ h).2
  log_agree := by
    intro x hx
    have hfinal := withQueryLog_finalCache _ _ _ hmem
    simp only at hfinal
    rw [hfinal, hashCacheOfLog]
    exact extendHashCacheWithLog_congr _ (progCachePruned_tweakable hx).symm

theorem run_progCachePruned (r : LeafRange) (seed : MasterSeed) (d : PrunedDerivations r) :
    (simulateQ randomOracle (prunedHonestRun d).withQueryLog).run (progCachePruned r seed d) =
      (fun p ↦ (p.1, overlay (progCachePruned r seed d) p.2)) <$>
        (simulateQ randomOracle (prunedHonestRun d).withQueryLog).run ∅ := by
  conv_lhs => rw [← overlay_empty (progCachePruned r seed d)]
  exact OnlyQueries.run_overlay (prunedHonestRun_tweakable d).withQueryLog
    (E := progCachePruned r seed d) (fun _ hx ↦ progCachePruned_tweakable hx) ∅

theorem mem_support_progCachePruned {r : LeafRange} {seed : MasterSeed} {d : PrunedDerivations r}
    {p : (Digest × QueryLog HashSpec) × QueryCache HashSpec}
    (hp : p ∈ support ((simulateQ randomOracle (prunedHonestRun d).withQueryLog).run ∅)) :
    (p.1, overlay (progCachePruned r seed d) p.2) ∈
      support ((simulateQ randomOracle (prunedHonestRun d).withQueryLog).run
        (progCachePruned r seed d)) := by
  rw [run_progCachePruned, support_map]
  exact ⟨p, hp, rfl⟩

theorem otsSecrets_resolves_pruned (r : LeafRange) (seed : MasterSeed) (d : PrunedDerivations r)
    (index : LeafIndex) :
    Resolves (progCachePruned r seed d) (simulateQ tagHash
      (leanXMSS.Generic.KeyGenerationAndSigning.otsSecretsWithHash
        (m := OracleComp leanXMSS.Generic.SchemeHashSpec) d.parameter index seed))
      (d.secret index) := by
  unfold leanXMSS.Generic.KeyGenerationAndSigning.otsSecretsWithHash
  simp only [simulateQ_bind, simulateQ_pure, tag_xof, bind_map_left]
  change Resolves _ (liftM (HashSpec.query (otsInput d.parameter seed index)) >>= fun output ↦
    (pure _ : OracleComp HashSpec _)) _
  exact .query _ _ (progCachePruned_ots r seed d index) _ _ (.pure _)

theorem surrogateNode_resolves_slot (r : LeafRange) (seed : MasterSeed) (d : PrunedDerivations r)
    (s : ActiveSlot r) :
    Resolves (progCachePruned r seed d) (simulateQ tagHash
      (surrogateNodeWithHash (m := OracleComp leanXMSS.Generic.SchemeHashSpec)
        d.parameter s.val.1.val (slotNode r s.val) seed))
      (d.surrDigest s) := by
  unfold surrogateNodeWithHash
  simp only [simulateQ_bind, simulateQ_pure, tag_xof, bind_map_left]
  change Resolves _ (liftM (HashSpec.query (surrInput r d.parameter seed s)) >>=
    fun output ↦ (pure (leanXMSS.HashSig.secretOf 0
      (leanXMSS.HashSig.xofPrefix .surrogate (xofAnswer output))) : OracleComp HashSpec _)) _
  refine .query _ _ (progCachePruned_surr r seed d s) _ _ ?_
  rw [secretOf_surrogate]
  exact .pure _

theorem erases_surrogate_match (r : LeafRange) (seed : MasterSeed) (d : PrunedDerivations r)
    {level node : ℕ} (hm : MaximalPruned r level node) :
    Erases (progCachePruned r seed d)
      (simulateQ tagHash (surrogateNodeWithHash
        (m := OracleComp leanXMSS.Generic.SchemeHashSpec) d.parameter level node seed))
      (match h : surrogateSlot? r level node with
       | some slot => pure (d.surrDigest ⟨slot, ((surrogateSlot?_eq_some_iff r level node slot).1 h).1⟩)
       | none => pure 0) := by
  split
  · next slot h =>
    have ⟨hact, hl, hn⟩ := (surrogateSlot?_eq_some_iff r level node slot).1 h
    subst hl hn
    exact erases_pure_of_resolves (surrogateNode_resolves_slot r seed d ⟨slot, hact⟩)
  · next h =>
    obtain ⟨slot, hact, rfl, rfl⟩ := (maximalPruned_iff_exists_slot r level node).1 hm
    rw [surrogateSlot?_slotNode hact] at h
    cases h

/-- A real pruned tree node erases to `prunedTreeNode` whenever it is active or maximal pruned. -/
theorem erases_prunedTreeNode (r : LeafRange) (seed : MasterSeed) (d : PrunedDerivations r) :
    ∀ (level : ℕ), level ≤ 32 → ∀ (j : ℕ),
      (ActiveNode r level j ∨ MaximalPruned r level j) →
      Erases (progCachePruned r seed d)
        (simulateQ tagHash (treeNodeRangeWithHash
          (m := OracleComp leanXMSS.Generic.SchemeHashSpec) r d.parameter seed level j))
        (prunedTreeNode r d.parameter d.secret d.surrDigest level j)
  | 0, _, j, hor => by
      simp only [treeNodeRangeWithHash, prunedTreeNode]
      by_cases hact : ActiveNode r 0 j
      · rw [ite_eq_left hact, ite_eq_left hact, Concrete.treeNode_zero_eq, leafKey_eq j]
        unfold leanXMSS.Generic.KeyGenerationAndSigning.oneTimePublicKeyWithHash Concrete.leafAt
          Concrete.oneTimePublicKey
        simp only [simulateQ_bind, bind_assoc]
        apply (erases_pure_of_resolves (otsSecrets_resolves_pruned r seed d _)).bind_known
        simp only [tag_sequenceFin, tag_chainWalk, tag_leafHash]
        exact .refl _ _
      · rw [ite_eq_right hact, ite_eq_right hact]
        exact erases_surrogate_match r seed d (hor.resolve_left hact)
  | level + 1, hlevel, j, hor => by
      simp only [treeNodeRangeWithHash, prunedTreeNode]
      by_cases hact : ActiveNode r (level + 1) j
      · have hlt : level < treeHeight := by simp only [treeHeight]; omega
        rw [ite_eq_left hact, ite_eq_left hact]
        simp only [simulateQ_bind]
        have hjlt : j < lifetime := by
          have h1 := activeNode_lt_pow (level := level + 1)
            (by simp only [leanXMSS.Generic.logLifetime]; omega) hact
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
        have hleft_or : ActiveNode r level (2 * j) ∨ MaximalPruned r level (2 * j) := by
          by_cases hL : ActiveNode r level (2 * j)
          · exact Or.inl hL
          · exact Or.inr ⟨by show level < 32; omega, hL, by
              rw [Nat.mul_div_right _ (by decide)]; exact hact⟩
        have hright_or : ActiveNode r level (2 * j + 1) ∨ MaximalPruned r level (2 * j + 1) := by
          by_cases hR : ActiveNode r level (2 * j + 1)
          · exact Or.inl hR
          · exact Or.inr ⟨by show level < 32; omega, hR, by
              rw [show (2 * j + 1) / 2 = j by omega]; exact hact⟩
        refine (erases_prunedTreeNode r seed d level (by omega) (2 * j) hleft_or).bind _ _
          fun left ↦
          (erases_prunedTreeNode r seed d level (by omega) (2 * j + 1) hright_or).bind _ _
            fun right ↦ ?_
        rw [dite_eq_left hlt]
        have hnode := tag_nodeHash d.parameter ⟨level, hlt⟩
          (Concrete.merkleNodeOfNat j) left right
        have hval : (Concrete.merkleNodeOfNat j).val = j := by
          change j % lifetime = j
          exact Nat.mod_eq_of_lt hjlt
        rw [hval] at hnode
        rw [← hnode]
        exact .refl _ _
      · rw [ite_eq_right hact, ite_eq_right hact]
        exact erases_surrogate_match r seed d (hor.resolve_left hact)

namespace PrunedPrepared

variable {r : LeafRange} {seed : MasterSeed} {d : PrunedDerivations r}
  {result : Digest × QueryLog HashSpec} {cache : QueryCache HashSpec}

theorem replay_eq (h : PrunedPrepared r seed d result cache) {α : Type}
    {c : OracleComp HashSpec α} (hc : OnlyQueries Tweakable c) {v : α} (hv : Resolves cache c v) :
    evalWithAnswerFn (Concrete.replayHash (hashCacheOfLog result.2)) c = v := by
  apply (Resolves.congr hv hc (fun x hx ↦ h.log_agree x hx)).eval
  intro x a hx
  simp [Concrete.replayHash, hx]

theorem tree_res (h : PrunedPrepared r seed d result cache) :
    ∀ (m : ℕ), m ≤ 32 → ∀ (j : ℕ), ActiveNode r (32 - m) j →
      Res cache (prunedTreeNode r d.parameter d.secret d.surrDigest (32 - m) j)
  | 0, _, j, hact => by
      have hj0 : j = 0 := by
        have := activeNode_lt_pow (level := 32) (by decide) hact
        simpa [leanXMSS.Generic.logLifetime] using this
      subst hj0
      exact ⟨result.1, h.resolves⟩
  | m + 1, hm, j, hact => by
      have hparent := h.tree_res m (by omega) (j / 2) (by
        have hp := activeNode_parent hact
        rwa [show 32 - (m + 1) + 1 = 32 - m by omega] at hp)
      obtain ⟨v, hv⟩ := hparent
      have hpa : ActiveNode r (32 - (m + 1) + 1) (j / 2) := by
        have hp := activeNode_parent hact
        exact hp
      rw [show 32 - m = 32 - (m + 1) + 1 by omega, prunedTreeNode, ite_eq_left hpa] at hv
      obtain ⟨left, hleft, hv⟩ := hv.of_bind
      obtain ⟨right, hright, -⟩ := hv.of_bind
      rcases Nat.mod_two_eq_zero_or_one j with hev | hodd
      · rw [show 2 * (j / 2) = j by omega] at hleft
        exact ⟨left, hleft⟩
      · rw [show 2 * (j / 2) + 1 = j by omega] at hright
        exact ⟨right, hright⟩

theorem tree_res_of_active_or_maximal (h : PrunedPrepared r seed d result cache)
    {level j : ℕ} (hlevel : level ≤ 32) (hor : ActiveNode r level j ∨ MaximalPruned r level j) :
    Res cache (prunedTreeNode r d.parameter d.secret d.surrDigest level j) := by
  rcases hor with hact | hm
  · have hres := h.tree_res (32 - level) (by omega) j (by rwa [show 32 - (32 - level) = level by omega])
    rwa [show 32 - (32 - level) = level by omega] at hres
  · cases level with
    | zero =>
      rw [prunedTreeNode, ite_eq_right hm.2.1]
      split <;> exact ⟨_, .pure _⟩
    | succ l =>
      rw [prunedTreeNode, ite_eq_right hm.2.1]
      split <;> exact ⟨_, .pure _⟩

theorem tree (h : PrunedPrepared r seed d result cache) {level j : ℕ} (hlevel : level ≤ 32)
    (hj : j < lifetime) (hor : ActiveNode r level j ∨ MaximalPruned r level j) :
    Resolves cache (prunedTreeNode r d.parameter d.secret d.surrDigest level j)
      ((prunedModelSecretKey r d result).treeValue ⟨level, by simp [treeHeight]; omega⟩
        (Concrete.merkleNodeOfNat j)) := by
  obtain ⟨v, hv⟩ := h.tree_res_of_active_or_maximal hlevel hor
  have hval := h.replay_eq (prunedTreeNode_tweakable r _ _ _ level j) hv
  have hmj : (Concrete.merkleNodeOfNat j).val = j := by
    simp [Concrete.merkleNodeOfNat, Nat.mod_eq_of_lt hj]
  simp only [prunedModelSecretKey, prunedSecretKey, hmj]
  rw [hval]
  exact hv

theorem chain (h : PrunedPrepared r seed d result cache) (index : LeafIndex)
    (hact : ActiveLeaf r index) (chain : ChainIndex) (digit : Digit) :
    Resolves cache (Concrete.chainWalk d.parameter index chain 0 digit.val (d.secret index chain))
      ((prunedModelSecretKey r d result).chainValue index chain digit) := by
  have hleaf := h.tree (level := 0) (j := index.val) (by omega) index.isLt
    (Or.inl ((activeNode_zero_iff r index).2 hact))
  rw [prunedTreeNode, ite_eq_left ((activeNode_zero_iff r index).2 hact)] at hleaf
  have hnode : Concrete.merkleNodeOfNat index.val = index := by
    apply Fin.ext
    simp [Concrete.merkleNodeOfNat, Nat.mod_eq_of_lt index.isLt]
  rw [hnode, Concrete.treeNode_zero_eq] at hleaf
  obtain ⟨endpoints, hendpoints, -⟩ := hleaf.of_bind
  have hfull := hendpoints.of_sequenceFin chain
  have hsplit := chainWalk_split d.parameter index chain 0 digit.val (chainLength - 1 - digit.val)
    (d.secret index chain)
  have hd : digit.val + (chainLength - 1 - digit.val) = chainLength - 1 := by
    have := digit.isLt
    simp only [chainLength, winternitzBits] at this ⊢
    omega
  rw [hd] at hsplit
  rw [hsplit] at hfull
  obtain ⟨v, hv, -⟩ := hfull.of_bind
  have hval := h.replay_eq (chainWalk_tweakable _ _ _ _ _ _) hv
  simp only [prunedModelSecretKey, prunedSecretKey]
  rw [hval]
  exact hv

theorem realNode (h : PrunedPrepared r seed d result cache) {level j : ℕ} (hlevel : level ≤ 32)
    (hj : j < lifetime) (hor : ActiveNode r level j ∨ MaximalPruned r level j) :
    Resolves cache (simulateQ tagHash (treeNodeRangeWithHash
        (m := OracleComp leanXMSS.Generic.SchemeHashSpec) r d.parameter seed level j))
      ((prunedModelSecretKey r d result).treeValue ⟨level, by simp [treeHeight]; omega⟩
        (Concrete.merkleNodeOfNat j)) :=
  (erases_prunedTreeNode r seed d level hlevel j hor).resolves h.prog_le (h.tree hlevel hj hor)

theorem realPath (h : PrunedPrepared r seed d result cache) (index : LeafIndex)
    (hact : ActiveLeaf r index) :
    Resolves cache (simulateQ tagHash (treePathRangeWithHash
        (m := OracleComp leanXMSS.Generic.SchemeHashSpec) r d.parameter seed index))
      (fun level ↦ (prunedModelSecretKey r d result).treeValue level.castSucc
        (Concrete.authenticationPathNode index level)) := by
  unfold treePathRangeWithHash
  rw [tag_sequenceFin]
  refine Resolves.sequenceFin fun level ↦ ?_
  have hlevel : level.val < 32 := level.isLt
  have hanc : ActiveNode r level.val (index.val / 2 ^ level.val) := by
    have h0 : ActiveNode r 0 index.val := (activeNode_zero_iff r index).2 hact
    simpa using activeNode_ancestor (k := level.val) h0
  have hpar : ActiveNode r (level.val + 1) ((Nat.xor (index.val / 2 ^ level.val) 1) / 2) := by
    have hp := activeNode_parent hanc
    have hxor : (Nat.xor (index.val / 2 ^ level.val) 1) / 2 = (index.val / 2 ^ level.val) / 2 := by
      show (index.val / 2 ^ level.val ^^^ 1) / 2 = _
      rw [Nat.xor_div_two]
      simp
    rw [hxor]
    exact hp
  have hor : ActiveNode r level.val (Nat.xor (index.val / 2 ^ level.val) 1) ∨
      MaximalPruned r level.val (Nat.xor (index.val / 2 ^ level.val) 1) := by
    by_cases ha : ActiveNode r level.val (Nat.xor (index.val / 2 ^ level.val) 1)
    · exact Or.inl ha
    · exact Or.inr ⟨hlevel, ha, hpar⟩
  have hb : index.val / 2 ^ level.val < 2 ^ (32 - level.val) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
      show 32 - level.val + level.val = 32 by omega]
    exact lt_of_lt_of_eq index.isLt (by norm_num [lifetime, treeHeight])
  have hlt : Nat.xor (index.val / 2 ^ level.val) 1 < lifetime :=
    lt_of_lt_of_le (xor_one_lt hb (by omega))
      (Nat.pow_le_pow_right (by decide) (show 32 - level.val ≤ 32 by omega))
  exact h.realNode (by omega) hlt hor

theorem realKeygen (h : PrunedPrepared r seed d result cache) :
    Resolves cache (simulateQ tagHash (keygenRangeWithHash
        (m := OracleComp leanXMSS.Generic.SchemeHashSpec) r seed))
      ((⟨result.1, d.parameter⟩ : leanXMSS.HashSig.PublicKey),
        (⟨seed, d.parameter, d.prf, result.1⟩ : leanXMSS.Generic.SecretKey)) := by
  have heq : simulateQ tagHash (keygenRangeWithHash
        (m := OracleComp leanXMSS.Generic.SchemeHashSpec) r seed) = (do
      let param ← (Concrete.oracleHash (keysInputR r seed) : OracleComp HashSpec HashOutput)
      let root ← simulateQ tagHash (treeNodeRangeWithHash
        (m := OracleComp leanXMSS.Generic.SchemeHashSpec) r (keysParameter param) seed
          leanXMSS.Generic.logLifetime 0)
      return ((⟨root, keysParameter param⟩ : leanXMSS.HashSig.PublicKey),
        (⟨seed, keysParameter param, keysPrf param, root⟩ : leanXMSS.Generic.SecretKey))) := by
    simp only [keygenRangeWithHash, deriveKeysRangeWithHash, simulateQ_bind, simulateQ_pure,
      tag_xof, bind_map_left, bind_assoc, pure_bind, keyParameter_keys, keyPrf_keys]
    rfl
  rw [heq]
  have hkeys : cache (keysInputR r seed) = some d.param := h.prog_le (progCachePruned_keys r seed d)
  change Resolves cache (liftM (HashSpec.query (keysInputR r seed)) >>= _) _
  refine .query _ _ hkeys _ _ ?_
  have hroot := h.realNode (level := 32) (j := 0) le_rfl (by decide) (Or.inl (activeNode_top r))
  have hval : (prunedModelSecretKey r d result).treeValue ⟨32, by simp [treeHeight]⟩
      (Concrete.merkleNodeOfNat 0) = result.1 := by
    have hr := h.replay_eq (prunedHonestRun_tweakable d) h.resolves
    simp only [prunedModelSecretKey, prunedSecretKey, Concrete.merkleNodeOfNat]
    exact hr
  rw [hval] at hroot
  exact hroot.bind (.pure _)

theorem erases_otsSignFrom (h : PrunedPrepared r seed d result cache) (index : LeafIndex)
    (hact : ActiveLeaf r index) (message : Message) (base : Randomness)
    (K : Option (leanXMSS.HashSig.Randomizer × (leanXMSS.Generic.ChainIndex → leanXMSS.HashSig.Digest)) →
      OracleComp HashSpec (Option leanXMSS.Generic.Signature))
    (hnone : K none = pure none)
    (hsome : ∀ (randomness : Randomness) (encoding : Encoding),
      Resolves cache (K (some (randomness, fun chain ↦
          (prunedModelSecretKey r d result).chainValue index chain (encoding chain))))
        (some (toRealSig index
          (Concrete.precomputedSignWithEncoding (prunedModelSecretKey r d result) index randomness encoding))))
    (attempts trial : Nat) :
    Erases cache (simulateQ tagHash (leanXMSS.Generic.KeyGenerationAndSigning.otsSignFromWithHash
        (m := OracleComp leanXMSS.Generic.SchemeHashSpec) d.parameter result.1 index seed message base
          attempts trial) >>= K)
      (Option.map (toRealSig index) <$> (tableSignFrom base (prunedModelSecretKey r d result)
        index message attempts trial : OracleComp HashSpec (Option Signature))) := by
  induction attempts generalizing trial with
  | zero =>
      simp only [leanXMSS.Generic.KeyGenerationAndSigning.otsSignFromWithHash, tableSignFrom,
        simulateQ_pure, pure_bind, hnone, map_pure, Option.map_none]
      exact .pure _
  | succ attempts ih =>
      rw [leanXMSS.Generic.KeyGenerationAndSigning.otsSignFromWithHash, tableSignFrom]
      simp only [Concrete.precomputedSignAttempt, simulateQ_bind, bind_assoc, map_bind,
        tag_messageDigest]
      refine (Erases.refl cache _).bind _ _ fun digest ↦ ?_
      rw [decode_eq]
      cases hdec : TargetSum.decodeDigest digest with
      | none =>
          simp only [pure_bind]
          exact ih (trial + 1)
      | some encoding =>
          simp only [pure_bind, map_pure, bind_assoc, simulateQ_bind, simulateQ_pure]
          apply erases_pure_of_resolves
          refine ((otsSecrets_resolves_pruned r seed d index).mono h.prog_le).bind ?_
          rw [tag_sequenceFin]
          refine (Resolves.sequenceFin (v := fun chain ↦
            (prunedModelSecretKey r d result).chainValue index chain (encoding chain)) fun chain ↦ ?_).bind ?_
          · rw [tag_chainWalk]
            exact h.chain index hact chain (encoding chain)
          · exact hsome _ encoding

theorem erases_sign (h : PrunedPrepared r seed d result cache) (index : LeafIndex)
    (hact : ActiveLeaf r index) (message : Message) :
    Erases cache (simulateQ tagHash (signRangeWithHash
        (m := OracleComp leanXMSS.Generic.SchemeHashSpec) r ⟨seed, d.parameter, d.prf, result.1⟩
        index message))
      (Option.map (toRealSig index) <$> (tableSign d.rnd (prunedModelSecretKey r d result) index message :
        OracleComp HashSpec (Option Signature))) := by
  rw [signRangeWithHash]
  simp only [leanXMSS.Generic.KeyGenerationAndSigning.otsSignWithHash,
    leanXMSS.Generic.KeyGenerationAndSigning.randomizerBaseWithHash, simulateQ_bind,
    tag_oracleHash, bind_map_left, bind_assoc, pure_bind]
  unfold tableSign
  have hR0 : cache (rndInput d.parameter d.prf ⟨index, message⟩) = some (d.rnd ⟨index, message⟩) :=
    h.prog_le (progCachePruned_rnd r seed d ⟨index, message⟩)
  change Erases cache (liftM (HashSpec.query (rndInput d.parameter d.prf ⟨index, message⟩)) >>= _) _
  refine .skip _ _ hR0 _ _ ?_
  refine h.erases_otsSignFrom index hact message _ _ ?_ ?_ signingAttemptLimit 0
  · rfl
  · intro randomness encoding
    simp only [simulateQ_bind, simulateQ_pure]
    exact (h.realPath index hact).bind (.pure _)

end PrunedPrepared

/-! ## Translating a pruned ROM adversary into a full model adversary -/

/-- A model adversary only calls the signing oracle on active leaf indices of `r`. -/
def SignsOnlyInRange (r : LeafRange) (adversary : Adversary) : Prop :=
  ∀ pk, AllQueriesSatisfy (adversary.main pk) fun t ↦
    match t with
    | .inl _ => True
    | .inr req => ActiveLeaf r req.leafIndex

/-- Answer a pruned ROM adversary's queries with the model's oracles. -/
noncomputable def prunedAdversaryImpl (r : LeafRange) :
    QueryImpl (leanXMSS.Generic.OracleWorld + (ActiveSigningRequest r →ₒ Option leanXMSS.Generic.Signature))
      (OracleComp (OracleWorld + SigningSpec))
  | .inl (.inl n) => liftM ((OracleWorld + SigningSpec).query (.inl (.inl n)))
  | .inl (.inr (.inl x)) => keccakAnswer <$>
      liftM ((OracleWorld + SigningSpec).query (.inl (.inr (keccakTag ++ x))))
  | .inl (.inr (.inr y)) => xofAnswer <$>
      liftM ((OracleWorld + SigningSpec).query (.inl (.inr (xofTag ++ y))))
  | .inr req => Option.map (toRealSig req.leafIndex.val) <$>
      liftM ((OracleWorld + SigningSpec).query (.inr ⟨req.leafIndex.val, req.message⟩))

/-- The pruned ROM adversary as a model adversary. -/
noncomputable def toModelAdversaryPruned (r : LeafRange)
    (main : leanXMSS.HashSig.PublicKey →
      OracleComp (leanXMSS.Generic.OracleWorld +
        (ActiveSigningRequest r →ₒ Option leanXMSS.Generic.Signature)) leanXMSS.Generic.Forgery) :
    Adversary where
  main pk := toModelForgery <$> simulateQ (prunedAdversaryImpl r) (main (toRealPk pk))

theorem signsOnlyInRange_simulateQ (r : LeafRange) {α : Type}
    (comp : OracleComp (leanXMSS.Generic.OracleWorld +
      (ActiveSigningRequest r →ₒ Option leanXMSS.Generic.Signature)) α) :
    AllQueriesSatisfy (simulateQ (prunedAdversaryImpl r) comp) fun t ↦
      match t with
      | .inl _ => True
      | .inr req => ActiveLeaf r req.leafIndex := by
  induction comp using OracleComp.inductionOn with
  | pure a => exact allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
      rw [simulateQ_query_bind]
      rcases t with (n | x | y) | req
      · exact allQueriesSatisfy_bind (by simp [prunedAdversaryImpl]) ih
      · exact allQueriesSatisfy_bind (by
          simp only [prunedAdversaryImpl, map_eq_bind_pure_comp]
          exact allQueriesSatisfy_bind (by simp) fun _ ↦ allQueriesSatisfy_pure _ _) ih
      · exact allQueriesSatisfy_bind (by
          simp only [prunedAdversaryImpl, map_eq_bind_pure_comp]
          exact allQueriesSatisfy_bind (by simp) fun _ ↦ allQueriesSatisfy_pure _ _) ih
      · exact allQueriesSatisfy_bind (by
          simp only [prunedAdversaryImpl, map_eq_bind_pure_comp]
          exact allQueriesSatisfy_bind (by simp [req.leafIndex.property]) fun _ ↦
            allQueriesSatisfy_pure _ _) ih

theorem signsOnlyInRange_toModelAdversaryPruned (r : LeafRange)
    (main : leanXMSS.HashSig.PublicKey →
      OracleComp (leanXMSS.Generic.OracleWorld +
        (ActiveSigningRequest r →ₒ Option leanXMSS.Generic.Signature)) leanXMSS.Generic.Forgery) :
    SignsOnlyInRange r (toModelAdversaryPruned r main) := by
  intro pk
  change AllQueriesSatisfy (toModelForgery <$> simulateQ (prunedAdversaryImpl r) (main (toRealPk pk))) _
  rw [map_eq_bind_pure_comp]
  exact allQueriesSatisfy_bind (signsOnlyInRange_simulateQ r _) fun _ ↦ allQueriesSatisfy_pure _ _

theorem signsOnlyInRange_memoize (r : LeafRange) {α : Type}
    (comp : OracleComp (OracleWorld + SigningSpec) α)
    (h : AllQueriesSatisfy comp fun t ↦ match t with | .inl _ => True | .inr req => ActiveLeaf r req.leafIndex) :
    ∀ cache, AllQueriesSatisfy (memoize comp cache) fun t ↦
      match t with | .inl _ => True | .inr req => ActiveLeaf r req.leafIndex := by
  induction comp using OracleComp.inductionOn with
  | pure a => intro _; exact allQueriesSatisfy_pure _ _
  | query_bind t k ih =>
      intro cache
      rw [allQueriesSatisfy_query_bind_iff] at h
      cases t with
      | inl w =>
          rw [memoize_base, allQueriesSatisfy_query_bind_iff]
          exact ⟨trivial, fun a ↦ ih a (h.2 a) cache⟩
      | inr req =>
          rw [memoize_request]
          split
          · exact ih _ (h.2 _) cache
          · rw [allQueriesSatisfy_query_bind_iff]
            exact ⟨h.1, fun a ↦ ih a (h.2 a) _⟩

theorem signsOnlyInRange_memoAdversary (r : LeafRange) (adversary : Adversary)
    (h : SignsOnlyInRange r adversary) : SignsOnlyInRange r (memoAdversary adversary) :=
  fun pk ↦ signsOnlyInRange_memoize r _ (h pk) ∅

theorem prunedAdversaryImpl_own (r : LeafRange) {α : Type}
    (comp : OracleComp (leanXMSS.Generic.OracleWorld +
      (ActiveSigningRequest r →ₒ Option leanXMSS.Generic.Signature)) α) :
    ∀ n : ℕ,
      leanXMSS.Model.QueryCostAtMost comp leanXMSS.Transfer.advHashCalls n →
      IsQueryBoundP (simulateQ (prunedAdversaryImpl r) comp) (OnWorld IsWorldHashQuery) n := by
  induction comp using OracleComp.inductionOn with
  | pure a => intro n _; exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
      intro n h
      rw [leanXMSS.Transfer.isWeightBound_query_bind_iff] at h
      rw [simulateQ_query_bind]
      rcases t with (m | x | y) | req
      · change IsQueryBoundP (liftM ((OracleWorld + SigningSpec).query (.inl (.inl m))) >>= fun u ↦
          simulateQ (prunedAdversaryImpl r) (k u)) _ n
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp [OnWorld, IsWorldHashQuery]), fun u ↦ by
          simpa [OnWorld, IsWorldHashQuery, leanXMSS.Transfer.advHashCalls] using ih u _ (h.2 u)⟩
      · change IsQueryBoundP ((keccakAnswer <$>
          liftM ((OracleWorld + SigningSpec).query (.inl (.inr (keccakTag ++ x))))) >>= fun u ↦
            simulateQ (prunedAdversaryImpl r) (k u)) _ n
        rw [map_eq_bind_pure_comp, bind_assoc, isQueryBoundP_query_bind_iff]
        have h1 : 1 ≤ n := h.1
        exact ⟨Or.inr (by omega), fun u ↦ by
          simpa [OnWorld, IsWorldHashQuery, leanXMSS.Transfer.advHashCalls] using ih _ _ (h.2 (keccakAnswer u))⟩
      · change IsQueryBoundP ((xofAnswer <$>
          liftM ((OracleWorld + SigningSpec).query (.inl (.inr (xofTag ++ y))))) >>= fun u ↦
            simulateQ (prunedAdversaryImpl r) (k u)) _ n
        rw [map_eq_bind_pure_comp, bind_assoc, isQueryBoundP_query_bind_iff]
        have h1 : 1 ≤ n := h.1
        exact ⟨Or.inr (by omega), fun u ↦ by
          simpa [OnWorld, IsWorldHashQuery, leanXMSS.Transfer.advHashCalls] using ih _ _ (h.2 (xofAnswer u))⟩
      · change IsQueryBoundP ((Option.map (toRealSig req.leafIndex.val) <$>
          liftM ((OracleWorld + SigningSpec).query (.inr ⟨req.leafIndex.val, req.message⟩))) >>= fun u ↦
            simulateQ (prunedAdversaryImpl r) (k u)) _ n
        rw [map_eq_bind_pure_comp, bind_assoc, isQueryBoundP_query_bind_iff,
          ite_eq_right (not_onWorld_inr _ _)]
        exact ⟨Or.inl (not_onWorld_inr _ _), fun u ↦ by
          simpa [leanXMSS.Transfer.advHashCalls] using ih _ n (h.2 _)⟩

theorem modelAdversaryPruned_own (r : LeafRange) (q : ℕ)
    (main : leanXMSS.HashSig.PublicKey →
      OracleComp (leanXMSS.Generic.OracleWorld +
        (ActiveSigningRequest r →ₒ Option leanXMSS.Generic.Signature)) leanXMSS.Generic.Forgery)
    (hadv : ∀ pk, leanXMSS.Model.QueryCostAtMost (main pk) leanXMSS.Transfer.advHashCalls q) :
    OwnHashBound (memoAdversary (toModelAdversaryPruned r main)) q := by
  intro pk
  refine (isQueryBoundP_congr_pred isAdvHashAction_iff).mpr ?_
  refine memoize_own IsWorldHashQuery _ q ∅ ?_
  change IsQueryBoundP (toModelForgery <$> simulateQ (prunedAdversaryImpl r) (main (toRealPk pk))) _ q
  rw [isQueryBoundP_map_iff]
  exact prunedAdversaryImpl_own r _ q (hadv _)

/-! ## The pruned ROM game equals the prepared table game with seeds laid on top -/

noncomputable def prunedTaggedGame (r : LeafRange)
    (main : leanXMSS.HashSig.PublicKey →
      OracleComp (leanXMSS.Generic.OracleWorld +
        (ActiveSigningRequest r →ₒ Option leanXMSS.Generic.Signature)) leanXMSS.Generic.Forgery) :
    OracleComp OracleWorld Bool :=
  simulateQ tagImpl (leanXMSS.Transfer.romGame leanXMSS.HashSig.xofPrefix (schemeWithHash r) main)

theorem prob_prunedRomGame_eq_tagged (r : LeafRange)
    (main : leanXMSS.HashSig.PublicKey →
      OracleComp (leanXMSS.Generic.OracleWorld +
        (ActiveSigningRequest r →ₒ Option leanXMSS.Generic.Signature)) leanXMSS.Generic.Forgery) :
    Pr{let res ← leanXMSS.Transfer.romExperiment leanXMSS.HashSig.xofPrefix
        (schemeWithHash r) main}[res.1 = true] =
      Pr{let b ← (simulateQ romImpl (prunedTaggedGame r main)).run' ∅}[b = true] := by
  unfold leanXMSS.Transfer.romExperiment prunedTaggedGame
  set G := leanXMSS.Transfer.romGame leanXMSS.HashSig.xofPrefix (schemeWithHash r) main
  refine (prEvent_map _ Prod.fst (· = true)).symm.trans ?_
  have h1 : (Prod.fst <$> (simulateQ (leanXMSS.Transfer.countedImpl leanXMSS.HashSig.HashOutput
      leanXMSS.HashSig.XofOutput) G).run.run' ∅) =
      (simulateQ (leanXMSS.Transfer.RoSpec leanXMSS.HashSig.HashOutput
        leanXMSS.HashSig.XofOutput).romImpl G).run' ∅ :=
    fst_run'_withAddCost _ _ G ∅
  erw [h1]
  have h2 := leanXMSS.Transfer.run'_simulateQ_evalDistEq_of_inv (romImpl ∘ₛ tagImpl)
    (leanXMSS.Transfer.RoSpec leanXMSS.HashSig.HashOutput leanXMSS.HashSig.XofOutput).romImpl
    (fun _ ↦ True) twoCache (fun _ _ _ _ _ ↦ trivial) (fun t s _ ↦ tagStep t s) G ∅ trivial
  rw [twoCache_empty, QueryImpl.simulateQ_compose] at h2
  exact (h2.prEvent_eq _).symm

noncomputable def prunedRealSign (r : LeafRange) (sk : leanXMSS.Generic.SecretKey)
    (req : ActiveSigningRequest r) : OracleComp HashSpec (Option leanXMSS.Generic.Signature) :=
  simulateQ tagHash (signRangeWithHash (m := OracleComp leanXMSS.Generic.SchemeHashSpec)
    r sk req.leafIndex.val req.message)

noncomputable def prunedRealOracles (r : LeafRange) (sk : leanXMSS.Generic.SecretKey) :
    QueryImpl (leanXMSS.Generic.OracleWorld +
        (ActiveSigningRequest r →ₒ Option leanXMSS.Generic.Signature))
      (WriterT (QueryLog (ActiveSigningRequest r →ₒ Option leanXMSS.Generic.Signature))
        (OracleComp OracleWorld)) :=
  (fun input ↦ (liftM (tagImpl input) :
    WriterT (QueryLog (ActiveSigningRequest r →ₒ Option leanXMSS.Generic.Signature))
      (OracleComp OracleWorld) _)) +
  QueryImpl.withLogging (spec := ActiveSigningRequest r →ₒ Option leanXMSS.Generic.Signature)
    (fun req ↦ (liftM (prunedRealSign r sk req) : OracleComp OracleWorld _))

noncomputable def prunedRealRest (r : LeafRange)
    (main : leanXMSS.HashSig.PublicKey →
      OracleComp (leanXMSS.Generic.OracleWorld +
        (ActiveSigningRequest r →ₒ Option leanXMSS.Generic.Signature)) leanXMSS.Generic.Forgery)
    (pk : leanXMSS.HashSig.PublicKey) (sk : leanXMSS.Generic.SecretKey) :
    OracleComp OracleWorld Bool := do
  let (forgery, log) ← (simulateQ (prunedRealOracles r sk) (main pk)).run
  let verified ← liftM (simulateQ tagHash (leanXMSS.Generic.Verification.verifyWithHash
    (m := OracleComp leanXMSS.Generic.SchemeHashSpec) pk forgery.message forgery.signature))
  return decide ((log.map (fun e ↦ e.1.leafIndex)).Nodup ∧
    ¬leanXMSS.Transfer.SufCma.SignerReturnedForgery ActiveSigningRequest.message log
      forgery.message forgery.signature) && verified

theorem prunedTaggedGame_eq (r : LeafRange)
    (main : leanXMSS.HashSig.PublicKey →
      OracleComp (leanXMSS.Generic.OracleWorld +
        (ActiveSigningRequest r →ₒ Option leanXMSS.Generic.Signature)) leanXMSS.Generic.Forgery) :
    prunedTaggedGame r main =
      (liftM leanXMSS.HashSig.sampleMasterSeed : OracleComp OracleWorld _) >>= fun seed ↦
        (liftM (simulateQ tagHash (keygenRangeWithHash
            (m := OracleComp leanXMSS.Generic.SchemeHashSpec) r seed)) :
          OracleComp OracleWorld _) >>= fun keys ↦
          prunedRealRest r main keys.1 keys.2 := by
  unfold prunedTaggedGame leanXMSS.Transfer.romGame
  rw [simulateQ_bind, tagImpl_liftM_prob]
  refine bind_congr fun seed ↦ ?_
  rw [simulateQ_bind, tagImpl_hashW_simulateQ]
  refine bind_congr fun keys ↦ ?_
  obtain ⟨pk, sk⟩ := keys
  unfold prunedRealRest
  rw [simulateQ_bind, simulateQ_writer_run tagImpl _ (prunedRealOracles r sk)]
  · refine bind_congr fun res ↦ ?_
    obtain ⟨forgery, log⟩ := res
    simp only [simulateQ_bind, simulateQ_pure, tagImpl_hashW_simulateQ]
    rfl
  · rintro (input | req)
    · simp only [QueryImpl.add_apply_inl, prunedRealOracles]
      change simulateQ tagImpl ((fun a ↦ (a, (∅ : QueryLog _))) <$>
        (liftM (leanXMSS.Generic.OracleWorld.query input) : OracleComp _ _)) =
          (fun a ↦ (a, (∅ : QueryLog _))) <$> tagImpl input
      rw [simulateQ_map, simulateQ_spec_query]
    · simp only [QueryImpl.add_apply_inr, prunedRealOracles, prunedRealSign,
        leanXMSS.Transfer.signingOracle, QueryImpl.run_withLogging_apply, simulateQ_bind,
        simulateQ_pure, tagImpl_hashW_simulateQ]
      rfl

/-- Translate a model signing transcript entry to an active-range entry when the leaf is active. -/
def toPrunedEntry (r : LeafRange) (entry : (_ : SignRequest) × Option Signature) :
    (_ : ActiveSigningRequest r) × Option leanXMSS.Generic.Signature :=
  if h : ActiveLeaf r entry.1.leafIndex then
    ⟨⟨⟨entry.1.leafIndex, h⟩, entry.1.message⟩, entry.2.map (toRealSig entry.1.leafIndex)⟩
  else
    ⟨⟨⟨⟨r.first, lt_of_le_of_lt r.first_le_last r.last_lt⟩, le_rfl, r.first_le_last⟩,
      entry.1.message⟩, none⟩

/-- Every entry logged by `toModelAdversaryPruned` has an active leaf index. -/
theorem erases_pruned_oracles {r : LeafRange} {seed : MasterSeed} {d : PrunedDerivations r}
    {result : Digest × QueryLog HashSpec} {cache : QueryCache HashSpec}
    (h : PrunedPrepared r seed d result cache)
    (input : (leanXMSS.Generic.OracleWorld +
      (ActiveSigningRequest r →ₒ Option leanXMSS.Generic.Signature)).Domain) :
    Erases (worldKnown cache)
      ((prunedRealOracles r ⟨seed, d.parameter, d.prf, result.1⟩) input).run
      ((fun p ↦ (p.1, p.2.map (toPrunedEntry r))) <$>
        (((forwardOracles + signingOracle (tableScheme d.rnd) (prunedModelSecretKey r d result)) ∘ₛ
          prunedAdversaryImpl r) input).run) := by
  cases input with
  | inl input =>
      apply Erases.of_eq
      rcases input with n | x | y
      · simp only [QueryImpl.add_apply_inl, QueryImpl.apply_compose, prunedAdversaryImpl, prunedRealOracles]
        rfl
      · simp only [QueryImpl.add_apply_inl, QueryImpl.apply_compose, prunedAdversaryImpl, prunedRealOracles,
          simulateQ_map, WriterT.run_map', Functor.map_map]
        rfl
      · simp only [QueryImpl.add_apply_inl, QueryImpl.apply_compose, prunedAdversaryImpl, prunedRealOracles,
          simulateQ_map, WriterT.run_map', Functor.map_map]
        rfl
  | inr req =>
      simp only [QueryImpl.add_apply_inr, QueryImpl.apply_compose, prunedAdversaryImpl,
        simulateQ_map, simulateQ_spec_query, WriterT.run_map', prunedRealOracles, prunedRealSign,
        signingOracle, QueryImpl.run_withLogging_apply, tableScheme]
      have key := (h.erases_sign req.leafIndex.val req.leafIndex.property req.message).lift_hash.bind
        (fun u ↦ (pure (u, [(⟨req, u⟩ :
          (_ : ActiveSigningRequest r) × Option leanXMSS.Generic.Signature)]) :
          OracleComp OracleWorld _))
        (fun u ↦ (pure (u, [(⟨req, u⟩ :
          (_ : ActiveSigningRequest r) × Option leanXMSS.Generic.Signature)]) :
          OracleComp OracleWorld _)) fun _ ↦ .pure _
      refine key.trans (Erases.of_eq ?_)
      simp only [liftM_hash_map, map_bind, bind_map_left, map_pure, Prod.map_apply, id_eq,
        List.map_cons, List.map_nil, toPrunedEntry, dite_eq_left req.leafIndex.property]

/-- On any log whose entries all have active leaf indices, the pruned winning condition matches the
model's winning condition. -/
theorem pruned_win_iff (r : LeafRange) (log : QueryLog SigningSpec)
    (hlog : ∀ e ∈ log, ActiveLeaf r e.1.leafIndex) (forgery : leanXMSS.Generic.Forgery) :
    (((log.map (toPrunedEntry r)).map (fun e ↦ e.1.leafIndex)).Nodup ∧
      ¬leanXMSS.Transfer.SufCma.SignerReturnedForgery ActiveSigningRequest.message
        (log.map (toPrunedEntry r)) forgery.message forgery.signature) ↔
      (SigningTranscript.Valid log ∧
        ¬SigningTranscript.Contains log (toModelForgery forgery)) := by
  have hnodup : ((log.map (toPrunedEntry r)).map (fun e ↦ e.1.leafIndex)).Nodup ↔
      SigningTranscript.Valid log := by
    rw [List.map_map, SigningTranscript.Valid]
    have hmap : (log.map (fun e ↦ (toPrunedEntry r e).1.leafIndex)).map Subtype.val =
        log.map (fun e ↦ e.1.leafIndex) := by
      rw [List.map_map]
      refine List.map_congr_left fun e he ↦ ?_
      simp [toPrunedEntry, hlog e he]
    constructor
    · intro hn
      rw [← hmap]
      exact hn.map Subtype.val_injective
    · intro hn
      rw [← hmap] at hn
      exact List.Nodup.of_map Subtype.val hn
  have hcont : leanXMSS.Transfer.SufCma.SignerReturnedForgery ActiveSigningRequest.message
      (log.map (toPrunedEntry r)) forgery.message forgery.signature ↔
      SigningTranscript.Contains log (toModelForgery forgery) := by
    rcases forgery with ⟨fmsg, fsig⟩
    simp only [leanXMSS.Transfer.SufCma.SignerReturnedForgery, SigningTranscript.Contains,
      List.mem_map]
    constructor
    · rintro ⟨_, ⟨entry, hentry, rfl⟩, hmsg, hsig⟩
      have hact := hlog entry hentry
      obtain ⟨req, ans⟩ := entry
      have hact' : ActiveLeaf r req.leafIndex := hact
      rw [toPrunedEntry, dite_eq_left hact'] at hmsg hsig
      cases ans with
      | none => simp at hsig
      | some sig =>
          simp only [Option.map_some, Option.some.injEq] at hsig
          refine ⟨⟨req, some sig⟩, hentry, ?_, ?_⟩
          · rw [← hsig]
            simp only [toModelForgery, Forgery.request, toRealSig_leafIndex]
            rw [← hmsg]
          · rw [← hsig]
            simp [toModelForgery]
    · rintro ⟨entry, hentry, hreq, hsig⟩
      have hact : ActiveLeaf r entry.1.leafIndex := hlog entry hentry
      refine ⟨toPrunedEntry r entry, ⟨entry, hentry, rfl⟩, ?_, ?_⟩
      · rw [toPrunedEntry, dite_eq_left hact]
        dsimp only
        rw [hreq]; rfl
      · rw [toPrunedEntry, dite_eq_left hact]
        dsimp only
        have hli : entry.1.leafIndex = fsig.leafIndex := by rw [hreq]; rfl
        rw [hsig, Option.map_some]
        exact congrArg some (by rw [hli]; simp [toModelForgery])
  rw [hnodup, hcont]

/-- Erasing the pruned rest of the game to the model's `gameRest` with `tableScheme`. -/
theorem PrunedPrepared.erases_rest {r : LeafRange} {seed : MasterSeed} {d : PrunedDerivations r}
    {result : Digest × QueryLog HashSpec} {cache : QueryCache HashSpec}
    (h : PrunedPrepared r seed d result cache)
    (main : leanXMSS.HashSig.PublicKey →
      OracleComp (leanXMSS.Generic.OracleWorld +
        (ActiveSigningRequest r →ₒ Option leanXMSS.Generic.Signature)) leanXMSS.Generic.Forgery) :
    Erases (worldKnown cache)
      (prunedRealRest r main ⟨result.1, d.parameter⟩ ⟨seed, d.parameter, d.prf, result.1⟩)
      (Seeded.gameRest (tableScheme d.rnd) (toModelAdversaryPruned r main)
        (prunedModelPublicKey d result) (prunedModelSecretKey r d result)) := by
  unfold prunedRealRest Seeded.gameRest toModelAdversaryPruned
  simp only [simulateQ_map, WriterT.run_map', ← QueryImpl.simulateQ_compose]
  have hcont : ∀ (comp : OracleComp (leanXMSS.Generic.OracleWorld +
        (ActiveSigningRequest r →ₒ Option leanXMSS.Generic.Signature)) leanXMSS.Generic.Forgery)
      (pref : QueryLog SigningSpec), (∀ e ∈ pref, ActiveLeaf r e.1.leafIndex) →
      Erases (worldKnown cache)
        ((simulateQ (prunedRealOracles r ⟨seed, d.parameter, d.prf, result.1⟩) comp).run >>= fun p ↦ do
          let verified ← liftM (simulateQ tagHash (leanXMSS.Generic.Verification.verifyWithHash
            (m := OracleComp leanXMSS.Generic.SchemeHashSpec) ⟨result.1, d.parameter⟩
            p.1.message p.1.signature))
          pure (decide (((pref.map (toPrunedEntry r) ++ p.2).map (fun e ↦ e.1.leafIndex)).Nodup ∧
            ¬leanXMSS.Transfer.SufCma.SignerReturnedForgery ActiveSigningRequest.message
              (pref.map (toPrunedEntry r) ++ p.2) p.1.message p.1.signature) && verified))
        ((simulateQ ((forwardOracles + signingOracle (tableScheme d.rnd)
            (prunedModelSecretKey r d result)) ∘ₛ prunedAdversaryImpl r) comp).run >>= fun p ↦ do
          let verified ← Concrete.scheme.verify (prunedModelPublicKey d result)
            (toModelForgery p.1).leafIndex (toModelForgery p.1).message (toModelForgery p.1).signature
          pure (decide (SigningTranscript.Valid (pref ++ p.2) ∧
            ¬SigningTranscript.Contains (pref ++ p.2) (toModelForgery p.1)) && verified)) := by
    intro comp
    induction comp using OracleComp.inductionOn with
    | pure f =>
        intro pref hpref
        simp only [simulateQ_pure, WriterT.run_pure', pure_bind]
        have h1 : pref.map (toPrunedEntry r) ++ (∅ : QueryLog (ActiveSigningRequest r →ₒ Option leanXMSS.Generic.Signature)) =
            pref.map (toPrunedEntry r) := List.append_nil _
        have h2 : pref ++ (∅ : QueryLog SigningSpec) = pref := List.append_nil _
        rw [h1, h2]
        apply Erases.of_eq
        rw [tag_verify_real]
        refine bind_congr fun v ↦ ?_
        congr 2
        exact decide_eq_decide.mpr (pruned_win_iff r pref hpref f)
    | query_bind t k ih =>
        intro pref hpref
        simp only [simulateQ_query_bind, WriterT.run_bind', bind_assoc, bind_map_left]
        have hstep := erases_pruned_oracles h t
        have hstep' : Erases (worldKnown cache)
            ((prunedRealOracles r ⟨seed, d.parameter, d.prf, result.1⟩ t).run >>= fun x ↦
              (simulateQ (prunedRealOracles r ⟨seed, d.parameter, d.prf, result.1⟩) (k x.1)).run >>= fun p ↦ do
                let verified ← liftM (simulateQ tagHash (leanXMSS.Generic.Verification.verifyWithHash
                  (m := OracleComp leanXMSS.Generic.SchemeHashSpec) ⟨result.1, d.parameter⟩
                  p.1.message p.1.signature))
                pure (decide (((pref.map (toPrunedEntry r) ++ (x.2 ++ p.2)).map (fun e ↦ e.1.leafIndex)).Nodup ∧
                  ¬leanXMSS.Transfer.SufCma.SignerReturnedForgery ActiveSigningRequest.message
                    (pref.map (toPrunedEntry r) ++ (x.2 ++ p.2)) p.1.message p.1.signature) && verified))
            ((((fun q ↦ (q.1, q.2.map (toPrunedEntry r))) <$>
              (((forwardOracles + signingOracle (tableScheme d.rnd) (prunedModelSecretKey r d result)) ∘ₛ
                prunedAdversaryImpl r) t).run) >>= fun x ↦
              (simulateQ (prunedRealOracles r ⟨seed, d.parameter, d.prf, result.1⟩) (k x.1)).run >>= fun p ↦ do
                let verified ← liftM (simulateQ tagHash (leanXMSS.Generic.Verification.verifyWithHash
                  (m := OracleComp leanXMSS.Generic.SchemeHashSpec) ⟨result.1, d.parameter⟩
                  p.1.message p.1.signature))
                pure (decide (((pref.map (toPrunedEntry r) ++ (x.2 ++ p.2)).map (fun e ↦ e.1.leafIndex)).Nodup ∧
                  ¬leanXMSS.Transfer.SufCma.SignerReturnedForgery ActiveSigningRequest.message
                    (pref.map (toPrunedEntry r) ++ (x.2 ++ p.2)) p.1.message p.1.signature) && verified))) :=
          hstep.bind _ _ fun _ ↦ Erases.refl _ _
        refine hstep'.trans ?_
        rw [bind_map_left]
        rcases t with w | req
        · have hlog_empty : (((forwardOracles + signingOracle (tableScheme d.rnd)
              (prunedModelSecretKey r d result)) ∘ₛ prunedAdversaryImpl r) (.inl w)).run =
              (fun a ↦ (a, ([] : QueryLog SigningSpec))) <$>
                (simulateQ (QueryImpl.ofLift OracleWorld (OracleComp OracleWorld) +
                  ((fun (_ : SigningSpec.Domain) ↦ (pure none : OracleComp OracleWorld (Option Signature))) :
                    QueryImpl SigningSpec (OracleComp OracleWorld))) (prunedAdversaryImpl r (.inl w))) := by
            rcases w with n | x | y <;>
              simp [QueryImpl.apply_compose, prunedAdversaryImpl, forwardOracles, Functor.map_map] <;> rfl
          dsimp only [liftM, monadLift, MonadLiftT.monadLift, OracleQuery.input_query,
            OracleQuery.cont_query, id_eq]
          simp only [hlog_empty, bind_map_left]
          refine (Erases.refl (worldKnown cache) _).bind _ _ fun a ↦ ?_
          have hih := ih a pref hpref
          convert hih using 1
          · simp only [List.map_nil, List.nil_append]; rfl
          · simp only [List.nil_append, Prod.map_fst, Prod.map_snd, id_eq]
        · have hlog_req : (((forwardOracles + signingOracle (tableScheme d.rnd)
              (prunedModelSecretKey r d result)) ∘ₛ prunedAdversaryImpl r) (.inr req)).run =
              (fun u ↦ (Option.map (toRealSig req.leafIndex.val) u,
                ([⟨⟨req.leafIndex.val, req.message⟩, u⟩] : QueryLog SigningSpec))) <$>
                (tableScheme d.rnd).sign (prunedModelSecretKey r d result) req.leafIndex.val req.message := by
            simp only [QueryImpl.apply_compose, prunedAdversaryImpl, simulateQ_map, simulateQ_spec_query,
              QueryImpl.add_apply_inr, signingOracle, QueryImpl.run_withLogging_apply, WriterT.run_map',
              map_bind, map_pure, Prod.map_apply, id_eq]
            rw [map_eq_bind_pure_comp]
            rfl
          dsimp only [liftM, monadLift, MonadLiftT.monadLift, OracleQuery.input_query,
            OracleQuery.cont_query, id_eq]
          simp only [hlog_req, bind_map_left]
          refine (Erases.refl (worldKnown cache) _).bind _ _ fun u ↦ ?_
          have hpref' : ∀ e ∈ pref ++ [⟨⟨req.leafIndex.val, req.message⟩, u⟩], ActiveLeaf r e.1.leafIndex := by
            intro e he
            rcases List.mem_append.mp he with h1 | h2
            · exact hpref e h1
            · simp only [List.mem_singleton] at h2
              subst h2
              exact req.leafIndex.property
          have hstep_ih := ih (Option.map (toRealSig req.leafIndex.val) u)
            (pref ++ [⟨⟨req.leafIndex.val, req.message⟩, u⟩]) hpref'
          convert hstep_ih using 1
          · simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
              toPrunedEntry, dite_eq_left req.leafIndex.property]; rfl
          · simp only [List.append_assoc, Prod.map_fst, Prod.map_snd, id_eq]
  rw [bind_map_left]
  have h0 := hcont (main (toRealPk (prunedModelPublicKey d result))) [] (fun _ h ↦ nomatch h)
  convert h0 using 1
  · simp only [List.map_nil, List.nil_append, toRealPk, prunedModelPublicKey]
  · simp only [List.nil_append, Prod.map_fst, Prod.map_snd, id_eq, tableScheme]

/-- Presampling every pruned derivation and the active tree for range `r`. -/
noncomputable def prunedPreparation (r : LeafRange) (seed : MasterSeed) :
    OracleComp HashSpec (PrunedDerivations r × (Digest × QueryLog HashSpec)) := do
  let d ← programPrunedDerivations r seed
  let result ← (prunedHonestRun d).withQueryLog
  return (d, result)

theorem run_prunedPreparation (r : LeafRange) (seed : MasterSeed) :
    ((simulateQ randomOracle (prunedPreparation r seed)).run ∅) =ᵈ
      (do
        let d ← drawPrunedDerivations r
        let res ← (simulateQ randomOracle (prunedHonestRun d).withQueryLog).run
          (progCachePruned r seed d)
        pure ((d, res.1), res.2)) := by
  unfold prunedPreparation
  rw [simulateQ_bind, StateT.run_bind]
  refine ((evalDist_programPrunedDerivations r seed).bind_left _).trans (.of_eq ?_)
  simp only [bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]

/-- **The pruned ROM game, with secret derivations isolated in the cache overlay**:
sampling `seeds` (`S` and keys' residual), a uniform pruned derivation table `d`, and running the
active honest tree gives the exact distribution of the pruned ROM game. -/
theorem evalDist_prunedRomGame (r : LeafRange)
    (main : leanXMSS.HashSig.PublicKey →
      OracleComp (leanXMSS.Generic.OracleWorld +
        (ActiveSigningRequest r →ₒ Option leanXMSS.Generic.Signature)) leanXMSS.Generic.Forgery) :
    ((simulateQ romImpl (prunedTaggedGame r main)).run' ∅) =ᵈ
      (do
        let d ← drawPrunedDerivations r
        let p ← (simulateQ randomOracle (prunedHonestRun d).withQueryLog).run ∅
        let seeds ← sampleSeeds
        (simulateQ romImpl (Seeded.gameRest (tableScheme d.rnd) (toModelAdversaryPruned r main)
          (prunedModelPublicKey d p.1) (prunedModelSecretKey r d p.1))).run'
            (overlay (progCachePruned r seeds.1 (d.withResidual seeds.2)) p.2)) := by
  have hfromSeed : ∀ seed : MasterSeed,
      ((simulateQ romImpl ((liftM (simulateQ tagHash (keygenRangeWithHash
          (m := OracleComp leanXMSS.Generic.SchemeHashSpec) r seed)) : OracleComp OracleWorld _) >>=
        fun keys ↦ prunedRealRest r main keys.1 keys.2)).run' ∅) =ᵈ
      (do
        let d ← drawPrunedDerivations r
        let p ← (simulateQ randomOracle (prunedHonestRun d).withQueryLog).run ∅
        (simulateQ romImpl (Seeded.gameRest (tableScheme d.rnd) (toModelAdversaryPruned r main)
          (prunedModelPublicKey d p.1) (prunedModelSecretKey r d p.1))).run'
            (overlay (progCachePruned r seed d) p.2)) := by
    intro seed
    refine (evalDist_presample_computation _ (liftM (prunedPreparation r seed) : OracleComp OracleWorld _)
      ∅).trans ?_
    rw [lift_hash_romImpl]
    refine ((run_prunedPreparation r seed).bind_left _).trans ?_
    simp only [bind_assoc, pure_bind]
    apply EvalDistEq.bind_right
    intro d
    rw [run_progCachePruned, bind_map_left]
    apply OracleComp.EvalDistEq.bind_congr_of_support
    intro p hp
    have h := prunedPrepared_of_mem r seed d p.1 _ (mem_support_progCachePruned hp)
    have herase : Erases (worldKnown (overlay (progCachePruned r seed d) p.2))
        ((liftM (simulateQ tagHash (keygenRangeWithHash
          (m := OracleComp leanXMSS.Generic.SchemeHashSpec) r seed)) : OracleComp OracleWorld _) >>=
          fun keys ↦ prunedRealRest r main keys.1 keys.2)
        (Seeded.gameRest (tableScheme d.rnd) (toModelAdversaryPruned r main)
          (prunedModelPublicKey d p.1) (prunedModelSecretKey r d p.1)) :=
      (erases_pure_of_resolves h.realKeygen).lift_hash.bind_known _ _ (h.erases_rest main)
    rw [StateT.run'_eq, StateT.run'_eq]
    exact ((herase.evalDist_run _ le_rfl).map _)
  have hreal : ((simulateQ romImpl (prunedTaggedGame r main)).run' ∅) =ᵈ
      (sampleMasterSeed >>= fun seed ↦ drawPrunedDerivations r >>= fun d ↦
        (simulateQ randomOracle (prunedHonestRun d).withQueryLog).run ∅ >>= fun p ↦
          (simulateQ romImpl (Seeded.gameRest (tableScheme d.rnd) (toModelAdversaryPruned r main)
            (prunedModelPublicKey d p.1) (prunedModelSecretKey r d p.1))).run'
              (overlay (progCachePruned r seed d) p.2)) := by
    rw [prunedTaggedGame_eq, show leanXMSS.HashSig.sampleMasterSeed = sampleMasterSeed from rfl,
      run'_lift_sample_bind]
    exact EvalDistEq.bind_right _ hfromSeed
  have hres : ∀ seed : MasterSeed,
      (drawPrunedDerivations r >>= fun d ↦
        (simulateQ randomOracle (prunedHonestRun d).withQueryLog).run ∅ >>= fun p ↦
          (simulateQ romImpl (Seeded.gameRest (tableScheme d.rnd) (toModelAdversaryPruned r main)
            (prunedModelPublicKey d p.1) (prunedModelSecretKey r d p.1))).run'
              (overlay (progCachePruned r seed d) p.2)) =ᵈ
      (drawPrunedDerivations r >>= fun d ↦ ($ᵗ Residual) >>= fun residual ↦
        (simulateQ randomOracle (prunedHonestRun d).withQueryLog).run ∅ >>= fun p ↦
          (simulateQ romImpl (Seeded.gameRest (tableScheme d.rnd) (toModelAdversaryPruned r main)
            (prunedModelPublicKey d p.1) (prunedModelSecretKey r d p.1))).run'
              (overlay (progCachePruned r seed (d.withResidual residual)) p.2)) := by
    intro seed
    refine (evalDist_drawPrunedDerivations_residual r _).trans (.of_eq ?_)
    refine bind_congr fun d ↦ bind_congr fun residual ↦ ?_
    simp only [prunedHonestRun_withResidual, prunedModelPublicKey_withResidual,
      prunedModelSecretKey_withResidual, PrunedDerivations.withResidual_rnd]
  have hswap : (sampleMasterSeed >>= fun seed ↦ drawPrunedDerivations r >>= fun d ↦
      ($ᵗ Residual) >>= fun residual ↦
        (simulateQ randomOracle (prunedHonestRun d).withQueryLog).run ∅ >>= fun p ↦
          (simulateQ romImpl (Seeded.gameRest (tableScheme d.rnd) (toModelAdversaryPruned r main)
            (prunedModelPublicKey d p.1) (prunedModelSecretKey r d p.1))).run'
              (overlay (progCachePruned r seed (d.withResidual residual)) p.2)) =ᵈ
      (drawPrunedDerivations r >>= fun d ↦
        (simulateQ randomOracle (prunedHonestRun d).withQueryLog).run ∅ >>= fun p ↦
          sampleSeeds >>= fun seeds ↦
            (simulateQ romImpl (Seeded.gameRest (tableScheme d.rnd) (toModelAdversaryPruned r main)
              (prunedModelPublicKey d p.1) (prunedModelSecretKey r d p.1))).run'
                (overlay (progCachePruned r seeds.1 (d.withResidual seeds.2)) p.2)) := by
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine EvalDistEq.bind_right _ fun d ↦ ?_
    refine (EvalDistEq.bind_right _ fun seed ↦ OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine EvalDistEq.bind_right _ fun p ↦ .of_eq ?_
    simp only [sampleSeeds, bind_assoc, pure_bind]
  exact hreal.trans ((EvalDistEq.bind_right _ hres).trans hswap)

end leanXMSS.Pruned
end
