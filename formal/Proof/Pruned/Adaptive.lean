module

public import Proof.Signing.Rom
public import Proof.Transfer.AdvBudget
public import Proof.Pruned.Generic

@[expose] public section

/-!
# Adaptive range choice in the random-oracle and random-permutation models

Turns any range-parametrized family of two-hash schemes `F : LeafRange → SchemeWithTwoHashes ...`
into an adaptive-range wrapper scheme `adaptScheme F` whose key generation is a single oracle query
`.inl r` (after arbitrary phase-1 queries to `π` / `π⁻¹`), and proves:

1. **ROM cache isolation (`romBoundAdv_adaptScheme`)**: if every static-`r` scheme `F r` has
   random-oracle bound `ε` (with `1 / 2^144 + ε n ≤ ε (n + 1)`), and all honest queries of
   `keygen` / `sign` / `verify` use the fresh 256-bit seed (`extractSeedBytes`) or fresh 144-bit
   public parameter (`extractParamBytes`), then `adaptScheme F` has the **exact same** ROM bound
   `ε` for `maxReq + 1` requests.
2. **RPM two-phase bridge (`wrapTwoPhase`, `prEvent_twoPhase_eq_adapt`)**: under every fixed
   permutation `σ`, running a two-phase RPM adversary `A` (choosing `r` before `sampleSeed` and
   `generateKeys seed r`) has the exact same winning probability as running `wrapTwoPhase A` in
   `SufCma.forgeryGame (adaptScheme F).overPermutation`.

This single module lifts both PR #16's static-`r` SUF-CMA bound (143 bits) and static-`r` signing
cost bound (`(q + 1) · 2^-144`) to adaptive range choice with zero loss.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Pruned.Adaptive

open leanXMSS.Model leanXMSS.Transfer leanXMSS.Transfer.SufCma
open leanXMSS.HashSig leanXMSS.Generic
open leanXMSS.Spec (LeafRange)
open leanXMSS.Spec.Gen (Hashes Cache roRun roRun_pure roRun_bind roRun_map roRun_query_inl
  roRun_query_inr roRun_le mem_support_of_roRun)

/-! ## Extracting seed and parameter bytes from honest hash inputs -/

/-- Extract the 32-byte seed from any 72-byte SHAKE256 input (`keys`, `secrets`, `surrogate`). -/
def extractSeedBytes (x : List UInt8) : Option (List UInt8) :=
  if x.length = 72 then some (x.drop 40) else none

/-- Extract the 18-byte public parameter `P` from any Keccak-256 input of `keygen`, `sign`, or
`verify` (all shapes have pairwise distinct byte lengths: `58, 76, 104, 118, 122, 1336`). -/
def extractParamBytes (x : List UInt8) : Option (List UInt8) :=
  match x.length with
  | 58 | 76 | 1336 => some (x.take 18)
  | 104 | 122 => some ((x.drop 18).take 18)
  | 118 => some ((x.drop 32).take 18)
  | _ => none

/-- The 18-byte public parameter derived from a SHAKE256 keys output. -/
def paramOfOut (out : XofOutput) : List UInt8 :=
  littleEndianBytes 18 (keyParameter (xofPrefix .keys out))

/-- Whether every query of a two-hash computation carries `seedBytes` (on SHAKE256) or `paramBytes`
(on Keccak-256). -/
def UsesSeedParam (seedBytes paramBytes : List UInt8) : Hashes.Domain → Prop
  | .inl x => extractParamBytes x = some paramBytes
  | .inr (x, _) => extractSeedBytes x = some seedBytes

theorem extractSeedBytes_append {a s : List UInt8} (ha : a.length = 40) (hs : s.length = 32) :
    extractSeedBytes (a ++ s) = some s := by
  unfold extractSeedBytes
  rw [List.length_append, ha, hs]
  simp [List.drop_left' ha]

theorem extractParamBytes_th {p a y : List UInt8} (hp : p.length = 18)
    (hlen : (p ++ a ++ y).length = 58 ∨ (p ++ a ++ y).length = 76 ∨ (p ++ a ++ y).length = 1336) :
    extractParamBytes (p ++ a ++ y) = some p := by
  unfold extractParamBytes
  have htake : (p ++ a ++ y).take 18 = p := by
    rw [List.append_assoc, List.take_left' hp]
  rcases hlen with h | h | h <;> (rw [h]; exact congrArg some htake)

theorem extractParamBytes_digest {r p rest : List UInt8} (hr : r.length = 18) (hp : p.length = 18)
    (hlen : (r ++ p ++ rest).length = 104 ∨ (r ++ p ++ rest).length = 122) :
    extractParamBytes (r ++ p ++ rest) = some p := by
  unfold extractParamBytes
  have htake : ((r ++ p ++ rest).drop 18).take 18 = p := by
    rw [List.append_assoc, List.drop_left' hr, List.take_left' hp]
  rcases hlen with h | h <;> (rw [h]; exact congrArg some htake)

theorem extractParamBytes_prf {prf p rest : List UInt8} (hprf : prf.length = 32)
    (hp : p.length = 18) (hlen : (prf ++ p ++ rest).length = 118) :
    extractParamBytes (prf ++ p ++ rest) = some p := by
  unfold extractParamBytes
  have htake : ((prf ++ p ++ rest).drop 32).take 18 = p := by
    rw [List.append_assoc, List.drop_left' hprf, List.take_left' hp]
  rw [hlen]
  exact congrArg some htake

theorem keyParameter_xofPrefix_keys (out : XofOutput) :
    keyParameter (xofPrefix .keys out) = keyParameter out := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hlt : i < 8 * XofRead.keys.bytes := by
    change i < 8 * 50; change i < 144 at hi; omega
  have hlt2 : i < 8 * xofBytes := by
    change i < 8 * 1296; change i < 144 at hi; omega
  simp only [keyParameter, xofPrefix, BitVec.getElem_extractLsb', Nat.zero_add]
  rw [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow]
  simp [hlt, hlt2, BitVec.testBit_toNat]

theorem paramOfOut_eq_le (out : XofOutput) :
    paramOfOut out = (Spec.le 50 (xofPrefix .keys out).toNat).take 18 := by
  have hle : paramOfOut out = Spec.le 18 (keyParameter (xofPrefix .keys out)).toNat :=
    Spec.littleEndianBytes_eq 18 (keyParameter (xofPrefix .keys out))
  rw [hle, Spec.take_le (by decide), keyParameter, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  refine List.ext_getElem (by simp [Spec.le_length]) fun i hi _ ↦ ?_
  have hi18 : i < 18 := by rwa [Spec.le_length] at hi
  simp only [Spec.le, List.getElem_map, List.getElem_range]
  apply UInt8.toNat_inj.mp
  simp only [Nat.toUInt8, UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]
  have hpow : 256 ^ i = 2 ^ (8 * i) := by
    rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]
  have hmod : 2 ^ 144 = 2 ^ (8 * i) * (2 ^ 8 * 2 ^ (144 - 8 * i - 8)) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [hpow]
  change ((xofPrefix .keys out).toNat % 2 ^ 144) / 2 ^ (8 * i) % 2 ^ 8 =
    (xofPrefix .keys out).toNat / 2 ^ (8 * i) % 2 ^ 8
  rw [hmod, Nat.mul_comm (2 ^ (8 * i)), Nat.mod_mul_left_div_self, Nat.mod_mul_right_mod]

/-! ## Uniformity bounds for pre-keygen seed and parameter collisions -/

/-- Whether a set of SHAKE256 inputs hits `seedBytes`. -/
def BadSeed (Sx : Finset (List UInt8)) (seedBytes : List UInt8) : Prop :=
  ∃ x ∈ Sx, extractSeedBytes x = some seedBytes

/-- Whether a set of Keccak-256 inputs hits `paramBytes`. -/
def BadParam (Sh : Finset (List UInt8)) (paramBytes : List UInt8) : Prop :=
  ∃ x ∈ Sh, extractParamBytes x = some paramBytes

theorem littleEndianBytes_inj (k : ℕ) : Function.Injective (littleEndianBytes k) := by
  intro a b hab
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hbyte : i / 8 < k := by omega
  have hbit : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have hget : (littleEndianBytes k a)[i / 8]'(by simp [littleEndianBytes, hbyte]) =
      (littleEndianBytes k b)[i / 8]'(by simp [littleEndianBytes, hbyte]) := by
    simp [hab]
  simp only [littleEndianBytes, List.getElem_ofFn] at hget
  have hbv := congrArg UInt8.toBitVec hget
  have hbit_eq := congrArg (fun v : BitVec 8 ↦ v[i % 8]) hbv
  simp only [BitVec.getElem_extractLsb', show 8 * (i / 8) + i % 8 = i by omega] at hbit_eq
  exact hbit_eq

theorem prEvent_uniform_eq_le {α β : Type} [Fintype α] [Nonempty α] [SampleableType α]
    [DecidableEq β] (f : α → β) (hf : Function.Injective f) (y : β) :
    Pr{let a ← ($ᵗ α : ProbComp α)}[f a = y] ≤ 1 / (Fintype.card α : ℝ≥0∞) := by
  classical
  have hcard : (Finset.univ.filter fun a : α ↦ f a = y).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb ↦
      hf ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  rw [prEvent_eq_tsum_ite, tsum_fintype]
  have hsum : ∑ a : α, (if f a = y then Pr{let x ← ($ᵗ α : ProbComp α)}[x = a] else 0) =
      ∑ a : α, if f a = y then (1 : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [SampleableType.prEvent_uniformSample_eq_singleton, one_div]
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc ((Finset.univ.filter fun a : α ↦ f a = y).card : ℝ≥0∞) * (1 / (Fintype.card α : ℝ≥0∞))
      ≤ 1 * (1 / (Fintype.card α : ℝ≥0∞)) := mul_le_mul' (by exact_mod_cast hcard) le_rfl
    _ = 1 / (Fintype.card α : ℝ≥0∞) := one_mul _

theorem prEvent_exists_finset_le {α ι : Type} (c : ProbComp α) (S : Finset ι)
    (P : ι → α → Prop) (b : ℝ≥0∞) (hb : ∀ i ∈ S, Pr{let a ← c}[P i a] ≤ b) :
    Pr{let a ← c}[∃ i ∈ S, P i a] ≤ (S.card : ℝ≥0∞) * b := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.card_empty, Nat.cast_zero,
      zero_mul]
    exact (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h ↦ h).le
  | insert x s hx ih =>
    have hsplit : Pr{let a ← c}[∃ i ∈ insert x s, P i a] ≤
        Pr{let a ← c}[P x a] + Pr{let a ← c}[∃ i ∈ s, P i a] := by
      refine (prEvent_mono_of_support _ _ _ fun a _ ha ↦ ?_).trans (prEvent_or_le _ _ _)
      obtain ⟨i, hi, hpi⟩ := ha
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact Or.inl hpi
      · exact Or.inr ⟨i, his, hpi⟩
    refine hsplit.trans ?_
    rw [Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm ((s.card : ℝ≥0∞) * b)]
    exact add_le_add (hb x (Finset.mem_insert_self x s))
      (ih fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))

theorem prEvent_badSeed_le {Seed : Type} [Fintype Seed] [Nonempty Seed] [SampleableType Seed]
    (hcard : Fintype.card Seed = 2 ^ 256) (seedBytes : Seed → List UInt8)
    (hinj : Function.Injective seedBytes) (Sx : Finset (List UInt8)) :
    Pr{let s ← ($ᵗ Seed : ProbComp Seed)}[BadSeed Sx (seedBytes s)] ≤
      (Sx.card : ℝ≥0∞) / 2 ^ 256 := by
  rw [div_eq_mul_inv, ← one_div]
  refine prEvent_exists_finset_le _ Sx (fun x s ↦ extractSeedBytes x = some (seedBytes s))
    (1 / 2 ^ 256) fun x _ ↦ ?_
  cases hx : extractSeedBytes x with
  | none =>
    simp only [reduceCtorEq]
    rw [prEvent_eq_zero_of_forall_mem_support ($ᵗ Seed : ProbComp Seed) _ fun _ _ h ↦ False.elim h]
    exact zero_le
  | some target =>
    have hle := prEvent_uniform_eq_le seedBytes hinj target
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at hle
    refine (prEvent_mono_of_support _ _ _ fun s _ hs ↦ ?_).trans hle
    exact (Option.some.inj hs).symm

/-- Splitting a bit vector into its high `n - k` bits and low `k` bits. -/
private def lowSplit (n k : ℕ) (hk : k ≤ n) : BitVec n ≃ BitVec (n - k) × BitVec k where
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
    refine Prod.ext (BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_) (BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_)
    · simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
      simp [hi, show ¬k + i < k by omega]
    · simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
      simp [hi]

/-- The low `k` bits of a uniform `n`-bit vector are uniform. -/
private theorem evalDist_lowBits (n k : ℕ) (hk : k ≤ n) :
    ((fun w : BitVec n ↦ w.extractLsb' 0 k) <$> ($ᵗ BitVec n)) =ᵈ ($ᵗ BitVec k) := by
  have h := SampleableType.map_uniformSample_evalDistEq_of_bijective (α := BitVec n)
    (lowSplit n k hk).bijective
  calc ((fun w : BitVec n ↦ w.extractLsb' 0 k) <$> ($ᵗ BitVec n))
      = Prod.snd <$> ((lowSplit n k hk) <$> ($ᵗ BitVec n)) := by
        simp only [Functor.map_map]; rfl
    _ =ᵈ Prod.snd <$> ($ᵗ (BitVec (n - k) × BitVec k)) := h.map Prod.snd
    _ =ᵈ ($ᵗ BitVec k) := by
        rw [SampleableType.uniformSample_prod_eq_bind]
        simp only [map_bind, map_pure, bind_pure]
        exact EvalDistEq.bind_const ($ᵗ BitVec (n - k)) ($ᵗ BitVec k)

theorem prEvent_keyParameter_eq_le (target : List UInt8) :
    Pr{let out ← ($ᵗ XofOutput : ProbComp XofOutput)}[paramOfOut out = target] ≤ 1 / 2 ^ 144 := by
  have heq : ∀ out : XofOutput,
      paramOfOut out = littleEndianBytes 18 ((out.extractLsb' 0 digestBits) : BitVec (8 * 18)) := by
    intro out
    rw [paramOfOut, keyParameter_xofPrefix_keys]
    rfl
  simp_rw [heq]
  have hdist : ((fun out : XofOutput ↦ out.extractLsb' 0 digestBits) <$>
      ($ᵗ XofOutput : ProbComp XofOutput)) =ᵈ ($ᵗ BitVec (8 * 18) : ProbComp (BitVec (8 * 18))) :=
    evalDist_lowBits (8 * xofBytes) digestBits (by decide)
  rw [← prEvent_map ($ᵗ XofOutput : ProbComp XofOutput)
      (fun out : XofOutput ↦ (out.extractLsb' 0 digestBits : BitVec (8 * 18)))
      (fun p ↦ littleEndianBytes 18 p = target), hdist.prEvent_eq]
  have hle := prEvent_uniform_eq_le (littleEndianBytes 18) (littleEndianBytes_inj 18) target
  rwa [show Fintype.card (BitVec (8 * 18)) = 2 ^ 144 from Fintype.card_bitVec (8 * 18),
    Nat.cast_pow, Nat.cast_ofNat] at hle

theorem prEvent_badParam_le (Sh : Finset (List UInt8)) :
    Pr{let out ← ($ᵗ XofOutput : ProbComp XofOutput)}[BadParam Sh (paramOfOut out)] ≤
      (Sh.card : ℝ≥0∞) / 2 ^ 144 := by
  rw [div_eq_mul_inv, ← one_div]
  refine prEvent_exists_finset_le _ Sh (fun x out ↦ extractParamBytes x = some (paramOfOut out))
    (1 / 2 ^ 144) fun x _ ↦ ?_
  cases hx : extractParamBytes x with
  | none =>
    simp only [reduceCtorEq]
    rw [prEvent_eq_zero_of_forall_mem_support ($ᵗ XofOutput : ProbComp XofOutput) _
      fun _ _ h ↦ False.elim h]
    exact zero_le
  | some target =>
    refine (prEvent_mono_of_support _ _ _ fun out _ hout ↦ ?_).trans
      (prEvent_keyParameter_eq_le target)
    exact (Option.some.inj hout).symm

/-! ## Cache merging and deterministic replay -/

/-- Overlay `base` on top of `c`: entries present in `base` take precedence. -/
def mergeCache (base c : Cache) : Cache :=
  QueryCache.ofFn fun t ↦ match base t with
    | some y => some y
    | none => c t

theorem mergeCache_empty (base : Cache) : mergeCache base ∅ = base := by
  cases base with
  | mk f =>
    apply congrArg QueryCache.mk
    funext t
    change (match f t with | some y => some y | none => none) = f t
    cases f t <;> rfl

theorem mergeCache_of_some {base c : Cache} {t : (RoSpec HashOutput XofOutput).Domain}
    {y : (RoSpec HashOutput XofOutput).Range t} (h : base t = some y) :
    mergeCache base c t = some y := by
  simp [mergeCache, h]

theorem mergeCache_of_none {base c : Cache} {t : (RoSpec HashOutput XofOutput).Domain}
    (h : base t = none) : mergeCache base c t = c t := by
  simp [mergeCache, h]

theorem cacheQuery_mergeCache {base c : Cache} {t : (RoSpec HashOutput XofOutput).Domain}
    (h : base t = none) (u : (RoSpec HashOutput XofOutput).Range t) :
    (mergeCache base c).cacheQuery t u = mergeCache base (c.cacheQuery t u) := by
  apply QueryCache.ext
  intro s
  by_cases hs : s = t
  · subst hs
    rw [QueryCache.cacheQuery_self, mergeCache_of_none h, QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ hs]
    cases hb : base s with
    | some y => rw [mergeCache_of_some hb, mergeCache_of_some hb]
    | none => rw [mergeCache_of_none hb, mergeCache_of_none hb, QueryCache.cacheQuery_of_ne _ _ hs]

/-- A two-hash query is outside the domain of `base`. -/
def OffCache (base : Cache) : Hashes.Domain → Prop
  | .inl x => base (.inl x) = none
  | .inr (x, _) => base (.inr x) = none

/-- Any two-hash computation whose queries all lie outside `base` commutes with `mergeCache base`. -/
theorem roRun_mergeCache {α : Type} (base : Cache) (Y : OracleComp Hashes α)
    (hY : AllQueriesSatisfy Y (OffCache base)) (c : Cache) :
    roRun Y (mergeCache base c) = Prod.map id (mergeCache base) <$> roRun Y c := by
  induction Y using OracleComp.inductionOn generalizing c with
  | pure a => simp [roRun_pure]
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hY
    rcases t with x | ⟨x, r⟩
    · rw [roRun_bind, roRun_bind, roRun_query_inl, roRun_query_inl, map_bind]
      have hnone : base (.inl x) = none := hY.1
      cases hc : c (.inl x) with
      | some u =>
        rw [roStep_of_some (by rw [mergeCache_of_none hnone, hc]), roStep_of_some hc,
          pure_bind, pure_bind]
        exact ih u (hY.2 u) c
      | none =>
        rw [roStep_of_none (by rw [mergeCache_of_none hnone, hc]), roStep_of_none hc]
        simp only [bind_assoc, pure_bind]
        refine bind_congr fun u ↦ ?_
        rw [cacheQuery_mergeCache hnone u]
        exact ih u (hY.2 u) (c.cacheQuery (.inl x) u)
    · rw [roRun_bind, roRun_bind, roRun_query_inr, roRun_query_inr, map_bind]
      have hnone : base (.inr x) = none := hY.1
      cases hc : c (.inr x) with
      | some u =>
        rw [roStep_of_some (by rw [mergeCache_of_none hnone, hc]), roStep_of_some hc]
        simp only [map_pure, pure_bind]
        exact ih (xofPrefix r u) (hY.2 _) c
      | none =>
        rw [roStep_of_none (by rw [mergeCache_of_none hnone, hc]), roStep_of_none hc]
        simp only [map_bind, map_pure, bind_assoc, pure_bind]
        refine bind_congr fun u ↦ ?_
        rw [cacheQuery_mergeCache hnone u]
        exact ih (xofPrefix r u) (hY.2 _) (c.cacheQuery (.inr x) u)

/-- A deterministic two-hash computation re-run from any larger cache returns the exact same output
and leaves the cache unchanged. -/
theorem roRun_replay {α : Type} (Y : OracleComp Hashes α) (c₁ c₂ c₃ : Cache) (a : α)
    (h : (a, c₂) ∈ support (roRun Y c₁)) (hle : c₂ ≤ c₃) :
    roRun Y c₃ = pure (a, c₃) := by
  induction Y using OracleComp.inductionOn generalizing c₁ with
  | pure x =>
    rw [roRun_pure, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact roRun_pure a c₃
  | query_bind t k ih =>
    rcases t with x | ⟨x, r⟩
    · rw [roRun_bind, roRun_query_inl, mem_support_bind_iff] at h
      obtain ⟨⟨u, c'⟩, hu, hk⟩ := h
      obtain ⟨-, hcached⟩ := le_of_mem_support_roStep (.inl x) c₁ hu
      have hc'2 : c' ≤ c₂ := roRun_le hk
      have hc3 : c₃ (.inl x) = some u := hle (hc'2 hcached)
      rw [roRun_bind, roRun_query_inl, roStep_of_some hc3, pure_bind]
      exact ih u c' hk
    · rw [roRun_bind, roRun_query_inr, mem_support_bind_iff] at h
      obtain ⟨⟨v, c'⟩, hv, hk⟩ := h
      rw [support_map] at hv
      obtain ⟨⟨u, c''⟩, hu, hEq⟩ := hv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      obtain ⟨-, hcached⟩ := le_of_mem_support_roStep (.inr x) c₁ hu
      have hc'2 : c'' ≤ c₂ := roRun_le hk
      have hc3 : c₃ (.inr x) = some u := hle (hc'2 hcached)
      rw [roRun_bind, roRun_query_inr, roStep_of_some hc3, map_pure, pure_bind]
      exact ih (xofPrefix r u) c'' hk

theorem roRun_world_step {α : Type} (c : Cache) (t : (World HashOutput XofOutput).Domain)
    (k : (World HashOutput XofOutput).Range t → OracleComp (World HashOutput XofOutput) α) :
    (simulateQ (RoSpec HashOutput XofOutput).romImpl
      (liftM ((World HashOutput XofOutput).query t) >>= k)).run c =
    ((RoSpec HashOutput XofOutput).romImpl t).run c >>= fun r ↦
      (simulateQ (RoSpec HashOutput XofOutput).romImpl (k r.1)).run r.2 := by
  simp [simulateQ_bind, StateT.run_bind]

/-! ## The adaptive-range wrapper scheme -/

section AdaptScheme

variable {Seed PK SK Req Resp Forg : Type}

/-- Whether every entry in `rest` is a phase-2 signing query for range `r`. -/
def allPhase2For {PK Req Resp : Type} (r : LeafRange) :
    QueryLog (LeafRange ⊕ (LeafRange × Req) →ₒ PK ⊕ Resp) → Bool
  | [] => true
  | ⟨.inr (r', _), .inr _⟩ :: tl => decide (r' = r) && allPhase2For r tl
  | _ :: _ => false

theorem allPhase2For_map {PK Req Resp : Type} (r : LeafRange) (rest : List (Req × Resp)) :
    allPhase2For (PK := PK) r
      (rest.map fun e ↦ (⟨.inr (r, e.1), .inr e.2⟩ : (_ : LeafRange ⊕ (LeafRange × Req)) × (PK ⊕ Resp))) =
      true := by
  induction rest with
  | nil => rfl
  | cons e tl ih => simp [allPhase2For, ih]

theorem allPhase2For_append_inl {PK Req Resp : Type} (r r' : LeafRange)
    (l₁ l₂ : QueryLog (LeafRange ⊕ (LeafRange × Req) →ₒ PK ⊕ Resp)) (resp : PK ⊕ Resp) :
    allPhase2For r (l₁ ++ ⟨.inl r', resp⟩ :: l₂) = false := by
  induction l₁ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨req, ans⟩
    rcases req with r0 | ⟨r0, rq⟩ <;> rcases ans with pk0 | rp0 <;>
      simp [allPhase2For, ih]

theorem allPhase2For_append_inr_ne {PK Req Resp : Type} {r r' : LeafRange} (hne : r' ≠ r)
    (req : Req) (l₁ l₂ : QueryLog (LeafRange ⊕ (LeafRange × Req) →ₒ PK ⊕ Resp)) (resp : PK ⊕ Resp) :
    allPhase2For r (l₁ ++ ⟨.inr (r', req), resp⟩ :: l₂) = false := by
  induction l₁ with
  | nil =>
    cases resp <;> simp [allPhase2For, hne]
  | cons hd tl ih =>
    rcases hd with ⟨rq0, ans⟩
    rcases rq0 with r0 | ⟨r0, rq⟩ <;> rcases ans with pk0 | rp0 <;>
      simp [allPhase2For, ih]

/-- Extract the phase-2 `(req, resp)` log entries from an `adaptScheme` log. -/
def filterPhase2Log {PK Req Resp : Type} :
    QueryLog (LeafRange ⊕ (LeafRange × Req) →ₒ PK ⊕ Resp) → QueryLog (Req →ₒ Resp) :=
  List.filterMap fun e ↦
    match e with
    | ⟨.inr (_, req), .inr resp⟩ => some ⟨req, resp⟩
    | _ => none

theorem filterPhase2Log_map_prod {PK Req Resp : Type} (r : LeafRange) (rest : List (Req × Resp)) :
    filterPhase2Log (PK := PK)
      (rest.map fun e ↦ (⟨.inr (r, e.1), .inr e.2⟩ : (_ : LeafRange ⊕ (LeafRange × Req)) × (PK ⊕ Resp))) =
      rest.map fun e ↦ ⟨e.1, e.2⟩ := by
  induction rest with
  | nil => rfl
  | cons e tl ih => simp only [List.map_cons, filterPhase2Log]; exact congrArg _ ih

theorem filterPhase2Log_map_log {PK Req Resp : Type} (r : LeafRange) (L : QueryLog (Req →ₒ Resp)) :
    filterPhase2Log (PK := PK)
      (L.map fun e ↦ (⟨.inr (r, e.1), .inr e.2⟩ : (_ : LeafRange ⊕ (LeafRange × Req)) × (PK ⊕ Resp))) =
      L := by
  induction L with
  | nil => rfl
  | cons e tl ih =>
    rcases e with ⟨req, resp⟩
    simp only [List.map_cons, filterPhase2Log]
    exact congrArg _ ih

/-- The adaptive-range wrapper scheme: key generation is deferred to the first oracle request
`.inl r`, while subsequent `.inr (r, req)` requests recompute `(pk, sk)` and answer `sign sk req`.
`win` enforces that the log starts with `⟨.inl r, .inl pk⟩` for the forgery's `(r, pk)` and all
subsequent entries are `.inr (r, req)` for that same `r`. -/
noncomputable def adaptScheme [DecidableEq PK]
    (F : LeafRange → SchemeWithTwoHashes HashOutput XofOutput XofRead Seed PK SK Req Resp Forg)
    (sample : ProbComp Seed) :
    SchemeWithTwoHashes HashOutput XofOutput XofRead Seed Unit Seed
      (LeafRange ⊕ (LeafRange × Req)) (PK ⊕ Resp) (LeafRange × PK × Forg) where
  sample := sample
  keygen seed := pure ((), seed)
  sign seed
    | .inl r => (fun ks ↦ Sum.inl ks.1) <$> (F r).keygen seed
    | .inr (r, req) => do
        let (_, sk) ← (F r).keygen seed
        Sum.inr <$> (F r).sign sk req
  verify _ f := (F f.1).verify f.2.1 f.2.2
  win log f :=
    match log with
    | ⟨.inl r, .inl pk⟩ :: rest =>
        decide (r = f.1 ∧ pk = f.2.1) && allPhase2For r rest &&
        (F r).win (filterPhase2Log rest) f.2.2
    | _ => false

/-- Hypotheses on a range-parametrized family of two-hash schemes for adaptive-range ROM lifting. -/
structure AdaptFamily
    (F : LeafRange → SchemeWithTwoHashes HashOutput XofOutput XofRead Seed PK SK Req Resp Forg)
    [Fintype Seed] [Nonempty Seed] [SampleableType Seed] where
  hcard : Fintype.card Seed = 2 ^ 256
  seedBytes : Seed → List UInt8
  seedBytes_inj : Function.Injective seedBytes
  hsample : ∀ r, (F r).sample = ($ᵗ Seed : ProbComp Seed)
  keysIn : LeafRange → Seed → List UInt8
  hkeysIn : ∀ r s, extractSeedBytes (keysIn r s) = some (seedBytes s)
  keygenRest : LeafRange → Seed → XofOutput → OracleComp Hashes (PK × SK)
  hkeygen : ∀ r s, (F r).keygen s =
    (liftM (Hashes.query (.inr (keysIn r s, .keys))) : OracleComp Hashes XofOutput) >>=
      keygenRest r s
  hrest_q : ∀ r s out,
    AllQueriesSatisfy (keygenRest r s out) (UsesSeedParam (seedBytes s) (paramOfOut out))
  hsign_q : ∀ r s out pk sk, (pk, sk) ∈ support (keygenRest r s out) → ∀ req,
    AllQueriesSatisfy ((F r).sign sk req) (UsesSeedParam (seedBytes s) (paramOfOut out))
  hverify_q : ∀ r s out pk sk, (pk, sk) ∈ support (keygenRest r s out) → ∀ f,
    AllQueriesSatisfy ((F r).verify pk f) (UsesSeedParam (seedBytes s) (paramOfOut out))

/-! ## Static adversary simulating phase 2 with pre-keygen cache `base` -/

abbrev AdaptReq (Req : Type) := LeafRange ⊕ (LeafRange × Req)
abbrev AdaptResp (PK Resp : Type) := PK ⊕ Resp
abbrev AdaptForg (PK Forg : Type) := LeafRange × PK × Forg

/-- Translate any phase-2 computation of `adaptScheme` into a static-`r` ROM computation: answers
hash queries in `base` directly from `base` (0 oracle queries), forwards other hash queries,
forwards `.inr (r, req)` signing queries, and aborts with `default` on any malformed request. -/
noncomputable def staticAdvBody [Inhabited Forg] (base : Cache) (r : LeafRange)
    (oa : OracleComp (World HashOutput XofOutput + (AdaptReq Req →ₒ AdaptResp PK Resp))
      (AdaptForg PK Forg)) :
    OracleComp (World HashOutput XofOutput + (Req →ₒ Resp)) Forg :=
  OracleComp.construct (fun f ↦ pure f.2.2)
    (fun (t : (World HashOutput XofOutput + (AdaptReq Req →ₒ AdaptResp PK Resp)).Domain) _ rec ↦
      match t with
      | .inl (.inl n) =>
          liftM ((World HashOutput XofOutput + (Req →ₒ Resp)).query (.inl (.inl n))) >>= rec
      | .inl (.inr hq) =>
          match base hq with
          | some y => rec y
          | none =>
              liftM ((World HashOutput XofOutput + (Req →ₒ Resp)).query (.inl (.inr hq))) >>= rec
      | .inr (.inl _) => pure default
      | .inr (.inr (r', req)) =>
          if r' = r then
            liftM ((World HashOutput XofOutput + (Req →ₒ Resp)).query (.inr req)) >>=
              fun resp ↦ rec (.inr resp)
          else pure default)
    oa

/-- Translate a phase-2 continuation of `adaptScheme` into a static-`r` ROM adversary. -/
noncomputable def staticAdv [Inhabited Forg] (base : Cache) (r : LeafRange)
    (cont : AdaptResp PK Resp →
      OracleComp (World HashOutput XofOutput + (AdaptReq Req →ₒ AdaptResp PK Resp))
        (AdaptForg PK Forg)) :
    PK → OracleComp (World HashOutput XofOutput + (Req →ₒ Resp)) Forg :=
  fun pk ↦ staticAdvBody base r (cont (.inl pk))

theorem staticAdvBody_hashCost [Inhabited Forg] (base : Cache) (r : LeafRange)
    (oa : OracleComp (World HashOutput XofOutput + (AdaptReq Req →ₒ AdaptResp PK Resp))
      (AdaptForg PK Forg)) (b : ℕ) (hb : QueryCostAtMost oa advHashCalls b) :
    QueryCostAtMost (staticAdvBody base r oa) advHashCalls b := by
  induction oa using OracleComp.inductionOn generalizing b with
  | pure f => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at hb
    unfold staticAdvBody
    rw [OracleComp.construct_query_bind]
    rcases t with (n | hq) | (r' | ⟨r', req⟩)
    · rw [isWeightBound_query_bind_iff]
      exact ⟨Nat.zero_le _, fun u ↦ ih u _ (hb.2 u)⟩
    · dsimp only
      cases hbase : base hq with
      | some y => exact (ih y _ (hb.2 y)).mono (Nat.sub_le _ _)
      | none =>
        rw [isWeightBound_query_bind_iff]
        exact ⟨hb.1, fun u ↦ ih u _ (hb.2 u)⟩
    · exact isWeightBound_pure _ _ _
    · dsimp only
      split_ifs
      · rw [isWeightBound_query_bind_iff]
        exact ⟨Nat.zero_le _, fun u ↦ ih (.inr u) _ (hb.2 (.inr u))⟩
      · exact isWeightBound_pure _ _ _

theorem staticAdv_hashCost [Inhabited Forg] (base : Cache) (r : LeafRange)
    (cont : AdaptResp PK Resp →
      OracleComp (World HashOutput XofOutput + (AdaptReq Req →ₒ AdaptResp PK Resp))
        (AdaptForg PK Forg))
    (q : ℕ) (hq : ∀ resp, QueryCostAtMost (cont resp) advHashCalls q) (pk : PK) :
    QueryCostAtMost (staticAdv base r cont pk) advHashCalls q :=
  staticAdvBody_hashCost base r (cont (.inl pk)) q (hq (.inl pk))

theorem staticAdvBody_reqCost [Inhabited Forg] (base : Cache) (r : LeafRange)
    (oa : OracleComp (World HashOutput XofOutput + (AdaptReq Req →ₒ AdaptResp PK Resp))
      (AdaptForg PK Forg)) (b : ℕ) (hb : QueryCostAtMost oa requestCalls b) :
    QueryCostAtMost (staticAdvBody base r oa) requestCalls b := by
  induction oa using OracleComp.inductionOn generalizing b with
  | pure f => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at hb
    unfold staticAdvBody
    rw [OracleComp.construct_query_bind]
    rcases t with (n | hq) | (r' | ⟨r', req⟩)
    · rw [isWeightBound_query_bind_iff]
      exact ⟨Nat.zero_le _, fun u ↦ ih u _ (hb.2 u)⟩
    · dsimp only
      cases hbase : base hq with
      | some y => exact (ih y _ (hb.2 y)).mono (Nat.sub_le _ _)
      | none =>
        rw [isWeightBound_query_bind_iff]
        exact ⟨Nat.zero_le _, fun u ↦ ih u _ (hb.2 u)⟩
    · exact isWeightBound_pure _ _ _
    · dsimp only
      split_ifs
      · rw [isWeightBound_query_bind_iff]
        exact ⟨hb.1, fun u ↦ ih (.inr u) _ (hb.2 (.inr u))⟩
      · exact isWeightBound_pure _ _ _

theorem staticAdv_reqCost [Inhabited Forg] (base : Cache) (r : LeafRange)
    (cont : AdaptResp PK Resp →
      OracleComp (World HashOutput XofOutput + (AdaptReq Req →ₒ AdaptResp PK Resp))
        (AdaptForg PK Forg))
    (m : ℕ) (hm : ∀ resp, QueryCostAtMost (cont resp) requestCalls m) (pk : PK) :
    QueryCostAtMost (staticAdv base r cont pk) requestCalls m :=
  staticAdvBody_reqCost base r (cont (.inl pk)) m (hm (.inl pk))

/-! ## Phase-2 coupling under `¬BadSeed ∧ ¬BadParam` -/

/-- Run a ROM phase of a scheme from an initial cache `c` and initial log `log`, then verify. -/
noncomputable def runRomPhase {R₁ R₂ K Seed' PK' SK' Req' Resp' F' : Type}
    [SampleableType R₁] [SampleableType R₂] (cut : K → R₂ → R₂)
    (S : SchemeWithTwoHashes R₁ R₂ K Seed' PK' SK' Req' Resp' F')
    (pk : PK') (sk : SK')
    (oa : OracleComp (World R₁ R₂ + (Req' →ₒ Resp')) F')
    (log : QueryLog (Req' →ₒ Resp')) (c : QueryCache (RoSpec R₁ R₂)) : ProbComp Bool :=
  (simulateQ (RoSpec R₁ R₂).romImpl (do
    let (forgery, log') ← (simulateQ (QueryImpl.ofLift (World R₁ R₂)
      (WriterT (QueryLog (Req' →ₒ Resp')) (OracleComp (World R₁ R₂))) +
        signingOracle cut S sk) oa).run
    let v ← simulateQ (hashW cut) (S.verify pk forgery)
    pure (S.win (log ++ log') forgery && v))).run' c

theorem runRomPhase_pure {R₁ R₂ K Seed' PK' SK' Req' Resp' F' : Type}
    [SampleableType R₁] [SampleableType R₂] (cut : K → R₂ → R₂)
    (S : SchemeWithTwoHashes R₁ R₂ K Seed' PK' SK' Req' Resp' F')
    (pk : PK') (sk : SK') (f : F') (log : QueryLog (Req' →ₒ Resp'))
    (c : QueryCache (RoSpec R₁ R₂)) :
    runRomPhase cut S pk sk (pure f) log c =
      (fun z ↦ S.win log f && z.1) <$>
        (simulateQ (RoSpec R₁ R₂).romImpl (simulateQ (hashW cut) (S.verify pk f))).run c := by
  simp [runRomPhase, StateT.run'_eq]

theorem runRomPhase_query_inl {R₁ R₂ K Seed' PK' SK' Req' Resp' F' : Type}
    [SampleableType R₁] [SampleableType R₂] (cut : K → R₂ → R₂)
    (S : SchemeWithTwoHashes R₁ R₂ K Seed' PK' SK' Req' Resp' F')
    (pk : PK') (sk : SK') (t : (World R₁ R₂).Domain)
    (k : (World R₁ R₂).Range t → OracleComp (World R₁ R₂ + (Req' →ₒ Resp')) F')
    (log : QueryLog (Req' →ₒ Resp')) (c : QueryCache (RoSpec R₁ R₂)) :
    runRomPhase cut S pk sk
      (liftM ((World R₁ R₂ + (Req' →ₒ Resp')).query (.inl t)) >>= k) log c =
      ((RoSpec R₁ R₂).romImpl t).run c >>= fun r ↦
        runRomPhase cut S pk sk (k r.1) log r.2 := by
  have hstep : (simulateQ (QueryImpl.ofLift (World R₁ R₂)
      (WriterT (QueryLog (Req' →ₒ Resp')) (OracleComp (World R₁ R₂))) +
        signingOracle cut S sk)
      (liftM ((World R₁ R₂ + (Req' →ₒ Resp')).query (.inl t)) >>= k)).run =
      liftM ((World R₁ R₂).query t) >>= fun u ↦
        (simulateQ (QueryImpl.ofLift (World R₁ R₂)
          (WriterT (QueryLog (Req' →ₒ Resp')) (OracleComp (World R₁ R₂))) +
            signingOracle cut S sk) (k u)).run := by
    have h1 : (liftM ((World R₁ R₂).query t) :
        WriterT (QueryLog (Req' →ₒ Resp')) (OracleComp (World R₁ R₂)) _).run =
        (fun u ↦ (u, [])) <$> (liftM ((World R₁ R₂).query t) : OracleComp (World R₁ R₂) _) := rfl
    simp [simulateQ_bind, h1]
  unfold runRomPhase
  rw [hstep, bind_assoc, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind,
    simulateQ_spec_query]
  refine bind_congr fun r ↦ ?_
  rw [StateT.run'_eq]

theorem runRomPhase_query_inr {R₁ R₂ K Seed' PK' SK' Req' Resp' F' : Type}
    [SampleableType R₁] [SampleableType R₂] (cut : K → R₂ → R₂)
    (S : SchemeWithTwoHashes R₁ R₂ K Seed' PK' SK' Req' Resp' F')
    (pk : PK') (sk : SK') (req : Req')
    (k : Resp' → OracleComp (World R₁ R₂ + (Req' →ₒ Resp')) F')
    (log : QueryLog (Req' →ₒ Resp')) (c : QueryCache (RoSpec R₁ R₂)) :
    runRomPhase cut S pk sk
      (liftM ((World R₁ R₂ + (Req' →ₒ Resp')).query (.inr req)) >>= k) log c =
      (simulateQ (RoSpec R₁ R₂).romImpl (simulateQ (hashW cut) (S.sign sk req))).run c >>= fun r ↦
        runRomPhase cut S pk sk (k r.1) (log ++ [⟨req, r.1⟩]) r.2 := by
  have hstep : (simulateQ (QueryImpl.ofLift (World R₁ R₂)
      (WriterT (QueryLog (Req' →ₒ Resp')) (OracleComp (World R₁ R₂))) +
        signingOracle cut S sk)
      (liftM ((World R₁ R₂ + (Req' →ₒ Resp')).query (.inr req)) >>= k)).run =
      simulateQ (hashW cut) (S.sign sk req) >>= fun u ↦
        (fun z ↦ (z.1, (⟨req, u⟩ : (_ : Req') × Resp') :: z.2)) <$>
          (simulateQ (QueryImpl.ofLift (World R₁ R₂)
            (WriterT (QueryLog (Req' →ₒ Resp')) (OracleComp (World R₁ R₂))) +
              signingOracle cut S sk) (k u)).run := by
    simp [simulateQ_bind, signingOracle]
  unfold runRomPhase
  rw [hstep, bind_assoc, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  refine bind_congr fun r ↦ ?_
  rw [StateT.run'_eq]
  simp only [bind_map_left, List.append_assoc, List.cons_append, List.nil_append]

theorem runRomPhase_adapt_badLog [DecidableEq PK]
    (F : LeafRange → SchemeWithTwoHashes HashOutput XofOutput XofRead Seed PK SK Req Resp Forg)
    (sample : ProbComp Seed) (seed : Seed)
    (oa : OracleComp (World HashOutput XofOutput + (AdaptReq Req →ₒ AdaptResp PK Resp))
      (AdaptForg PK Forg))
    (log : QueryLog (AdaptReq Req →ₒ AdaptResp PK Resp))
    (hbad : ∀ f : AdaptForg PK Forg, ∀ rest, (adaptScheme F sample).win (log ++ rest) f = false)
    (c : Cache) :
    Pr{let b ← runRomPhase xofPrefix (adaptScheme F sample) () seed oa log c}[b = true] = 0 := by
  unfold runRomPhase
  rw [StateT.run'_eq, prEvent_map]
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun o ho ↦ ?_
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure, StateT.run_pure,
    support_pure, Set.mem_singleton_iff] at ho
  obtain ⟨z, -, v, -, rfl⟩ := ho
  simp [hbad z.1.1 z.1.2]

theorem prEvent_phase2_le_static [DecidableEq PK] [Inhabited Forg]
    (F : LeafRange → SchemeWithTwoHashes HashOutput XofOutput XofRead Seed PK SK Req Resp Forg)
    (sample : ProbComp Seed) (base : Cache) (r : LeafRange) (seed : Seed)
    (pk : PK) (sk : SK) (c₂ : Cache)
    (hkg_cached : ∀ c₃ : Cache, c₂ ≤ c₃ → roRun ((F r).keygen seed) c₃ = pure ((pk, sk), c₃))
    (hsign_off : ∀ req, AllQueriesSatisfy ((F r).sign sk req) (OffCache base))
    (hver_off : ∀ f, AllQueriesSatisfy ((F r).verify pk f) (OffCache base))
    (oa : OracleComp (World HashOutput XofOutput + (AdaptReq Req →ₒ AdaptResp PK Resp))
      (AdaptForg PK Forg))
    (rest : List (Req × Resp)) (c : Cache) (hc₂ : c₂ ≤ mergeCache base c) :
    Pr{let b ← runRomPhase xofPrefix (adaptScheme F sample) () seed oa
        (⟨.inl r, .inl pk⟩ :: rest.map fun e ↦ ⟨.inr (r, e.1), .inr e.2⟩) (mergeCache base c)}[
        b = true] ≤
      Pr{let b ← runRomPhase xofPrefix (F r) pk sk (staticAdvBody base r oa)
          (rest.map fun e ↦ ⟨e.1, e.2⟩) c}[b = true] := by
  induction oa using OracleComp.inductionOn generalizing rest c with
  | pure f =>
    rcases f with ⟨rf, pkf, ff⟩
    unfold staticAdvBody
    rw [OracleComp.construct_pure, runRomPhase_pure, runRomPhase_pure]
    by_cases hmatch : r = rf ∧ pk = pkf
    · obtain ⟨rfl, rfl⟩ := hmatch
      have hwin : (adaptScheme F sample).win
          (⟨.inl r, .inl pk⟩ :: rest.map fun e ↦ ⟨.inr (r, e.1), .inr e.2⟩) (r, pk, ff) =
          (F r).win (rest.map fun e ↦ ⟨e.1, e.2⟩) ff := by
        simp only [adaptScheme, and_self, decide_true, allPhase2For_map, filterPhase2Log_map_prod,
          Bool.true_and]
      have hver : (simulateQ (RoSpec HashOutput XofOutput).romImpl
          (simulateQ (hashW xofPrefix) ((adaptScheme F sample).verify () (r, pk, ff)))).run
            (mergeCache base c) =
          Prod.map id (mergeCache base) <$>
            (simulateQ (RoSpec HashOutput XofOutput).romImpl
              (simulateQ (hashW xofPrefix) ((F r).verify pk ff))).run c :=
        roRun_mergeCache base ((F r).verify pk ff) (hver_off ff) c
      rw [hwin, hver, Functor.map_map, prEvent_map, prEvent_map]
      exact le_rfl
    · have hfalse : (adaptScheme F sample).win
          (⟨.inl r, .inl pk⟩ :: rest.map fun e ↦ ⟨.inr (r, e.1), .inr e.2⟩) (rf, pkf, ff) = false := by
        simp only [adaptScheme, decide_eq_false hmatch, Bool.false_and]
      rw [hfalse]
      simp only [Bool.false_and, prEvent_map, Bool.false_eq_true]
      exact (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h ↦ False.elim h).le.trans bot_le
  | query_bind t k ih =>
    unfold staticAdvBody
    rw [OracleComp.construct_query_bind]
    rcases t with (n | hq) | (r' | ⟨r', req⟩)
    · rw [runRomPhase_query_inl, runRomPhase_query_inl]
      have hcoin : ∀ c' : Cache,
          ((RoSpec HashOutput XofOutput).romImpl (.inl n)).run c' =
          (fun u ↦ (u, c')) <$> ($ᵗ Fin (n + 1) : ProbComp (Fin (n + 1))) := fun _ ↦ rfl
      rw [hcoin, hcoin, bind_map_left, bind_map_left]
      exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun u ↦ ih u rest c hc₂
    · rw [runRomPhase_query_inl]
      dsimp only
      cases hb : base hq with
      | some y =>
        rw [romImpl_inr_run, roStep_of_some (mergeCache_of_some hb), pure_bind]
        exact ih y rest c hc₂
      | none =>
        rw [runRomPhase_query_inl, romImpl_inr_run, romImpl_inr_run]
        cases hc : c hq with
        | some u =>
          rw [roStep_of_some (by rw [mergeCache_of_none hb, hc]), roStep_of_some hc,
            pure_bind, pure_bind]
          exact ih u rest c hc₂
        | none =>
          rw [roStep_of_none (by rw [mergeCache_of_none hb, hc]), roStep_of_none hc]
          simp only [bind_assoc, pure_bind]
          refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun u ↦ ?_
          rw [cacheQuery_mergeCache hb u]
          have hle' : mergeCache base c ≤ mergeCache base (c.cacheQuery hq u) := by
            rw [← cacheQuery_mergeCache hb u]
            exact QueryCache.le_cacheQuery _ (by rw [mergeCache_of_none hb, hc])
          exact ih u rest (c.cacheQuery hq u) (hc₂.trans hle')
    · rw [runRomPhase_query_inr]
      refine (prEvent_bind_le_of_forall_le_of_support _ _ _ fun resp _ ↦ ?_).trans bot_le
      refine (runRomPhase_adapt_badLog F sample seed (k resp.1) _ (fun f tail ↦ ?_) resp.2).le
      simp only [List.cons_append, List.append_assoc, adaptScheme,
        allPhase2For_append_inl, Bool.and_false, Bool.false_and]
    · dsimp only
      by_cases hr' : r' = r
      · rcases hr'.symm with rfl
        rw [ite_eq_left rfl, runRomPhase_query_inr, runRomPhase_query_inr]
        have hsign_eq : (simulateQ (RoSpec HashOutput XofOutput).romImpl
            (simulateQ (hashW xofPrefix) ((adaptScheme F sample).sign seed (.inr (r, req))))).run
              (mergeCache base c) =
            (fun z ↦ (Sum.inr z.1, mergeCache base z.2)) <$>
              (simulateQ (RoSpec HashOutput XofOutput).romImpl
                (simulateQ (hashW xofPrefix) ((F r).sign sk req))).run c := by
          change roRun ((F r).keygen seed >>= fun ks ↦ Sum.inr <$> (F r).sign ks.2 req)
            (mergeCache base c) = _
          rw [roRun_bind, hkg_cached _ hc₂, pure_bind, roRun_map,
            roRun_mergeCache base ((F r).sign sk req) (hsign_off req) c, Functor.map_map]
          rfl
        rw [hsign_eq, bind_map_left]
        refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun z hz ↦ ?_
        have hle' : mergeCache base c ≤ mergeCache base z.2 := by
          have hzle : c ≤ z.2 := roRun_le hz
          intro t u htu
          cases hbt : base t with
          | some v =>
            rw [mergeCache_of_some hbt] at htu ⊢; exact htu
          | none =>
            rw [mergeCache_of_none hbt] at htu ⊢; exact hzle htu
        have hlog1 : ((⟨.inl r, .inl pk⟩ : (_ : AdaptReq Req) × AdaptResp PK Resp) ::
            rest.map fun e ↦ ⟨.inr (r, e.1), .inr e.2⟩) ++ [⟨.inr (r, req), .inr z.1⟩] =
            ⟨.inl r, .inl pk⟩ :: (rest ++ [(req, z.1)]).map fun e ↦ ⟨.inr (r, e.1), .inr e.2⟩ := by
          simp
        have hlog2 : (rest.map fun e ↦ (⟨e.1, e.2⟩ : (_ : Req) × Resp)) ++ [⟨req, z.1⟩] =
            (rest ++ [(req, z.1)]).map fun e ↦ ⟨e.1, e.2⟩ := by
          simp
        rw [hlog1, hlog2]
        exact ih (.inr z.1) (rest ++ [(req, z.1)]) z.2 (hc₂.trans hle')
      · rw [ite_eq_right hr', runRomPhase_query_inr]
        refine (prEvent_bind_le_of_forall_le_of_support _ _ _ fun resp _ ↦ ?_).trans bot_le
        refine (runRomPhase_adapt_badLog F sample seed (k resp.1) _ (fun f tail ↦ ?_) resp.2).le
        simp only [List.cons_append, List.append_assoc, adaptScheme,
          allPhase2For_append_inr_ne hr', Bool.and_false, Bool.false_and]

/-! ## Main adaptive-range ROM theorem -/

theorem offCache_of_not_bad {base : Cache} {Sh Sx : Finset (List UInt8)}
    (hSh : ∀ x, base (.inl x) ≠ none → x ∈ Sh) (hSx : ∀ x, base (.inr x) ≠ none → x ∈ Sx)
    {sb pb : List UInt8} (hns : ¬BadSeed Sx sb) (hnp : ¬BadParam Sh pb)
    {t : Hashes.Domain} (ht : UsesSeedParam sb pb t) : OffCache base t := by
  rcases t with x | ⟨x, _⟩
  · change base (.inl x) = none
    by_contra hne
    exact hnp ⟨x, hSh x hne, ht⟩
  · change base (.inr x) = none
    by_contra hne
    exact hns ⟨x, hSx x hne, ht⟩

theorem prEvent_firstInl_le [Fintype Seed] [Nonempty Seed] [SampleableType Seed]
    [DecidableEq PK] [Inhabited Forg]
    {F : LeafRange → SchemeWithTwoHashes HashOutput XofOutput XofRead Seed PK SK Req Resp Forg}
    (hf : AdaptFamily F) {maxReq : ℕ} {ε : ℕ → ℝ≥0∞}
    (hstatic : ∀ r, RomBoundAdv xofReadingOf.cut (F r) ε maxReq)
    (r : LeafRange)
    (cont : AdaptResp PK Resp →
      OracleComp (World HashOutput XofOutput + (AdaptReq Req →ₒ AdaptResp PK Resp))
        (AdaptForg PK Forg))
    {q₂ : ℕ} (hq₂ : ∀ resp, QueryCostAtMost (cont resp) advHashCalls q₂)
    (hm : ∀ resp, QueryCostAtMost (cont resp) requestCalls maxReq)
    (base : Cache) (Sh Sx : Finset (List UInt8))
    (hSh : ∀ x, base (.inl x) ≠ none → x ∈ Sh) (hSx : ∀ x, base (.inr x) ≠ none → x ∈ Sx) :
    Pr{let b ← (($ᵗ Seed : ProbComp Seed) >>= fun seed ↦
        roRun ((adaptScheme F ($ᵗ Seed)).sign seed (.inl r)) base >>= fun z ↦
          runRomPhase xofPrefix (adaptScheme F ($ᵗ Seed)) () seed (cont z.1)
            [⟨.inl r, z.1⟩] z.2)}[b = true] ≤
      (Sx.card : ℝ≥0∞) / 2 ^ 256 + (Sh.card : ℝ≥0∞) / 2 ^ 144 + ε q₂ := by
  -- Express static-`r` ROM experiment explicitly in terms of `(seed, out, rest)`.
  have hstatic_eq :
      Pr{let res ← romExperiment xofReadingOf.cut (F r) (staticAdv base r cont)}[res.1 = true] =
      Pr{let b ← (($ᵗ Seed : ProbComp Seed) >>= fun seed ↦
        ($ᵗ XofOutput : ProbComp XofOutput) >>= fun out ↦
          roRun (hf.keygenRest r seed (xofPrefix .keys out))
            ((∅ : Cache).cacheQuery (.inr (hf.keysIn r seed)) out) >>= fun ks ↦
            runRomPhase xofPrefix (F r) ks.1.1 ks.1.2 (staticAdv base r cont ks.1.1) [] ks.2)}[
        b = true] := by
    rw [prob_romExperiment]
    unfold romGame
    rw [hf.hsample r, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
      simulateQ_romImpl_liftM_run, bind_map_left, map_bind]
    refine congrArg (fun p : ProbComp Bool ↦ Pr{let b ← p}[b = true]) (bind_congr fun seed ↦ ?_)
    rw [hf.hkeygen r seed, simulateQ_bind, StateT.run_bind, map_bind]
    have hkg : (simulateQ (RoSpec HashOutput XofOutput).romImpl
          (simulateQ (hashW xofReadingOf.cut)
            ((liftM (Hashes.query (.inr (hf.keysIn r seed, .keys))) : OracleComp Hashes XofOutput) >>=
              hf.keygenRest r seed))).run ∅ =
        ($ᵗ XofOutput : ProbComp XofOutput) >>= fun out ↦
          roRun (hf.keygenRest r seed (xofPrefix .keys out))
            ((∅ : Cache).cacheQuery (.inr (hf.keysIn r seed)) out) := by
      change roRun ((liftM (Hashes.query (.inr (hf.keysIn r seed, .keys))) :
            OracleComp Hashes XofOutput) >>= hf.keygenRest r seed) ∅ = _
      rw [roRun_bind, roRun_query_inr, roStep_of_none rfl]
      simp only [map_bind, map_pure, bind_assoc, pure_bind]
      rfl
    rw [hkg, bind_assoc]
    refine bind_congr fun out ↦ bind_congr fun ks ↦ ?_
    rfl
  have hstat_le :
      Pr{let b ← (($ᵗ Seed : ProbComp Seed) >>= fun seed ↦
        ($ᵗ XofOutput : ProbComp XofOutput) >>= fun out ↦
          roRun (hf.keygenRest r seed (xofPrefix .keys out))
            ((∅ : Cache).cacheQuery (.inr (hf.keysIn r seed)) out) >>= fun ks ↦
            runRomPhase xofPrefix (F r) ks.1.1 ks.1.2 (staticAdv base r cont ks.1.1) [] ks.2)}[
        b = true] ≤ ε q₂ := by
    rw [← hstatic_eq]
    exact hstatic r q₂ (staticAdv base r cont) (staticAdv_hashCost base r cont q₂ hq₂)
      (staticAdv_reqCost base r cont maxReq hm)
  -- Split on `BadSeed Sx (hf.seedBytes seed)` first, then `BadParam Sh (paramOfOut out)`.
  classical
  have hsplit_seed : ∀ seed : Seed,
      Pr{let b ← (roRun ((adaptScheme F ($ᵗ Seed)).sign seed (.inl r)) base >>= fun z ↦
          runRomPhase xofPrefix (adaptScheme F ($ᵗ Seed)) () seed (cont z.1)
            [⟨.inl r, z.1⟩] z.2)}[b = true] ≤
        (if BadSeed Sx (hf.seedBytes seed) then (1 : ℝ≥0∞) else 0) +
        Pr{let out ← ($ᵗ XofOutput : ProbComp XofOutput)}[BadParam Sh (paramOfOut out)] +
        Pr{let b ← (($ᵗ XofOutput : ProbComp XofOutput) >>= fun out ↦
          roRun (hf.keygenRest r seed (xofPrefix .keys out))
            ((∅ : Cache).cacheQuery (.inr (hf.keysIn r seed)) out) >>= fun ks ↦
            runRomPhase xofPrefix (F r) ks.1.1 ks.1.2 (staticAdv base r cont ks.1.1) [] ks.2)}[
          b = true] := by
    intro seed
    by_cases hbs : BadSeed Sx (hf.seedBytes seed)
    · rw [ite_eq_left hbs]
      exact (prEvent_le_one _).trans (le_trans le_self_add le_self_add)
    · rw [ite_eq_right hbs, zero_add]
      have hkeys_none : base (.inr (hf.keysIn r seed)) = none := by
        by_contra hne
        exact hbs ⟨hf.keysIn r seed, hSx _ hne, hf.hkeysIn r seed⟩
      have hsign_inl : roRun ((adaptScheme F ($ᵗ Seed)).sign seed (.inl r)) base =
          ($ᵗ XofOutput : ProbComp XofOutput) >>= fun out ↦
            (fun ks ↦ (Sum.inl ks.1.1, ks.2)) <$>
              roRun (hf.keygenRest r seed (xofPrefix .keys out))
                (base.cacheQuery (.inr (hf.keysIn r seed)) out) := by
        change roRun ((fun ks ↦ Sum.inl ks.1) <$> (F r).keygen seed) base = _
        rw [hf.hkeygen r seed, roRun_map, roRun_bind, roRun_query_inr, roStep_of_none hkeys_none]
        simp only [map_bind, map_pure, bind_assoc, pure_bind]
        refine bind_congr fun out ↦ ?_
        rw [map_eq_bind_pure_comp]
      rw [hsign_inl, bind_assoc, prEvent_bind_eq_tsum]
      have hper_out : ∀ out : XofOutput,
          Pr{let b ← ((fun ks ↦ (Sum.inl ks.1.1, ks.2)) <$>
              roRun (hf.keygenRest r seed (xofPrefix .keys out))
                (base.cacheQuery (.inr (hf.keysIn r seed)) out) >>= fun z ↦
              runRomPhase xofPrefix (adaptScheme F ($ᵗ Seed)) () seed (cont z.1)
                [⟨.inl r, z.1⟩] z.2)}[b = true] ≤
          (if BadParam Sh (paramOfOut out) then (1 : ℝ≥0∞) else 0) +
          Pr{let b ← (roRun (hf.keygenRest r seed (xofPrefix .keys out))
              ((∅ : Cache).cacheQuery (.inr (hf.keysIn r seed)) out) >>= fun ks ↦
              runRomPhase xofPrefix (F r) ks.1.1 ks.1.2 (staticAdv base r cont ks.1.1) [] ks.2)}[
            b = true] := by
        intro out
        by_cases hbp : BadParam Sh (paramOfOut out)
        · rw [ite_eq_left hbp]; exact (prEvent_le_one _).trans le_self_add
        · rw [ite_eq_right hbp, zero_add]
          have hparam_eq : paramOfOut (xofPrefix .keys out) = paramOfOut out := by
            simp [paramOfOut, keyParameter_xofPrefix_keys]
          have hnp : ¬BadParam Sh (paramOfOut (xofPrefix .keys out)) := by rwa [hparam_eq]
          have hrest_off : AllQueriesSatisfy (hf.keygenRest r seed (xofPrefix .keys out))
              (OffCache base) :=
            (hf.hrest_q r seed (xofPrefix .keys out)).mono fun _ ht ↦
              offCache_of_not_bad hSh hSx hbs hnp ht
          have hmerge_init : base.cacheQuery (.inr (hf.keysIn r seed)) out =
              mergeCache base ((∅ : Cache).cacheQuery (.inr (hf.keysIn r seed)) out) := by
            rw [← cacheQuery_mergeCache hkeys_none out, mergeCache_empty]
          rw [hmerge_init, roRun_mergeCache base _ hrest_off, Functor.map_map, bind_map_left]
          refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun ks hks ↦ ?_
          have hsup : ks.1 ∈ support (hf.keygenRest r seed (xofPrefix .keys out)) :=
            mem_support_of_roRun hks
          have hkg_mem : (ks.1, mergeCache base ks.2) ∈
              support (roRun ((F r).keygen seed) base) := by
            rw [hf.hkeygen r seed, roRun_bind, roRun_query_inr, roStep_of_none hkeys_none]
            simp only [map_bind, map_pure, bind_assoc, pure_bind, mem_support_bind_iff]
            refine ⟨out, by rw [support_uniformSample]; trivial, ?_⟩
            rw [hmerge_init, roRun_mergeCache base _ hrest_off, support_map]
            exact ⟨ks, hks, rfl⟩
          have hphase := prEvent_phase2_le_static F ($ᵗ Seed) base r seed ks.1.1 ks.1.2
            (mergeCache base ks.2)
            (fun c₃ hle ↦ roRun_replay ((F r).keygen seed) base (mergeCache base ks.2) c₃ ks.1
              hkg_mem hle)
            (fun req ↦ (hf.hsign_q r seed (xofPrefix .keys out) ks.1.1 ks.1.2 hsup req).mono
              fun _ ht ↦ offCache_of_not_bad hSh hSx hbs hnp ht)
            (fun f ↦ (hf.hverify_q r seed (xofPrefix .keys out) ks.1.1 ks.1.2 hsup f).mono
              fun _ ht ↦ offCache_of_not_bad hSh hSx hbs hnp ht)
            (cont (.inl ks.1.1)) [] ks.2 le_rfl
          simpa [staticAdv] using hphase
      calc ∑' out : XofOutput,
              Pr{let x ← ($ᵗ XofOutput : ProbComp XofOutput)}[x = out] *
                Pr{let b ← ((fun ks ↦ (Sum.inl ks.1.1, ks.2)) <$>
                  roRun (hf.keygenRest r seed (xofPrefix .keys out))
                    (base.cacheQuery (.inr (hf.keysIn r seed)) out) >>= fun z ↦
                  runRomPhase xofPrefix (adaptScheme F ($ᵗ Seed)) () seed (cont z.1)
                    [⟨.inl r, z.1⟩] z.2)}[b = true]
          ≤ ∑' out : XofOutput,
              Pr{let x ← ($ᵗ XofOutput : ProbComp XofOutput)}[x = out] *
                ((if BadParam Sh (paramOfOut out) then (1 : ℝ≥0∞) else 0) +
                Pr{let b ← (roRun (hf.keygenRest r seed (xofPrefix .keys out))
                  ((∅ : Cache).cacheQuery (.inr (hf.keysIn r seed)) out) >>= fun ks ↦
                  runRomPhase xofPrefix (F r) ks.1.1 ks.1.2 (staticAdv base r cont ks.1.1) []
                    ks.2)}[b = true]) :=
            tsum_le_tsum fun out ↦ mul_le_mul' le_rfl (hper_out out)
        _ = Pr{let out ← ($ᵗ XofOutput : ProbComp XofOutput)}[BadParam Sh (paramOfOut out)] +
            Pr{let b ← (($ᵗ XofOutput : ProbComp XofOutput) >>= fun out ↦
              roRun (hf.keygenRest r seed (xofPrefix .keys out))
                ((∅ : Cache).cacheQuery (.inr (hf.keysIn r seed)) out) >>= fun ks ↦
                runRomPhase xofPrefix (F r) ks.1.1 ks.1.2 (staticAdv base r cont ks.1.1) [] ks.2)}[
              b = true] := by
            simp_rw [mul_add, mul_ite, mul_one, mul_zero]
            rw [tsum_add, ← prEvent_eq_tsum_ite, prEvent_bind_eq_tsum]
  -- Average over uniform `seed`.
  rw [prEvent_bind_eq_tsum]
  have hconst_param :
      ∑' seed : Seed, Pr{let x ← ($ᵗ Seed : ProbComp Seed)}[x = seed] *
        Pr{let out ← ($ᵗ XofOutput : ProbComp XofOutput)}[BadParam Sh (paramOfOut out)] =
      Pr{let out ← ($ᵗ XofOutput : ProbComp XofOutput)}[BadParam Sh (paramOfOut out)] := by
    rw [ENNReal.tsum_mul_right, show (∑' seed : Seed, Pr{let x ← ($ᵗ Seed : ProbComp Seed)}[x = seed]) = 1 by
      have h1 := prEvent_eq_tsum_ite ($ᵗ Seed : ProbComp Seed) (fun _ ↦ True)
      simp only [ite_true] at h1
      rw [← h1]
      exact prEvent_eq_one_of_forall_mem_support _ _ fun _ _ ↦ trivial, one_mul]
  calc ∑' seed : Seed, Pr{let x ← ($ᵗ Seed : ProbComp Seed)}[x = seed] *
          Pr{let b ← (roRun ((adaptScheme F ($ᵗ Seed)).sign seed (.inl r)) base >>= fun z ↦
            runRomPhase xofPrefix (adaptScheme F ($ᵗ Seed)) () seed (cont z.1)
              [⟨.inl r, z.1⟩] z.2)}[b = true]
      ≤ ∑' seed : Seed, Pr{let x ← ($ᵗ Seed : ProbComp Seed)}[x = seed] *
          (((if BadSeed Sx (hf.seedBytes seed) then (1 : ℝ≥0∞) else 0) +
            Pr{let out ← ($ᵗ XofOutput : ProbComp XofOutput)}[BadParam Sh (paramOfOut out)]) +
          Pr{let b ← (($ᵗ XofOutput : ProbComp XofOutput) >>= fun out ↦
            roRun (hf.keygenRest r seed (xofPrefix .keys out))
              ((∅ : Cache).cacheQuery (.inr (hf.keysIn r seed)) out) >>= fun ks ↦
              runRomPhase xofPrefix (F r) ks.1.1 ks.1.2 (staticAdv base r cont ks.1.1) [] ks.2)}[
            b = true]) :=
        tsum_le_tsum fun seed ↦ mul_le_mul' le_rfl (hsplit_seed seed)
    _ = Pr{let seed ← ($ᵗ Seed : ProbComp Seed)}[BadSeed Sx (hf.seedBytes seed)] +
        Pr{let out ← ($ᵗ XofOutput : ProbComp XofOutput)}[BadParam Sh (paramOfOut out)] +
        Pr{let b ← (($ᵗ Seed : ProbComp Seed) >>= fun seed ↦
          ($ᵗ XofOutput : ProbComp XofOutput) >>= fun out ↦
            roRun (hf.keygenRest r seed (xofPrefix .keys out))
              ((∅ : Cache).cacheQuery (.inr (hf.keysIn r seed)) out) >>= fun ks ↦
              runRomPhase xofPrefix (F r) ks.1.1 ks.1.2 (staticAdv base r cont ks.1.1) [] ks.2)}[
          b = true] := by
        simp_rw [mul_add, mul_ite, mul_one, mul_zero]
        rw [tsum_add, tsum_add, ← prEvent_eq_tsum_ite, hconst_param, prEvent_bind_eq_tsum]
    _ ≤ (Sx.card : ℝ≥0∞) / 2 ^ 256 + (Sh.card : ℝ≥0∞) / 2 ^ 144 + ε q₂ :=
        add_le_add (add_le_add (prEvent_badSeed_le hf.hcard hf.seedBytes hf.seedBytes_inj Sx)
          (prEvent_badParam_le Sh)) hstat_le

/-- **Adaptive-range ROM bound**: any `AdaptFamily` whose static-`r` ROM bound `ε` grows by at least
`1 / 2^144` per hash query lifts to `adaptScheme F` with the **exact same** bound `ε`. -/
theorem romBoundAdv_adaptScheme [Fintype Seed] [Nonempty Seed] [SampleableType Seed]
    [DecidableEq PK] [Inhabited Forg]
    {F : LeafRange → SchemeWithTwoHashes HashOutput XofOutput XofRead Seed PK SK Req Resp Forg}
    (hf : AdaptFamily F) {maxReq : ℕ} {ε : ℕ → ℝ≥0∞}
    (hstep : ∀ n, (1 : ℝ≥0∞) / 2 ^ 144 + ε n ≤ ε (n + 1))
    (hstatic : ∀ r, RomBoundAdv xofReadingOf.cut (F r) ε maxReq) :
    RomBoundAdv xofReadingOf.cut (adaptScheme F ($ᵗ Seed)) ε (maxReq + 1) := by
  have hstep256 : ∀ n, (1 : ℝ≥0∞) / 2 ^ 256 + ε n ≤ ε (n + 1) := fun n ↦
    (add_le_add (ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by norm_num)) 1)
      le_rfl).trans (hstep n)
  have hmain : ∀ (oa : OracleComp (World HashOutput XofOutput + (AdaptReq Req →ₒ AdaptResp PK Resp))
      (AdaptForg PK Forg)) (q : ℕ) (base : Cache) (Sh Sx : Finset (List UInt8)),
      (∀ x, base (.inl x) ≠ none → x ∈ Sh) → (∀ x, base (.inr x) ≠ none → x ∈ Sx) →
      QueryCostAtMost oa advHashCalls q → QueryCostAtMost oa requestCalls (maxReq + 1) →
      Pr{let b ← (($ᵗ Seed : ProbComp Seed) >>= fun seed ↦
          runRomPhase xofPrefix (adaptScheme F ($ᵗ Seed)) () seed oa [] base)}[b = true] ≤
        (Sx.card : ℝ≥0∞) / 2 ^ 256 + (Sh.card : ℝ≥0∞) / 2 ^ 144 + ε q := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure f =>
      intro q base Sh Sx _ _ _ _
      have h0 : ∀ seed : Seed,
          Pr{let b ← runRomPhase xofPrefix (adaptScheme F ($ᵗ Seed)) () seed (pure f) [] base}[
            b = true] = 0 := by
        intro seed
        rw [runRomPhase_pure]
        simp only [adaptScheme, Bool.false_and, prEvent_map, Bool.false_eq_true]
        exact prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h ↦ False.elim h
      exact (prEvent_bind_le_of_forall_le _ _ _ fun seed ↦ (h0 seed).le).trans bot_le
    | query_bind t k ih =>
      intro q base Sh Sx hSh hSx hq hm
      rw [isWeightBound_query_bind_iff] at hq hm
      rcases t with (n | hqu) | (r | ⟨r, req⟩)
      · -- Phase-1 coin query: commutes past `seed`
        have hcomm : (($ᵗ Seed : ProbComp Seed) >>= fun seed ↦
            runRomPhase xofPrefix (adaptScheme F ($ᵗ Seed)) () seed
              (liftM ((World HashOutput XofOutput + (AdaptReq Req →ₒ AdaptResp PK Resp)).query
                (.inl (.inl n))) >>= k) [] base) =ᵈ
            (($ᵗ Fin (n + 1) : ProbComp (Fin (n + 1))) >>= fun u ↦
              ($ᵗ Seed : ProbComp Seed) >>= fun seed ↦
                runRomPhase xofPrefix (adaptScheme F ($ᵗ Seed)) () seed (k u) [] base) := by
          simp_rw [runRomPhase_query_inl]
          have hcoin : ((RoSpec HashOutput XofOutput).romImpl (.inl n)).run base =
              (fun u ↦ (u, base)) <$> ($ᵗ Fin (n + 1) : ProbComp (Fin (n + 1))) := rfl
          simp_rw [hcoin, bind_map_left]
          exact EvalDistEq.bind_bind_swap _ _ _
        rw [hcomm.prEvent_eq]
        exact prEvent_bind_le_of_forall_le _ _ _ fun u ↦
          ih u q base Sh Sx hSh hSx (hq.2 u) (hm.2 u)
      · -- Phase-1 hash query `hqu`: commutes past `seed`, adds at most 1 to `Sh` or `Sx`
        have hqpos : 1 ≤ q := hq.1
        have hcomm : (($ᵗ Seed : ProbComp Seed) >>= fun seed ↦
            runRomPhase xofPrefix (adaptScheme F ($ᵗ Seed)) () seed
              (liftM ((World HashOutput XofOutput + (AdaptReq Req →ₒ AdaptResp PK Resp)).query
                (.inl (.inr hqu))) >>= k) [] base) =ᵈ
            (roStep (hs := RoSpec HashOutput XofOutput) hqu base >>= fun r ↦
              ($ᵗ Seed : ProbComp Seed) >>= fun seed ↦
                runRomPhase xofPrefix (adaptScheme F ($ᵗ Seed)) () seed (k r.1) [] r.2) := by
          simp_rw [runRomPhase_query_inl, romImpl_inr_run]
          exact EvalDistEq.bind_bind_swap _ _ _
        rw [hcomm.prEvent_eq]
        refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun res hres ↦ ?_
        have hsub : ∀ s, res.2 s ≠ none → base s ≠ none ∨ s = hqu := by
          intro s hs
          by_cases heq : s = hqu
          · exact Or.inr heq
          · left
            cases hb : base hqu with
            | some u =>
              rw [roStep_of_some hb, support_pure, Set.mem_singleton_iff] at hres
              rw [(Prod.mk.inj hres).2] at hs; exact hs
            | none =>
              rw [roStep_of_none hb, mem_support_bind_iff] at hres
              obtain ⟨u, -, hEq⟩ := hres
              rw [support_pure, Set.mem_singleton_iff] at hEq
              rw [(Prod.mk.inj hEq).2, QueryCache.cacheQuery_of_ne _ _ heq] at hs
              exact hs
        rcases hqu with x | x
        · have hSh' : ∀ y, res.2 (.inl y) ≠ none → y ∈ insert x Sh := fun y hy ↦ by
            rcases hsub (.inl y) hy with h1 | h2
            · exact Finset.mem_insert_of_mem (hSh y h1)
            · cases h2; exact Finset.mem_insert_self x Sh
          have hSx' : ∀ y, res.2 (.inr y) ≠ none → y ∈ Sx := fun y hy ↦ by
            rcases hsub (.inr y) hy with h1 | h2
            · exact hSx y h1
            · cases h2
          have hstep_ih := ih res.1 (q - 1) res.2 (insert x Sh) Sx hSh' hSx' (hq.2 res.1) (hm.2 res.1)
          have hcard_le : ((insert x Sh).card : ℝ≥0∞) ≤ (Sh.card : ℝ≥0∞) + 1 := by
            exact_mod_cast Finset.card_insert_le x Sh
          have hq_eq : q - 1 + 1 = q := Nat.sub_add_cancel hqpos
          calc _ ≤ (Sx.card : ℝ≥0∞) / 2 ^ 256 + ((insert x Sh).card : ℝ≥0∞) / 2 ^ 144 + ε (q - 1) :=
                hstep_ih
            _ ≤ (Sx.card : ℝ≥0∞) / 2 ^ 256 + ((Sh.card : ℝ≥0∞) + 1) / 2 ^ 144 + ε (q - 1) :=
                add_le_add (add_le_add le_rfl (ENNReal.div_le_div_right hcard_le _)) le_rfl
            _ = (Sx.card : ℝ≥0∞) / 2 ^ 256 + (Sh.card : ℝ≥0∞) / 2 ^ 144 + (1 / 2 ^ 144 + ε (q - 1)) := by
                rw [ENNReal.add_div]; ring
            _ ≤ (Sx.card : ℝ≥0∞) / 2 ^ 256 + (Sh.card : ℝ≥0∞) / 2 ^ 144 + ε q := by
                rw [← hq_eq]
                exact add_le_add le_rfl (hstep (q - 1))
        · have hSh' : ∀ y, res.2 (.inl y) ≠ none → y ∈ Sh := fun y hy ↦ by
            rcases hsub (.inl y) hy with h1 | h2
            · exact hSh y h1
            · cases h2
          have hSx' : ∀ y, res.2 (.inr y) ≠ none → y ∈ insert x Sx := fun y hy ↦ by
            rcases hsub (.inr y) hy with h1 | h2
            · exact Finset.mem_insert_of_mem (hSx y h1)
            · cases h2; exact Finset.mem_insert_self x Sx
          have hstep_ih := ih res.1 (q - 1) res.2 Sh (insert x Sx) hSh' hSx' (hq.2 res.1) (hm.2 res.1)
          have hcard_le : ((insert x Sx).card : ℝ≥0∞) ≤ (Sx.card : ℝ≥0∞) + 1 := by
            exact_mod_cast Finset.card_insert_le x Sx
          have hq_eq : q - 1 + 1 = q := Nat.sub_add_cancel hqpos
          calc _ ≤ ((insert x Sx).card : ℝ≥0∞) / 2 ^ 256 + (Sh.card : ℝ≥0∞) / 2 ^ 144 + ε (q - 1) :=
                hstep_ih
            _ ≤ ((Sx.card : ℝ≥0∞) + 1) / 2 ^ 256 + (Sh.card : ℝ≥0∞) / 2 ^ 144 + ε (q - 1) :=
                add_le_add (add_le_add (ENNReal.div_le_div_right hcard_le _) le_rfl) le_rfl
            _ = (Sx.card : ℝ≥0∞) / 2 ^ 256 + (Sh.card : ℝ≥0∞) / 2 ^ 144 + (1 / 2 ^ 256 + ε (q - 1)) := by
                rw [ENNReal.add_div]; ring
            _ ≤ (Sx.card : ℝ≥0∞) / 2 ^ 256 + (Sh.card : ℝ≥0∞) / 2 ^ 144 + ε q := by
                rw [← hq_eq]
                exact add_le_add le_rfl (hstep256 (q - 1))
      · -- First signing query is `.inl r`: apply `prEvent_firstInl_le`
        simp_rw [runRomPhase_query_inr, List.nil_append]
        have hm' : ∀ resp, QueryCostAtMost (k resp) requestCalls maxReq := fun resp ↦ by
          have := hm.2 resp; simpa [requestCalls] using this
        have hq' : ∀ resp, QueryCostAtMost (k resp) advHashCalls q := fun resp ↦ by
          have := hq.2 resp; simpa [advHashCalls] using this
        exact prEvent_firstInl_le hf hstatic r k hq' hm' base Sh Sx hSh hSx
      · -- First signing query is `.inr (r, req)`: violates `adaptWin`
        simp_rw [runRomPhase_query_inr, List.nil_append]
        refine (prEvent_bind_le_of_forall_le _ _ _ fun seed ↦
          prEvent_bind_le_of_forall_le _ _ _ fun resp ↦ ?_).trans bot_le
        exact (runRomPhase_adapt_badLog F ($ᵗ Seed) seed (k resp.1) [⟨.inr (r, req), resp.1⟩]
          (fun _ _ ↦ rfl) resp.2).le
  intro q main hq hm
  rw [prob_romExperiment]
  have hgame : (simulateQ (RoSpec HashOutput XofOutput).romImpl
        (romGame xofReadingOf.cut (adaptScheme F ($ᵗ Seed)) main)).run' ∅ =
      (($ᵗ Seed : ProbComp Seed) >>= fun seed ↦
        runRomPhase xofPrefix (adaptScheme F ($ᵗ Seed)) () seed (main ()) [] ∅) := by
    unfold romGame
    rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind]
    have hs : (adaptScheme F ($ᵗ Seed)).sample = ($ᵗ Seed : ProbComp Seed) := rfl
    rw [hs, simulateQ_romImpl_liftM_run, bind_map_left]
    refine bind_congr fun seed ↦ ?_
    have hk : (adaptScheme F ($ᵗ Seed)).keygen seed = pure ((), seed) := rfl
    rw [hk, simulateQ_pure, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
      pure_bind]
    rfl
  rw [hgame]
  have h := hmain (main ()) q ∅ ∅ ∅ (fun _ h ↦ absurd rfl h) (fun _ h ↦ absurd rfl h) (hq ()) (hm ())
  simp only [Finset.card_empty, Nat.cast_zero, ENNReal.zero_div, zero_add] at h
  exact h

end AdaptScheme

/-! ## Wrapping a two-phase RPM adversary for `adaptScheme.overPermutation` -/

section WrapRPM

variable {Seed PK SK Req Resp Forg : Type} [Inhabited PK] [Inhabited Resp] [Inhabited Forg]

/-- Embed phase-1 queries (`RandomPermutationOracles`) into `RandomPermutationOracles + (AdaptReq →ₒ AdaptResp)`. -/
def embedPre : QueryImpl RandomPermutationOracles
    (OracleComp (RandomPermutationOracles + (AdaptReq Req →ₒ AdaptResp PK Resp))) :=
  fun t ↦ liftM ((RandomPermutationOracles + (AdaptReq Req →ₒ AdaptResp PK Resp)).query (.inl t))

/-- Translate phase-2 queries (`RandomPermutationOracles + (Req →ₒ Resp)`) into `adaptScheme`'s
oracles for fixed range `r`. -/
def translatePost (r : LeafRange) :
    QueryImpl (RandomPermutationOracles + (Req →ₒ Resp))
      (OracleComp (RandomPermutationOracles + (AdaptReq Req →ₒ AdaptResp PK Resp)))
  | .inl t => liftM ((RandomPermutationOracles + (AdaptReq Req →ₒ AdaptResp PK Resp)).query (.inl t))
  | .inr req =>
      (fun resp ↦ match resp with | .inr ans => ans | .inl _ => default) <$>
        liftM ((RandomPermutationOracles + (AdaptReq Req →ₒ AdaptResp PK Resp)).query
          (.inr (.inr (r, req))))

/-- Wrap a two-phase RPM adversary into a single-phase adversary for `adaptScheme`. -/
def wrapTwoPhase
    (A : OracleComp RandomPermutationOracles
      (LeafRange × (PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) Forg))) :
    Unit → OracleComp (RandomPermutationOracles + (AdaptReq Req →ₒ AdaptResp PK Resp))
      (AdaptForg PK Forg) :=
  fun _ ↦ do
    let (r, cont) ← simulateQ embedPre A
    let resp ← liftM ((RandomPermutationOracles + (AdaptReq Req →ₒ AdaptResp PK Resp)).query
      (.inr (.inl r)))
    match resp with
    | .inl pk => (fun f ↦ (r, pk, f)) <$> simulateQ (translatePost r) (cont pk)
    | .inr _ => pure (r, default, default)

theorem translatePost_permCost (r : LeafRange)
    (t : (RandomPermutationOracles + (Req →ₒ Resp)).Domain) :
    QueryCostAtMost (translatePost (PK := PK) (Resp := Resp) r t) adversaryPermutationCost
      (adversaryPermutationCost t) := by
  rcases t with t | req
  · exact isWeightBound_query _ _
  · exact isWeightBound_map _ ((isWeightBound_query _ _).mono
      (by simp [adversaryPermutationCost]))

theorem translatePost_reqCost (r : LeafRange)
    (t : (RandomPermutationOracles + (Req →ₒ Resp)).Domain) :
    QueryCostAtMost (translatePost (PK := PK) (Resp := Resp) r t) signingRequestCost
      (signingRequestCost t) := by
  rcases t with t | req
  · exact isWeightBound_query _ _
  · exact isWeightBound_map _ (isWeightBound_query _ _)

theorem wrapTwoPhase_permCost
    (A : OracleComp RandomPermutationOracles
      (LeafRange × (PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) Forg)))
    (q : ℕ)
    (hA : OracleComp.construct
      (fun out rem ↦ ∀ pk, QueryCostAtMost (out.2 pk) adversaryPermutationCost rem)
      (fun t _ next rem ↦ permutationCallCost t ≤ rem ∧ ∀ u, next u (rem - permutationCallCost t))
      A q) :
    QueryCostAtMost (wrapTwoPhase A ()) adversaryPermutationCost q := by
  unfold wrapTwoPhase
  induction A using OracleComp.inductionOn generalizing q with
  | pure pair =>
    rw [OracleComp.construct_pure] at hA
    simp only [simulateQ_pure, pure_bind]
    rw [isWeightBound_query_bind_iff]
    refine ⟨Nat.zero_le _, fun resp ↦ ?_⟩
    cases resp with
    | inl pk =>
      simpa [adversaryPermutationCost] using isWeightBound_map _
        (queryCostAtMost_simulateQ _ _ _ (translatePost_permCost pair.1) (hA pk))
    | inr _ => exact isWeightBound_pure _ _ _
  | query_bind t k ih =>
    rw [OracleComp.construct_query_bind] at hA
    simp only [simulateQ_bind, embedPre, simulateQ_spec_query, bind_assoc]
    rw [isWeightBound_query_bind_iff]
    exact ⟨hA.1, fun u ↦ ih u _ (hA.2 u)⟩

theorem wrapTwoPhase_reqCost
    (A : OracleComp RandomPermutationOracles
      (LeafRange × (PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) Forg)))
    (m : ℕ)
    (hA : ∀ pair ∈ support A, ∀ pk, QueryCostAtMost (pair.2 pk) signingRequestCost m) :
    QueryCostAtMost (wrapTwoPhase A ()) signingRequestCost (m + 1) := by
  unfold wrapTwoPhase
  induction A using OracleComp.inductionOn with
  | pure pair =>
    simp only [simulateQ_pure, pure_bind]
    rw [isWeightBound_query_bind_iff]
    refine ⟨by simp [signingRequestCost], fun resp ↦ ?_⟩
    cases resp with
    | inl pk =>
      simpa [signingRequestCost] using isWeightBound_map _
        (queryCostAtMost_simulateQ _ _ _ (translatePost_reqCost pair.1) (hA pair (by simp) pk))
    | inr _ => exact isWeightBound_pure _ _ _
  | query_bind t k ih =>
    simp only [simulateQ_bind, embedPre, simulateQ_spec_query, bind_assoc]
    rw [isWeightBound_query_bind_iff]
    refine ⟨Nat.zero_le _, fun u ↦ ih u fun pair hp ↦ hA pair ?_⟩
    simp only [mem_support_bind_iff]
    exact ⟨u, by simp, hp⟩

/-- Under a fixed permutation, running `phase` on `embedPre A` produces an empty signing log. -/
theorem phase_embedPre (sign : AdaptReq Req → OracleComp RandomPermutationOracles (AdaptResp PK Resp))
    {α : Type} (A : OracleComp RandomPermutationOracles α) :
    phase sign (simulateQ embedPre A) = (fun a ↦ (a, [])) <$> A := by
  induction A using OracleComp.inductionOn with
  | pure a => simp [phase_pure]
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    change phase sign (liftM ((RandomPermutationOracles + (AdaptReq Req →ₒ AdaptResp PK Resp)).query
      (.inl t)) >>= fun u ↦ simulateQ embedPre (k u)) = _
    rw [phase_query_bind_inl, map_bind]
    exact bind_congr fun u ↦ ih u

/-- Under a fixed permutation, running `phase` on `translatePost r oa` matches running `phase` on
`oa` when `signAdapt (.inr (r, req))` computes `Sum.inr <$> signOrig req`. -/
theorem phase_translatePost_fixed (σ : Equiv.Perm KeccakState) (r : LeafRange)
    (signOrig : Req → OracleComp RandomPermutationOracles Resp)
    (signAdapt : AdaptReq Req → OracleComp RandomPermutationOracles (AdaptResp PK Resp))
    (hsign : ∀ req, simulateQ (permutationImpl σ) (signAdapt (.inr (r, req))) =
      Sum.inr <$> simulateQ (permutationImpl σ) (signOrig req))
    {α : Type} (oa : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) :
    simulateQ (permutationImpl σ) (phase signAdapt (simulateQ (translatePost r) oa)) =
      (fun z ↦ (z.1, z.2.map fun e ↦ ⟨.inr (r, e.1), .inr e.2⟩)) <$>
        simulateQ (permutationImpl σ) (phase signOrig oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [phase_pure]
  | query_bind t k ih =>
    rcases t with t | req
    · rw [simulateQ_bind, simulateQ_spec_query]
      change simulateQ (permutationImpl σ) (phase signAdapt
        (liftM ((RandomPermutationOracles + (AdaptReq Req →ₒ AdaptResp PK Resp)).query (.inl t)) >>=
          fun u ↦ simulateQ (translatePost r) (k u))) = _
      rw [phase_query_bind_inl, phase_query_bind_inl, simulateQ_bind, simulateQ_bind, map_bind]
      exact bind_congr fun u ↦ ih u
    · rw [simulateQ_bind, simulateQ_spec_query]
      change simulateQ (permutationImpl σ) (phase signAdapt
        (((fun resp ↦ match resp with | .inr ans => ans | .inl _ => default) <$>
          liftM ((RandomPermutationOracles + (AdaptReq Req →ₒ AdaptResp PK Resp)).query
            (.inr (.inr (r, req))))) >>= fun u ↦ simulateQ (translatePost r) (k u))) = _
      rw [bind_map_left, phase_query_bind_inr, phase_query_bind_inr, simulateQ_bind, simulateQ_bind,
        hsign req, bind_map_left, map_bind]
      refine bind_congr fun u ↦ ?_
      rw [simulateQ_map, simulateQ_map, ih u, Functor.map_map, Functor.map_map]
      rfl

/-- Under a fixed permutation, running the two-phase RPM game of a scheme family `F` has the exact
same winning probability as running `SufCma.forgeryGame (adaptScheme F sample).overPermutation`
with `wrapTwoPhase A`, whenever `(F r).keygen seed` is deterministic under `σ`. -/
theorem prEvent_twoPhase_eq_adapt [DecidableEq PK]
    (F : LeafRange → SchemeWithTwoHashes HashOutput XofOutput XofRead Seed PK SK Req Resp Forg)
    (sample : ProbComp Seed)
    (σ : Equiv.Perm KeccakState)
    (hdet : ∀ r seed, ∃ ks,
      simulateQ (permutationImpl σ)
        (simulateQ (twoHashOverPermutation keccakReading xofReadingOf.len xofReadingOf.rd)
          ((F r).keygen seed)) = pure ks)
    (A : OracleComp RandomPermutationOracles
      (LeafRange × (PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) Forg))) :
    Pr{let b ← simulateQ (permutationImpl σ) (do
        let (r, cont) ← A
        let seed ← liftM sample
        let (pk, sk) ← simulateQ (twoHashOverPermutation keccakReading xofReadingOf.len
          xofReadingOf.rd) ((F r).keygen seed)
        let (f, log) ← phase (fun req ↦ simulateQ (twoHashOverPermutation keccakReading
          xofReadingOf.len xofReadingOf.rd) ((F r).sign sk req)) (cont pk)
        let v ← simulateQ (twoHashOverPermutation keccakReading xofReadingOf.len xofReadingOf.rd)
          ((F r).verify pk f)
        pure ((F r).win log f && v))}[b = true] =
      Pr{let b ← simulateQ (permutationImpl σ) (SufCma.forgeryGame
          ((adaptScheme F sample).overPermutation keccakReading xofReadingOf.len xofReadingOf.rd)
          (wrapTwoPhase A))}[b = true] := by
  set overPi := twoHashOverPermutation keccakReading xofReadingOf.len xofReadingOf.rd
  have hL : simulateQ (permutationImpl σ) (do
        let (r, cont) ← A
        let seed ← liftM sample
        let (pk, sk) ← simulateQ overPi ((F r).keygen seed)
        let (f, log) ← phase (fun req ↦ simulateQ overPi ((F r).sign sk req)) (cont pk)
        let v ← simulateQ overPi ((F r).verify pk f)
        pure ((F r).win log f && v)) =ᵈ
      (sample >>= fun seed ↦ simulateQ (permutationImpl σ) A >>= fun pair ↦
        simulateQ (permutationImpl σ) (simulateQ overPi ((F pair.1).keygen seed)) >>= fun ks ↦
        simulateQ (permutationImpl σ) (phase (fun req ↦ simulateQ overPi ((F pair.1).sign ks.2 req))
          (pair.2 ks.1)) >>= fun z ↦
        simulateQ (permutationImpl σ) (simulateQ overPi ((F pair.1).verify ks.1 z.1)) >>= fun v ↦
        pure ((F pair.1).win z.2 z.1 && v)) := by
    simp only [simulateQ_bind, simulateQ_pure, Model.simulateQ_permutationImpl_liftM]
    exact EvalDistEq.bind_bind_swap _ _ _
  rw [hL.prEvent_eq]
  rw [forgeryGame_eq]
  simp only [SchemeWithTwoHashes.overPermutation, adaptScheme, simulateQ_pure, pure_bind,
    simulateQ_bind, Model.simulateQ_permutationImpl_liftM]
  refine congrArg (fun p : ProbComp Bool ↦ Pr{let b ← p}[b = true]) (bind_congr fun seed ↦ ?_)
  unfold wrapTwoPhase
  have hphase_bind : ∀ (sign : AdaptReq Req → OracleComp RandomPermutationOracles (AdaptResp PK Resp))
      {α β : Type} (X : OracleComp (RandomPermutationOracles + (AdaptReq Req →ₒ AdaptResp PK Resp)) α)
      (f : α → OracleComp (RandomPermutationOracles + (AdaptReq Req →ₒ AdaptResp PK Resp)) β),
      phase sign (X >>= f) = phase sign X >>= fun z ↦
        (fun w ↦ (w.1, z.2 ++ w.2)) <$> phase sign (f z.1) := by
    intro sign α β X f
    simp [phase, simulateQ_bind]
  rw [hphase_bind (sign := _), phase_embedPre, bind_map_left, simulateQ_bind, bind_assoc]
  refine bind_congr fun pair ↦ ?_
  obtain ⟨r, cont⟩ := pair
  dsimp only
  simp only [List.nil_append, id_map']
  rw [phase_query_bind_inr]
  obtain ⟨⟨pk, sk⟩, hkg⟩ := hdet r seed
  have hsign_inl : simulateQ (permutationImpl σ)
      (simulateQ overPi ((fun ks ↦ Sum.inl ks.1) <$> (F r).keygen seed)) =
      pure (Sum.inl pk : AdaptResp PK Resp) := by
    rw [simulateQ_map, simulateQ_map, hkg, map_pure]
  rw [simulateQ_bind, hkg, pure_bind]
  dsimp only
  rw [hsign_inl, pure_bind, simulateQ_map, bind_map_left, phase_map, simulateQ_map, bind_map_left]
  have hsign_inr : ∀ req, simulateQ (permutationImpl σ)
      (simulateQ overPi ((F r).keygen seed >>= fun ks ↦
        (Sum.inr : Resp → AdaptResp PK Resp) <$> (F r).sign ks.2 req)) =
      (Sum.inr : Resp → AdaptResp PK Resp) <$>
        simulateQ (permutationImpl σ) (simulateQ overPi ((F r).sign sk req)) := by
    intro req
    rw [simulateQ_bind, simulateQ_bind, hkg, pure_bind, simulateQ_map, simulateQ_map]
  rw [phase_translatePost_fixed σ r _ _ (fun req ↦ hsign_inr req), bind_map_left]
  refine bind_congr fun z ↦ ?_
  refine bind_congr fun v ↦ ?_
  dsimp only
  have hall : allPhase2For (PK := PK) r
      (z.2.map fun e ↦ (⟨.inr (r, e.1), .inr e.2⟩ : (_ : AdaptReq Req) × AdaptResp PK Resp)) =
      true := by
    induction z.2 with
    | nil => rfl
    | cons e rest ih => simp [allPhase2For, ih]
  simp only [and_self, decide_true, hall, filterPhase2Log_map_log, Bool.true_and]

end WrapRPM

end leanXMSS.Pruned.Adaptive

end
