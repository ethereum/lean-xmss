module

public import Proof.MultiUser.Reduction.LazyBound
public import Proof.ScanSigner.PerKey

@[expose] public section

/-!
# Digest cache projection and `otsScan` probability laws under `gameLazy`

Projects the simulator log `Sim.State.log : D → Option Rng` onto a `QueryCache Security.HashSpec`
(`toHashCache`), bridges `Security.Partner` potentials to `gameLazy`, and proves three key laws for
`otsScan` under `gameLazy`:
1. **Cached-selection law** (`prEvent_askBase_otsScan_partnered_le`): starting from an unrevealed
   randomizer base, `askBase` + `otsScan` selects a previously cached partnered input with
   probability at most `Φ / 2^160`.
2. **Fresh-selection collision law** (`prEvent_askBase_otsScan_fresh_coll_le`): `askBase` + `otsScan`
   selects a fresh (previously uncached) input whose digest collides with an already-cached valid
   digest at `(u, e)` with probability at most `V / |ValidDigests|`.
3. **Support characterization** (`otsScan_support_facts`): `otsScan` only logs `digestInput` calls
   for `(P, root, m, e)`, every newly logged non-selected attempt has an invalid digest, and the
   selected attempt (if any) is logged with a valid digest.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser.Core

open leanXMSS.HashSig leanXMSS.Generic leanXMSS.Generic.Verification
  leanXMSS.Generic.KeyGenerationAndSigning leanXMSS.HashSig.OverPermutation
  leanXMSS.MultiUser leanXMSS.MultiUser.Sim leanXMSS.MultiUser.Hidden
  leanXMSS.MultiUser.Cover leanXMSS.Transfer.LoopWalk RandomOracleModel

open leanXMSS.Security (keccakTag bytesBE bytesLE signingAttemptLimit)

variable [leanXMSS.Generic.Pruning]

attribute [local irreducible] Codeword.decode sequenceFin walkChain foldPath buildTree
  chainCount logLifetime lifetime randomizerAttemptLimit otsSignFromWithHash

variable {N : ℕ}

/-! ## Bridging `HashSig` and `Security` bit-vector types without unfolding widths -/

/-- Cast `Generic.LeafIndex` to `Security.LeafIndex` without unfolding `2 ^ 32`. -/
def toSecLeaf (e : LeafIndex) : Security.LeafIndex :=
  ⟨e.val, by
    have hlt := e.isLt
    unfold lifetime logLifetime at hlt
    unfold Security.lifetime Security.treeHeight
    exact hlt⟩

@[simp] theorem toSecLeaf_val (e : LeafIndex) : (toSecLeaf e).val = e.val := rfl

theorem toSecLeaf_injective : Function.Injective toSecLeaf := fun _ _ h =>
  Fin.ext (congrArg (fun x : Security.LeafIndex => x.val) h)

theorem digestBits_eq : digestBits = Security.digestBits := rfl
theorem paramBits_eq : digestBits = Security.publicParameterBits := rfl
theorem randBits_eq : digestBits = Security.randomnessBits := rfl
theorem msgBits_eq : 320 = Security.messageBits := rfl

theorem xofBits_eq : 8 * xofBytes = Security.hashOutputBits := by
  unfold xofBytes Security.hashOutputBits; rfl

/-- Explicit cast `Digest → Security.Digest` so `rw` never unfolds width constants at
`implicit` transparency. -/
def toSecDigest (d : Digest) : Security.Digest := d.cast digestBits_eq
def ofSecDigest (d : Security.Digest) : Digest := d.cast digestBits_eq.symm
def toSecParam (P : PublicParameter) : Security.PublicParameter := P.cast paramBits_eq
def toSecRand (r : Randomizer) : Security.Randomness := r.cast randBits_eq
def ofSecRand (r : Security.Randomness) : Randomizer := r.cast randBits_eq.symm
def toSecMsg (m : Message) : Security.Message := m.cast msgBits_eq
def ofSecMsg (m : Security.Message) : Message := m.cast msgBits_eq.symm

@[simp] theorem ofSecDigest_toSecDigest (d : Digest) : ofSecDigest (toSecDigest d) = d := rfl
@[simp] theorem toSecDigest_ofSecDigest (d : Security.Digest) : toSecDigest (ofSecDigest d) = d := rfl
@[simp] theorem ofSecRand_toSecRand (r : Randomizer) : ofSecRand (toSecRand r) = r := rfl
@[simp] theorem toSecRand_ofSecRand (r : Security.Randomness) : toSecRand (ofSecRand r) = r := rfl
@[simp] theorem ofSecMsg_toSecMsg (m : Message) : ofSecMsg (toSecMsg m) = m := by
  unfold ofSecMsg toSecMsg; exact BitVec.cast_cast _ _ _
@[simp] theorem toSecMsg_ofSecMsg (m : Security.Message) : toSecMsg (ofSecMsg m) = m := by
  unfold ofSecMsg toSecMsg; exact BitVec.cast_cast _ _ _

theorem toSecDigest_injective : Function.Injective toSecDigest :=
  Function.LeftInverse.injective ofSecDigest_toSecDigest

theorem toSecRand_injective : Function.Injective toSecRand :=
  Function.LeftInverse.injective ofSecRand_toSecRand

theorem toSecRand_add (a b : Randomizer) : toSecRand (a + b) = toSecRand a + toSecRand b := rfl

theorem toSecRand_ofNat (k : ℕ) :
    toSecRand (BitVec.ofNat digestBits k) = BitVec.ofNat Security.randomnessBits k := rfl

def secRandEquiv : Randomizer ≃ Security.Randomness :=
  ⟨toSecRand, ofSecRand, ofSecRand_toSecRand, toSecRand_ofSecRand⟩

def secDigestEquiv : Digest ≃ Security.Digest :=
  ⟨toSecDigest, ofSecDigest, ofSecDigest_toSecDigest, toSecDigest_ofSecDigest⟩

/-- Embed a unified-oracle output `y : Rng` into `Security.HashOutput` (`BitVec 12800`) so that
its low 160 bits are `toSecDigest (truncateHash y.1)` and its high 12640 bits come from `y.2`.
Under uniform sampling of `Rng`, `toSecOut y` is uniform on `Security.HashOutput`. -/
def toSecOut (y : Rng) : Security.HashOutput :=
  Security.Rom.joinDigest (Security.Rom.highDigest (y.2.cast xofBits_eq))
    (toSecDigest (truncateHash y.1))

theorem secTruncate_toSecOut (y : Rng) :
    Security.truncateHash (toSecOut y) = toSecDigest (truncateHash y.1) :=
  congrArg Prod.snd (Security.Rom.hashOutputEquivDigestPair.right_inv
    (Security.Rom.highDigest (y.2.cast xofBits_eq), toSecDigest (truncateHash y.1)))

theorem partnerInput_eq (P : PublicParameter) (root : Digest) (e : LeafIndex)
    (m : Message) (r : Randomizer) :
    Security.Partner.input (toSecParam P) (toSecDigest root) (toSecLeaf e)
        (toSecMsg m, toSecRand r) =
      keccakTag ++ digestInput r P root m e := by
  unfold Security.Partner.input Security.Concrete.CacheView.encodingInput
    Security.Concrete.encodingHashInput digestInput
  have h1 : bytesBE 20 (toSecRand r) = bigEndianBytes 20 r := rfl
  have h2 : bytesLE 20 (toSecParam P) = littleEndianBytes 20 P := rfl
  have h3 : bytesLE 20 (toSecDigest root) = littleEndianBytes 20 root := rfl
  have h4 : Security.Concrete.encodingFrame = frame := rfl
  have h5 : bytesLE 40 (toSecMsg m) = littleEndianBytes 40 m := by
    unfold bytesLE littleEndianBytes toSecMsg
    refine congrArg List.ofFn (funext fun i => ?_)
    apply congrArg UInt8.ofBitVec
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change (BitVec.extractLsb' (8 * i.val) 8 (BitVec.cast (rfl : 320 = 8 * 40) m)).getLsbD j =
      (BitVec.extractLsb' (8 * i.val) 8 m).getLsbD j
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast]
  have h6 : bytesBE 4 (BitVec.ofNat 32 (toSecLeaf e).val) =
      bigEndianBytes 4 (BitVec.ofNat 32 e.val) := rfl
  rw [h1, h2, h3, h4, h5, h6]
  simp only [List.append_assoc]

theorem codeword_valid_iff (d : Digest) :
    Codeword.Valid d ↔ Security.TargetSum.ValidDigest (toSecDigest d) := by
  have hchain : chainCount = Security.numChains := by
    unfold chainCount Security.numChains; rfl
  let eChain : ChainIndex ≃ Security.ChainIndex :=
    ⟨fun i => ⟨i.val, hchain ▸ i.isLt⟩, fun i => ⟨i.val, hchain.symm ▸ i.isLt⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hsum : digitSum (digestDigits (n := chainCount) d) =
      Security.TargetSum.sum (Security.TargetSum.digestEncoding (toSecDigest d)) := by
    unfold digitSum Security.TargetSum.sum
    refine Fintype.sum_equiv eChain _ _ fun i => ?_
    rfl
  have hvalid : Codeword.Valid d ↔
      Security.TargetSum.Valid (Security.TargetSum.digestEncoding (toSecDigest d)) := by
    unfold Codeword.Valid Security.TargetSum.Valid
    rw [hsum]
    rfl
  rw [hvalid]
  constructor
  · intro hv
    exact ⟨Security.TargetSum.digestEncoding (toSecDigest d),
      Security.TargetSum.decodeDigest_eq_some_iff.mpr ⟨rfl, hv⟩⟩
  · rintro ⟨w, hw⟩
    obtain ⟨rfl, hv⟩ := Security.TargetSum.decodeDigest_eq_some_iff.mp hw
    exact hv

theorem codeword_decode_eq_some_iff (d : Digest) :
    (∃ w, Codeword.decode d = some w) ↔ Security.TargetSum.ValidDigest (toSecDigest d) := by
  rw [← codeword_valid_iff]
  unfold Codeword.decode
  by_cases hv : Codeword.Valid d <;> simp [hv]

theorem codeword_decode_eq_none_iff (d : Digest) :
    Codeword.decode d = none ↔ ¬Security.TargetSum.ValidDigest (toSecDigest d) := by
  rw [← codeword_valid_iff]
  unfold Codeword.decode
  by_cases hv : Codeword.Valid d <;> simp [hv]

/-! ## Projecting `Sim.State.log` onto `QueryCache Security.HashSpec` -/

/-- Project a unified-oracle log `D → Option Rng` onto a `QueryCache Security.HashSpec` by matching
`keccakTag`-prefixed Keccak inputs. -/
def toHashCache (log : D → Option Rng) : QueryCache Security.HashSpec :=
  QueryCache.ofFn fun (x : HashInput) =>
    if x.take keccakTag.length = keccakTag then
      (log (.inl (x.drop keccakTag.length))).map toSecOut
    else none

theorem toHashCache_keccak (log : D → Option Rng) (raw : HashInput) :
    toHashCache log (keccakTag ++ raw) = (log (.inl raw)).map toSecOut := by
  unfold toHashCache
  simp [keccakTag]

theorem toHashCache_partnerInput (log : D → Option Rng) (P : PublicParameter) (root : Digest)
    (e : LeafIndex) (m : Message) (r : Randomizer) :
    toHashCache log (Security.Partner.input (toSecParam P) (toSecDigest root) (toSecLeaf e)
        (toSecMsg m, toSecRand r)) =
      (log (.inl (digestInput r P root m e))).map toSecOut := by
  rw [partnerInput_eq, toHashCache_keccak]

theorem toHashCache_update_keccak (log : D → Option Rng) (raw : HashInput) (y : Rng) :
    toHashCache (Function.update log (.inl raw) (some y)) =
      (toHashCache log).cacheQuery (keccakTag ++ raw) (toSecOut y) := by
  refine QueryCache.ext fun (x : HashInput) => ?_
  by_cases hx : x = keccakTag ++ raw
  · subst hx
    rw [QueryCache.cacheQuery_self, toHashCache_keccak, Function.update_self]
    rfl
  · rw [QueryCache.cacheQuery_of_ne _ _ hx]
    unfold toHashCache
    simp only [QueryCache.ofFn_apply]
    by_cases hpre : x.take keccakTag.length = keccakTag
    · rw [ite_eq_left hpre, ite_eq_left hpre]
      have hne : (Sum.inl (x.drop keccakTag.length) : D) ≠ .inl raw := by
        intro heq
        apply hx
        have hdrop := Sum.inl.inj heq
        rw [← List.take_append_drop keccakTag.length x, hpre, hdrop]
      rw [Function.update_of_ne hne]
    · rw [ite_eq_right hpre, ite_eq_right hpre]

theorem toHashCache_update_partnerInput (log : D → Option Rng) (P : PublicParameter) (root : Digest)
    (e : LeafIndex) (m : Message) (r : Randomizer) (y : Rng) :
    toHashCache (Function.update log (.inl (digestInput r P root m e)) (some y)) =
      (toHashCache log).cacheQuery
        (Security.Partner.input (toSecParam P) (toSecDigest root) (toSecLeaf e)
          (toSecMsg m, toSecRand r))
        (toSecOut y) := by
  rw [partnerInput_eq, toHashCache_update_keccak]

theorem toHashCache_update_inr (log : D → Option Rng) (raw : HashInput) (y : Rng) :
    toHashCache (Function.update log (.inr raw) (some y)) = toHashCache log := by
  refine QueryCache.ext fun (x : HashInput) => ?_
  unfold toHashCache
  simp only [QueryCache.ofFn_apply]
  by_cases hpre : x.take keccakTag.length = keccakTag
  · rw [ite_eq_left hpre, ite_eq_left hpre, Function.update_of_ne (by simp)]
  · rw [ite_eq_right hpre, ite_eq_right hpre]

theorem toHashCache_empty : toHashCache (fun _ => none) = (∅ : QueryCache Security.HashSpec) := by
  refine QueryCache.ext fun (x : HashInput) => ?_
  unfold toHashCache
  simp only [QueryCache.ofFn_apply, QueryCache.empty_apply]
  split_ifs <;> rfl

/-! ## Decoding which `(u, e, m, r)` a unified-oracle input belongs to -/

theorem publicKey_ext {a b : PublicKey} (hr : a.root = b.root) (hp : a.parameter = b.parameter) :
    a = b := by
  cases a; cases b; cases hr; cases hp; rfl

open Classical in
/-- If `x` is a digest input for some user `u` of `pk`, return `(u, e, m, r)`. -/
noncomputable def decodeKey (pk : Fin N → PublicKey) (x : D) :
    Option (Fin N × LeafIndex × Message × Randomizer) :=
  if h : ∃ u e m r, x = .inl (digestInput r (pk u).parameter (pk u).root m e) then
    some (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
      h.choose_spec.choose_spec.choose_spec.choose)
  else none

theorem decodeKey_eq_some {pk : Fin N → PublicKey} {x : D}
    {u : Fin N} {e : LeafIndex} {m : Message} {r : Randomizer}
    (h : decodeKey pk x = some (u, e, m, r)) :
    x = .inl (digestInput r (pk u).parameter (pk u).root m e) := by
  classical
  unfold decodeKey at h
  split at h
  · rename_i hex
    have hinj := Option.some.inj h
    have h1 : hex.choose = u := congrArg Prod.fst hinj
    have h2 : hex.choose_spec.choose = e := congrArg (fun p => p.2.1) hinj
    have h3 : hex.choose_spec.choose_spec.choose = m := congrArg (fun p => p.2.2.1) hinj
    have h4 : hex.choose_spec.choose_spec.choose_spec.choose = r := congrArg (fun p => p.2.2.2) hinj
    rw [← h1, ← h2, ← h3, ← h4]
    exact hex.choose_spec.choose_spec.choose_spec.choose_spec
  · cases h

theorem decodeKey_digest {pk : Fin N → PublicKey} (hinj : Function.Injective pk)
    (u : Fin N) (e : LeafIndex) (m : Message) (r : Randomizer) :
    decodeKey pk (.inl (digestInput r (pk u).parameter (pk u).root m e)) = some (u, e, m, r) := by
  classical
  have hex : ∃ u' e' m' r',
      (Sum.inl (digestInput r (pk u).parameter (pk u).root m e) : D) =
        .inl (digestInput r' (pk u').parameter (pk u').root m' e') := ⟨u, e, m, r, rfl⟩
  unfold decodeKey
  rw [dite_eq_left hex]
  have hspec := hex.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨hr, hP, hrt, hm, he⟩ := digestInput_inj (Sum.inl.inj hspec)
  have hu : u = hex.choose := hinj (publicKey_ext hrt hP)
  exact congrArg some (Prod.ext hu.symm (Prod.ext he.symm (Prod.ext hm.symm hr.symm)))

theorem decodeKey_eq_none_not_partnerInput {pk : Fin N → PublicKey} {raw : HashInput}
    (h : decodeKey pk (.inl raw) = none) (u : Fin N) (e : LeafIndex)
    (p : Security.Partner.Position) :
    keccakTag ++ raw ≠
      Security.Partner.input (toSecParam (pk u).parameter) (toSecDigest (pk u).root)
        (toSecLeaf e) p := by
  rcases p with ⟨m, r⟩
  have hm : m = toSecMsg (ofSecMsg m) := (toSecMsg_ofSecMsg m).symm
  have hr : r = toSecRand (ofSecRand r) := (toSecRand_ofSecRand r).symm
  intro heq
  rw [hm, hr, partnerInput_eq] at heq
  have hraw := List.append_cancel_left heq
  classical
  unfold decodeKey at h
  rw [dite_eq_left ⟨u, e, ofSecMsg m, ofSecRand r, congrArg Sum.inl hraw⟩] at h
  cases h

theorem decodeKey_other_ue_not_partnerInput {pk : Fin N → PublicKey} (hinj : Function.Injective pk)
    {u u' : Fin N} {e e' : LeafIndex} {m : Message} {r : Randomizer}
    (hne : (u', e') ≠ (u, e)) (p : Security.Partner.Position) :
    Security.Partner.input (toSecParam (pk u).parameter) (toSecDigest (pk u).root) (toSecLeaf e)
        (toSecMsg m, toSecRand r) ≠
      Security.Partner.input (toSecParam (pk u').parameter) (toSecDigest (pk u').root)
        (toSecLeaf e') p := by
  rcases p with ⟨m', r'⟩
  have hm' : m' = toSecMsg (ofSecMsg m') := (toSecMsg_ofSecMsg m').symm
  have hr' : r' = toSecRand (ofSecRand r') := (toSecRand_ofSecRand r').symm
  intro heq
  rw [hm', hr', partnerInput_eq, partnerInput_eq] at heq
  obtain ⟨_, hP, hrt, _, he⟩ := digestInput_inj (List.append_cancel_left heq)
  exact hne (Prod.ext (hinj (publicKey_ext hrt hP)).symm he.symm)

/-! ## Bridging `average` over `Rng` to `Security.Partner.ex` -/

/-- Re-pair `Rng = BitVec 256 × BitVec 12800` as `Security.HashOutput × (BitVec 96 × Security.Digest)`
whose first projection is `toSecOut`. -/
def rngToSecEquiv : Rng ≃ Security.HashOutput × (BitVec (256 - digestBits) × Security.Digest) :=
  ((loHiEquiv.trans (secDigestEquiv.prodCongr (Equiv.refl _))).prodCongr
      ((Equiv.mk (BitVec.cast xofBits_eq) (BitVec.cast xofBits_eq.symm)
          (fun _ => by simp) (fun _ => by simp)).trans
        Security.Rom.hashOutputEquivDigestPair)).trans
    ((Equiv.mk
        (fun p => ((p.2.1, p.1.1), (p.1.2, p.2.2)))
        (fun q => ((q.1.2, q.2.1), (q.1.1, q.2.2)))
        (fun _ => rfl) (fun _ => rfl)).trans
      (Security.Rom.hashOutputEquivDigestPair.symm.prodCongr (Equiv.refl _)))

theorem rngToSecEquiv_fst (y : Rng) : (rngToSecEquiv y).1 = toSecOut y := rfl

theorem average_toSecOut_eq_ex (f : Security.HashOutput → ℝ≥0∞) :
    average (fun y : Rng => f (toSecOut y)) = Security.Partner.ex f := by
  change average (fun y : Rng => f (rngToSecEquiv y).1) = _
  rw [average_equiv rngToSecEquiv (fun q => f q.1),
    average_fst (α := Security.HashOutput) (β := BitVec (256 - digestBits) × Security.Digest) f]
  unfold average Security.Partner.ex
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Fintype.sum_congr _ _ fun u => ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton, mul_comm]

open Classical in
theorem average_valid_eq_landing :
    average (fun y : Rng =>
      if Security.TargetSum.ValidDigest (toSecDigest (truncateHash y.1)) then (1 : ℝ≥0∞) else 0) =
      Security.Partner.landing := by
  have heq : (fun y : Rng =>
        if Security.TargetSum.ValidDigest (toSecDigest (truncateHash y.1)) then (1 : ℝ≥0∞) else 0) =
      (fun y : Rng =>
        if Security.TargetSum.ValidDigest (Security.truncateHash (toSecOut y))
          then (1 : ℝ≥0∞) else 0) :=
    funext fun y => by rw [secTruncate_toSecOut]
  rw [heq, average_toSecOut_eq_ex (fun u =>
    if Security.TargetSum.ValidDigest (Security.truncateHash u) then (1 : ℝ≥0∞) else 0),
    Security.Partner.ex_valid]

/-! ## Unfolding one step of `otsScan` under `gameLazy` -/

theorem lazyHash_digest_run_fresh {x : D} (hx : IsAnyDigestInput x) {s : Sim.State D Rng}
    {hs : HState (Coord N) (Val (N := N)) D Rng} (hlog : s.log x = none) (hfr : Fresh (s, hs)) :
    (lazyHash (builder N).graph x).run (s, hs) =
      (fun y : Rng => (y,
        { s with log := Function.update s.log x (some y) },
        { hs with base := hs.base.cacheQuery x y })) <$> ($ᵗ Rng) := by
  rw [lazyHash_run_fresh (builder N).graph hlog (findL_of_digest hs.known hx) (hfr x hlog)]
  refine congrArg (· <$> ($ᵗ Rng)) (funext fun y => ?_)
  simp [hashFreshL, findCost_of_digest hs.known hx, targetCost_of_digest hs.known hx,
    anyL_of_digest hs.known hx]

theorem otsScan_lazy_succ (P : PublicParameter) (root : Digest) (e : LeafIndex) (m : Message)
    (base : Randomizer) (attempts offset : ℕ) (z : SimState N) :
    (simulateQ (gameLazy (N := N)) (liftWorld (simulateQ uHash
        (otsScan (m := OracleComp SchemeHashSpec) P root e m base (attempts + 1) offset)))).run z =
      (lazyHash (builder N).graph (.inl (digestInput (base + BitVec.ofNat digestBits offset)
        P root m e))).run z >>= fun r =>
        match Codeword.decode (truncateHash r.1.1) with
        | some w => pure (some (base + BitVec.ofNat digestBits offset, w), r.2)
        | none => (simulateQ (gameLazy (N := N)) (liftWorld (simulateQ uHash
            (otsScan (m := OracleComp SchemeHashSpec) P root e m base attempts (offset + 1))))).run r.2 := by
  conv_lhs => unfold otsScan
  rw [simulateQ_liftWorld, simulateQ_bind, simulateQ_bind, StateT.run_bind]
  have h1 : (simulateQ (fun t => gameLazy (N := N) (.inl t)) (simulateQ uHash
      (messageDigestWithHash (m := OracleComp SchemeHashSpec) P root e m
        (base + BitVec.ofNat digestBits offset)))).run z =
      (fun r : Rng × SimState N => (truncateHash r.1.1, r.2)) <$>
        (lazyHash (builder N).graph (.inl (digestInput (base + BitVec.ofNat digestBits offset)
          P root m e))).run z := by
    unfold messageDigestWithHash oracleHashWithHash
    rw [simulateQ_bind, simulateQ_bind, StateT.run_bind]
    have hq : simulateQ (fun t => gameLazy (N := N) (.inl t)) (simulateQ uHash
        (liftM (SchemeHashSpec.query (.inl (digestInput (base + BitVec.ofNat digestBits offset)
          P root m e))))) =
        (fun o : Rng => o.1) <$> lazyHash (builder N).graph
          (.inl (digestInput (base + BitVec.ofNat digestBits offset) P root m e)) := by
      rw [simulateQ_spec_query]; unfold uHash
      rw [simulateQ_map, simulateQ_spec_query, gameLazy_hash]; rfl
    change ((simulateQ (fun t => gameLazy (N := N) (.inl t)) (simulateQ uHash
        (liftM (SchemeHashSpec.query (.inl (digestInput (base + BitVec.ofNat digestBits offset)
          P root m e)))))).run z >>= _) = _
    rw [hq, StateT.run_map]
    simp only [map_eq_bind_pure_comp, bind_assoc, simulateQ_pure, StateT.run_pure]
    rfl
  rw [h1, bind_map_left]
  refine bind_congr fun r => ?_
  cases Codeword.decode (truncateHash r.1.1) with
  | some w =>
    simp only [simulateQ_pure, StateT.run_pure]
  | none =>
    rw [simulateQ_liftWorld]

/-! ## 1. Cached-selection probability law for `otsScan` -/

theorem otsScan_lazy_selection_eq_reach (P : PublicParameter) (root : Digest) (e : LeafIndex)
    (m : Message) (base : Randomizer) (st : Security.Randomness → St) (y : Randomizer) :
    ∀ (A offset : ℕ) (z : SimState N),
      Fresh z → A ≤ 2 ^ Security.randomnessBits →
      Security.Partner.status (toHashCache z.1.log) (toSecParam P) (toSecDigest root)
          (toSecLeaf e) (toSecMsg m, toSecRand y) = .hit →
      (∀ j < A, Security.Partner.status (toHashCache z.1.log) (toSecParam P) (toSecDigest root)
          (toSecLeaf e) (toSecMsg m, toSecRand base + BitVec.ofNat Security.randomnessBits (offset + j)) =
        st (toSecRand base + BitVec.ofNat Security.randomnessBits (offset + j))) →
      Pr{let res ← (simulateQ (gameLazy (N := N)) (liftWorld (simulateQ uHash
          (otsScan (m := OracleComp SchemeHashSpec) P root e m base A offset)))).run z}[
          ∃ w, res.1 = some (y, w)] =
        reach Security.Partner.nextRand Security.Partner.landing st (toSecRand y) A
          (toSecRand base + BitVec.ofNat Security.randomnessBits offset)
  | 0, _, _, _, _, _, _ => by
    simp [otsScan, simulateQ_liftWorld, simulateQ_pure, StateT.run_pure, reach]
  | A + 1, offset, ⟨s, hs⟩, hfr, hA, hy, hst => by
    classical
    set cur := base + BitVec.ofNat digestBits offset with hcur
    have hcur_sec : toSecRand cur = toSecRand base + BitVec.ofNat Security.randomnessBits offset := rfl
    have hnext : Security.Partner.nextRand (toSecRand cur) =
        toSecRand base + BitVec.ofNat Security.randomnessBits (offset + 1) :=
      Security.Scan.nextRand_trial (toSecRand base) offset
    have hstr : Security.Partner.status (toHashCache s.log) (toSecParam P) (toSecDigest root)
        (toSecLeaf e) (toSecMsg m, toSecRand cur) = st (toSecRand cur) := by
      simpa [hcur_sec] using hst 0 (Nat.succ_pos A)
    have hshift : ∀ j < A, Security.Partner.status (toHashCache s.log) (toSecParam P)
        (toSecDigest root) (toSecLeaf e)
        (toSecMsg m, toSecRand base + BitVec.ofNat Security.randomnessBits (offset + 1 + j)) =
        st (toSecRand base + BitVec.ofNat Security.randomnessBits (offset + 1 + j)) := fun j hj => by
      rw [show offset + 1 + j = offset + (j + 1) by omega]
      exact hst (j + 1) (by omega)
    rw [otsScan_lazy_succ]
    have hdig : IsAnyDigestInput (.inl (digestInput cur P root m e)) := ⟨_, _, _, _, _, rfl⟩
    cases hlog : s.log (.inl (digestInput cur P root m e)) with
    | some out =>
      rw [lazyHash_run_logged (builder N).graph hlog, pure_bind]
      cases hdec : Codeword.decode (truncateHash out.1) with
      | some w =>
        have hv : Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1)) :=
          (codeword_decode_eq_some_iff _).mp ⟨w, hdec⟩
        rw [prEvent_pure]
        by_cases hcy : cur = y
        · subst hcy
          rw [← hcur_sec, reach_self, ite_eq_left ⟨w, rfl⟩]
        · have hcy_sec : toSecRand cur ≠ toSecRand y := fun h => hcy (toSecRand_injective h)
          have hhit : st (toSecRand cur) = .hit := by
            rw [← hstr]
            simp [Security.Partner.status, toHashCache_partnerInput, hlog,
              secTruncate_toSecOut, hv]
          rw [← hcur_sec, reach_succ_hit A hcy_sec hhit, ite_eq_right]
          rintro ⟨w', hw'⟩
          exact hcy (Prod.mk.inj (Option.some.inj hw')).1
      | none =>
        have hnv : ¬Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1)) :=
          (codeword_decode_eq_none_iff _).mp hdec
        have hmiss : st (toSecRand cur) = .miss := by
          rw [← hstr]
          simp [Security.Partner.status, toHashCache_partnerInput, hlog,
            secTruncate_toSecOut, hnv]
        have hcy_sec : toSecRand cur ≠ toSecRand y := by
          intro heq
          rw [heq] at hstr hmiss
          rw [hy] at hstr
          rw [← hstr] at hmiss
          cases hmiss
        rw [← hcur_sec, reach_succ_miss A hcy_sec hmiss, hnext]
        exact otsScan_lazy_selection_eq_reach P root e m base st y A (offset + 1) (s, hs)
          hfr (by omega) hy hshift
    | none =>
      have hfresh : st (toSecRand cur) = .fresh := by
        rw [← hstr]
        simp [Security.Partner.status, toHashCache_partnerInput, hlog]
      have hcy_sec : toSecRand cur ≠ toSecRand y := by
        intro heq
        rw [heq] at hstr hfresh
        rw [hy] at hstr
        rw [← hstr] at hfresh
        cases hfresh
      have hcy : cur ≠ y := fun h => hcy_sec (congrArg toSecRand h)
      rw [lazyHash_digest_run_fresh hdig hlog hfr, bind_map_left,
        ← expectedValue_ite_one, expectedValue_bind, expectedValue_uniformSample,
        ← hcur_sec, reach_succ_fresh A hcy_sec hfresh, hnext]
      have hbody : ∀ out : Rng,
          expectedValue (match Codeword.decode (truncateHash out.1) with
            | some w => pure (some (cur, w),
                { s with log := Function.update s.log (.inl (digestInput cur P root m e)) (some out) },
                { hs with base := hs.base.cacheQuery (.inl (digestInput cur P root m e)) out })
            | none => (simulateQ (gameLazy (N := N)) (liftWorld (simulateQ uHash
                (otsScan (m := OracleComp SchemeHashSpec) P root e m base A (offset + 1))))).run
                ({ s with log := Function.update s.log (.inl (digestInput cur P root m e)) (some out) },
                 { hs with base := hs.base.cacheQuery (.inl (digestInput cur P root m e)) out }))
            (fun res => if ∃ w, res.1 = some (y, w) then (1 : ℝ≥0∞) else 0) =
          (if Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1))
            then (0 : ℝ≥0∞) else 1) *
            reach Security.Partner.nextRand Security.Partner.landing st (toSecRand y) A
              (toSecRand base + BitVec.ofNat Security.randomnessBits (offset + 1)) := by
        intro out
        cases hdec : Codeword.decode (truncateHash out.1) with
        | some w =>
          have hv : Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1)) :=
            (codeword_decode_eq_some_iff _).mp ⟨w, hdec⟩
          rw [expectedValue_pure, ite_eq_left (t := (0 : ℝ≥0∞)) hv, zero_mul, ite_eq_right]
          rintro ⟨w', hw'⟩; exact hcy (Prod.mk.inj (Option.some.inj hw')).1
        | none =>
          have hnv : ¬Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1)) :=
            (codeword_decode_eq_none_iff _).mp hdec
          rw [ite_eq_right hnv, one_mul, expectedValue_ite_one]
          have hfr' : Fresh ({ s with log := Function.update s.log (.inl (digestInput cur P root m e)) (some out) },
              { hs with base := hs.base.cacheQuery (.inl (digestInput cur P root m e)) out }) := by
            intro x' hx'
            dsimp only at hx'
            have hne : x' ≠ .inl (digestInput cur P root m e) := fun h => by
              subst h; simp at hx'
            rw [Function.update_of_ne hne] at hx'
            exact (QueryCache.cacheQuery_of_ne _ _ hne).trans (hfr x' hx')
          have hupd : toHashCache (Function.update s.log (.inl (digestInput cur P root m e)) (some out)) =
              (toHashCache s.log).cacheQuery
                (Security.Partner.input (toSecParam P) (toSecDigest root) (toSecLeaf e)
                  (toSecMsg m, toSecRand cur))
                (toSecOut out) :=
            toHashCache_update_partnerInput s.log P root e m cur out
          refine otsScan_lazy_selection_eq_reach P root e m base st y A (offset + 1) _ hfr'
            (by omega) ?_ ?_
          · rw [hupd, Security.Partner.status_cacheQuery (toSecMsg m, toSecRand cur)
                (toSecMsg m, toSecRand y) (toSecOut out),
              ite_eq_right (fun h => hcy_sec (Prod.mk.inj h).2.symm)]
            exact hy
          · intro j hj
            have hne_r : toSecRand base + BitVec.ofNat Security.randomnessBits (offset + 1 + j) ≠
                toSecRand cur := by
              rw [hcur_sec, show offset + 1 + j = offset + (j + 1) by omega]
              exact Security.Scan.trial_ne (toSecRand base) offset (j + 1) (by omega) (by omega)
            rw [hupd, Security.Partner.status_cacheQuery (toSecMsg m, toSecRand cur) _
                (toSecOut out),
              ite_eq_right (fun h => hne_r (Prod.mk.inj h).2)]
            exact hshift j hj
      refine (congrArg average (funext fun out => hbody out)).trans ?_
      rw [show (fun out : Rng =>
            (if Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1))
              then (0 : ℝ≥0∞) else 1) *
            reach Security.Partner.nextRand Security.Partner.landing st (toSecRand y) A
              (toSecRand base + BitVec.ofNat Security.randomnessBits (offset + 1))) =
          (fun out : Rng =>
            reach Security.Partner.nextRand Security.Partner.landing st (toSecRand y) A
              (toSecRand base + BitVec.ofNat Security.randomnessBits (offset + 1)) *
            (if Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1))
              then (0 : ℝ≥0∞) else 1)) from funext fun _ => mul_comm _ _,
        average_const_mul, mul_comm]
      refine congrArg (· * reach Security.Partner.nextRand Security.Partner.landing st
        (toSecRand y) A (toSecRand base + BitVec.ofNat Security.randomnessBits (offset + 1))) ?_
      have hsum : average (fun out : Rng =>
            if Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1))
              then (1 : ℝ≥0∞) else 0) +
          average (fun out : Rng =>
            if Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1))
              then (0 : ℝ≥0∞) else 1) = 1 := by
        rw [← average_add]
        refine (congrArg average (funext fun out => ?_)).trans (average_const 1)
        by_cases hv : Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1))
        · rw [ite_eq_left hv, ite_eq_left hv, add_zero]
        · rw [ite_eq_right hv, ite_eq_right hv, zero_add]
      rw [average_valid_eq_landing, add_comm] at hsum
      exact ENNReal.eq_sub_of_add_eq Security.Partner.landing_ne_top hsum

theorem randomizerAttemptLimit_eq_signingAttemptLimit :
    randomizerAttemptLimit = signingAttemptLimit := by
  unfold randomizerAttemptLimit signingAttemptLimit; rfl

theorem randomizerAttemptLimit_le : randomizerAttemptLimit ≤ 2 ^ Security.randomnessBits := by
  rw [randomizerAttemptLimit_eq_signingAttemptLimit]
  exact Security.Scan.signingAttemptLimit_le

theorem prEvent_askBase_otsScan_eq_average {u : Fin N} {e : LeafIndex} {m : Message}
    {P_ : PublicParameter} {root : Digest} {z : SimState N}
    (hnone : z.2.known (partC (randNode u e m) .lo) = none) (hfr : Fresh z)
    (Q : Option (Randomizer × Encoding) × Sim.State D Rng → Prop) [DecidablePred Q] :
    Pr{let r ← (simulateQ (gameLazy (N := N)) (do
        let base ← askBase u e m
        liftWorld (simulateQ uHash
          (otsScan (m := OracleComp SchemeHashSpec) P_ root e m base randomizerAttemptLimit 0)))).run z}[
        Q (r.1, r.2.1)] =
      average fun base : Randomizer =>
        Pr{let r ← (simulateQ (gameLazy (N := N)) (liftWorld (simulateQ uHash
          (otsScan (m := OracleComp SchemeHashSpec) P_ root e m base randomizerAttemptLimit 0)))).run z}[
          Q (r.1, r.2.1)] := by
  have hindep : ∀ (A offset : ℕ) (base : Randomizer) (s : Sim.State D Rng)
      (hs₁ hs₂ : HState (Coord N) (Val (N := N)) D Rng),
      Fresh (s, hs₁) → hs₁.base = hs₂.base →
      Pr{let r ← (simulateQ (gameLazy (N := N)) (liftWorld (simulateQ uHash
          (otsScan (m := OracleComp SchemeHashSpec) P_ root e m base A offset)))).run (s, hs₁)}[
          Q (r.1, r.2.1)] =
      Pr{let r ← (simulateQ (gameLazy (N := N)) (liftWorld (simulateQ uHash
          (otsScan (m := OracleComp SchemeHashSpec) P_ root e m base A offset)))).run (s, hs₂)}[
          Q (r.1, r.2.1)] := by
    intro A
    induction A with
    | zero =>
      intro offset base s hs₁ hs₂ _ _
      simp [otsScan, simulateQ_liftWorld, simulateQ_pure, StateT.run_pure]
    | succ A ih =>
      intro offset base s hs₁ hs₂ hfr₁ hbase
      have hfr₂ : Fresh (s, hs₂) := fun x hx => by rw [← hbase]; exact hfr₁ x hx
      rw [otsScan_lazy_succ, otsScan_lazy_succ]
      cases hlog : s.log (.inl (digestInput (base + BitVec.ofNat digestBits offset) P_ root m e)) with
      | some out =>
        rw [lazyHash_run_logged (builder N).graph hlog, lazyHash_run_logged (builder N).graph hlog,
          pure_bind, pure_bind]
        cases Codeword.decode (truncateHash out.1) with
        | some w => simp
        | none => exact ih (offset + 1) base s hs₁ hs₂ hfr₁ hbase
      | none =>
        have hdig' : IsAnyDigestInput (.inl (digestInput (base + BitVec.ofNat digestBits offset)
            P_ root m e)) := ⟨_, _, _, _, _, rfl⟩
        rw [lazyHash_digest_run_fresh hdig' hlog hfr₁, lazyHash_digest_run_fresh hdig' hlog hfr₂,
          bind_map_left, bind_map_left, ← expectedValue_ite_one, ← expectedValue_ite_one,
          expectedValue_bind, expectedValue_bind, expectedValue_uniformSample,
          expectedValue_uniformSample]
        refine congrArg average (funext fun out => ?_)
        cases Codeword.decode (truncateHash out.1) with
        | some w => simp
        | none =>
          rw [expectedValue_ite_one, expectedValue_ite_one]
          refine ih (offset + 1) base _ _ _ (fun x' hx' => ?_) (by simp [hbase])
          dsimp only at hx'
          have hne : x' ≠ .inl (digestInput (base + BitVec.ofNat digestBits offset) P_ root m e) :=
            fun h => by subst h; simp at hx'
          rw [Function.update_of_ne hne] at hx'
          exact (QueryCache.cacheQuery_of_ne _ _ hne).trans (hfr₁ x' hx')
  rw [simulateQ_bind, StateT.run_bind, simulateQ_gameLazy_askBase, ← expectedValue_ite_one,
    expectedValue_bind]
  have h1 : simulateQ (lazySim (builder N).graph) (revealPart (randNode u e m) .lo) =
      (fun x : Val (partC (randNode u e m) .lo) => asDigest x) <$>
        lazyReveal (builder N).graph (partC (randNode u e m) .lo) := by
    have hm := simulateQ_map (lazySim (builder N).graph) (revealCoord (partC (randNode u e m) .lo))
      (fun x : Val (partC (randNode u e m) .lo) => asDigest x)
    rw [simulateQ_revealCoord] at hm
    exact hm
  have h2 : simulateQ (lazySim (builder N).graph) (revealBase u e m) =
      reverseBytes20 <$> ((fun x : Val (partC (randNode u e m) .lo) => asDigest x) <$>
        lazyReveal (builder N).graph (partC (randNode u e m) .lo)) := by
    have hm := simulateQ_map (lazySim (builder N).graph) (revealPart (randNode u e m) .lo)
      reverseBytes20
    rw [h1] at hm
    exact hm
  rw [h2, StateT.run_map, StateT.run_map, lazyReveal_run, hnone]
  dsimp only
  rw [Functor.map_map, Functor.map_map, expectedValue_map, expectedValue_uniformSample]
  have hstep : ∀ d : Val (partC (randNode u e m) .lo),
      expectedValue ((simulateQ (gameLazy (N := N)) (liftWorld (simulateQ uHash
        (otsScan (m := OracleComp SchemeHashSpec) P_ root e m (reverseBytes20 (asDigest d))
          randomizerAttemptLimit 0)))).run
        (z.1, { z.2 with known := Function.update z.2.known (partC (randNode u e m) .lo) (some d) }))
        (fun r => if Q (r.1, r.2.1) then (1 : ℝ≥0∞) else 0) =
      Pr{let r ← (simulateQ (gameLazy (N := N)) (liftWorld (simulateQ uHash
        (otsScan (m := OracleComp SchemeHashSpec) P_ root e m (reverseBytes20 (asDigest d))
          randomizerAttemptLimit 0)))).run z}[Q (r.1, r.2.1)] := by
    intro d
    rw [expectedValue_ite_one]
    exact hindep randomizerAttemptLimit 0 (reverseBytes20 (asDigest d)) z.1 _ z.2
      (fun x hx => hfr x hx) rfl
  simp_rw [hstep]
  let eBase : Val (partC (randNode u e m) .lo) ≃ Randomizer :=
    Equiv.trans ⟨asDigest, fun d => d, asDigest_self, asDigest_self⟩
      (Equiv.ofBijective reverseBytes20 reverseBytes20_bijective)
  exact average_equiv eBase (fun base : Randomizer =>
      Pr{let r ← (simulateQ (gameLazy (N := N)) (liftWorld (simulateQ uHash
        (otsScan (m := OracleComp SchemeHashSpec) P_ root e m base
          randomizerAttemptLimit 0)))).run z}[Q (r.1, r.2.1)])

open Classical in
/-- **Cached-selection collision law for `askBase` + `otsScan` under `gameLazy`.** -/
theorem prEvent_askBase_otsScan_partnered_le {u : Fin N} {e : LeafIndex} {m : Message}
    {P_ : PublicParameter} {root : Digest} {z : SimState N}
    (hnone : z.2.known (partC (randNode u e m) .lo) = none) (hfr : Fresh z) :
    Pr{let r ← (simulateQ (gameLazy (N := N)) (do
        let base ← askBase u e m
        liftWorld (simulateQ uHash
          (otsScan (m := OracleComp SchemeHashSpec) P_ root e m base randomizerAttemptLimit 0)))).run z}[
        ∃ rho w, r.1 = some (rho, w) ∧
          Security.Partner.IsPartnered (toHashCache z.1.log) (toSecParam P_) (toSecDigest root)
            (toSecLeaf e) (toSecMsg m, toSecRand rho)] ≤
      Security.Partner.Φ (toHashCache z.1.log) (toSecParam P_) (toSecDigest root) (toSecLeaf e) *
        ((2 ^ Security.digestBits : ℕ) : ℝ≥0∞)⁻¹ := by
  let S : Finset Security.Randomness :=
    Finset.univ.filter fun rho =>
      Security.Partner.IsPartnered (toHashCache z.1.log) (toSecParam P_) (toSecDigest root)
        (toSecLeaf e) (toSecMsg m, rho)
  calc Pr{let r ← (simulateQ (gameLazy (N := N)) (do
          let base ← askBase u e m
          liftWorld (simulateQ uHash
            (otsScan (m := OracleComp SchemeHashSpec) P_ root e m base randomizerAttemptLimit 0)))).run z}[
          ∃ rho w, r.1 = some (rho, w) ∧
            Security.Partner.IsPartnered (toHashCache z.1.log) (toSecParam P_) (toSecDigest root)
              (toSecLeaf e) (toSecMsg m, toSecRand rho)]
      ≤ Pr{let r ← (simulateQ (gameLazy (N := N)) (do
          let base ← askBase u e m
          liftWorld (simulateQ uHash
            (otsScan (m := OracleComp SchemeHashSpec) P_ root e m base randomizerAttemptLimit 0)))).run z}[
          ∃ rho ∈ S, ∃ w, r.1 = some (ofSecRand rho, w)] := by
        refine prEvent_mono_of_support _ _ _ fun r _ h => ?_
        obtain ⟨rho, w, h1, hp⟩ := h
        exact ⟨toSecRand rho, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, w, by simpa using h1⟩
    _ ≤ ∑ rho ∈ S, Pr{let r ← (simulateQ (gameLazy (N := N)) (do
          let base ← askBase u e m
          liftWorld (simulateQ uHash
            (otsScan (m := OracleComp SchemeHashSpec) P_ root e m base randomizerAttemptLimit 0)))).run z}[
          ∃ w, r.1 = some (ofSecRand rho, w)] :=
        prEvent_exists_finset_le S _ _
    _ = ∑ rho ∈ S, Security.Partner.W (toHashCache z.1.log) (toSecParam P_) (toSecDigest root)
          (toSecLeaf e) (toSecMsg m, rho) * ((2 ^ Security.digestBits : ℕ) : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_congr rfl fun rho hrho => ?_
        have hpart : Security.Partner.IsPartnered (toHashCache z.1.log) (toSecParam P_)
            (toSecDigest root) (toSecLeaf e) (toSecMsg m, rho) :=
          (Finset.mem_filter.mp hrho).2
        have hhit : Security.Partner.status (toHashCache z.1.log) (toSecParam P_)
            (toSecDigest root) (toSecLeaf e) (toSecMsg m, rho) = .hit :=
          (Security.Partner.isHit_iff (toSecMsg m, rho)).mp
            ⟨hpart.choose, hpart.choose_spec.1, hpart.choose_spec.2.1⟩
        rw [prEvent_askBase_otsScan_eq_average hnone hfr
          (fun p => ∃ w, p.1 = some (ofSecRand rho, w))]
        have havg_eq := average_equiv secRandEquiv (fun r_sec : Security.Randomness =>
          Pr{let r ← (simulateQ (gameLazy (N := N)) (liftWorld (simulateQ uHash
            (otsScan (m := OracleComp SchemeHashSpec) P_ root e m (ofSecRand r_sec)
              randomizerAttemptLimit 0)))).run z}[∃ w, r.1 = some (ofSecRand rho, w)])
        have hcomp : (fun base : Randomizer =>
            Pr{let r ← (simulateQ (gameLazy (N := N)) (liftWorld (simulateQ uHash
              (otsScan (m := OracleComp SchemeHashSpec) P_ root e m base
                randomizerAttemptLimit 0)))).run z}[∃ w, r.1 = some (ofSecRand rho, w)]) =
            (fun base : Randomizer =>
              Pr{let r ← (simulateQ (gameLazy (N := N)) (liftWorld (simulateQ uHash
                (otsScan (m := OracleComp SchemeHashSpec) P_ root e m (ofSecRand (secRandEquiv base))
                  randomizerAttemptLimit 0)))).run z}[∃ w, r.1 = some (ofSecRand rho, w)]) := rfl
        rw [hcomp, havg_eq]
        unfold average
        rw [div_eq_mul_inv, Fintype.card_bitVec]
        refine congrArg₂ (· * ·) ?_
          (congrArg (fun n : ℕ => ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹)
            (show Security.randomnessBits = Security.digestBits from rfl))
        unfold Security.Partner.W
        rw [← randomizerAttemptLimit_eq_signingAttemptLimit]
        refine Fintype.sum_congr _ _ fun base_sec => ?_
        have hreach := otsScan_lazy_selection_eq_reach P_ root e m (ofSecRand base_sec)
          (fun r' => Security.Partner.status (toHashCache z.1.log) (toSecParam P_)
            (toSecDigest root) (toSecLeaf e) (toSecMsg m, r'))
          (ofSecRand rho) randomizerAttemptLimit 0 z hfr randomizerAttemptLimit_le
          (by simpa using hhit) (fun _ _ => rfl)
        simpa using hreach
    _ ≤ Security.Partner.Φ (toHashCache z.1.log) (toSecParam P_) (toSecDigest root) (toSecLeaf e) *
          ((2 ^ Security.digestBits : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [← Finset.sum_mul]
        refine mul_le_mul' ?_ le_rfl
        unfold Security.Partner.Φ
        rw [Fintype.sum_prod_type, Finset.sum_filter]
        exact Finset.single_le_sum (f := fun m' : Security.Message => ∑ rho : Security.Randomness,
          if Security.Partner.IsPartnered (toHashCache z.1.log) (toSecParam P_) (toSecDigest root)
              (toSecLeaf e) (m', rho) then
            Security.Partner.W (toHashCache z.1.log) (toSecParam P_) (toSecDigest root)
              (toSecLeaf e) (m', rho) else 0)
          (fun _ _ => zero_le) (Finset.mem_univ (toSecMsg m))

/-! ## 2. Support characterization of `otsScan` -/

theorem otsScan_support_facts (P : PublicParameter) (root : Digest) (e : LeafIndex) (m : Message)
    (base : Randomizer) :
    ∀ (A offset : ℕ) {z : SimState N} {res : Option (Randomizer × Encoding) × SimState N},
      res ∈ support ((simulateQ (gameLazy (N := N)) (liftWorld (simulateQ uHash
        (otsScan (m := OracleComp SchemeHashSpec) P root e m base A offset)))).run z) →
      (∀ x y, z.1.log x = some y → res.2.1.log x = some y) ∧
      (∀ x y, z.1.log x = none → res.2.1.log x = some y →
        ∃ r, x = .inl (digestInput r P root m e) ∧
          (res.1.map Prod.fst = some r ∧
              Security.TargetSum.ValidDigest (toSecDigest (truncateHash y.1)) ∨
           ¬Security.TargetSum.ValidDigest (toSecDigest (truncateHash y.1)))) ∧
      (∀ r w, res.1 = some (r, w) →
        ∃ o, res.2.1.log (.inl (digestInput r P root m e)) = some o ∧
          Security.TargetSum.ValidDigest (toSecDigest (truncateHash o.1)))
  | 0, _, _, _, hr => by
    simp [otsScan, simulateQ_liftWorld, simulateQ_pure, StateT.run_pure] at hr
    subst hr
    exact ⟨fun _ _ h => h, fun _ _ h1 h2 => absurd h2 (by rw [h1]; simp),
      fun _ _ h => by cases h⟩
  | A + 1, offset, z, res, hr => by
    rw [otsScan_lazy_succ, mem_support_bind_iff] at hr
    obtain ⟨r1, hr1, hr⟩ := hr
    have hlog1 := log_of_mem_lazyHash (builder N).graph hr1
    have hnew1 : ∀ x y, z.1.log x = none → r1.2.1.log x = some y →
        x = .inl (digestInput (base + BitVec.ofNat digestBits offset) P root m e) ∧ y = r1.1 := by
      intro x y hnone hsome
      have hne_or : x = .inl (digestInput (base + BitVec.ofNat digestBits offset) P root m e) := by
        by_contra hne
        obtain ⟨s, hs⟩ := z
        dsimp only at hnone
        rw [lazyHash_run] at hr1
        rcases hl : s.log _ with _ | _
        · rw [hl, findL_of_digest hs.known ⟨_, _, _, _, _, rfl⟩] at hr1
          simp only [support_map, Set.mem_image] at hr1
          obtain ⟨_, _, h'⟩ := hr1
          cases h'
          simp only [hashFreshL, Function.update_of_ne hne] at hsome
          rw [hnone] at hsome; cases hsome
        · rw [hl, support_pure, Set.mem_singleton_iff] at hr1
          cases hr1
          rw [hnone] at hsome; cases hsome
      subst hne_or
      rw [hlog1.2] at hsome
      exact ⟨rfl, (Option.some.inj hsome).symm⟩
    cases hdec : Codeword.decode (truncateHash r1.1.1) with
    | some w =>
      rw [hdec, support_pure, Set.mem_singleton_iff] at hr
      subst hr
      have hv : Security.TargetSum.ValidDigest (toSecDigest (truncateHash r1.1.1)) :=
        (codeword_decode_eq_some_iff _).mp ⟨w, hdec⟩
      refine ⟨hlog1.1, fun x y hnone hsome => ?_, fun r w' h1 => ?_⟩
      · obtain ⟨rfl, rfl⟩ := hnew1 x y hnone hsome
        exact ⟨_, rfl, Or.inl ⟨rfl, hv⟩⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
        exact ⟨r1.1, hlog1.2, hv⟩
    | none =>
      rw [hdec] at hr
      have hnv : ¬Security.TargetSum.ValidDigest (toSecDigest (truncateHash r1.1.1)) :=
        (codeword_decode_eq_none_iff _).mp hdec
      obtain ⟨hmono2, hnew2, hret2⟩ := otsScan_support_facts P root e m base A (offset + 1) hr
      refine ⟨fun x y hxy => hmono2 x y (hlog1.1 x y hxy), fun x y hnone hsome => ?_, hret2⟩
      cases h1 : r1.2.1.log x with
      | none => exact hnew2 x y h1 hsome
      | some y1 =>
        obtain ⟨rfl, rfl⟩ := hnew1 x y1 hnone h1
        have hy_eq := hmono2 _ r1.1 h1
        rw [hsome] at hy_eq
        obtain rfl := Option.some.inj hy_eq
        exact ⟨_, rfl, Or.inr hnv⟩

/-! ## 3. Fresh-selection collision law for `otsScan` -/

open Classical in
theorem otsScan_fresh_coll_le (P : PublicParameter) (root : Digest) (e : LeafIndex) (m : Message)
    (base : Randomizer) (S : Finset Security.Digest) :
    ∀ (A offset : ℕ) (z : SimState N), Fresh z →
      Pr{let res ← (simulateQ (gameLazy (N := N)) (liftWorld (simulateQ uHash
          (otsScan (m := OracleComp SchemeHashSpec) P root e m base A offset)))).run z}[
          ∃ r w o, res.1 = some (r, w) ∧
            z.1.log (.inl (digestInput r P root m e)) = none ∧
            res.2.1.log (.inl (digestInput r P root m e)) = some o ∧
            toSecDigest (truncateHash o.1) ∈ S] ≤
        ((S.filter Security.TargetSum.ValidDigest).card : ℝ≥0∞) /
          (Security.TargetSum.validDigests.card : ℝ≥0∞)
  | 0, _, _, _ => by
    unfold otsScan
    rw [simulateQ_liftWorld, simulateQ_pure, simulateQ_pure, StateT.run_pure, prEvent_pure,
      ite_eq_right]
    · exact zero_le
    · rintro ⟨_, _, _, h, _⟩; cases h
  | A + 1, offset, ⟨s, hs⟩, hfr => by
    set cur := base + BitVec.ofNat digestBits offset
    rw [otsScan_lazy_succ]
    have hdig : IsAnyDigestInput (.inl (digestInput cur P root m e)) := ⟨_, _, _, _, _, rfl⟩
    cases hlog : s.log (.inl (digestInput cur P root m e)) with
    | some out =>
      rw [lazyHash_run_logged (builder N).graph hlog, pure_bind]
      cases hdec : Codeword.decode (truncateHash out.1) with
      | some w =>
        rw [prEvent_pure, ite_eq_right]
        · exact zero_le
        · rintro ⟨r, w', o, h1, hnone, _, _⟩
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h1)
          rw [hlog] at hnone; cases hnone
      | none =>
        exact otsScan_fresh_coll_le P root e m base S A (offset + 1) (s, hs) hfr
    | none =>
      rw [lazyHash_digest_run_fresh hdig hlog hfr, bind_map_left,
        ← expectedValue_ite_one, expectedValue_bind, expectedValue_uniformSample]
      let α : ℝ≥0∞ := ((S.filter Security.TargetSum.ValidDigest).card : ℝ≥0∞) /
        (Security.TargetSum.validDigests.card : ℝ≥0∞)
      have hbody : ∀ out : Rng,
          expectedValue (match Codeword.decode (truncateHash out.1) with
            | some w => pure (some (cur, w),
                { s with log := Function.update s.log (.inl (digestInput cur P root m e)) (some out) },
                { hs with base := hs.base.cacheQuery (.inl (digestInput cur P root m e)) out })
            | none => (simulateQ (gameLazy (N := N)) (liftWorld (simulateQ uHash
                (otsScan (m := OracleComp SchemeHashSpec) P root e m base A (offset + 1))))).run
                ({ s with log := Function.update s.log (.inl (digestInput cur P root m e)) (some out) },
                 { hs with base := hs.base.cacheQuery (.inl (digestInput cur P root m e)) out }))
            (fun res =>
              if ∃ r w o, res.1 = some (r, w) ∧
                  s.log (.inl (digestInput r P root m e)) = none ∧
                  res.2.1.log (.inl (digestInput r P root m e)) = some o ∧
                  toSecDigest (truncateHash o.1) ∈ S then (1 : ℝ≥0∞) else 0) ≤
          (if Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1)) ∧
              toSecDigest (truncateHash out.1) ∈ S
            then (1 : ℝ≥0∞) else 0) +
          (if Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1))
            then (0 : ℝ≥0∞) else α) := by
        intro out
        cases hdec : Codeword.decode (truncateHash out.1) with
        | some w =>
          have hv : Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1)) :=
            (codeword_decode_eq_some_iff _).mp ⟨w, hdec⟩
          rw [expectedValue_pure, ite_eq_left (t := (0 : ℝ≥0∞)) hv, add_zero]
          by_cases hmem : toSecDigest (truncateHash out.1) ∈ S
          · rw [ite_eq_left (c := Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1)) ∧
              toSecDigest (truncateHash out.1) ∈ S) ⟨hv, hmem⟩]
            split_ifs <;> simp
          · rw [ite_eq_right (c := Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1)) ∧
              toSecDigest (truncateHash out.1) ∈ S) (fun h => hmem h.2), ite_eq_right]
            rintro ⟨r, w', o, h1, _, ho, hoS⟩
            obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h1)
            simp only [Function.update_self, Option.some.injEq] at ho
            subst ho; exact hmem hoS
        | none =>
          have hnv : ¬Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1)) :=
            (codeword_decode_eq_none_iff _).mp hdec
          rw [ite_eq_right (fun h => hnv h.1), ite_eq_right hnv, zero_add, expectedValue_ite_one]
          set s' := { s with log := Function.update s.log (.inl (digestInput cur P root m e)) (some out) }
          set hs' := { hs with base := hs.base.cacheQuery (.inl (digestInput cur P root m e)) out }
          have hfr' : Fresh (s', hs') := by
            intro x' hx'
            have hne : x' ≠ .inl (digestInput cur P root m e) := fun h => by subst h; simp [s'] at hx'
            rw [show s'.log x' = s.log x' from Function.update_of_ne hne _ _] at hx'
            exact (QueryCache.cacheQuery_of_ne _ _ hne).trans (hfr x' hx')
          refine (prEvent_mono_of_support _ _ _ fun res hres hcond => ?_).trans
            (otsScan_fresh_coll_le P root e m base S A (offset + 1) (s', hs') hfr')
          obtain ⟨r, w', o, h1, hs_none, ho, hoS⟩ := hcond
          refine ⟨r, w', o, h1, ?_, ho, hoS⟩
          have hne : r ≠ cur := by
            rintro rfl
            obtain ⟨hmono, _, hret⟩ := otsScan_support_facts P root e m base A (offset + 1) hres
            have hs'_cur : s'.log (.inl (digestInput cur P root m e)) = some out :=
              Function.update_self _ _ _
            have hcur_eq := hmono _ out hs'_cur
            obtain ⟨o', ho', hv'⟩ := hret cur w' h1
            rw [ho'] at hcur_eq
            obtain rfl := Option.some.inj hcur_eq
            exact hnv hv'
          have hne_d : (Sum.inl (digestInput r P root m e) : D) ≠ .inl (digestInput cur P root m e) :=
            fun h => hne (digestInput_inj (Sum.inl.inj h)).1
          show Function.update s.log (.inl (digestInput cur P root m e)) (some out)
            (.inl (digestInput r P root m e)) = none
          rw [Function.update_of_ne hne_d]
          exact hs_none
      refine (average_mono hbody).trans ?_
      rw [average_add]
      have hcard_S : average (fun out : Rng =>
          if Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1)) ∧
              toSecDigest (truncateHash out.1) ∈ S
            then (1 : ℝ≥0∞) else 0) =
          ((S.filter Security.TargetSum.ValidDigest).card : ℝ≥0∞) / 2 ^ Security.digestBits := by
        rw [average_fst (α := HashOutput) (β := XofOutput)
          (fun h => if Security.TargetSum.ValidDigest (toSecDigest (truncateHash h)) ∧
              toSecDigest (truncateHash h) ∈ S
            then (1 : ℝ≥0∞) else 0)]
        have h2 := average_equiv (loHiEquiv.trans (secDigestEquiv.prodCongr (Equiv.refl _)))
          (fun p : Security.Digest × BitVec (256 - digestBits) =>
            if Security.TargetSum.ValidDigest p.1 ∧ p.1 ∈ S then (1 : ℝ≥0∞) else 0)
        change average (fun h : HashOutput =>
          if Security.TargetSum.ValidDigest
              ((loHiEquiv.trans (secDigestEquiv.prodCongr (Equiv.refl _))) h).1 ∧
              ((loHiEquiv.trans (secDigestEquiv.prodCongr (Equiv.refl _))) h).1 ∈ S
            then (1 : ℝ≥0∞) else 0) = _
        rw [h2, average_fst (α := Security.Digest) (β := BitVec (256 - digestBits))
          (fun d => if Security.TargetSum.ValidDigest d ∧ d ∈ S then (1 : ℝ≥0∞) else 0)]
        rw [average_indicator (fun d : Security.Digest => Security.TargetSum.ValidDigest d ∧ d ∈ S)]
        have hf_eq : Finset.univ.filter (fun d : Security.Digest =>
            Security.TargetSum.ValidDigest d ∧ d ∈ S) =
            S.filter Security.TargetSum.ValidDigest := by
          ext d; simp [and_comm]
        rw [hf_eq, Fintype.card_bitVec, Nat.cast_pow, Nat.cast_ofNat]
      have hcard_notV : average (fun out : Rng =>
          if Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1))
            then (0 : ℝ≥0∞) else α) =
          (1 - Security.Partner.landing) * α := by
        have hmul : (fun out : Rng =>
              if Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1))
                then (0 : ℝ≥0∞) else α) =
            fun out => α * if Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1))
              then (0 : ℝ≥0∞) else 1 := by
          funext out; split_ifs <;> simp
        rw [hmul, average_const_mul, mul_comm]
        refine congrArg (· * α) ?_
        have hsum : average (fun out : Rng =>
              if Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1))
                then (1 : ℝ≥0∞) else 0) +
            average (fun out : Rng =>
              if Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1))
                then (0 : ℝ≥0∞) else 1) = 1 := by
          rw [← average_add]
          refine (congrArg average (funext fun out => ?_)).trans (average_const 1)
          by_cases hv : Security.TargetSum.ValidDigest (toSecDigest (truncateHash out.1))
          · rw [ite_eq_left hv, ite_eq_left hv, add_zero]
          · rw [ite_eq_right hv, ite_eq_right hv, zero_add]
        rw [average_valid_eq_landing, add_comm] at hsum
        exact ENNReal.eq_sub_of_add_eq Security.Partner.landing_ne_top hsum
      rw [hcard_S, hcard_notV]
      have hv_pos : (0 : ℝ≥0∞) < Security.TargetSum.validDigests.card := by
        exact_mod_cast (lt_of_lt_of_le (by positivity)
          Security.TargetSum.two_pow_143_le_validDigests_card)
      have hv_ne0 : (Security.TargetSum.validDigests.card : ℝ≥0∞) ≠ 0 := hv_pos.ne'
      have hv_ne_top : (Security.TargetSum.validDigests.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hα_mul : Security.Partner.landing * α =
          ((S.filter Security.TargetSum.ValidDigest).card : ℝ≥0∞) / 2 ^ Security.digestBits := by
        unfold Security.Partner.landing α
        rw [div_eq_mul_inv, div_eq_mul_inv,
          mul_comm (Security.TargetSum.validDigests.card : ℝ≥0∞),
          mul_assoc, ← mul_assoc (Security.TargetSum.validDigests.card : ℝ≥0∞),
          mul_comm (Security.TargetSum.validDigests.card : ℝ≥0∞) _, mul_assoc,
          ENNReal.mul_inv_cancel hv_ne0 hv_ne_top, mul_one, mul_comm,
          Nat.cast_pow, Nat.cast_ofNat]
      rw [← hα_mul, ← add_mul, add_tsub_cancel_of_le Security.Partner.landing_le_one, one_mul]

/-! ## 4. Cached valid digests set and fresh-collision corollary -/

open Classical in
/-- The finite set of valid digests already cached for `(P, root, e)` in `cache`. -/
noncomputable def cachedValidDigests (cache : QueryCache Security.HashSpec) (P : PublicParameter)
    (root : Digest) (e : LeafIndex) : Finset Security.Digest :=
  (Finset.univ.filter fun p : Security.Partner.Position =>
    Security.Partner.IsHit cache (toSecParam P) (toSecDigest root) (toSecLeaf e) p).image fun p =>
    Security.Partner.dig cache (toSecParam P) (toSecDigest root) (toSecLeaf e) p

open Classical in
theorem mem_cachedValidDigests_of_cached {cache : QueryCache Security.HashSpec}
    {P : PublicParameter} {root : Digest} {e : LeafIndex} {p : Security.Partner.Position}
    {o : Security.HashOutput}
    (ho : cache (Security.Partner.input (toSecParam P) (toSecDigest root) (toSecLeaf e) p) =
      some o)
    (hv : Security.TargetSum.ValidDigest (Security.truncateHash o)) :
    Security.truncateHash o ∈ cachedValidDigests cache P root e := by
  unfold cachedValidDigests
  rw [Finset.mem_image]
  refine ⟨p, ?_, ?_⟩
  · rw [Finset.mem_filter]
    refine ⟨?_, ⟨o, ho, hv⟩⟩
    exact @Finset.mem_univ Security.Partner.Position _ p
  · unfold Security.Partner.dig
    rw [ho]
    rfl

open Classical in
theorem card_cachedValidDigests_le_V (cache : QueryCache Security.HashSpec) (P : PublicParameter)
    (root : Digest) (e : LeafIndex) :
    ((cachedValidDigests cache P root e).filter Security.TargetSum.ValidDigest).card ≤
      Security.Partner.V cache (toSecParam P) (toSecDigest root) (toSecLeaf e) := by
  unfold cachedValidDigests
  refine (Finset.card_filter_le _ _).trans ?_
  exact Finset.card_image_le

open Classical in
/-- **Fresh-selection collision law for `askBase` + `otsScan` under `gameLazy`.** -/
theorem prEvent_askBase_otsScan_fresh_coll_le {u : Fin N} {e : LeafIndex} {m : Message}
    {P_ : PublicParameter} {root : Digest} {z : SimState N}
    (hnone : z.2.known (partC (randNode u e m) .lo) = none) (hfr : Fresh z) :
    Pr{let r ← (simulateQ (gameLazy (N := N)) (do
        let base ← askBase u e m
        liftWorld (simulateQ uHash
          (otsScan (m := OracleComp SchemeHashSpec) P_ root e m base randomizerAttemptLimit 0)))).run z}[
        ∃ rho w o, r.1 = some (rho, w) ∧
          z.1.log (.inl (digestInput rho P_ root m e)) = none ∧
          r.2.1.log (.inl (digestInput rho P_ root m e)) = some o ∧
          toSecDigest (truncateHash o.1) ∈ cachedValidDigests (toHashCache z.1.log) P_ root e] ≤
      (Security.Partner.V (toHashCache z.1.log) (toSecParam P_) (toSecDigest root)
          (toSecLeaf e) : ℝ≥0∞) /
        (Security.TargetSum.validDigests.card : ℝ≥0∞) := by
  rw [prEvent_askBase_otsScan_eq_average hnone hfr
    (fun p => ∃ rho w o, p.1 = some (rho, w) ∧
      z.1.log (.inl (digestInput rho P_ root m e)) = none ∧
      p.2.log (.inl (digestInput rho P_ root m e)) = some o ∧
      toSecDigest (truncateHash o.1) ∈ cachedValidDigests (toHashCache z.1.log) P_ root e)]
  refine (average_le_of_le fun base =>
    otsScan_fresh_coll_le P_ root e m base (cachedValidDigests (toHashCache z.1.log) P_ root e)
      randomizerAttemptLimit 0 z hfr).trans ?_
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (card_cachedValidDigests_le_V _ _ _ _)) _

end leanXMSS.MultiUser.Core
