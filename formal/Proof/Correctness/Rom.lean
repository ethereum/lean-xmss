module

public import Proof.Correctness.Cells
public import Proof.Signing.Transfer
public import Proof.Spec.Lists

@[expose] public section

set_option linter.constructorNameAsVariable false

/-!
# A failed signature with the random oracles

The signer fails when its search rejects all its `2^32` attempts: it leaves every attempt's input
cached with a rejected answer (`search_none_cached`). The `2^32` randomizers `R0 + c` contain a
block of `2^31` randomizers `hi · 2^31 + j`, so a failed signature fills a cell of `2^31` digest
inputs (`cellPoint`), whatever the adversary queried before. The cells' potential then bounds the
failure: after `n` hash queries in all, a cell is full with probability at most `n · δ`, when
`rho ^ 2^31 ≤ δ` (`romBoundAdv_failScheme`). The honest parties' hash queries are at most their
calls of `π` (`hashCalls_le`): each makes at least one, and every answer of a query is the answer of
some run over `π`, once SHAKE256's answer is cut to the call's length (`cutImpl`), as the random
oracle's answer is.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Correctness

open Model Transfer Transfer.SufCma Spec Spec.Gen Calls HashSig Generic

/-! ### The cells of the digest inputs -/

/-- A cell: a parameter, a root, a leaf index, a message and the high part of a randomizer. -/
abbrev Cell := Bytes × Bytes × ℕ × Bytes × ℕ

/-- Point `j` of a cell: the digest input of the randomizer `hi · 2^31 + j`. -/
def cellPoint (k : Cell) (j : ℕ) : Bytes :=
  Gen.digestInput k.1 k.2.1 k.2.2.1 k.2.2.2.1 (be N (k.2.2.2.2 * 2 ^ 31 + j))

/-- A cell has `2^31` points, when its parameter, leaf index, message and high part are a signer's. -/
def cellSize (k : Cell) : ℕ :=
  if k.1.length = N ∧ k.2.2.1 < 2 ^ 32 ∧ k.2.2.2.1.length = MSG_LEN ∧ k.2.2.2.2 < 2 ^ 113 then
    2 ^ 31
  else 0

/-- A rejected answer weighs one, an accepted one nothing, an uncached point `rho`. -/
noncomputable def cellGain (_ : Cell) : Option (BitVec 256) → ℝ≥0∞
  | some u => if Codeword u then 0 else 1
  | none => rho

theorem of_lt_cellSize {k : Cell} {j : ℕ} (hj : j < cellSize k) :
    (k.1.length = N ∧ k.2.2.1 < 2 ^ 32 ∧ k.2.2.2.1.length = MSG_LEN ∧ k.2.2.2.2 < 2 ^ 113) ∧
      j < 2 ^ 31 := by
  unfold cellSize at hj
  split_ifs at hj with h
  · exact ⟨h, hj⟩
  · exact absurd hj (Nat.not_lt_zero _)

theorem cellPoint_inj (k k' : Cell) (j j' : ℕ) (hj : j < cellSize k) (hj' : j' < cellSize k')
    (h : cellPoint k j = cellPoint k' j') : k = k' ∧ j = j' := by
  obtain ⟨⟨hP, he, hm, hhi⟩, hj⟩ := of_lt_cellSize hj
  obtain ⟨⟨hP', he', hm', hhi'⟩, hj'⟩ := of_lt_cellSize hj'
  obtain ⟨P, root, e, m, hi⟩ := k
  obtain ⟨P', root', e', m', hi'⟩ := k'
  dsimp only at *
  unfold cellPoint Gen.digestInput at h
  dsimp only at h
  have hlen := congrArg List.length h
  simp only [List.append_assoc] at h
  obtain ⟨hR, h2⟩ := List.append_inj h (by rw [Calls.be_length, Calls.be_length])
  obtain ⟨hPP, h3⟩ := List.append_inj h2 (by rw [hP, hP'])
  simp only [List.length_append, Calls.be_length, hP, hP', hm, hm'] at hlen
  obtain ⟨hrr, h4⟩ := List.append_inj h3 (by omega)
  obtain ⟨hmm, h5⟩ := List.append_inj (List.append_cancel_left h4) (by rw [hm, hm'])
  have hee := Spec.be_inj (n := 4) (by norm_num; omega) (by norm_num; omega) h5
  have hRR := Spec.be_inj (n := N) (by norm_num [N]; omega) (by norm_num [N]; omega) hR
  subst hPP hrr hmm hee
  have hhi : hi = hi' := by omega
  subst hhi
  exact ⟨rfl, by omega⟩

theorem cellGain_mean (k : Cell) :
    ∑' u, Pr{let v ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))}[v = u] * cellGain k (some u) ≤
      cellGain k none := by
  have h := tsum_uniform_ite 1
  simp only [mul_one] at h
  simp only [cellGain]
  rw [h]

/-- A cell of the cache is full. -/
def HasFullCell (c : Cache) : Prop := ∃ k, Full cellPoint cellSize cellGain c k

/-! ### A failed search -/

/-- A failed search leaves every one of its inputs cached with a rejected answer. -/
theorem search_none_cached (P root : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) :
    ∀ (a c₀ : ℕ) (σ : Cache), ∀ o ∈ support (roRun (randomizerTries khH P root e m R0 a c₀) σ),
      o.1.1 = none → ∀ j < a, ∃ u, o.2 (.inl (dIn P root e m R0 (c₀ + j))) = some u ∧
        ¬ Codeword u := by
  intro a
  induction a with
  | zero => intro _ _ _ _ _ j hj; exact absurd hj (Nat.not_lt_zero _)
  | succ a ih =>
    intro c₀ σ o ho hnone j hj
    rw [Gen.randomizerTries, digits_khH, bind_assoc, roRun_bind, roRun_khH, mem_support_bind_iff] at ho
    obtain ⟨w, hw, ho⟩ := ho
    rw [support_map] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    have hcached := (roStep_support _ σ hz).2.1
    simp only [pure_bind] at ho
    by_cases hcw : Codeword z.1
    · have hc : (digitsOf (digestBytesEquivBitVec.symm z.1).toList).sum = T := hcw
      simp only [hc, ite_true, roRun_pure, support_pure, Set.mem_singleton_iff] at ho
      subst ho
      cases hnone
    · have hc : ¬ (digitsOf (digestBytesEquivBitVec.symm z.1).toList).sum = T := hcw
      simp only [hc, ite_false, roRun_map, support_map] at ho
      obtain ⟨o', ho', rfl⟩ := ho
      rcases j with _ | j
      · exact ⟨z.1, roRun_le ho' hcached, hcw⟩
      · have := ih (c₀ + 1) z.2 o' ho' hnone j (by omega)
        rwa [show c₀ + 1 + j = c₀ + (j + 1) by omega] at this

/-- The block of `2^31` randomizers above `R0`'s: `R0 + c` for an attempt `c < 2^32`. -/
theorem exists_attempt (R0 j : ℕ) (hj : j < 2 ^ 31) :
    ∃ c < 2 ^ 32, (R0 + c) % 2 ^ (8 * N) = ((R0 / 2 ^ 31 + 1) % 2 ^ 113) * 2 ^ 31 + j := by
  refine ⟨2 ^ 31 - R0 % 2 ^ 31 + j, by omega, ?_⟩
  norm_num [N] at hj ⊢
  omega

/-! ### A failed signature -/

/-- Key generation from a seed and range and one signature: whether the signer returns nothing
at an active leaf index in the chosen range. -/
noncomputable def signFails
    (f : Vector UInt8 32 × LeafRange × Fin (2 ^ H) × Vector UInt8 MSG_LEN) :
    OracleComp Hashes Bool :=
  if f.2.1.contains f.2.2.1 then
    (fun res ↦ res.1.isNone) <$>
      (keygen khH shH f.2.1.first f.2.1.last f.1.toList >>= fun keys ↦
        signTries khH shH keys.2 f.2.2.1.val f.2.2.2.toList)
  else pure false

set_option exponentiation.threshold 20000 in
/-- **A failed signature fills a cell**, whatever the cache it starts from. -/
theorem full_of_signFails
    (f : Vector UInt8 32 × LeafRange × Fin (2 ^ H) × Vector UInt8 MSG_LEN) (c : Cache) :
    ∀ o ∈ support (roRun (signFails f) c), o.1 = true → HasFullCell o.2 := by
  intro o ho hfail
  unfold signFails at ho
  split_ifs at ho with hact
  · rw [roRun_map, support_map] at ho
    obtain ⟨o, ho, rfl⟩ := ho
    rw [roRun_bind, mem_support_bind_iff] at ho
    obtain ⟨z, hz, ho⟩ := ho
    have hP : z.1.2.P.length = N :=
      ((allQ_keygenWith f.2.1.first f.2.1.last H CACHED f.1.toList).2 z.1 (mem_support_of_roRun hz)).1
    have hfl := fields_of_mem_support_keygenWith (mem_support_of_roRun hz)
    have hnone : o.1.1 = none := by simpa using hfail
    obtain ⟨seed, r, e, m⟩ := f
    dsimp only at ho hnone hact ⊢
    have he : (e : ℕ) < 2 ^ H := e.isLt
    have hlo : z.1.2.first ≤ (e : ℕ) := by rw [hfl.2.1]; exact hact.1
    have hhi_e : (e : ℕ) ≤ z.1.2.last := by rw [hfl.2.2]; exact hact.2
    have hm : m.toList.length = MSG_LEN := by simp
    rw [Gen.signTries, Gen.signTriesWith, ite_eq_right (by rw [hm]; simp; omega), roRun_bind,
      mem_support_bind_iff] at ho
    obtain ⟨y, -, ho⟩ := ho
    rw [roRun_bind, mem_support_bind_iff] at ho
    obtain ⟨s, hs, ho⟩ := ho
    rcases hs1 : s.1 with ⟨_ | ⟨R, x⟩, tries⟩
    · rw [hs1] at ho
      dsimp only at ho
      rw [roRun_pure, support_pure, Set.mem_singleton_iff] at ho
      subst ho
      have hall := search_none_cached _ _ _ _ _ ATTEMPTS 0 y.2 s hs (by rw [hs1])
      set R0 := toNat (y.1.take N)
      have hhi : (R0 / 2 ^ 31 + 1) % 2 ^ 113 < 2 ^ 113 := Nat.mod_lt _ (by positivity)
      refine ⟨(z.1.2.P, z.1.2.root, e.val, m.toList, (R0 / 2 ^ 31 + 1) % 2 ^ 113), ?_, fun j hj ↦ ?_⟩
      · unfold cellSize
        rw [ite_eq_left ⟨hP, he.trans_eq (by norm_num [H]), hm, hhi⟩]
        positivity
      obtain ⟨-, hj⟩ := of_lt_cellSize hj
      obtain ⟨t, ht, hEq⟩ := exists_attempt R0 j hj
      obtain ⟨u, hu, hcw⟩ := hall t (ht.trans_eq (by norm_num [ATTEMPTS]))
      have hpt : cellPoint (z.1.2.P, z.1.2.root, e.val, m.toList, (R0 / 2 ^ 31 + 1) % 2 ^ 113) j =
          dIn z.1.2.P z.1.2.root e.val m.toList R0 (0 + t) := by
        rw [cellPoint, dIn, Nat.zero_add, hEq]
      rw [hpt, hu]
      refine ⟨Option.some_ne_none u, ?_⟩
      simp [cellGain, hcw]
    · rw [hs1] at ho
      dsimp only at ho
      simp only [roRun_bind, mem_support_bind_iff, roRun_pure, support_pure,
        Set.mem_singleton_iff] at ho
      obtain ⟨_, -, _, -, _, -, rfl⟩ := ho
      cases hnone
  · rw [roRun_pure, support_pure, Set.mem_singleton_iff] at ho
    subst ho
    cases hfail

/-! ### The scheme of a failure -/

/-- A scheme whose forgery is a seed, a leaf range, a leaf index and a message: its verifier runs
key generation from the seed and range and one signature of the message at the leaf index (when in
the range), and accepts when the signer returns nothing. -/
noncomputable def failScheme :
    SchemeWithTwoHashes HashOutput XofOutput XofRead Unit Unit Unit Unit Unit
      (Vector UInt8 32 × LeafRange × Fin (2 ^ H) × Vector UInt8 MSG_LEN) where
  sample := pure ()
  keygen _ := pure ((), ())
  sign _ _ := pure ()
  verify _ f := signFails f
  win _ _ := true

/-- `failScheme` over `π`. -/
noncomputable abbrev failOver :=
  failScheme.overPermutation keccakReading xofReadingOf.len xofReadingOf.rd

/-! ### Hash calls from permutation calls -/

/-- The two hashes, SHAKE256's answer cut to the call's length. -/
noncomputable def cutImpl : QueryImpl Hashes (OracleComp Hashes)
  | .inl d => liftM (Hashes.query (.inl d))
  | .inr (d, k) => xofPrefix k <$> (liftM (Hashes.query (.inr (d, k))) : OracleComp Hashes XofOutput)

theorem xofReading_toNat (l : Bytes) (hl : l.length ≤ xofBytes) : (xofReading l).toNat = ofLe l := by
  change (BitVec.ofNat (8 * xofBytes) (ofLe l)).toNat = ofLe l
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  refine lt_of_lt_of_le (ofLe_lt l) ?_
  rw [pow256]
  exact Nat.pow_le_pow_right (by decide) hl

theorem xofPrefix_xofReading {l : Bytes} {k : XofRead} (hl : l.length = k.bytes) :
    xofPrefix k (xofReading l) = xofReading l := by
  apply BitVec.eq_of_toNat_eq
  rw [xofPrefix_toNat, xofReading_toNat l (hl ▸ XofRead.bytes_le k)]
  refine Nat.mod_eq_of_lt (lt_of_lt_of_le (ofLe_lt l) ?_)
  rw [pow256, hl]

theorem xofPrefix_xofPrefix (k : XofRead) (u : XofOutput) :
    xofPrefix k (xofPrefix k u) = xofPrefix k u := by
  apply BitVec.eq_of_toNat_eq
  rw [xofPrefix_toNat, xofPrefix_toNat, Nat.mod_mod]

theorem overPi_cutImpl : overPi ∘ₛ cutImpl = overPi := by
  funext t
  rcases t with d | ⟨d, k⟩
  · simp only [QueryImpl.apply_compose, cutImpl, simulateQ_spec_query]
  · simp only [QueryImpl.apply_compose, cutImpl, simulateQ_map, simulateQ_spec_query,
      twoHashOverPermutation, Functor.map_map]
    refine congrArg (· <$> _) (funext fun v ↦ ?_)
    exact xofPrefix_xofReading (by rw [Vector.length_toList]; rfl)

theorem hashW_cutImpl : hashW (R₁ := HashOutput) xofPrefix ∘ₛ cutImpl = hashW xofPrefix := by
  funext t
  rcases t with d | ⟨d, k⟩
  · simp only [QueryImpl.apply_compose, cutImpl, simulateQ_spec_query]
  · simp only [QueryImpl.apply_compose, cutImpl, simulateQ_map, simulateQ_spec_query, hashW,
      Functor.map_map, xofPrefix_xofPrefix]

/-- A Keccak-256 block whose digest is a given one. -/
def blockOf (x : DigestBytes) : RateBytes := Vector.ofFn fun i : Fin 136 ↦ x.toList.getD i.val 0

theorem digest_blockOf (x : DigestBytes) : (blockOf x).digest = x := by
  refine Vector.ext fun i hi ↦ ?_
  simp [RateBytes.digest, blockOf, List.getD_eq_getElem?_getD]

/-- SHAKE256 blocks whose first `L` bytes are given ones. -/
def blocksOf (L : ℕ) (v : Bytes) : Fin ((L - 1) / 136 + 1) → RateBytes :=
  fun j ↦ Vector.ofFn fun i : Fin 136 ↦ v.getD (136 * j.val + i.val) 0

theorem readBlocks_blocksOf {L : ℕ} {v : Bytes} (hv : v.length = L) :
    (readBlocks L (List.ofFn (blocksOf L v))).toList = v := by
  refine List.ext_getElem (by simp [hv]) fun p h1 h2 ↦ ?_
  have hp : p < L := by simpa using h1
  have hq : p / 136 < (L - 1) / 136 + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  rw [Vector.getElem_toList]
  simp only [readBlocks, Vector.getElem_ofFn]
  rw [getD_flatMap_toList (by decide : 0 < 136)]
  have hm : p % 136 < 136 := Nat.mod_lt p (by decide)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hq, blocksOf]
  simp only [dite_true, Option.getD_some, Vector.toList_ofFn, List.getElem?_ofFn, hm,
    Nat.div_add_mod, List.getElem?_eq_getElem h2]

/-- Each hash query makes at least one call of `π`, and every answer of a cut query is the answer
of some run over `π`. -/
theorem hashCalls_le {α : Type} :
    ∀ (X : OracleComp Hashes α) {Q : ℕ},
      QueryCostAtMost (simulateQ overPi X) permutationCallCost Q →
      QueryCostAtMost (simulateQ cutImpl X) (fun _ ↦ 1) Q := by
  intro X
  induction X using OracleComp.inductionOn with
  | pure a => intro _ _; trivial
  | query_bind t k ih =>
    intro Q h
    rw [simulateQ_query_bind] at h
    rw [simulateQ_query_bind]
    rcases t with d | ⟨d, r⟩
    · change QueryCostAtMost ((keccakReading <$> (Keccak.Digest256.toBytes <$>
        Keccak.keccak256With queryPermutation d)) >>= fun u ↦ simulateQ overPi (k u))
        permutationCallCost Q at h
      rw [Lanes.keccak256With_eq_xof, Functor.map_map, Functor.map_map, bind_map_left] at h
      obtain ⟨h1, h2⟩ := isWeightBound_xofOverPermutation_bind_inv (.inl d) h
      change QueryCostAtMost (liftM (Hashes.query (.inl d)) >>= fun u ↦ simulateQ cutImpl (k u))
        _ Q
      rw [isWeightBound_query_bind_iff]
      refine ⟨by simp only [XofInput.calls] at h1; omega, fun u ↦ ?_⟩
      have := h2 (blockOf (keccakReading.symm u))
      simp only [digest_blockOf, Lanes.toBytes_ofRpm,
        Equiv.apply_symm_apply] at this
      exact ih u (this.mono (by simp only [XofInput.calls]; omega))
    · change QueryCostAtMost (((fun bytes ↦ xofReading (Vector.toList bytes)) <$>
        Keccak.shake256With queryPermutation d (XofRead.bytes r)) >>= fun u ↦
          simulateQ overPi (k u)) permutationCallCost Q at h
      rw [Lanes.shake256With_eq_xof, Functor.map_map, bind_map_left] at h
      obtain ⟨h1, h2⟩ := isWeightBound_xofOverPermutation_bind_inv (.inr (d, _)) h
      change QueryCostAtMost ((xofPrefix r <$> liftM (Hashes.query (.inr (d, r)))) >>= fun u ↦
        simulateQ cutImpl (k u)) _ Q
      rw [bind_map_left, isWeightBound_query_bind_iff]
      refine ⟨by simp only [XofInput.calls] at h1; omega, fun u ↦ ?_⟩
      have := h2 (blocksOf r.bytes (le r.bytes u.toNat))
      have hread : xofReading (readBlocks r.bytes
          (List.ofFn (blocksOf r.bytes (le r.bytes u.toNat)))).toList = xofPrefix r u := by
        rw [readBlocks_blocksOf (le_length _ _)]
        apply BitVec.eq_of_toNat_eq
        rw [xofReading_toNat _ (by rw [le_length]; exact XofRead.bytes_le r), xofPrefix_toNat,
          ofLe_le, pow256]
      simp only [hread] at this
      exact ih _ (this.mono (by simp only [XofInput.calls]; omega))

theorem cut_hashCalls {α : Type} :
    ∀ (Y : OracleComp Hashes α) {Q : ℕ}, QueryCostAtMost Y (fun _ ↦ 1) Q →
      QueryCostAtMost (simulateQ (hashW xofPrefix) Y) hashCallW Q :=
  fun _ _ h ↦ isWeightBound_simulateQ _ _ _ (fun t ↦ by
    rcases t with d | ⟨d, k⟩
    · exact isWeightBound_query _ _
    · exact isWeightBound_map _ (isWeightBound_query _ _)) h

/-- Worst-case calls of `π` of key generation (any range) and one signature. -/
def Vc : ℕ := keygenCalls LeafRange.full + signCalls

theorem signFails_cost
    (f : Vector UInt8 32 × LeafRange × Fin (2 ^ H) × Vector UInt8 MSG_LEN) :
    QueryCostAtMost (simulateQ overPi (signFails f)) permutationCallCost Vc := by
  unfold signFails
  split_ifs
  · rw [simulateQ_map, simulateQ_bind, simulate_keygen]
    simp only [simulate_signTries]
    exact isWeightBound_map _ ((queryCostAtMost_of_runs _ (runs_keygenSign f.2.1 _ (by simp) _ _)).mono
      (Nat.add_le_add_right (Calls.keygenCalls_le_full f.2.1) signCalls))
  · rw [simulateQ_pure]
    exact (isWeightBound_pure _ _ 0).mono (Nat.zero_le _)

theorem signFails_hashCalls
    (f : Vector UInt8 32 × LeafRange × Fin (2 ^ H) × Vector UInt8 MSG_LEN) :
    QueryCostAtMost (simulateQ (hashW xofPrefix) (signFails f)) hashCallW Vc := by
  have h := cut_hashCalls _ (hashCalls_le _ (signFails_cost f))
  rwa [← QueryImpl.simulateQ_compose, hashW_cutImpl] at h

/-- The game of `failScheme` with the random oracles: the adversary's hash calls and those of key
generation and one signature. -/
theorem romGame_failScheme_cost
    (main : Unit → OracleComp (RoWorld + (Unit →ₒ Unit))
      (Vector UInt8 32 × LeafRange × Fin (2 ^ H) × Vector UInt8 MSG_LEN))
    (q : ℕ) (hq : QueryCostAtMost (main ()) advHashCalls q) :
    QueryCostAtMost (romGame xofPrefix failScheme main) hashCallW (q + Vc) := by
  unfold romGame
  have h0 := isWeightBound_liftM_probComp hashCallW (fun _ ↦ rfl) failScheme.sample
  refine (h0.bind fun _ ↦ ?_).mono (Nat.zero_add _).le
  change QueryCostAtMost (simulateQ (hashW xofPrefix)
    (pure ((), ()) : OracleComp Hashes (Unit × Unit)) >>= _) _ _
  rw [simulateQ_pure, pure_bind]
  have hphase := isWeightBound_run_simulateQ_writer
    (QueryImpl.ofLift RoWorld (WriterT (QueryLog (Unit →ₒ Unit)) (OracleComp RoWorld)) +
      signingOracle xofPrefix failScheme ()) advHashCalls hashCallW (fun t ↦ by
        rcases t with t | req
        · show QueryCostAtMost ((fun u ↦ (u, (∅ : QueryLog (Unit →ₒ Unit)))) <$>
            (liftM (RoWorld.query t) : OracleComp RoWorld _)) _ _
          exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by
            rcases t with n | x <;> simp [advHashCalls, hashCallW]))
        · simp only [signingOracle, QueryImpl.add_apply_inr, QueryImpl.withLogging_apply,
            WriterT.run_bind', WriterT.run_monadLift']
          refine (isWeightBound_map _ (cut_hashCalls _ (isWeightBound_pure _ _ 0))).bind
            (b := 0) fun x ↦ isWeightBound_map _ ?_
          simp only [WriterT.run_tell, pure_bind, WriterT.run_pure]
          exact isWeightBound_map _ (isWeightBound_pure _ _ 0)) hq
  exact hphase.bind fun z ↦ ((signFails_hashCalls z.1).bind fun _ ↦
    isWeightBound_pure _ _ 0).mono (by omega)

/-- **The failure with the random oracles**: an adversary that makes `q` hash calls itself wins the
game of `failScheme` with probability at most `(q + Vc) · δ`. -/
theorem romBoundAdv_failScheme (δ : ℝ≥0∞) (hδ : rho ^ 2 ^ 31 ≤ δ) :
    RomBoundAdv xofReadingOf.cut failScheme (fun q ↦ ((q + Vc : ℕ) : ℝ≥0∞) * δ) 0 := by
  intro q main hq _
  rw [prob_romExperiment, StateT.run'_eq, prEvent_map]
  show _ ≤ ((q + Vc : ℕ) : ℝ≥0∞) * δ
  have hfull := prEvent_full_le cellPoint cellSize cellGain δ cellPoint_inj cellGain_mean
    (fun k hk ↦ ?_) _ _ (romGame_failScheme_cost main q (hq ()))
  refine le_trans (prEvent_mono_of_support _ _ _ fun o ho hwin ↦ ?_) hfull
  · unfold romGame at ho
    simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at ho
    obtain ⟨_, -, _, -, w, -, v, hv, rfl⟩ := ho
    exact full_of_signFails _ _ v hv (by simpa [failScheme] using hwin)
  · have hsize : cellSize k = 2 ^ 31 := by
      unfold cellSize
      rw [ite_eq_left (of_lt_cellSize (j := 0) hk).1]
    rw [hsize]
    exact hδ

end leanXMSS.Correctness
