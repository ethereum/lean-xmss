module

public import Proof.Signing.Adaptive
public import Proof.Spec.Costs
public import Proof.Spec.LiftSpec
public import Proof.Transfer.Truncate
public import Proof.Pruned.Adaptive

@[expose] public section

set_option linter.constructorNameAsVariable false

/-!
# The signer at an adversary's range, leaf index and message, over the random permutation

The range-parametrized adaptive signer family `fun r ↦ adaptiveScheme r X` (`Proof/Signing/Adaptive.lean`)
satisfies `Pruned.Adaptive.AdaptFamily`: every SHAKE256 query carries the 32-byte seed at bytes
`40..71` and every Keccak-256 query carries the 18-byte public parameter `P` at a length-determined
offset (`adaptFamily_adaptive`). For any `X ≤ ATTEMPTS` with `rho ^ X ≤ 2^-144`, its static-`r`
random-oracle bound `(q + 1) · rho ^ X ≤ q · 2^-144 + rho ^ X` lifts via
`Pruned.Adaptive.romBoundAdv_adaptScheme` to `adaptScheme (fun r ↦ adaptiveScheme r X)` with the
same bound `q · 2^-144 + rho ^ X` for `2^32 + 1` requests, and then over `π` via
`advantageAtMost_of_romBoundAdv` with the sponges' term `Q² / 2^509`.

The two-phase signing-cost game of `Model/Costs.lean` is bounded by the two-phase game of
`adaptiveScheme`, truncated to `2^32` signing requests in phase 2 and equated with `adaptScheme`
via `Pruned.Adaptive.prEvent_twoPhase_eq_adapt`, yielding `signsWithin_adaptive`.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Spec.Gen

open Model Transfer Transfer.SufCma Calls HashSig Generic
open leanXMSS.Pruned.Adaptive

private local instance : Inhabited SecretKey := ⟨⟨[], [], [], [], 0, 0, []⟩⟩
private local instance : Inhabited Line := ⟨⟨⟨0, by decide⟩, Vector.replicate MSG_LEN 0⟩⟩

/-! ### Worst-case costs from runs -/

/-- A bound on the calls of every run is a worst-case bound. -/
theorem queryCostAtMost_of_runs {α : Type} {Q : ℕ} :
    ∀ (x : Perm α), Runs x (fun _ n ↦ n ≤ Q) → QueryCostAtMost x permutationCallCost Q := by
  intro x
  induction x using OracleComp.inductionOn generalizing Q with
  | pure a => intro _; trivial
  | query_bind t k ih =>
    intro h
    rw [isWeightBound_query_bind_iff]
    have hk : ∀ u, Runs (k u) fun _ n ↦ permutationCallCost t + n ≤ Q := by
      intro u r hr
      refine h (r.1, permutationCallCost t + r.2) ?_
      rw [withQueryCost_query_bind]
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
      exact ⟨u, by simp, r, hr, rfl⟩
    refine ⟨?_, fun u ↦ ih u fun r hr ↦ ?_⟩
    · obtain ⟨u⟩ : Nonempty (RandomPermutationOracles.Range t) := by
        rcases t with n | q
        · exact ⟨(0 : Fin (n + 1))⟩
        · exact ⟨Vector.replicate 25 0⟩
      obtain ⟨r, hr⟩ := support_nonempty (withQueryCost permutationCallCost (k u))
      have := hk u r hr
      omega
    · have := hk u r hr
      omega

/-- Key generation from a seed for range `r` and one signature: at most `keygenCalls r + signCalls` calls. -/
theorem runs_keygenSign (r : LeafRange) (seed : Bytes) (hseed : seed.length = 32) (e : ℕ) (m : Bytes) :
    Runs (Spec.keygen seed r.first r.last >>= fun keys ↦ Spec.signTries keys.2 e m)
      fun _ n ↦ n ≤ keygenCalls r + signCalls :=
  (runs_keygen r seed hseed).bind fun keys n hk ↦ (runs_signTries keys.2 hk.1 e m).mono
    fun res n' h ↦ by
      rw [hk.2.2.2]
      have := h.2
      have := h.1
      unfold signCalls
      omega

/-! ### The scheme over `π` -/

/-- `adaptiveScheme r` over `π`. -/
noncomputable abbrev adaptiveOver (r : LeafRange) (X : ℕ) :=
  (adaptiveScheme r X).overPermutation keccakReading xofReadingOf.len xofReadingOf.rd

theorem Shaped.wellFormed {r : LeafRange} {sk : SecretKey} (h : Shaped r sk) : sk.WellFormed :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.elim (fun h ↦ h ▸ Nat.zero_le _) le_of_eq,
    h.2.2.2.2.1 ▸ h.2.2.2.2.2 ▸ r.first_le_last, h.2.2.2.2.2 ▸ r.last_lt⟩

/-- Key generation over `π` from a 32-byte seed gives a shaped secret key. -/
theorem shaped_of_mem_support_spec_keygen (r : LeafRange) {S : Bytes} (hS : S.length = 32)
    {keys : Bytes × SecretKey} (h : keys ∈ support (Spec.keygen S r.first r.last)) : Shaped r keys.2 := by
  rw [← simulate_keygen] at h
  exact shaped_of_mem_support_keygenWith (h := H) (c := CACHED) hS
    (support_simulateQ_subset _ _ h)

theorem adaptiveOver_generateKeys (r : LeafRange) (X : ℕ) (seed : Vector UInt8 32) :
    (adaptiveOver r X).generateKeys seed =
      (fun keys ↦ (keys, keys.2)) <$> Spec.keygen seed.toList r.first r.last := by
  change simulateQ overPi ((adaptiveScheme r X).keygen seed) = _
  rw [adaptiveScheme_keygen, simulateQ_map, simulate_keygen]

theorem adaptiveOver_sign (r : LeafRange) (X : ℕ) {sk : SecretKey} (h : Shaped r sk) (req : Line) :
    (adaptiveOver r X).sign sk req = Prod.fst <$> Spec.signTries sk req.1.val req.2.toList := by
  change simulateQ overPi ((adaptiveScheme r X).sign sk req) = _
  rw [adaptiveScheme_sign r X h, simulateQ_map, simulate_signTries]

theorem adaptiveOver_verify (r : LeafRange) (X : ℕ) {pk : Bytes × SecretKey} (h : Shaped r pk.2)
    (f : Line) :
    (adaptiveOver r X).verify pk f = slowFlag X <$> Spec.signTries pk.2 f.1.val f.2.toList := by
  change simulateQ overPi ((adaptiveScheme r X).verify pk f) = _
  rw [adaptiveScheme_verify r X h, simulateQ_map, simulate_signTries]

/-! ### The costs of its honest parties -/

theorem adaptiveOver_keygen_cost (r : LeafRange) (X : ℕ) (seed : Vector UInt8 32) :
    QueryCostAtMost ((adaptiveOver r X).generateKeys seed) permutationCallCost (keygenCalls r) := by
  rw [adaptiveOver_generateKeys]
  exact isWeightBound_map _ (queryCostAtMost_of_runs _
    ((runs_keygen r seed.toList (by simp)).mono fun _ _ h ↦ h.2.2.2.le))

theorem signTries_cost {r : LeafRange} {sk : SecretKey} (h : Shaped r sk) (e : ℕ) (m : Bytes) :
    QueryCostAtMost (Spec.signTries sk e m) permutationCallCost signCalls :=
  queryCostAtMost_of_runs _ ((runs_signTries sk h.wellFormed e m).mono fun _ _ h ↦
    h.2.trans (Nat.add_le_add_left h.1 _))

theorem adaptiveOver_sign_cost (r : LeafRange) (X : ℕ) (sk : SecretKey) (req : Line) :
    QueryCostAtMost ((adaptiveOver r X).sign sk req) permutationCallCost signCalls := by
  by_cases h : Shaped r sk
  · rw [adaptiveOver_sign r X h]
    exact isWeightBound_map _ (signTries_cost h _ _)
  · change QueryCostAtMost (simulateQ overPi ((adaptiveScheme r X).sign sk req)) _ _
    simp only [adaptiveScheme, h, ite_false, simulateQ_pure]
    exact isWeightBound_pure _ _ _

theorem adaptiveOver_verify_cost (r : LeafRange) (X : ℕ) (pk : Bytes × SecretKey) (f : Line) :
    QueryCostAtMost ((adaptiveOver r X).verify pk f) permutationCallCost signCalls := by
  by_cases h : Shaped r pk.2
  · rw [adaptiveOver_verify r X h]
    exact isWeightBound_map _ (signTries_cost h _ _)
  · change QueryCostAtMost (simulateQ overPi ((adaptiveScheme r X).verify pk f)) _ _
    simp only [adaptiveScheme, h, ite_false, simulateQ_pure]
    exact isWeightBound_pure _ _ _

/-! ### `UsesSeedParam` verification for `Spec.keygen` and `Spec.signTries` -/

theorem keysInputSpec_extract (r : LeafRange) (S : Bytes) (hS : S.length = 32) :
    extractSeedBytes (TAG ++ List.replicate 2 0 ++ be 4 r.first ++ be 4 r.last ++ adrs KEYS ++ S) =
      some S :=
  extractSeedBytes_append
    (by simp [List.length_append, TAG_length, be_length, adrs_length]) hS

private theorem paramOfOut_eq_take_le (out : XofOutput) :
    paramOfOut out = (le 50 out.toNat).take N := by
  have h1 := paramOfOut_eq_le out
  have h2 : (le 50 (xofPrefix .keys out).toNat).take 18 = (le 50 out.toNat).take 18 := by
    rw [take_le (by decide), take_le (by decide)]
    have hlt : 2 ^ 144 ∣ 2 ^ (8 * XofRead.keys.bytes) :=
      Nat.pow_dvd_pow 2 (by decide)
    have hto : (xofPrefix .keys out).toNat = out.toNat % 2 ^ (8 * XofRead.keys.bytes) := by
      simp only [xofPrefix, BitVec.toNat_ofNat]
      have hlt2 : out.toNat % 2 ^ (8 * XofRead.keys.bytes) < 2 ^ (8 * xofBytes) :=
        lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
          (Nat.pow_le_pow_right (by decide) (by decide))
      exact Nat.mod_eq_of_lt hlt2
    rw [hto]
    refine List.ext_getElem (by simp [le_length]) fun i hi _ ↦ ?_
    have hi18 : i < 18 := by rwa [le_length] at hi
    simp only [le, List.getElem_map, List.getElem_range]
    apply UInt8.toNat_inj.mp
    simp only [Nat.toUInt8, UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]
    have hpow : 256 ^ i = 2 ^ (8 * i) := by
      rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]
    have hmod : 2 ^ (8 * XofRead.keys.bytes) =
        2 ^ (8 * i) * (2 ^ 8 * 2 ^ (8 * XofRead.keys.bytes - 8 * i - 8)) := by
      rw [← pow_add, ← pow_add]; congr 1
      change 8 * 50 = 8 * i + (8 + (8 * 50 - 8 * i - 8)); omega
    rw [hpow]
    change (out.toNat % 2 ^ (8 * XofRead.keys.bytes)) / 2 ^ (8 * i) % 2 ^ 8 =
      out.toNat / 2 ^ (8 * i) % 2 ^ 8
    rw [hmod, Nat.mul_comm (2 ^ (8 * i)), Nat.mod_mul_left_div_self, Nat.mod_mul_right_mod]
  exact h1.trans h2

private theorem uses_khH {S P d : Bytes} (hd : extractParamBytes d = some P) :
    AllQueriesSatisfy (khH d) (UsesSeedParam S P) :=
  allQ_map _ ((allQueriesSatisfy_query_iff (spec := Hashes) (Sum.inl d) _).mpr hd)

private theorem uses_shH {S P d : Bytes} (k : XofRead) (hd : extractSeedBytes d = some S) :
    AllQueriesSatisfy (shH d k) (UsesSeedParam S P) :=
  allQ_map _ ((allQueriesSatisfy_query_iff (spec := Hashes) (Sum.inr (d, k)) _).mpr hd)

private theorem uses_th {S P A y : Bytes} (hP : P.length = N) (hA : A.length = 22)
    (hy : y.length = 18 ∨ y.length = 36 ∨ y.length = 1296) :
    AllQueriesSatisfy (th khH P A y) (UsesSeedParam S P) := by
  refine allQ_map _ (uses_khH (extractParamBytes_th hP ?_))
  simp only [List.length_append, hP, hA, N]
  rcases hy with h | h | h <;> omega

private theorem uses_chain {S P : Bytes} (hP : P.length = N) (e i : ℕ) {v : Bytes}
    (hv : v.length = N) (s t : ℕ) :
    AllQueriesSatisfy (chain khH P e i v s t) (UsesSeedParam S P) :=
  (allQ_foldlM (fun w : Bytes ↦ w.length = N) _ v
    (fun _ _ _ hw ↦ ⟨uses_th hP (adrs_length _ _ _ _) (Or.inl hw),
      fun _ h ↦ length_of_mem_support_th h⟩) hv).1

private theorem uses_wotsSecrets {S P : Bytes} (hS : S.length = 32) (hP : P.length = N) (e : ℕ) :
    AllQueriesSatisfy (wotsSecrets shH P S e) (UsesSeedParam S P) :=
  allQ_map _ (uses_shH _ (extractSeedBytes_append (by simp [hP, adrs_length, N]) hS))

private theorem uses_surrogate {S P : Bytes} (hS : S.length = 32) (hP : P.length = N) (z j : ℕ) :
    AllQueriesSatisfy (surrogate shH P S z j) (UsesSeedParam S P) :=
  allQ_map _ (allQ_map _ (uses_shH _ (extractSeedBytes_append (by simp [hP, adrs_length, N]) hS)))

private theorem length_of_mem_support_wotsSecrets {P S : Bytes} {e : ℕ} {starts : List Bytes}
    (h : starts ∈ support (wotsSecrets shH P S e)) : starts.length = V := by
  rw [wotsSecrets, support_map] at h
  obtain ⟨o, ho, rfl⟩ := h
  exact chunks_length V N (by decide) o (length_of_mem_support_shH ho)

private theorem length_of_mem_support_mapM {ι α β : Type} {spec : OracleSpec.{0, 0} ι}
    {f : α → OracleComp spec β} :
    ∀ {l : List α} {bs : List β}, bs ∈ support (l.mapM f) → bs.length = l.length
  | [], bs, hbs => by
      rw [List.mapM_nil, support_pure, Set.mem_singleton_iff] at hbs
      subst hbs; rfl
  | a :: l, bs, hbs => by
      rw [List.mapM_cons, mem_support_bind_iff] at hbs
      obtain ⟨b, -, hb2⟩ := hbs
      rw [mem_support_bind_iff] at hb2
      obtain ⟨bs', hbs', hEq⟩ := hb2
      rw [support_pure, Set.mem_singleton_iff] at hEq
      subst hEq
      simp [length_of_mem_support_mapM hbs']

private theorem uses_wotsPk {S P : Bytes} (hS : S.length = 32) (hP : P.length = N) (e : ℕ) :
    AllQueriesSatisfy (wotsPk khH shH P S e) (UsesSeedParam S P) := by
  unfold wotsPk
  have hs := allQ_wotsSecrets hP S e
  refine allQ_bind_support (uses_wotsSecrets hS hP e) fun starts hst ↦ ?_
  have hmap := allQ_mapM (Q := UsesSeedParam S P) (R := fun w : Bytes ↦ w.length = N)
    starts.zipIdx fun p hp ↦
      ⟨uses_chain hP e p.2 (hs.2 starts hst _ (List.fst_mem_of_mem_zipIdx hp)) 0 (W - 1),
        (allQ_chain hP e p.2 (hs.2 starts hst _ (List.fst_mem_of_mem_zipIdx hp)) 0 (W - 1)).2⟩
  refine allQ_bind_support hmap.1 fun ends hen ↦ ?_
  refine uses_th hP (adrs_length _ _ _ _) (Or.inr (Or.inr ?_))
  rw [flatten_length_const N ends (hmap.2 ends hen), length_of_mem_support_mapM hen,
    List.length_zipIdx, length_of_mem_support_wotsSecrets hst]
  rfl

private theorem uses_merkle {S P : Bytes} (hS : S.length = 32) (hP : P.length = N) (first : ℕ) :
    ∀ h leaves, (∀ v ∈ leaves, v.length = N) →
      AllQueriesSatisfy (merkle (treeNode khH P) (surrogate shH P S) first h leaves)
        (UsesSeedParam S P)
  | 0, _, _ => allQueriesSatisfy_pure _ _
  | h + 1, leaves, hl => by
      have hlen := (allQ_merkle hP S first h leaves hl).2
      rw [merkle]
      refine allQ_bind_support (uses_merkle hS hP first h leaves hl) fun levels hlev ↦ ?_
      have hch : ∀ c : ℕ,
          let low := levels.getLastD []
          let lowBase := first / 2 ^ h
          let ch : OracleComp Hashes Bytes :=
            if lowBase ≤ c ∧ c < lowBase + low.length then pure (low.getD (c - lowBase) [])
            else surrogate shH P S h c
          AllQueriesSatisfy ch (UsesSeedParam S P) ∧ ∀ v ∈ support ch, v.length = N := by
        intro c
        dsimp only
        split_ifs with hc
        · refine ⟨allQueriesSatisfy_pure _ _, fun v hv ↦ ?_⟩
          rw [support_pure, Set.mem_singleton_iff] at hv
          subst hv
          have hidx : c - first / 2 ^ h < (levels.getLastD []).length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
          rcases getLastD_mem_or levels [] with hm | hm
          · exact hlen levels hlev _ hm _ (List.getElem_mem hidx)
          · exfalso; rw [hm] at hidx; cases hidx
        · exact ⟨uses_surrogate hS hP h c, (allQ_surrogate hP S h c).2⟩
      refine allQueriesSatisfy_bind (allQ_mapM (Q := UsesSeedParam S P) (R := fun _ ↦ True) _
        fun j _ ↦ ?_).1 fun _ ↦ allQueriesSatisfy_pure _ _
      refine ⟨allQ_bind_support (hch (2 * j)).1 fun l hl' ↦
        allQ_bind_support (hch (2 * j + 1)).1 fun r hr' ↦
          uses_th hP (adrs_length _ _ _ _) (Or.inr (Or.inl (by
            rw [List.length_append, (hch (2 * j)).2 l hl', (hch (2 * j + 1)).2 r hr']; rfl))),
        fun _ _ ↦ trivial⟩

private theorem uses_pathWith {sk : SecretKey} (hS : sk.S.length = 32) (hP : sk.P.length = N)
    (c h e : ℕ) :
    AllQueriesSatisfy (pathWith khH shH c h sk e) (UsesSeedParam sk.S sk.P) := by
  unfold pathWith
  dsimp only
  have hleaves := allQ_mapM (Q := UsesSeedParam sk.S sk.P) (R := fun v : Bytes ↦ v.length = N)
    (List.range' (max sk.first (e / 2 ^ c * 2 ^ c))
      (min sk.last (e / 2 ^ c * 2 ^ c + 2 ^ c - 1) + 1 - max sk.first (e / 2 ^ c * 2 ^ c)))
    fun idx _ ↦ ⟨uses_wotsPk hS hP idx, (allQ_wotsPk hP sk.S idx).2⟩
  refine allQ_bind_support hleaves.1 fun leaves hl ↦
    allQueriesSatisfy_bind (uses_merkle hS hP _ c leaves (hleaves.2 leaves hl)) fun _ ↦ ?_
  exact (allQ_mapM (Q := UsesSeedParam sk.S sk.P) (R := fun _ ↦ True) (List.range h) fun z _ ↦ by
    split_ifs
    · exact ⟨allQueriesSatisfy_pure _ _, fun _ _ ↦ trivial⟩
    · exact ⟨allQueriesSatisfy_pure _ _, fun _ _ ↦ trivial⟩
    · exact ⟨uses_surrogate hS hP z _, fun _ _ ↦ trivial⟩).1

private theorem extractParamBytes_digestInput_spec {P root m R : Bytes} (hP : P.length = N)
    (hroot : root.length = 0 ∨ root.length = N) (hm : m.length = MSG_LEN) (hR : R.length = N)
    (e : ℕ) :
    extractParamBytes (digestInput P root e m R) = some P := by
  unfold digestInput
  have hassoc : R ++ P ++ root ++ FRAME ++ m ++ be 4 e =
      R ++ P ++ (root ++ FRAME ++ m ++ be 4 e) := by
    simp [List.append_assoc]
  rw [hassoc]
  refine extractParamBytes_digest hR hP ?_
  have hlen : (R ++ P ++ (root ++ FRAME ++ m ++ be 4 e)).length =
      N + N + root.length + 28 + MSG_LEN + 4 := by
    rw [List.length_append, List.length_append, List.length_append, List.length_append,
      List.length_append, hR, hP, FRAME_length, hm, be_length]
    omega
  rw [hlen]
  rcases hroot with hr | hr <;> [left; right] <;> simp [hr, N, MSG_LEN]

private theorem uses_randomizerTries {S P root : Bytes} (hP : P.length = N)
    (hroot : root.length = 0 ∨ root.length = N) (e : ℕ) {m : Bytes} (hm : m.length = MSG_LEN)
    (R0 : ℕ) :
    ∀ a c₀, AllQueriesSatisfy (randomizerTries khH P root e m R0 a c₀) (UsesSeedParam S P)
  | 0, _ => allQueriesSatisfy_pure _ _
  | a + 1, c₀ => by
      rw [randomizerTries, digits_khH, bind_assoc]
      have hd : AllQueriesSatisfy (khH (dIn P root e m R0 c₀)) (UsesSeedParam S P) :=
        uses_khH (extractParamBytes_digestInput_spec hP hroot hm (be_length _ _) e)
      refine allQueriesSatisfy_bind hd fun d ↦ ?_
      rw [pure_bind]
      split
      · exact allQueriesSatisfy_pure _ _
      · exact allQ_map _ (uses_randomizerTries hP hroot e hm R0 a (c₀ + 1))

private theorem uses_signTries {sk : SecretKey} (hS : sk.S.length = 32) (hP : sk.P.length = N)
    (hprf : sk.prf.length = 32) (hroot : sk.root.length = 0 ∨ sk.root.length = N)
    (e : ℕ) (m : Bytes) :
    AllQueriesSatisfy (signTries khH shH sk e m) (UsesSeedParam sk.S sk.P) := by
  unfold signTries signTriesWith
  split_ifs with h
  · exact allQueriesSatisfy_pure _ _
  · push Not at h
    obtain ⟨hm, -, -, -⟩ := h
    have hprf_q : AllQueriesSatisfy (khH (sk.prf ++ sk.P ++ FRAME ++ m ++ be 4 e))
        (UsesSeedParam sk.S sk.P) := by
      refine uses_khH ?_
      have hassoc : sk.prf ++ sk.P ++ FRAME ++ m ++ be 4 e =
          sk.prf ++ sk.P ++ (FRAME ++ m ++ be 4 e) := by
        simp [List.append_assoc]
      rw [hassoc]
      refine extractParamBytes_prf hprf hP ?_
      simp [List.length_append, hprf, hP, FRAME_length, hm, be_length, N, MSG_LEN]
    refine allQueriesSatisfy_bind hprf_q fun _ ↦
      allQueriesSatisfy_bind (uses_randomizerTries hP hroot e hm _ _ _) fun res ↦ ?_
    rcases res with ⟨_ | ⟨R, x⟩, tries⟩
    · exact allQueriesSatisfy_pure _ _
    · have hs := allQ_wotsSecrets hP sk.S e
      refine allQ_bind_support (uses_wotsSecrets hS hP e) fun starts hst ↦ ?_
      have hvals := allQ_mapM (Q := UsesSeedParam sk.S sk.P) (R := fun _ ↦ True)
        (f := fun p : Bytes × ℕ ↦ chain khH sk.P e p.2 p.1 0 (x.getD p.2 0)) starts.zipIdx
        fun p hp ↦ ⟨uses_chain hP e p.2 (hs.2 starts hst _ (List.fst_mem_of_mem_zipIdx hp)) _ _,
          fun _ _ ↦ trivial⟩
      exact allQueriesSatisfy_bind hvals.1 fun _ ↦
        allQueriesSatisfy_bind (uses_pathWith hS hP _ _ e) fun _ ↦ allQueriesSatisfy_pure _ _

/-- `fun r ↦ adaptiveScheme r X` satisfies the adaptive-range ROM lifting hypotheses. -/
noncomputable def adaptFamily_adaptive (X : ℕ) :
    AdaptFamily (fun r ↦ adaptiveScheme r X) where
  hcard := by
    let e : Vector UInt8 32 ≃ (Fin 32 → BitVec 8) :=
      { toFun := fun v i ↦ v[i].toBitVec
        invFun := fun f ↦ Vector.ofFn (fun i ↦ UInt8.ofBitVec (f i))
        left_inv := fun v ↦ by ext i hi; simp
        right_inv := fun f ↦ by funext i; simp }
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bitVec, Fintype.card_fin]
    norm_num
  seedBytes := Vector.toList
  seedBytes_inj _ _ h := Vector.toList_inj.mp h
  hsample _ := rfl
  keysIn r seed := TAG ++ List.replicate 2 0 ++ be 4 r.first ++ be 4 r.last ++ adrs KEYS ++ seed.toList
  hkeysIn r seed := keysInputSpec_extract r seed.toList (by simp)
  keygenRest r seed out :=
    let o := le XofRead.keys.bytes out.toNat
    let P := o.take N
    let prf := o.drop N
    (fun keys ↦ (keys, keys.2)) <$> do
      let leaves ← (List.range' r.first (r.last + 1 - r.first)).mapM fun e ↦
        wotsPk khH shH P seed.toList e
      let levels ← merkle (treeNode khH P) (surrogate shH P seed.toList) r.first H leaves
      let root := (levels.getD H []).getD 0 []
      pure (root ++ P, ⟨seed.toList, P, prf, root, r.first, r.last, levels.drop CACHED⟩)
  hkeygen r seed := by
    change ((fun keys ↦ (keys, keys.2)) <$> keygenWith khH shH r.first r.last H CACHED seed.toList) = _
    unfold keygenWith keysInput shH
    simp only [bind_map_left, map_bind]
  hrest_q r seed out := by
    dsimp only
    have hP : ((le XofRead.keys.bytes out.toNat).take N).length = N := by
      rw [List.length_take, le_length]; decide
    have hparam : paramOfOut out = (le XofRead.keys.bytes out.toNat).take N :=
      paramOfOut_eq_take_le out
    rw [hparam]
    refine allQ_map _ ?_
    have hleaves := allQ_mapM (Q := UsesSeedParam seed.toList ((le XofRead.keys.bytes out.toNat).take N))
      (R := fun v : Bytes ↦ v.length = N)
      (List.range' r.first (r.last + 1 - r.first))
      fun e _ ↦ ⟨uses_wotsPk (by simp) hP e, (allQ_wotsPk hP seed.toList e).2⟩
    refine allQ_bind_support hleaves.1 fun leaves hl ↦
      allQueriesSatisfy_bind (uses_merkle (by simp) hP r.first H leaves (hleaves.2 leaves hl))
        fun _ ↦ allQueriesSatisfy_pure _ _
  hsign_q r seed out pk sk hsup req := by
    dsimp only at hsup
    rw [support_map] at hsup
    obtain ⟨keys, hkeys, hEq⟩ := hsup
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hkeys
    obtain ⟨leaves, hl, levels, hlev, rfl⟩ := hkeys
    dsimp only [adaptiveScheme]
    split_ifs with hsh
    · have hparam : paramOfOut out = (le XofRead.keys.bytes out.toNat).take N :=
        paramOfOut_eq_take_le out
      rw [hparam]
      exact allQ_map _ (uses_signTries hsh.1 hsh.2.1 hsh.2.2.1 hsh.2.2.2.1 _ _)
    · exact allQueriesSatisfy_pure _ _
  hverify_q r seed out pk sk hsup f := by
    dsimp only at hsup
    rw [support_map] at hsup
    obtain ⟨keys, hkeys, hEq⟩ := hsup
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hkeys
    obtain ⟨leaves, hl, levels, hlev, rfl⟩ := hkeys
    dsimp only [adaptiveScheme]
    split_ifs with hsh
    · have hparam : paramOfOut out = (le XofRead.keys.bytes out.toNat).take N :=
        paramOfOut_eq_take_le out
      rw [hparam]
      exact allQ_map _ (uses_signTries hsh.1 hsh.2.1 hsh.2.2.1 hsh.2.2.2.1 _ _)
    · exact allQueriesSatisfy_pure _ _

/-! ### The adaptive-range signer over `π` -/

/-- **The adaptive-range signer over `π`**: against a two-phase adversary of at most `q` total
calls of `π` and `π⁻¹` and at most `2^32` signing requests in phase 2, `q · 2^-144 + rho ^ X` and
the sponges' term for the game's calls. -/
theorem advantageAtMost_adaptive_range {X : ℕ} (hX : X ≤ ATTEMPTS)
    (hpow : rho ^ X ≤ (2 : ℝ≥0∞)⁻¹ ^ 144) :
    letI := Classical.decEq (Bytes × SecretKey)
    SufCma.AdvantageAtMost
      ((adaptScheme (fun r ↦ adaptiveScheme r X) ($ᵗ Vector UInt8 32)).overPermutation
        keccakReading xofReadingOf.len xofReadingOf.rd)
      (2 ^ H + 1)
      fun q ↦ (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 144 + rho ^ X +
        ((0 + (q + (keygenCalls .full + signCalls) * (2 ^ H + 1)) + signCalls : ℕ) : ℝ≥0∞) ^ 2 /
          2 ^ 509 := by
  let := Classical.decEq (Bytes × SecretKey)
  let ε : ℕ → ℝ≥0∞ := fun n ↦ (n : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 144 + rho ^ X
  have hstep : ∀ n, (1 : ℝ≥0∞) / 2 ^ 144 + ε n ≤ ε (n + 1) := by
    intro n
    simp only [ε, one_div, ENNReal.inv_pow, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [← add_assoc, add_comm ((2 : ℝ≥0∞)⁻¹ ^ 144)]
  have hstatic : ∀ r, RomBoundAdv xofReadingOf.cut (adaptiveScheme r X) ε (2 ^ H) := by
    intro r q main hq hm
    refine (romBoundAdv_adaptive r hX (2 ^ H) q main hq hm).trans ?_
    simp only [ε, add_mul, one_mul]
    exact add_le_add (mul_le_mul' le_rfl hpow) le_rfl
  have hrom : RomBoundAdv xofReadingOf.cut
      (adaptScheme (fun r ↦ adaptiveScheme r X) ($ᵗ Vector UInt8 32)) ε (2 ^ H + 1) :=
    romBoundAdv_adaptScheme (adaptFamily_adaptive X) hstep hstatic
  have hkg_le : ∀ r : LeafRange, keygenCalls r ≤ keygenCalls .full := fun r ↦ by
    rw [Spec.keygenCalls_full_eq]; exact Calls.keygenCalls_le_full r
  refine advantageAtMost_of_romBoundAdv keccakReading xofReadingOf
    (adaptScheme (fun r ↦ adaptiveScheme r X) ($ᵗ Vector UInt8 32)) hrom
    (fun _ ↦ isWeightBound_pure _ _ 0)
    (fun seed req ↦ ?_)
    (fun _ f ↦ adaptiveOver_verify_cost f.1 X f.2.1 f.2.2)
  cases req with
  | inl r =>
    change QueryCostAtMost (simulateQ overPi ((fun ks ↦ Sum.inl ks.1) <$> (adaptiveScheme r X).keygen seed)) _ _
    rw [simulateQ_map]
    exact (isWeightBound_map _ (adaptiveOver_keygen_cost r X seed)).mono
      ((hkg_le r).trans (Nat.le_add_right _ _))
  | inr rr =>
    rcases rr with ⟨r, req⟩
    change QueryCostAtMost (simulateQ overPi ((adaptiveScheme r X).keygen seed >>= fun ks ↦
      Sum.inr <$> (adaptiveScheme r X).sign ks.2 req)) _ _
    rw [simulateQ_bind]
    refine ((adaptiveOver_keygen_cost r X seed).mono (hkg_le r)).bind fun ks ↦ ?_
    rw [simulateQ_map]
    exact isWeightBound_map _ (adaptiveOver_sign_cost r X ks.2 req)

/-! ### The two-phase signing-cost game -/

/-- The signing oracles of the statement, with a transcript `L` so far: the signing phase, its
transcript after `L`. -/
theorem run_signingOracles {α : Type} (sk : SecretKey)
    (oa : OracleComp (RandomPermutationOracles + (Line →ₒ Option Bytes)) α) (L : SignLog) :
    (simulateQ (signingOracles scheme sk) oa).run L =
      (fun z ↦ (z.1, L ++ z.2)) <$> phase (fun req ↦ scheme.sign sk req.1 req.2) oa := by
  induction oa using OracleComp.inductionOn generalizing L with
  | pure a => simp [phase_pure]
  | query_bind t k ih =>
    rcases t with t | req
    · rw [phase_query_bind_inl, simulateQ_query_bind, StateT.run_bind, map_bind]
      simp [signingOracles, ih]
    · rw [phase_query_bind_inr, simulateQ_query_bind, StateT.run_bind, map_bind]
      simp [signingOracles, ih]

private theorem support_phase_fst {Req Resp α : Type}
    (sign : Req → OracleComp RandomPermutationOracles Resp)
    (oa : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α)
    {z : α × QueryLog (Req →ₒ Resp)} (hz : z ∈ support (phase sign oa)) :
    z.1 ∈ support oa := by
  induction oa using OracleComp.inductionOn generalizing z with
  | pure a =>
    simp only [phase_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; simp
  | query_bind t k ih =>
    rcases t with t | req
    · rw [phase_query_bind_inl, mem_support_bind_iff] at hz
      obtain ⟨u, _, hu⟩ := hz
      rw [mem_support_bind_iff]
      exact ⟨u, by simp, ih u hu⟩
    · rw [phase_query_bind_inr, mem_support_bind_iff] at hz
      obtain ⟨u, _, hu⟩ := hz
      rw [support_map] at hu
      obtain ⟨w, hw, hweq⟩ := hu
      rw [← hweq]
      rw [mem_support_bind_iff]
      exact ⟨u, by simp, ih u (z := w) hw⟩

theorem signingCostGame_eq {Seed Range PK SK Index M Sig : Type} [DecidableEq Index]
    (S : SignatureScheme Seed Range PK SK Index M Sig)
    (adversary : SigningCostAdversary Range PK Index M Sig) :
    signingCostGame S adversary =
      (do let (range, cont) ← adversary
          let seed ← liftM S.sampleSeed
          let keys ← S.generateKeys seed range
          let z ← (simulateQ (signingOracles S keys.2) (cont keys.1)).run []
          let res ← withQueryCost permutationCallCost (S.sign keys.2 z.1.1 z.1.2)
          pure (decide (NoIndexReused (z.2 ++ [⟨z.1, res.1⟩])), res.1, res.2)) :=
  rfl

theorem scheme_sampleSeed :
    scheme.sampleSeed = ($ᵗ Vector UInt8 32 : ProbComp _) := by
  simp only [scheme]

theorem scheme_generateKeys (seed : Vector UInt8 32) (r : LeafRange) :
    scheme.generateKeys seed r = Spec.keygen seed.toList r.first r.last := by
  simp only [scheme]

theorem scheme_sign (sk : SecretKey) (e : Fin (2 ^ H)) (m : Vector UInt8 MSG_LEN) :
    scheme.sign sk e m = Prod.fst <$> Spec.signTries sk e.val m.toList := by
  simp only [scheme, signTries_fst]

theorem noIndexReused_append_singleton (L : SignLog) (f : Line) (a b : Option Bytes) :
    NoIndexReused (L ++ [⟨f, a⟩]) ↔ NoIndexReused (L ++ [⟨f, b⟩]) := by
  simp [NoIndexReused]

/-- The last signature: of more than `signFixed + X` calls, or none, only if the verifier of
`adaptiveScheme` accepts. -/
theorem prEvent_lastSign_le (r : LeafRange) (X : ℕ) (σ : Equiv.Perm KeccakState)
    {pk : Bytes × SecretKey} (hsh : Shaped r pk.2) (L : SignLog) {f : Line} (hf : r.contains f.1) :
    Pr{let out ← simulateQ (permutationImpl σ)
        (withQueryCost permutationCallCost (scheme.sign pk.2 f.1 f.2) >>= fun res ↦
          pure (decide (NoIndexReused (L ++ [⟨f, res.1⟩])), res.1, res.2))}[
        out.1 = true ∧ (out.2.1 = none ∨ signFixed + X < out.2.2)] ≤
      Pr{let b ← simulateQ (permutationImpl σ) ((adaptiveOver r X).verify pk f >>= fun v ↦
        pure ((adaptiveScheme r X).win L f && v))}[b = true] := by
  set W := withQueryCost permutationCallCost (Spec.signTries pk.2 f.1.val f.2.toList)
  have hL : (withQueryCost permutationCallCost (scheme.sign pk.2 f.1 f.2) >>= fun res ↦
      pure (decide (NoIndexReused (L ++ [⟨f, res.1⟩])), res.1, res.2)) =
      (fun res ↦ (decide (NoIndexReused (L ++ [⟨f, res.1.1⟩])), res.1.1, res.2)) <$> W := by
    rw [scheme_sign, withQueryCost_map, bind_map_left, ← bind_pure_comp]
  have hR : ((adaptiveOver r X).verify pk f >>= fun v ↦
        pure ((adaptiveScheme r X).win L f && v)) =
      (fun res ↦ (adaptiveScheme r X).win L f && slowFlag X res.1) <$> W := by
    rw [adaptiveOver_verify r X hsh, ← fst_map_withQueryCost permutationCallCost
      (Spec.signTries pk.2 f.1.val f.2.toList), Functor.map_map, bind_map_left,
      ← bind_pure_comp]
  rw [hL, hR, simulateQ_map, simulateQ_map, prEvent_map, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun res hr hev ↦ ?_
  simp only [decide_eq_true_eq] at hev
  have hslow := slow_of_tries hsh.wellFormed f.1.val f.2.toList X res
    (support_simulateQ_subset _ _ hr) hev.2
  simp only [adaptiveScheme, Bool.and_eq_true, decide_eq_true_eq, slowFlag_eq_true]
  exact ⟨⟨hf, (noIndexReused_append_singleton L f _ _).mp hev.1⟩, hslow⟩

theorem ownCalls_eq : (ownCalls : RandomPermutationOracles.Domain ⊕ Line → ℕ) =
    adversaryPermutationCost := by
  funext t
  rcases t with t | req <;> rfl

/-- Lift a two-phase signing-cost adversary to the two-phase `adaptiveScheme` interface, truncating
phase 2 to at most `2^H` signing requests. -/
noncomputable def liftSigningCostAdv
    (A : SigningCostAdversary LeafRange Bytes (Fin (2 ^ H)) (Vector UInt8 MSG_LEN) Bytes) :
    OracleComp RandomPermutationOracles
      (LeafRange × ((Bytes × SecretKey) →
        OracleComp (RandomPermutationOracles + (Line →ₒ Option Bytes)) Line)) :=
  Functor.map (f := OracleComp RandomPermutationOracles)
    (fun p ↦ (p.1, fun pk : Bytes × SecretKey ↦ truncate signingRequestCost (p.2 pk.1) (2 ^ H))) A

/-- **Signing at a range, leaf index and message an adversary chooses**: within `signFixed + X`
calls, except with probability `q · 2^-144 + rho ^ X` and the sponges' term for the game of at
most `2^32` signatures. -/
theorem signsWithin_adaptive {X : ℕ} (hX : X ≤ ATTEMPTS)
    (hpow : rho ^ X ≤ (2 : ℝ≥0∞)⁻¹ ^ 144) :
    SignsWithin scheme (signFixed + X) fun q ↦
      (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 144 + rho ^ X +
        ((0 + (q + (keygenCalls .full + signCalls) * (2 ^ H + 1)) + signCalls : ℕ) : ℝ≥0∞) ^ 2 /
          2 ^ 509 := by
  let := Classical.decEq (Bytes × SecretKey)
  intro q A hA hvalid
  -- Bound `signingCostGame` by the two-phase game of `adaptiveScheme` on `liftSigningCostAdv A`,
  -- then equate with `adaptScheme` via `prEvent_twoPhase_eq_adapt`.
  have hle : Pr{let out ← runWithRandomPermutation (signingCostGame scheme A)}[
        out.1 = true ∧ (out.2.1 = none ∨ signFixed + X < out.2.2)] ≤
      Pr{let b ← runWithRandomPermutation (forgeryGame
        ((adaptScheme (fun r ↦ adaptiveScheme r X) ($ᵗ Vector UInt8 32)).overPermutation
          keccakReading xofReadingOf.len xofReadingOf.rd)
        (wrapTwoPhase (liftSigningCostAdv A)))}[b = true] := by
    refine prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦ ?_
    have heq := prEvent_twoPhase_eq_adapt (fun r ↦ adaptiveScheme r X) ($ᵗ Vector UInt8 32) σ
      (fun r seed ↦ by
        refine ⟨(fun keys ↦ (keys, keys.2)) (Spec.runFixed σ (Spec.keygen seed.toList r.first r.last)), ?_⟩
        change simulateQ (permutationImpl σ) ((adaptiveOver r X).generateKeys seed) = _
        rw [adaptiveOver_generateKeys, simulateQ_map,
          Spec.fixed_keygen (fun _ ↦ rfl) seed.toList r.first r.last, map_pure])
      (liftSigningCostAdv A)
    rw [← heq]
    rw [signingCostGame_eq, liftSigningCostAdv]
    change Pr{let out ← simulateQ (permutationImpl σ) (A >>= _)}[_] ≤
      Pr{let b ← simulateQ (permutationImpl σ)
          (Functor.map (f := OracleComp RandomPermutationOracles) _ A >>= _)}[_]
    rw [bind_map_left, simulateQ_bind, simulateQ_bind]
    refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun pair hpair ↦ ?_
    have hpair_sup : pair ∈ support (m := OracleComp RandomPermutationOracles) A :=
      support_simulateQ_subset _ _ hpair
    simp only [scheme_sampleSeed, scheme_generateKeys, run_signingOracles, List.nil_append,
      id_map', simulateQ_bind]
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun seed ↦ ?_
    have hkg : simulateQ overPi ((adaptiveScheme pair.1 X).keygen seed) =
        (fun keys ↦ (keys, keys.2)) <$> Spec.keygen seed.toList pair.1.first pair.1.last :=
      adaptiveOver_generateKeys pair.1 X seed
    rw [hkg, simulateQ_map, bind_map_left]
    refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun keys hkeys ↦ ?_
    have hsh : Shaped pair.1 keys.2 :=
      shaped_of_mem_support_spec_keygen pair.1 (by simp) (support_simulateQ_subset _ _ hkeys)
    have hsign : (fun req : Line ↦ simulateQ overPi ((adaptiveScheme pair.1 X).sign keys.2 req)) =
        fun req ↦ scheme.sign keys.2 req.1 req.2 :=
      funext fun req ↦ by
        change (adaptiveOver pair.1 X).sign keys.2 req = _
        rw [adaptiveOver_sign pair.1 X hsh, scheme_sign]
    rw [hsign]
    have hstep1 :
        Pr{let out ← simulateQ (permutationImpl σ) (phase (fun req ↦ scheme.sign keys.2 req.1 req.2)
            (pair.2 keys.1)) >>= fun z ↦
          simulateQ (permutationImpl σ)
            (withQueryCost permutationCallCost (scheme.sign keys.2 z.1.1 z.1.2) >>= fun res ↦
              pure (decide (NoIndexReused (z.2 ++ [⟨z.1, res.1⟩])), res.1, res.2))}[
          out.1 = true ∧ (out.2.1 = none ∨ signFixed + X < out.2.2)] ≤
        Pr{let b ← simulateQ (permutationImpl σ) (phase (fun req ↦ scheme.sign keys.2 req.1 req.2)
            (pair.2 keys.1)) >>= fun z ↦
          simulateQ (permutationImpl σ)
            (simulateQ overPi ((adaptiveScheme pair.1 X).verify keys z.1) >>= fun v ↦
              pure ((adaptiveScheme pair.1 X).win z.2 z.1 && v))}[b = true] := by
      refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun z hz ↦ ?_
      have hzf : pair.1.contains z.1.1 :=
        hvalid pair hpair_sup keys.1 z.1 (support_phase_fst _ _ (support_simulateQ_subset _ _ hz))
      exact prEvent_lastSign_le pair.1 X σ hsh z.2 hzf
    have hstep2 :
        Pr{let b ← simulateQ (permutationImpl σ) (phase (fun req ↦ scheme.sign keys.2 req.1 req.2)
            (pair.2 keys.1)) >>= fun z ↦
          simulateQ (permutationImpl σ)
            (simulateQ overPi ((adaptiveScheme pair.1 X).verify keys z.1) >>= fun v ↦
              pure ((adaptiveScheme pair.1 X).win z.2 z.1 && v))}[b = true] ≤
        Pr{let b ← simulateQ (permutationImpl σ) (phase (fun req ↦ scheme.sign keys.2 req.1 req.2)
            (truncate signingRequestCost (pair.2 keys.1) (2 ^ H))) >>= fun z ↦
          simulateQ (permutationImpl σ)
            (simulateQ overPi ((adaptiveScheme pair.1 X).verify keys z.1) >>= fun v ↦
              pure ((adaptiveScheme pair.1 X).win z.2 z.1 && v))}[b = true] := by
      have key := prEvent_phase_le_truncate_signing σ (fun req ↦ scheme.sign keys.2 req.1 req.2)
        (2 ^ H)
        (fun z ↦ simulateQ overPi ((adaptiveScheme pair.1 X).verify keys z.1) >>= fun v ↦
          pure ((adaptiveScheme pair.1 X).win z.2 z.1 && v))
        (fun b ↦ b = true) ?_ (pair.2 keys.1) []
      · simpa using key
      · intro x L hL
        refine prEvent_eq_zero_of_forall_mem_support _ _ fun b hb ↦ ?_
        simp only [simulateQ_bind, simulateQ_pure, support_bind, support_pure, Set.mem_iUnion,
          Set.mem_singleton_iff] at hb
        obtain ⟨v, -, rfl⟩ := hb
        intro hw
        rw [Bool.and_eq_true] at hw
        have hw1 : NoIndexReused (L ++ [⟨x, none⟩]) := (of_decide_eq_true hw.1).2
        have hcard := hw1.length_le_card
        simp only [Fintype.card_fin, List.length_map, List.length_append,
          List.length_singleton] at hcard
        omega
    refine le_trans ?_ (by simpa only [simulateQ_bind] using hstep2)
    simpa only [simulateQ_bind] using hstep1
  refine hle.trans (advantageAtMost_adaptive_range hX hpow q _
    (fun _ ↦ wrapTwoPhase_permCost (liftSigningCostAdv A) q ?_)
    (fun _ ↦ wrapTwoPhase_reqCost (liftSigningCostAdv A) (2 ^ H) ?_))
  · have hown : ∀ (oa : SigningCostAdversary LeafRange Bytes (Fin (2 ^ H)) (Vector UInt8 MSG_LEN) Bytes)
        (rem : ℕ), TwoPhaseQueryCostAtMost oa rem →
        OracleComp.construct
          (fun out rem ↦ ∀ pk : Bytes × SecretKey,
            QueryCostAtMost (out.2 pk) adversaryPermutationCost rem)
          (fun t _ next rem ↦ permutationCallCost t ≤ rem ∧
            ∀ u, next u (rem - permutationCallCost t))
          (liftSigningCostAdv oa) rem := by
      intro oa
      induction oa using OracleComp.inductionOn with
      | pure p =>
        intro rem hrem
        rw [twoPhaseQueryCostAtMost_pure] at hrem
        rw [liftSigningCostAdv, map_pure, OracleComp.construct_pure]
        intro pk
        rw [← ownCalls_eq]
        exact (hrem pk.1).truncate _ _
      | query_bind t k ih =>
        intro rem hrem
        rw [twoPhaseQueryCostAtMost_query_bind] at hrem
        rw [liftSigningCostAdv, map_bind, OracleComp.construct_query_bind]
        exact ⟨hrem.1, fun u ↦ ih u _ (hrem.2 u)⟩
    exact hown A q hA
  · intro pair hpair pk
    rw [liftSigningCostAdv, support_map] at hpair
    rcases hpair with ⟨p', -, rfl⟩
    exact truncate_cost _ _ _

end leanXMSS.Spec.Gen
