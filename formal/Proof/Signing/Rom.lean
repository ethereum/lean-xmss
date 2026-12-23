module

public import Proof.Signing.Generic
public import Proof.Generic.OverPermutation
public import Proof.Spec.Bytes

@[expose] public section

set_option linter.constructorNameAsVariable false

/-!
# The signer's search with two random oracles

The scheme with Keccak-256 and SHAKE256 queries of two hash oracles (`khH`, `shH`): over `π` it is
the specification (`simulate_keygen`, `simulate_signTries`, `simulate_verify`). With the two lazily
sampled random oracles (`roRun`):

* key generation and the randomizer `R0` hash no search input, an input of 104 or 124 bytes
  (`IsSearchInput`) to Keccak-256: a chain step hashes 62 bytes, a leaf `42 + 20 k`, a node at most
  82, `R0` 116 (`allQ_keygenWith`, `allQ_th`); SHAKE256 is the other oracle;
* so when the signer starts from a cache without its search's inputs (after key generation, say),
  none of them is cached when the search starts: they are the inputs
  `R ‖ P ‖ root ‖ FRAME ‖ M ‖ BE32 e` (`dIn`), of 104 or 124 bytes as the root has 0 or 20,
  distinct for distinct attempts (`dIn_inj`), and each attempt draws a fresh answer, which the
  search rejects with probability `rho` (`search_rom`): it makes more than `n` attempts with
  probability at most `rho ^ n`;
* from a cache without the inputs of its search, the signer is slow or fails with probability at
  most `rho ^ X` (`signTriesWith_rom`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Spec.Gen

open Model Transfer HashSig Generic Calls

/-! ### The two hashes as queries -/

/-- The two hash oracles of the scheme: Keccak-256, and SHAKE256 read to a call's length. -/
abbrev Hashes := TwoHashSpec HashOutput XofOutput XofRead

/-- The two hashes over `π`. -/
noncomputable abbrev overPi : QueryImpl Hashes (OracleComp RandomPermutationOracles) :=
  twoHashOverPermutation keccakReading xofReadingOf.len xofReadingOf.rd

/-- Keccak-256 as a query: the 32 bytes of its answer. -/
noncomputable def khH (d : Bytes) : OracleComp Hashes Bytes :=
  (fun b ↦ (digestBytesEquivBitVec.symm b).toList) <$>
    (liftM (Hashes.query (.inl d)) : OracleComp Hashes HashOutput)

/-- SHAKE256 as a query, read to a call's length: the bytes of its answer. -/
noncomputable def shH (d : Bytes) (k : XofRead) : OracleComp Hashes Bytes :=
  (fun v ↦ le k.bytes v.toNat) <$> (liftM (Hashes.query (.inr (d, k))) : OracleComp Hashes XofOutput)

theorem simulate_khH (d : Bytes) : simulateQ overPi (khH d) = keccak256 d := by
  simp only [khH, simulateQ_map, simulateQ_spec_query, twoHashOverPermutation,
    keccak256OverPermutation, Functor.map_map, keccakReading, Equiv.symm_apply_apply,
    Spec.keccak256]
  rfl

theorem le_xofReading {l : Bytes} {n : ℕ} (hl : l.length = n) (hn : n ≤ xofBytes) :
    le n (xofReading l).toNat = l := by
  have hlt : ofLe l < 2 ^ (8 * xofBytes) := by
    refine lt_of_lt_of_le (ofLe_lt l) ?_
    rw [pow256, hl]
    exact Nat.pow_le_pow_right (by decide) hn
  change le n (BitVec.ofNat (8 * xofBytes) (ofLe l)).toNat = l
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact le_ofLe_of_length hl

theorem simulate_shH (d : Bytes) (k : XofRead) : simulateQ overPi (shH d k) = shake d k := by
  simp only [shH, simulateQ_map, simulateQ_spec_query, twoHashOverPermutation,
    shake256OverPermutation, Functor.map_map, shake, Spec.shake256]
  refine congrArg (· <$> _) (funext fun v ↦ ?_)
  exact le_xofReading (by rw [Vector.length_toList]; rfl) (XofRead.bytes_le k)

theorem simulate_kh : (fun d ↦ simulateQ overPi (khH d)) = keccak256 :=
  funext simulate_khH

theorem simulate_sh : (fun d k ↦ simulateQ overPi (shH d k)) = shake :=
  funext fun d ↦ funext (simulate_shH d)

theorem simulate_keygen (S : Bytes) (b : Fin (H + 1)) :
    simulateQ overPi (keygen khH shH S b) = Spec.keygen S b := by
  rw [keygen_eq, ← simulate_kh, ← simulate_sh]
  exact (simulateMap overPi).keygen khH shH S b

theorem simulate_signTries (sk : SecretKey) (e : ℕ) (m : Bytes) :
    simulateQ overPi (signTries khH shH sk e m) = Spec.signTries sk e m := by
  rw [signTries_eq, ← simulate_kh, ← simulate_sh]
  exact (simulateMap overPi).signTries khH shH sk e m

theorem simulate_verify (pk m sig : Bytes) :
    simulateQ overPi (verify khH pk m sig) = Spec.verify pk m sig := by
  rw [verify_eq, ← simulate_kh]
  exact (simulateMap overPi).verify khH pk m sig

/-! ### Lengths of answers -/

theorem length_of_mem_support_khH {d v : Bytes} (h : v ∈ support (khH d)) : v.length = 32 := by
  rw [khH, support_map] at h
  obtain ⟨u, -, rfl⟩ := h
  simp

theorem length_of_mem_support_shH {d v : Bytes} {k : XofRead} (h : v ∈ support (shH d k)) :
    v.length = k.bytes := by
  rw [shH, support_map] at h
  obtain ⟨u, -, rfl⟩ := h
  exact Calls.le_length _ _

theorem length_of_mem_support_th {P A y v : Bytes} (h : v ∈ support (th khH P A y)) :
    v.length = N := by
  rw [th, support_map] at h
  obtain ⟨w, hw, rfl⟩ := h
  rw [List.length_take, length_of_mem_support_khH hw]
  rfl

/-! ### Runs with the two random oracles -/

abbrev Cache := QueryCache (RoSpec HashOutput XofOutput)

/-- A computation over the two hashes run with the two lazily sampled random oracles, SHAKE256's
answer cut to the call's length, from a cache. -/
noncomputable def roRun {α : Type} (X : OracleComp Hashes α) (c : Cache) : ProbComp (α × Cache) :=
  (simulateQ (RoSpec HashOutput XofOutput).romImpl (simulateQ (hashW xofPrefix) X)).run c

section RoRun

variable {α β : Type}

theorem roRun_pure (a : α) (c : Cache) : roRun (pure a : OracleComp Hashes α) c = pure (a, c) := by
  simp [roRun]

theorem roRun_bind (X : OracleComp Hashes α) (f : α → OracleComp Hashes β) (c : Cache) :
    roRun (X >>= f) c = roRun X c >>= fun o ↦ roRun (f o.1) o.2 := by
  simp only [roRun, simulateQ_bind, StateT.run_bind]

theorem roRun_map (f : α → β) (X : OracleComp Hashes α) (c : Cache) :
    roRun (f <$> X) c = (fun o ↦ (f o.1, o.2)) <$> roRun X c := by
  simp only [roRun, simulateQ_map, StateT.run_map]

theorem roRun_query_inl (d : Bytes) (c : Cache) :
    roRun (liftM (Hashes.query (.inl d)) : OracleComp Hashes HashOutput) c =
      roStep (hs := RoSpec HashOutput XofOutput) (.inl d) c := by
  rw [roRun, simulateQ_spec_query]
  change (simulateQ (RoSpec HashOutput XofOutput).romImpl
    (liftM ((World HashOutput XofOutput).query (.inr (.inl d))))).run c = _
  rw [simulateQ_spec_query]
  exact romImpl_inr_run _ c

theorem roRun_query_inr (d : Bytes) (k : XofRead) (c : Cache) :
    roRun (liftM (Hashes.query (.inr (d, k))) : OracleComp Hashes XofOutput) c =
      (fun z ↦ (xofPrefix k z.1, z.2)) <$>
        roStep (hs := RoSpec HashOutput XofOutput) (.inr d) c := by
  rw [roRun, simulateQ_spec_query]
  change (simulateQ (RoSpec HashOutput XofOutput).romImpl
    (xofPrefix k <$> (liftM ((World HashOutput XofOutput).query (.inr (.inr d))) :
      OracleComp (World HashOutput XofOutput) XofOutput))).run c = _
  rw [simulateQ_map, StateT.run_map, simulateQ_spec_query, romImpl_inr_run]
  rfl

theorem roRun_khH (d : Bytes) (c : Cache) :
    roRun (khH d) c = (fun z ↦ ((digestBytesEquivBitVec.symm z.1).toList, z.2)) <$>
      roStep (hs := RoSpec HashOutput XofOutput) (.inl d) c := by
  rw [khH, roRun_map, roRun_query_inl]
  rfl

theorem mem_support_of_roRun {X : OracleComp Hashes α} {c : Cache} {o : α × Cache}
    (h : o ∈ support (roRun X c)) : o.1 ∈ support X :=
  support_simulateQ_subset (hashW xofPrefix) X (mem_support_of_mem_support_simulateQ_run _ _ c h)

theorem roRun_le {X : OracleComp Hashes α} {c : Cache} {o : α × Cache}
    (ho : o ∈ support (roRun X c)) : c ≤ o.2 :=
  le_of_mem_support_run _ c ho

end RoRun

/-! ### Search inputs -/

/-- A search input: 104 or 124 bytes, to Keccak-256. -/
def IsSearchInput (x : Bytes) : Prop := x.length = 104 ∨ x.length = 124

/-- The queries other than search inputs. -/
def NotSearch : Bytes ⊕ (Bytes × XofRead) → Prop
  | .inl x => ¬ IsSearchInput x
  | .inr _ => True

/-- A cache without a search input. -/
def KeysIn (c : Cache) : Prop := ∀ x, c (.inl x) ≠ none → ¬ IsSearchInput x

/-- Every input that a computation hashes is not a search input. -/
abbrev NoSearch {α : Type} (X : OracleComp Hashes α) : Prop := AllQueriesSatisfy X NotSearch

section AllQ

variable {α β γ : Type} {Q : Hashes.Domain → Prop}

theorem allQ_bind_support {X : OracleComp Hashes α} {f : α → OracleComp Hashes β}
    (hX : AllQueriesSatisfy X Q) (hf : ∀ a ∈ support X, AllQueriesSatisfy (f a) Q) :
    AllQueriesSatisfy (X >>= f) Q := by
  induction X using OracleComp.inductionOn with
  | pure a => simpa using hf a (by simp)
  | query_bind t k ih =>
    rw [bind_assoc, allQueriesSatisfy_query_bind_iff]
    rw [allQueriesSatisfy_query_bind_iff] at hX
    refine ⟨hX.1, fun u ↦ ih u (hX.2 u) fun a ha ↦ hf a ?_⟩
    simp only [mem_support_bind_iff]
    exact ⟨u, by simp, ha⟩

theorem allQ_map (g : α → β) {X : OracleComp Hashes α} (hX : AllQueriesSatisfy X Q) :
    AllQueriesSatisfy (g <$> X) Q := by
  rw [← bind_pure_comp]
  exact allQueriesSatisfy_bind hX fun _ ↦ allQueriesSatisfy_pure _ _

/-- `List.mapM` of computations that query well and whose values have a property. -/
theorem allQ_mapM {f : α → OracleComp Hashes β} {R : β → Prop} :
    ∀ l : List α, (∀ a ∈ l, AllQueriesSatisfy (f a) Q ∧ ∀ b ∈ support (f a), R b) →
      AllQueriesSatisfy (l.mapM f) Q ∧ ∀ bs ∈ support (l.mapM f), ∀ b ∈ bs, R b
  | [], _ => by
    rw [List.mapM_nil]
    exact ⟨allQueriesSatisfy_pure _ _, fun bs hbs ↦ by simp_all⟩
  | a :: l, h => by
    rw [List.mapM_cons]
    have ih := allQ_mapM l fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    refine ⟨allQueriesSatisfy_bind (h a List.mem_cons_self).1 fun _ ↦
      allQueriesSatisfy_bind ih.1 fun _ ↦ allQueriesSatisfy_pure _ _, fun bs hbs b hb ↦ ?_⟩
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hbs
    obtain ⟨b₀, hb₀, bs', hbs', rfl⟩ := hbs
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (h a List.mem_cons_self).2 b hb₀
    · exact ih.2 bs' hbs' b hb

/-- `List.foldlM` of steps that query well and keep an invariant. -/
theorem allQ_foldlM {f : β → α → OracleComp Hashes β} (Inv : β → Prop) :
    ∀ (l : List α) (b : β), (∀ a ∈ l, ∀ b, Inv b →
      AllQueriesSatisfy (f b a) Q ∧ ∀ b' ∈ support (f b a), Inv b') → Inv b →
      AllQueriesSatisfy (l.foldlM f b) Q ∧ ∀ b' ∈ support (l.foldlM f b), Inv b'
  | [], b, _, hb => by
    rw [List.foldlM_nil]
    exact ⟨allQueriesSatisfy_pure _ _, fun b' hb' ↦ by simp_all⟩
  | a :: l, b, h, hb => by
    rw [List.foldlM_cons]
    have ha := h a List.mem_cons_self b hb
    refine ⟨allQ_bind_support ha.1 fun b' hb' ↦
      (allQ_foldlM Inv l b' (fun c hc ↦ h c (List.mem_cons_of_mem _ hc)) (ha.2 b' hb')).1,
      fun b'' hb'' ↦ ?_⟩
    simp only [mem_support_bind_iff] at hb''
    obtain ⟨b', hb', hb''⟩ := hb''
    exact (allQ_foldlM Inv l b' (fun c hc ↦ h c (List.mem_cons_of_mem _ hc)) (ha.2 b' hb')).2 b'' hb''

end AllQ

theorem allQ_khH {d : Bytes} (hd : ¬ IsSearchInput d) : NoSearch (khH d) :=
  allQ_map _ ((allQueriesSatisfy_query_iff (spec := Hashes) (Sum.inl d) _).mpr hd)

theorem allQ_shH (d : Bytes) (k : XofRead) : NoSearch (shH d k) :=
  allQ_map _ ((allQueriesSatisfy_query_iff (spec := Hashes) (Sum.inr (d, k)) _).mpr trivial)

/-- The tweakable hash under an `N`-byte parameter and a 22-byte address, of a payload of neither
62 nor 82 bytes. -/
theorem allQ_th {P A : Bytes} (hP : P.length = N) (hA : A.length = 22) {y : Bytes}
    (hy : y.length ≠ 62 ∧ y.length ≠ 82) :
    NoSearch (th khH P A y) ∧ ∀ v ∈ support (th khH P A y), v.length = N := by
  refine ⟨allQ_map _ (allQ_khH fun h ↦ ?_), fun v hv ↦ length_of_mem_support_th hv⟩
  simp only [IsSearchInput, List.length_append, hP, hA, N] at h
  omega

section Blocks

variable {P : Bytes} (hP : P.length = N)
include hP

theorem allQ_chain (e i : ℕ) {v : Bytes} (hv : v.length = N) (s t : ℕ) :
    NoSearch (chain khH P e i v s t) ∧ ∀ w ∈ support (chain khH P e i v s t), w.length = N :=
  allQ_foldlM (fun w : Bytes ↦ w.length = N) _ v
    (fun _ _ w hw ↦ allQ_th hP (adrs_length _ _ _ _) (by simp only [hw, N]; omega)) hv

omit hP in
theorem allQ_wotsSecrets (S : Bytes) (e : ℕ) :
    NoSearch (wotsSecrets shH P S e) ∧ ∀ v ∈ support (wotsSecrets shH P S e), ∀ x ∈ v,
      x.length = N := by
  refine ⟨allQ_map _ (allQ_shH _ _), fun v hv ↦ ?_⟩
  rw [wotsSecrets, support_map] at hv
  obtain ⟨o, ho, rfl⟩ := hv
  exact chunks_mem_length V N (by decide) o (length_of_mem_support_shH ho)

theorem allQ_wotsPk (S : Bytes) (e : ℕ) :
    NoSearch (wotsPk khH shH P S e) ∧ ∀ v ∈ support (wotsPk khH shH P S e), v.length = N := by
  have hs := allQ_wotsSecrets (P := P) S e
  have hends : ∀ starts ∈ support (wotsSecrets shH P S e),
      NoSearch (starts.zipIdx.mapM fun (x, i) ↦ chain khH P e i x 0 (W - 1)) ∧
        ∀ ends ∈ support (starts.zipIdx.mapM fun (x, i) ↦ chain khH P e i x 0 (W - 1)),
          ∀ v ∈ ends, v.length = N := fun starts hst ↦
    allQ_mapM _ fun p hp ↦ allQ_chain hP e p.2 (hs.2 starts hst _ (List.fst_mem_of_mem_zipIdx hp)) _ _
  have hleaf : ∀ ends : List Bytes, (∀ v ∈ ends, v.length = N) →
      NoSearch (th khH P (adrs WOTS_PK e) ends.flatten) ∧
        ∀ v ∈ support (th khH P (adrs WOTS_PK e) ends.flatten), v.length = N := by
    intro ends h
    refine allQ_th hP (adrs_length _ _ _ _) ?_
    rw [flatten_length_const N ends h]
    simp only [N]
    omega
  unfold wotsPk
  refine ⟨allQ_bind_support hs.1 fun starts hst ↦ allQ_bind_support (hends starts hst).1
    fun ends hen ↦ (hleaf ends ((hends starts hst).2 ends hen)).1, fun v hv ↦ ?_⟩
  simp only [mem_support_bind_iff] at hv
  obtain ⟨starts, hst, ends, hen, hv⟩ := hv
  exact (hleaf ends ((hends starts hst).2 ends hen)).2 v hv

theorem allQ_merkle (first : ℕ) : ∀ h leaves, (∀ v ∈ leaves, v.length = N) →
    NoSearch (merkle (treeNode khH P) first h leaves) ∧
      ∀ levels ∈ support (merkle (treeNode khH P) first h leaves), ∀ lvl ∈ levels, ∀ v ∈ lvl,
        v.length = N
  | 0, leaves, hl => ⟨allQueriesSatisfy_pure _ _, fun levels h ↦ by
      rw [merkle, support_pure, Set.mem_singleton_iff] at h
      subst h
      simpa using hl⟩
  | h + 1, leaves, hl => by
    have ih := allQ_merkle first h leaves hl
    have hhigh : ∀ levels ∈ support (merkle (treeNode khH P) first h leaves),
        NoSearch ((List.range ((levels.getLastD []).length / 2)).mapM fun j ↦
          treeNode khH P (h + 1) (first / 2 ^ (h + 1) + j)
            ((levels.getLastD []).getD (2 * j) [] ++ (levels.getLastD []).getD (2 * j + 1) [])) ∧
          ∀ high ∈ support ((List.range ((levels.getLastD []).length / 2)).mapM fun j ↦
            treeNode khH P (h + 1) (first / 2 ^ (h + 1) + j)
              ((levels.getLastD []).getD (2 * j) [] ++ (levels.getLastD []).getD (2 * j + 1) [])),
            ∀ v ∈ high, v.length = N := by
      intro levels hlev
      have hlow : ∀ k, ((levels.getLastD []).getD k []).length ≤ N := fun k ↦ by
        rcases getD_mem_or (levels.getLastD []) k [] with hk | hk
        · rcases getLastD_mem_or levels [] with hm | hm
          · exact (ih.2 levels hlev _ hm _ hk).le
          · rw [hm] at hk
            cases hk
        · rw [hk]
          exact Nat.zero_le _
      refine allQ_mapM _ fun j _ ↦ allQ_th hP (adrs_length _ _ _ _) ?_
      rw [List.length_append]
      have := hlow (2 * j)
      have := hlow (2 * j + 1)
      simp only [N] at *
      omega
    rw [merkle]
    refine ⟨allQ_bind_support ih.1 fun levels hlev ↦ allQueriesSatisfy_bind (hhigh levels hlev).1
      fun _ ↦ allQueriesSatisfy_pure _ _, fun levels' hl' lvl hlvl v hv ↦ ?_⟩
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hl'
    obtain ⟨levels, hlev, high, hhi, rfl⟩ := hl'
    rcases List.mem_append.mp hlvl with hlvl | hlvl
    · exact ih.2 levels hlev lvl hlvl v hv
    · rw [List.mem_singleton.mp hlvl] at hv
      exact (hhigh levels hlev).2 high hhi v hv

theorem allQ_surrogate (S : Bytes) (z : ℕ) :
    NoSearch (surrogate shH P S z) ∧ ∀ v ∈ support (surrogate shH P S z), v.length = N := by
  refine ⟨allQ_map _ (allQ_map _ (allQ_shH _ _)), fun v hv ↦ ?_⟩
  simp only [surrogate, support_map, Set.mem_image] at hv
  obtain ⟨l, ⟨o, ho, rfl⟩, rfl⟩ := hv
  have hlen := length_of_mem_support_shH ho
  have h1 := Calls.chunks_length 1 N (by decide) o hlen
  have h2 := Calls.chunks_mem_length 1 N (by decide) o hlen
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
  rw [hx] at h2 ⊢
  exact h2 x (List.mem_singleton_self x)

/-- The spine hashes no search input, and its levels hold values of none or `N` bytes. -/
theorem allQ_spine (S : Bytes) : ∀ (k z : ℕ) (top : Bytes), (top.length = 0 ∨ top.length = N) →
    NoSearch (spine khH shH P S z top k) ∧ ∀ levels ∈ support (spine khH shH P S z top k),
      ∀ lvl ∈ levels, ∀ v ∈ lvl, v.length = 0 ∨ v.length = N
  | 0, _, top, ht => ⟨allQueriesSatisfy_pure _ _, fun levels h ↦ by
      rw [spine, support_pure, Set.mem_singleton_iff] at h
      subst h
      simpa using ht⟩
  | k + 1, z, top, ht => by
    have hsur := allQ_surrogate hP S z
    have hnode : ∀ s ∈ support (surrogate shH P S z),
        NoSearch (treeNode khH P (z + 1) 0 (top ++ s)) ∧
          ∀ v ∈ support (treeNode khH P (z + 1) 0 (top ++ s)), v.length = N := fun s hs ↦
      allQ_th hP (adrs_length _ _ _ _) (by
        rw [List.length_append, hsur.2 s hs]
        rcases ht with h | h <;> rw [h] <;> decide)
    rw [spine]
    refine ⟨allQ_bind_support hsur.1 fun s hs ↦ allQ_bind_support (hnode s hs).1 fun up hup ↦
      allQueriesSatisfy_bind (allQ_spine S k (z + 1) up (Or.inr ((hnode s hs).2 up hup))).1
        fun _ ↦ allQueriesSatisfy_pure _ _, fun levels' hl' lvl hlvl v hv ↦ ?_⟩
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hl'
    obtain ⟨s, hs, up, hup, levels, hlev, rfl⟩ := hl'
    rcases List.mem_cons.mp hlvl with rfl | hlvl
    · rcases List.mem_pair.mp hv with rfl | rfl
      · exact ht
      · exact Or.inr (hsur.2 v hs)
    · exact (allQ_spine S k (z + 1) up (Or.inr ((hnode s hs).2 up hup))).2 levels hlev lvl hlvl v hv

end Blocks

/-- Key generation hashes no search input, and its secret key has a parameter of `N` bytes, a
randomizer's secret of 32 and a root of none or `N`. -/
theorem allQ_keygenWith (b c : ℕ) (S : Bytes) :
    NoSearch (keygenWith khH shH b c S) ∧ ∀ keys ∈ support (keygenWith khH shH b c S),
      keys.2.P.length = N ∧ keys.2.prf.length = 32 ∧
        (keys.2.root.length = 0 ∨ keys.2.root.length = N) := by
  have hP : ∀ o ∈ support (shH (keysInput S b) .keys), (o.take N).length = N := fun o ho ↦ by
    rw [List.length_take, length_of_mem_support_shH ho]
    rfl
  have hleaves : ∀ o ∈ support (shH (keysInput S b) .keys),
      NoSearch ((List.range (2 ^ b)).mapM fun e ↦ wotsPk khH shH (o.take N) S e) ∧
        ∀ leaves ∈ support ((List.range (2 ^ b)).mapM fun e ↦ wotsPk khH shH (o.take N) S e),
          ∀ v ∈ leaves, v.length = N := fun o ho ↦
    allQ_mapM _ fun e _ ↦ allQ_wotsPk (hP o ho) S e
  have htop : ∀ o ∈ support (shH (keysInput S b) .keys),
      ∀ leaves ∈ support ((List.range (2 ^ b)).mapM fun e ↦ wotsPk khH shH (o.take N) S e),
      ∀ kept ∈ support (merkle (treeNode khH (o.take N)) 0 b leaves),
        ((kept.getD b []).getD 0 []).length = 0 ∨ ((kept.getD b []).getD 0 []).length = N := by
    intro o ho leaves hl kept hk
    have hm := (allQ_merkle (hP o ho) 0 b leaves ((hleaves o ho).2 leaves hl)).2 kept hk
    rcases getD_mem_or (kept.getD b []) 0 [] with hr | hr
    · rcases getD_mem_or kept b [] with hr' | hr'
      · exact Or.inr (hm _ hr' _ hr)
      · rw [hr'] at hr
        cases hr
    · rw [hr]
      exact Or.inl rfl
  unfold keygenWith
  refine ⟨allQ_bind_support (allQ_shH _ _) fun o ho ↦ allQ_bind_support (hleaves o ho).1
    fun leaves hl ↦ allQ_bind_support
      (allQ_merkle (hP o ho) 0 b leaves ((hleaves o ho).2 leaves hl)).1 fun kept hk ↦
        allQueriesSatisfy_bind (allQ_spine (hP o ho) S _ _ _ (htop o ho leaves hl kept hk)).1
          fun _ ↦ allQueriesSatisfy_pure _ _, fun keys hkeys ↦ ?_⟩
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hkeys
  obtain ⟨o, ho, leaves, hl, kept, hk, spineLevels, hsp, rfl⟩ := hkeys
  have hm := (allQ_merkle (hP o ho) 0 b leaves ((hleaves o ho).2 leaves hl)).2 kept hk
  have hs := (allQ_spine (hP o ho) S _ _ _ (htop o ho leaves hl kept hk)).2 spineLevels hsp
  have hall : ∀ lvl ∈ kept.dropLast ++ spineLevels, ∀ v ∈ lvl, v.length = 0 ∨ v.length = N := by
    intro lvl hlvl v hv
    rcases List.mem_append.mp hlvl with hlvl | hlvl
    · exact Or.inr (hm lvl (List.dropLast_subset _ hlvl) v hv)
    · exact hs lvl hlvl v hv
  refine ⟨hP o ho, ?_, ?_⟩
  · rw [List.length_drop, length_of_mem_support_shH ho]
    rfl
  · dsimp only
    rcases getD_mem_or ((kept.dropLast ++ spineLevels).getD H []) 0 [] with hr | hr
    · rcases getD_mem_or (kept.dropLast ++ spineLevels) H [] with hr' | hr'
      · exact hall _ hr' _ hr
      · rw [hr'] at hr
        cases hr
    · rw [hr]
      exact Or.inl rfl

/-- A Keccak-256 input cached after a run was cached before it, or the run queries it. -/
theorem cached_roRun {α : Type} {X : OracleComp Hashes α} {Q : Hashes.Domain → Prop}
    (hX : AllQueriesSatisfy X Q) :
    ∀ (c : Cache), ∀ o ∈ support (roRun X c), ∀ x, o.2 (.inl x) ≠ none →
      c (.inl x) ≠ none ∨ Q (.inl x) := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro c o ho x hx
    rw [roRun_pure, support_pure, Set.mem_singleton_iff] at ho
    subst ho
    exact Or.inl hx
  | query_bind t k ih =>
    intro c o ho x hx
    replace hX := (allQueriesSatisfy_query_bind_iff _ _ _).mp hX
    rw [roRun_bind, mem_support_bind_iff] at ho
    obtain ⟨z, hz, ho⟩ := ho
    rcases t with d | ⟨d, r⟩
    · rw [roRun_query_inl] at hz
      have hs := roStep_support _ c hz
      by_cases hxd : x = d
      · subst hxd
        exact Or.inr hX.1
      · refine (ih z.1 (hX.2 z.1) z.2 o ho x hx).imp_left fun h ↦ ?_
        rwa [hs.2.2 (.inl x) (by simpa using hxd)] at h
    · rw [roRun_query_inr, support_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      have hs := roStep_support _ c hw
      refine (ih _ (hX.2 _) _ o ho x hx).imp_left fun h ↦ ?_
      rwa [hs.2.2 (.inl x) (by simp)] at h

/-- A computation that hashes no search input keeps a cache without one. -/
theorem keysIn_roRun {α : Type} {X : OracleComp Hashes α} (hX : NoSearch X) :
    ∀ (c : Cache), KeysIn c → ∀ o ∈ support (roRun X c), KeysIn o.2 :=
  fun c hc o ho x hx ↦ (cached_roRun hX c o ho x hx).elim (hc x) id

/-! ### The search's inputs -/

/-- The input of attempt `c` of the search from `R0`. -/
def dIn (P root : Bytes) (e : ℕ) (m : Bytes) (R0 c : ℕ) : Bytes :=
  digestInput P root e m (be N ((R0 + c) % 2 ^ (8 * N)))

theorem isSearchInput_dIn {P root : Bytes} (hP : P.length = N)
    (hroot : root.length = 0 ∨ root.length = N) (e : ℕ) {m : Bytes} (hm : m.length = MSG_LEN)
    (R0 c : ℕ) : IsSearchInput (dIn P root e m R0 c) := by
  unfold IsSearchInput dIn digestInput
  simp only [List.length_append, Calls.be_length, hP, hm, FRAME_length]
  simp only [N, MSG_LEN] at hroot ⊢
  omega

/-- Distinct attempts hash distinct inputs. -/
theorem dIn_inj (P root : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) {c c' : ℕ} (hc : c < 2 ^ (8 * N))
    (hc' : c' < 2 ^ (8 * N)) (h : dIn P root e m R0 c = dIn P root e m R0 c') : c = c' := by
  unfold dIn digestInput at h
  simp only [List.append_assoc] at h
  have h1 := (List.append_inj h (by rw [Calls.be_length, Calls.be_length])).1
  rw [pow256] at hc hc'
  have h2 := Spec.be_inj (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) h1
  have h3 : c ≡ c' [MOD 256 ^ N] := Nat.ModEq.add_left_cancel' R0 h2
  exact Nat.ModEq.eq_of_lt_of_lt h3 hc hc'

/-! ### The search -/

/-- A codeword answer: the digits of its first `N` bytes sum to `T`. -/
def Codeword (u : BitVec 256) : Prop :=
  (digitsOf (digestBytesEquivBitVec.symm u).toList).sum = T

instance (u : BitVec 256) : Decidable (Codeword u) := inferInstanceAs (Decidable (_ = _))

/-- The share of answers that the search rejects. -/
noncomputable def rho : ℝ≥0∞ := Pr{let u ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))}[¬ Codeword u]

theorem tsum_uniform_ite (B : ℝ≥0∞) :
    ∑' u, Pr{let v ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))}[v = u] *
      (if Codeword u then 0 else B) = rho * B := by
  classical
  rw [rho, prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun u ↦ ?_
  by_cases h : Codeword u <;>
    simp only [h, ite_true, ite_false, not_true_eq_false, not_false_eq_true, mul_zero, zero_mul]

theorem digits_khH (P root : Bytes) (e : ℕ) (m : Bytes) (R0 c : ℕ) :
    digits khH P root e m (be N ((R0 + c) % 2 ^ (8 * N))) =
      khH (dIn P root e m R0 c) >>= fun d ↦ pure (digitsOf d) := rfl

/-- **The search over fresh inputs**: from a cache that holds none of the inputs of its attempts, it
makes more than `n` attempts, or fails, with probability at most `rho ^ n`. -/
theorem search_rom (P root : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) :
    ∀ (a c₀ : ℕ) (σ : Cache) (n : ℕ), n ≤ a → c₀ + a ≤ 2 ^ (8 * N) →
      (∀ j, c₀ ≤ j → j < c₀ + a → σ (.inl (dIn P root e m R0 j)) = none) →
      Pr{let o ← roRun (randomizerTries khH P root e m R0 a c₀) σ}[o.1.1 = none ∨ n < o.1.2] ≤
        rho ^ n
  | 0, c₀, σ, n, hn, _, _ => by
    obtain rfl : n = 0 := by omega
    rw [pow_zero]
    exact prEvent_le_one _
  | a + 1, c₀, σ, 0, _, _, _ => by
    rw [pow_zero]
    exact prEvent_le_one _
  | a + 1, c₀, σ, n + 1, hn, ha, hfresh => by
    have hσ : σ (.inl (dIn P root e m R0 c₀)) = none := hfresh c₀ le_rfl (by omega)
    rw [randomizerTries, digits_khH, bind_assoc, roRun_bind, roRun_khH, roStep_of_none hσ,
      bind_map_left, bind_assoc]
    simp only [pure_bind]
    rw [prEvent_bind_eq_tsum, pow_succ', ← tsum_uniform_ite]
    refine tsum_le_tsum fun u ↦ mul_le_mul' le_rfl ?_
    by_cases hcw : Codeword u
    · have hc : (digitsOf (digestBytesEquivBitVec.symm u).toList).sum = T := hcw
      simp only [hc, hcw, ite_true, roRun_pure]
      simp
    · have hc : ¬ (digitsOf (digestBytesEquivBitVec.symm u).toList).sum = T := hcw
      simp only [hc, hcw, ite_false]
      have hfresh' : ∀ j, c₀ + 1 ≤ j → j < c₀ + 1 + a →
          (σ.cacheQuery (.inl (dIn P root e m R0 c₀)) u) (.inl (dIn P root e m R0 j)) = none := by
        intro j hj hj'
        have hne : (.inl (dIn P root e m R0 j) : List UInt8 ⊕ List UInt8) ≠
            .inl (dIn P root e m R0 c₀) := fun h ↦ by
          have := dIn_inj P root e m R0 (by omega) (by omega) (Sum.inl.inj h)
          omega
        rw [QueryCache.cacheQuery_of_ne _ _ hne]
        exact hfresh j (by omega) (by omega)
      have ih := search_rom P root e m R0 a (c₀ + 1) (σ.cacheQuery (.inl (dIn P root e m R0 c₀)) u)
        n (by omega) (by omega) hfresh'
      rw [roRun_map, prEvent_map]
      refine (prEvent_mono_of_support _ _ _ fun o _ h ↦ ?_).trans ih
      simp only at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)

/-! ### The signer -/

/-- The input of `R0` is no search input: 116 bytes. -/
theorem not_isSearchInput_prfInput {sk : SecretKey} (hP : sk.P.length = N)
    (hprf : sk.prf.length = 32) (e : ℕ) {m : Bytes} (hm : m.length = MSG_LEN) :
    ¬ IsSearchInput (prfInput sk e m) := by
  unfold IsSearchInput prfInput
  simp only [List.length_append, Calls.be_length, hP, hprf, hm, FRAME_length]
  simp only [N, MSG_LEN]
  omega

/-- **The signer from a cache without its search's inputs**: from a cache that holds no input
`dIn` of its parameter, root, leaf index and message, the signer fails or makes more than `X`
attempts with probability at most `rho ^ X`. -/
theorem signTriesWith_rom (sk : SecretKey) (hP : sk.P.length = N) (hprf : sk.prf.length = 32)
    (hroot : sk.root.length = 0 ∨ sk.root.length = N) {A c h B e : ℕ} (he : e < B)
    {m : Bytes} (hm : m.length = MSG_LEN) (hA : A ≤ 2 ^ (8 * N)) {X : ℕ} (hX : X ≤ A) (σ : Cache)
    (hσ : ∀ R0 j, σ (.inl (dIn sk.P sk.root e m R0 j)) = none) :
    Pr{let o ← roRun (signTriesWith khH shH A c h B sk e m) σ}[o.1.1 = none ∨ X < o.1.2] ≤
      rho ^ X := by
  unfold signTriesWith
  rw [ite_eq_right (by rw [hm]; simp; omega), roRun_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz ↦ ?_
  rw [roRun_bind]
  refine (prEvent_bind_le_prEvent_of_forall_eq_zero _ _
    (fun o ↦ o.1.1 = none ∨ X < o.1.2) _ fun o ho ↦ ?_).trans
    (search_rom sk.P sk.root e m _ A 0 z.2 X hX (by omega) fun j _ _ ↦ ?_)
  · refine prEvent_eq_zero_of_forall_mem_support _ _ fun o' ho' hev ↦ ho ?_
    have hmem := mem_support_of_roRun ho'
    rcases o with ⟨⟨_ | ⟨R, x⟩, tries⟩, s⟩
    · exact Or.inl rfl
    · dsimp only at hmem
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
      obtain ⟨_, -, _, -, _, -, h⟩ := hmem
      rw [h] at hev
      simpa using hev
  · by_contra hne
    rcases cached_roRun (allQ_khH (not_isSearchInput_prfInput hP hprf e hm)) σ z hz _ hne with
      h | h
    · exact h (hσ _ j)
    · exact h (isSearchInput_dIn hP hroot e hm _ j)

end leanXMSS.Spec.Gen
