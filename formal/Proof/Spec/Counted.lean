module

public import Scheme.Spec
public import Proof.Spec.Bytes
public import Model.Costs
import all Batteries.Data.List.Basic

@[expose] public section

/-!
# Counting the calls of `π`

A computation of the model `Runs` with a property of its value and of its count of calls of `π` when
every run has it, whatever `π` answers: every output of the computation counted by `withQueryCost`,
over all the answers of the oracles. The rules of `Runs` for the monad, the lists and the sponge,
then the lengths of the hash inputs of `Scheme/Spec.lean`.
-/

open OracleComp OracleSpec

namespace leanXMSS.Spec.Calls

open Model

/-! ### `withQueryCost` -/

section WithQueryCost

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}

theorem withQueryCost_pure (cost : ι → ℕ) (a : α) :
    withQueryCost cost (pure a : OracleComp spec α) = pure (a, 0) := rfl

theorem withQueryCost_query_bind (cost : ι → ℕ) (t : ι) (f : spec.Range t → OracleComp spec α) :
    withQueryCost cost (liftM (spec.query t) >>= f) = (do
      let u ← liftM (spec.query t)
      let r ← withQueryCost cost (f u)
      pure (r.1, cost t + r.2)) := rfl

theorem withQueryCost_bind (cost : ι → ℕ) (oa : OracleComp spec α) (f : α → OracleComp spec β) :
    withQueryCost cost (oa >>= f) = (do
      let r ← withQueryCost cost oa
      let s ← withQueryCost cost (f r.1)
      pure (s.1, r.2 + s.2)) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [pure_bind, withQueryCost_pure, zero_add, Prod.mk.eta, bind_pure]
  | query_bind t k ih =>
      simp only [bind_assoc, withQueryCost_query_bind, ih, pure_bind, Nat.add_assoc]

theorem withQueryCost_map (cost : ι → ℕ) (oa : OracleComp spec α) (f : α → β) :
    withQueryCost cost (f <$> oa) = (fun r ↦ (f r.1, r.2)) <$> withQueryCost cost oa := by
  rw [show f <$> oa = oa >>= fun a ↦ pure (f a) from (bind_pure_comp f oa).symm,
    withQueryCost_bind]
  simp only [withQueryCost_pure, Nat.add_zero, bind_pure_comp, map_pure]

/-- Forgetting the count gives the computation back. -/
theorem fst_map_withQueryCost (cost : ι → ℕ) (oa : OracleComp spec α) :
    Prod.fst <$> withQueryCost cost oa = oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [withQueryCost_pure, map_pure]
  | query_bind t k ih =>
      simp only [withQueryCost_query_bind, map_bind, map_pure]
      refine bind_congr fun u ↦ ?_
      rw [bind_pure_comp]
      exact ih u

/-- A value the computation can return, with the count of some run that returns it. -/
theorem exists_mem_support_withQueryCost (cost : ι → ℕ) {oa : OracleComp spec α} {a : α}
    (h : a ∈ support oa) : ∃ n, (a, n) ∈ support (withQueryCost cost oa) := by
  rw [← fst_map_withQueryCost cost oa, support_map] at h
  obtain ⟨⟨a', n⟩, hn, rfl⟩ := h
  exact ⟨n, hn⟩

end WithQueryCost

/-! ### `Runs` -/

/-- Every run of `x`, whatever `π` answers, returns a value `a` with `n` calls of `π` such that
`P a n`. -/
def Runs {α : Type} (x : Perm α) (P : α → ℕ → Prop) : Prop :=
  ∀ out ∈ support (withQueryCost permutationCallCost x), P out.1 out.2

section Runs

variable {α β γ : Type}

theorem Runs.mono {x : Perm α} {P Q : α → ℕ → Prop} (h : Runs x P) (hPQ : ∀ a n, P a n → Q a n) :
    Runs x Q := fun out hout ↦ hPQ _ _ (h out hout)

theorem Runs.pure {P : α → ℕ → Prop} (a : α) (h : P a 0) : Runs (Pure.pure a) P := by
  intro out hout
  rw [withQueryCost_pure, support_pure, Set.mem_singleton_iff] at hout
  subst hout
  exact h

theorem Runs.bind {x : Perm α} {f : α → Perm β} {P : α → ℕ → Prop} {Q : β → ℕ → Prop}
    (hx : Runs x P) (hf : ∀ a n, P a n → Runs (f a) fun b m ↦ Q b (n + m)) :
    Runs (x >>= f) Q := by
  intro out hout
  rw [withQueryCost_bind] at hout
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
  obtain ⟨r, hr, s, hs, rfl⟩ := hout
  exact hf r.1 r.2 (hx r hr) s hs

theorem Runs.map {x : Perm α} {f : α → β} {Q : β → ℕ → Prop} (h : Runs x fun a n ↦ Q (f a) n) :
    Runs (f <$> x) Q := by
  intro out hout
  rw [withQueryCost_map, support_map] at hout
  obtain ⟨r, hr, rfl⟩ := hout
  exact h r hr

/-- A call of `π`: one call. -/
theorem Runs.queryPermutation (s : KeccakState) :
    Runs (Model.queryPermutation s) fun _ n ↦ n = 1 := by
  intro out hout
  rw [← bind_pure (Model.queryPermutation s), Model.queryPermutation, withQueryCost_query_bind]
    at hout
  simp only [withQueryCost_pure, pure_bind, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hout
  obtain ⟨_, _, rfl⟩ := hout
  rfl

/-- `List.mapM`: the values are related to the elements one by one, and the counts add. -/
theorem Runs.mapM {f : γ → Perm β} {Q : γ → β → Prop} (c : γ → ℕ) :
    ∀ l : List γ, (∀ a ∈ l, Runs (f a) fun b n ↦ Q a b ∧ n = c a) →
      Runs (l.mapM f) fun bs n ↦ List.Forall₂ Q l bs ∧ n = (l.map c).sum
  | [], _ => by
    simp only [List.mapM_nil]
    exact Runs.pure _ ⟨List.Forall₂.nil, rfl⟩
  | a :: l, h => by
    simp only [List.mapM_cons]
    refine (h a List.mem_cons_self).bind fun b n hb ↦
      (Runs.mapM c l fun a' ha' ↦ h a' (List.mem_cons_of_mem _ ha')).bind fun bs m hbs ↦
        Runs.pure _ ⟨List.Forall₂.cons hb.1 hbs.1, ?_⟩
    rw [hb.2, hbs.2, List.map_cons, List.sum_cons]
    omega

/-- `List.foldlM` of steps of one count that keep an invariant. -/
theorem Runs.foldlM {f : β → γ → Perm β} (Inv : β → Prop) (c : ℕ) :
    ∀ (l : List γ) (b : β), (∀ a ∈ l, ∀ b, Inv b → Runs (f b a) fun b' n ↦ Inv b' ∧ n = c) →
      Inv b → Runs (l.foldlM f b) fun b' n ↦ Inv b' ∧ n = l.length * c
  | [], b, _, hb => by
    simp only [List.foldlM_nil]
    exact Runs.pure _ ⟨hb, by simp⟩
  | a :: l, b, h, hb => by
    simp only [List.foldlM_cons]
    refine (h a List.mem_cons_self b hb).bind fun b' n hb' ↦
      (Runs.foldlM Inv c l b' (fun a' ha' ↦ h a' (List.mem_cons_of_mem _ ha')) hb'.1).mono
        fun b'' m hb'' ↦ ⟨hb''.1, ?_⟩
    rw [hb'.2, hb''.2, List.length_cons, Nat.succ_mul]
    omega

end Runs

/-! ### The sponge -/

/-- Absorbing `n` whole blocks and the last one: `n + 1` calls. -/
theorem runs_absorbWith (first : UInt8) : ∀ (n : ℕ) (s : KeccakState) (d : List UInt8),
    Runs (Keccak.absorbWith Model.queryPermutation first n s d) fun _ k ↦ k = n + 1
  | 0, _, _ => Runs.queryPermutation _
  | n + 1, _, d =>
    (Runs.queryPermutation _).bind fun _ _ h ↦ (runs_absorbWith first n _ _).mono fun _ _ h' ↦ by
      omega

theorem digestBytes_length (d : Keccak.Digest256) : (Keccak.digestBytes d).length = 32 := by
  simp [Keccak.digestBytes, Keccak.wordBytes, List.length_flatMap]

/-- Keccak-256 of `n` bytes: `⌊n / 136⌋ + 1` calls, 32 bytes. -/
theorem runs_keccak256 (data : Bytes) :
    Runs (keccak256 data) fun h n ↦ h.length = 32 ∧ n = data.length / 136 + 1 :=
  Runs.map <| (runs_absorbWith _ _ _ _).bind fun _ _ h ↦ Runs.pure _ ⟨digestBytes_length _, by
    rw [h]
    rfl⟩

/-- Squeezing `more` further blocks: `more` calls. -/
theorem runs_squeezeWith : ∀ (more : ℕ) (s : KeccakState),
    Runs (Keccak.squeezeWith Model.queryPermutation more s) fun _ k ↦ k = more
  | 0, _ => Runs.pure _ rfl
  | more + 1, _ =>
    (Runs.queryPermutation _).bind fun _ _ h ↦ (runs_squeezeWith more _).bind fun _ _ h' ↦
      Runs.pure _ (by omega)

/-- SHAKE256 of `n` bytes read to `L` bytes: `⌊n / 136⌋ + 1 + ⌊(L − 1) / 136⌋` calls, `L` bytes. -/
theorem runs_shake256 (data : Bytes) (length : ℕ) :
    Runs (shake256 data length) fun h n ↦
      h.length = length ∧ n = data.length / 136 + 1 + (length - 1) / 136 :=
  Runs.map <| (runs_absorbWith _ _ _ _).bind fun _ _ h ↦ (runs_squeezeWith _ _).bind fun _ _ h' ↦
    Runs.pure _ ⟨Vector.length_toList, by
      rw [h, h']
      rfl⟩

/-- The tweakable hash: `N` bytes, in the calls of Keccak-256 of its input. -/
theorem runs_th (P address x : Bytes) :
    Runs (th P address x) fun h n ↦ h.length = N ∧ n = (P ++ address ++ x).length / 136 + 1 :=
  Runs.map <| (runs_keccak256 _).mono fun _ _ h ↦ ⟨by rw [List.length_take, h.1]; rfl, h.2⟩

/-! ### Lengths -/

theorem be_length (width x : ℕ) : (be width x).length = width := by simp [be]

theorem le_length (width x : ℕ) : (le width x).length = width := by simp [le]

theorem adrs_length (typ keypair word2 word3 : ℕ) : (adrs typ keypair word2 word3).length = 22 := by
  simp [adrs, be_length]

theorem TAG_length : TAG.length = 8 := by decide +kernel

theorem FRAME_length : FRAME.length = 20 := by decide +kernel

theorem sum_map_const {α : Type} (l : List α) (c : ℕ) : (l.map fun _ ↦ c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- The list `0, …, length − 1` read in a list: the list. -/
theorem map_range_getD {α : Type} (x : List α) (d : α) :
    (List.range x.length).map (x.getD · d) = x := by
  refine List.ext_getElem (by simp) fun i _ h2 ↦ ?_
  have h3 : i < x.length := by simpa using h2
  simp [List.getD_eq_getElem?_getD, h3]

theorem map_range_getD_map {α β : Type} (x : List α) (d : α) (g : α → β) :
    (List.range x.length).map (fun i ↦ g (x.getD i d)) = x.map g := by
  refine List.ext_getElem (by simp) fun i _ h2 ↦ ?_
  have h3 : i < x.length := by simpa using h2
  simp [List.getD_eq_getElem?_getD, h3]

/-- Values related one by one to the elements of a list: as many, each with the property. -/
theorem Forall₂.mem {α β : Type} {Q : β → Prop} {l : List α} {bs : List β}
    (h : List.Forall₂ (fun _ b ↦ Q b) l bs) : ∀ b ∈ bs, Q b := by
  induction h with
  | nil => simp
  | cons hb _ ih =>
    intro b hb'
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact hb
    · exact ih b hb'

/-- The concatenation of lists of `n` elements each. -/
theorem flatten_length_const {α : Type} (n : ℕ) (l : List (List α)) (h : ∀ x ∈ l, x.length = n) :
    l.flatten.length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatten_cons, List.length_append, ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx),
      h a List.mem_cons_self, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-! ### Chunks -/

/-- The chunking loop: the chunk under way is completed, then the rest is chunked. -/
private theorem toChunks_go {α : Type} (n : ℕ) (hn : 0 < n) : ∀ (xs : List α) (acc₁ : Array α)
    (acc₂ : Array (List α)), acc₁.size ≤ n →
    List.toChunks.go n xs acc₁ acc₂ =
      acc₂.toList ++ (acc₁.toList ++ xs.take (n - acc₁.size)) ::
        List.toChunks n (xs.drop (n - acc₁.size))
  | [], acc₁, acc₂, _ => by simp [List.toChunks.go, List.toChunks]
  | x :: xs, acc₁, acc₂, h => by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [List.toChunks.go]
      split
      · next heq =>
        have heq' : acc₁.size = k + 1 := by simpa using heq
        rw [toChunks_go (k + 1) hn xs _ _ (by simp)]
        rw [heq', Nat.sub_self, List.take_zero, List.drop_zero, List.toChunks,
          toChunks_go (k + 1) hn xs #[x] #[] (by simp)]
        · simp
        · exact Nat.succ_ne_zero k
      · next hne =>
        have hne' : acc₁.size ≠ k + 1 := by simpa using hne
        rw [toChunks_go (k + 1) hn xs _ _ (by simp; omega)]
        obtain ⟨j, hj⟩ : ∃ j, k + 1 - acc₁.size = j + 1 := ⟨k - acc₁.size, by omega⟩
        have hj' : k + 1 - (acc₁.size + 1) = j := by omega
        simp [hj, hj']

/-- A nonempty list in chunks: its first `n` elements, then the chunks of the rest. -/
theorem toChunks_eq_cons {α : Type} (n : ℕ) (hn : 0 < n) (l : List α) (hl : l ≠ []) :
    l.toChunks n = l.take n :: (l.drop n).toChunks n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    rw [List.toChunks, toChunks_go (k + 1) hn xs #[x] #[] (by simp)]
    · simp
    · exact Nat.succ_ne_zero k

/-- A list of `c` chunks of `n` elements in chunks. -/
theorem toChunks_mul {α : Type} (n : ℕ) (hn : 0 < n) : ∀ (c : ℕ) (l : List α), l.length = c * n →
    l.toChunks n = (List.range c).map fun i ↦ (l.drop (i * n)).take n
  | 0, l, hl => by
      obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      simp [List.toChunks]
  | c + 1, l, hl => by
      have hne : l ≠ [] := by
        rintro rfl
        simp at hl
        omega
      rw [toChunks_eq_cons n hn l hne, toChunks_mul n hn c (l.drop n) (by
        rw [List.length_drop, hl, Nat.succ_mul, Nat.add_sub_cancel]), List.range_succ_eq_map]
      simp [List.drop_drop, Nat.succ_mul, Nat.add_comm]

/-- The number of chunks of a list of `c` chunks. -/
theorem chunks_length (c n : ℕ) (hn : 0 < n) (l : Bytes) (hl : l.length = c * n) :
    (chunks l n).length = c := by
  rw [chunks, toChunks_mul n hn c l hl, List.length_map, List.length_range]

/-- The length of a chunk of a list of `c` chunks. -/
theorem chunks_mem_length (c n : ℕ) (hn : 0 < n) (l : Bytes) (hl : l.length = c * n) :
    ∀ x ∈ chunks l n, x.length = n := by
  intro x hx
  rw [chunks, toChunks_mul n hn c l hl, List.mem_map] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt (List.mem_range.mp hi))
  rw [Nat.succ_mul] at this
  rw [List.length_take, List.length_drop, hl]
  omega

end leanXMSS.Spec.Calls
