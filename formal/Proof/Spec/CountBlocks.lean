module

public import Proof.Spec.Counted

@[expose] public section

/-!
# The calls of the building blocks

The calls of `π` of the building blocks of `Scheme/Spec.lean`, whatever `π` answers: the tweakable
hash (one call for an input of at most 93 bytes after the parameter and the address, 13 for a leaf),
the secrets of a one-time key (12 calls: one absorbed block and 11 more blocks for 1,600 bytes), a
chain, a one-time public key (265 calls), the digits, a one-time public key from a signature, the
levels of a tree and a climb.
-/

namespace leanXMSS.Spec.Calls

open Model

/-- The tweakable hash under an `N`-byte parameter and a 22-byte address. -/
theorem runs_th_input {P address : Bytes} (x : Bytes) (hP : P.length = N)
    (ha : address.length = 22) :
    Runs (th P address x) fun h n ↦ h.length = N ∧ n = (42 + x.length) / 136 + 1 :=
  (runs_th P address x).mono fun _ _ h ↦ ⟨h.1, by
    rw [h.2, List.length_append, List.length_append, hP, ha]
    rfl⟩

/-- The tweakable hash of at most `2 N` bytes: one call. -/
theorem runs_th_short {P address x : Bytes} (hP : P.length = N) (ha : address.length = 22)
    (hx : x.length ≤ 2 * N) : Runs (th P address x) fun h n ↦ h.length = N ∧ n = 1 :=
  (runs_th_input x hP ha).mono fun _ _ h ↦ ⟨h.1, by
    rw [h.2]
    simp only [N] at hx
    omega⟩

/-- `count` secrets under an `N`-byte parameter, a 32-byte seed and a 22-byte address: one absorbed
block and `⌊(20 count − 1) / 136⌋` more. -/
theorem runs_secrets {P S address : Bytes} (count : ℕ) (hP : P.length = N) (hS : S.length = 32)
    (ha : address.length = 22) :
    Runs (secrets P S count address) fun v n ↦
      v.length = count ∧ (∀ x ∈ v, x.length = N) ∧ n = 1 + (count * N - 1) / 136 :=
  Runs.map <| (runs_shake256 _ _).mono fun _ _ h ↦
    ⟨chunks_length count N (by decide) _ h.1, chunks_mem_length count N (by decide) _ h.1, by
      rw [h.2, List.length_append, List.length_append, hP, ha, hS]
      rfl⟩

/-- The `V` secrets of a one-time key: 12 calls. -/
theorem runs_wotsSecrets {P S : Bytes} (e : ℕ) (hP : P.length = N) (hS : S.length = 32) :
    Runs (wotsSecrets P S e) fun v n ↦ v.length = V ∧ (∀ x ∈ v, x.length = N) ∧ n = 12 :=
  (runs_secrets V hP hS (adrs_length _ _ _ _)).mono fun _ _ h ↦ ⟨h.1, h.2.1, by rw [h.2.2]; rfl⟩

/-- A chain from `start` to `stop`: one call per step. -/
theorem runs_chain {P : Bytes} (e i : ℕ) {value : Bytes} (start stop : ℕ) (hP : P.length = N)
    (hv : value.length = N) :
    Runs (chain P e i value start stop) fun v n ↦ v.length = N ∧ n = stop - start := by
  unfold chain
  refine (Runs.foldlM (fun v : Bytes ↦ v.length = N) 1 _ value (fun j _ v hv' ↦ ?_) hv).mono
    fun _ _ h ↦ ⟨h.1, by rw [h.2, List.length_range', Nat.mul_one]⟩
  exact runs_th_short hP (adrs_length _ _ _ _) (by rw [hv']; decide)

/-- The leaf of a one-time key, the hash of its `V` chain ends: 13 calls for its `42 + V N` bytes. -/
theorem runs_leaf {P : Bytes} (e : ℕ) {ends : List Bytes} (hP : P.length = N)
    (hlen : ends.length = V) (hends : ∀ x ∈ ends, x.length = N) :
    Runs (th P (adrs WOTS_PK e) ends.flatten) fun v n ↦ v.length = N ∧ n = 13 :=
  (runs_th_input _ hP (adrs_length _ _ _ _)).mono fun _ _ h ↦ ⟨h.1, by
    rw [h.2, flatten_length_const N ends hends, hlen]
    rfl⟩

/-- A one-time public key: the secrets, `V · (W − 1)` chain steps and the leaf; 265 calls. -/
theorem runs_wotsPk {P S : Bytes} (e : ℕ) (hP : P.length = N) (hS : S.length = 32) :
    Runs (wotsPk P S e) fun v n ↦ v.length = N ∧ n = 265 := by
  unfold wotsPk
  refine (runs_wotsSecrets e hP hS).bind fun starts n hs ↦
    (Runs.mapM (Q := fun _ b ↦ b.length = N) (fun _ ↦ 3) _ fun p hp ↦
      runs_chain e p.2 0 (W - 1) hP (hs.2.1 _ (List.fst_mem_of_mem_zipIdx hp))).bind
      fun ends m h ↦ (runs_leaf e hP ?_ (Forall₂.mem h.1)).mono fun _ _ h' ↦ ⟨h'.1, ?_⟩
  · rw [← h.1.length_eq, List.length_zipIdx, hs.1]
  · rw [hs.2.2, h.2, h'.2, sum_map_const, List.length_zipIdx, hs.1]
    rfl

/-! ### The digits -/

/-- The digits: one call for an `N`-byte randomizer, parameter and root of at most `N` bytes; `V`
digits, each below `W`. -/
theorem runs_digits {P root m R : Bytes} (e : ℕ) (hP : P.length = N) (hroot : root.length ≤ N)
    (hm : m.length = MSG_LEN) (hR : R.length = N) :
    Runs (digits P root e m R) fun x n ↦ x.length = V ∧ (∀ a ∈ x, a < W) ∧ n = 1 := by
  unfold digits
  refine (runs_keccak256 _).bind fun d n hn ↦ Runs.pure _ ⟨by simp, ?_, ?_⟩
  · intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨i, -, rfl⟩ := ha
    exact Nat.mod_lt _ (by decide)
  · rw [hn.2]
    simp only [List.length_append, hP, hm, hR, FRAME_length, be_length, N, MSG_LEN] at hroot ⊢
    omega

/-- The steps from digits below `W` to the chain ends. -/
theorem sum_sub_add_sum (x : List ℕ) (h : ∀ a ∈ x, a < W) :
    (x.map (W - 1 - ·)).sum + x.sum = x.length * (W - 1) := by
  induction x with
  | nil => simp
  | cons a x ih =>
    have ha := h a List.mem_cons_self
    have := ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul]
    have hW : W = 4 := rfl
    rw [hW] at ha this ⊢
    omega

/-- A sum over an indexed list of terms that depend on the index only. -/
theorem sum_map_zipIdx {α : Type} (l : List α) (g : ℕ → ℕ) :
    (l.zipIdx.map fun p ↦ g p.2).sum = ((List.range l.length).map g).sum := by
  congr 1
  refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
  simp

/-- The one-time public key from a signature's `V N` bytes of chain values: the digits, then, once
they sum to `T`, the `V · (W − 1) − T = 80` steps to the chain ends and the 13 calls of the leaf; 94
calls when it returns a key, one when it does not. -/
theorem runs_wotsPkFromSig {P root m R values : Bytes} (e : ℕ) (hP : P.length = N)
    (hroot : root.length ≤ N) (hm : m.length = MSG_LEN) (hR : R.length = N)
    (hvalues : values.length = V * N) :
    Runs (wotsPkFromSig P root e m R values) fun r n ↦
      (r = none ∧ n = 1) ∨ ∃ leaf, r = some leaf ∧ leaf.length = N ∧ n = 94 := by
  unfold wotsPkFromSig
  refine (runs_digits e hP hroot hm hR).bind fun x n hx ↦ ?_
  split
  · exact Runs.pure _ (Or.inl ⟨rfl, hx.2.2⟩)
  · next hsum =>
    have hsum : x.sum = T := Decidable.not_not.mp hsum
    refine (Runs.mapM (Q := fun _ b ↦ b.length = N) (fun p ↦ W - 1 - x.getD p.2 0) _ ?_).bind
      fun ends k hk ↦ ?_
    · rintro ⟨v, i⟩ hp
      exact runs_chain _ _ _ _ hP (chunks_mem_length V N (by decide) _ hvalues _
        (List.fst_mem_of_mem_zipIdx hp))
    have hlen : ends.length = V := by
      rw [← hk.1.length_eq, List.length_zipIdx, chunks_length V N (by decide) _ hvalues]
    refine Runs.map ((runs_leaf e hP hlen (Forall₂.mem hk.1)).mono fun l j hj ↦
      Or.inr ⟨l, rfl, hj.1, ?_⟩)
    have hsteps : k = V * (W - 1) - T := by
      rw [hk.2, sum_map_zipIdx _ fun i ↦ W - 1 - x.getD i 0,
        chunks_length V N (by decide) _ hvalues, ← hx.1, map_range_getD_map x 0 (W - 1 - ·), hx.1]
      have := sum_sub_add_sum x hx.2.1
      rw [hsum, hx.1] at this
      omega
    rw [hx.2.2, hsteps, hj.2]
    rfl

/-! ### Trees -/

/-- The nodes of the levels `1` to `height` above `L` leaves. -/
def merkleCalls (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | height + 1 => merkleCalls L height + L / 2 ^ (height + 1)

theorem getLastD_mem_or {α : Type} (l : List α) (d : α) : l.getLastD d ∈ l ∨ l.getLastD d = d := by
  cases l with
  | nil => exact Or.inr rfl
  | cons a l =>
    left
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (List.cons_ne_nil a l),
      Option.getD_some]
    exact List.getLast_mem _

theorem getD_mem_or {α : Type} (l : List α) (i : ℕ) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < l.length
  · rw [List.getElem?_eq_getElem h, Option.getD_some]
    exact Or.inl (List.getElem_mem h)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none]
    exact Or.inr rfl

/-- A node: one call, for children of at most `2 N` bytes. -/
theorem runs_treeNode {P x : Bytes} (z j : ℕ) (hP : P.length = N) (hx : x.length ≤ 2 * N) :
    Runs (treeNode P z j x) fun v n ↦ v.length = N ∧ n = 1 :=
  runs_th_short hP (adrs_length _ _ _ _) hx

/-- The levels `0` to `height` above `L` leaves: `L / 2^z` nodes on level `z`, one call each. -/
theorem runs_merkle {P : Bytes} (first : ℕ) (hP : P.length = N) :
    ∀ (height : ℕ) (leaves : List Bytes), (∀ v ∈ leaves, v.length ≤ N) →
      Runs (merkle (treeNode P) first height leaves) fun levels n ↦
        (∀ lvl ∈ levels, ∀ v ∈ lvl, v.length ≤ N) ∧
          (levels.getLastD []).length = leaves.length / 2 ^ height ∧
          n = merkleCalls leaves.length height
  | 0, leaves, h => Runs.pure _ ⟨by simpa using h, by simp, rfl⟩
  | height + 1, leaves, h => by
    rw [merkle]
    refine (runs_merkle first hP height leaves h).bind fun levels n hl ↦ ?_
    have hlow : ∀ k, (levels.getLastD [] |>.getD k []).length ≤ N := fun k ↦ by
      rcases getD_mem_or (levels.getLastD []) k [] with hk | hk
      · rcases getLastD_mem_or levels [] with hm | hm
        · exact hl.1 _ hm _ hk
        · rw [hm] at hk
          cases hk
      · rw [hk]
        exact Nat.zero_le _
    refine (Runs.mapM (Q := fun _ b ↦ b.length = N) (fun _ ↦ 1) _ fun j _ ↦
      runs_treeNode _ _ hP (by
        rw [List.length_append]
        have := hlow (2 * j)
        have := hlow (2 * j + 1)
        omega)).bind fun high m hh ↦ Runs.pure _ ⟨?_, ?_, ?_⟩
    · intro lvl hlvl v hv
      rcases List.mem_append.mp hlvl with hlvl | hlvl
      · exact hl.1 lvl hlvl v hv
      · rw [List.mem_singleton.mp hlvl] at hv
        exact (Forall₂.mem hh.1 v hv).le
    · rw [List.getLastD_concat, ← hh.1.length_eq, List.length_range, hl.2.1, Nat.div_div_eq_div_mul,
        Nat.pow_succ]
    · rw [hh.2, merkleCalls, hl.2.2, hl.2.1, sum_map_const, List.length_range, Nat.mul_one,
        Nat.add_zero, Nat.div_div_eq_div_mul, Nat.pow_succ]

/-- The levels `0` to `h ≤ b` above `2^b` leaves: `2^b - 2^(b - h)` nodes. -/
theorem merkleCalls_pow (b : ℕ) : ∀ h, h ≤ b → merkleCalls (2 ^ b) h = 2 ^ b - 2 ^ (b - h)
  | 0, _ => by simp [merkleCalls]
  | h + 1, hh => by
    rw [merkleCalls, merkleCalls_pow b h (by omega)]
    have hpow : (2 : ℕ) ^ b = 2 ^ (h + 1) * 2 ^ (b - (h + 1)) := by
      rw [← pow_add]; congr 1; omega
    have hpow' : (2 : ℕ) ^ (b - h) = 2 * 2 ^ (b - (h + 1)) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow', hpow, Nat.mul_div_cancel_left _ (by positivity)]
    have : 2 * 2 ^ (b - (h + 1)) ≤ 2 ^ (h + 1) * 2 ^ (b - (h + 1)) :=
      Nat.mul_le_mul_right _ (by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
    omega

/-- A surrogate: one call, `N` bytes. -/
theorem runs_surrogate {P S : Bytes} (z : ℕ) (hP : P.length = N) (hS : S.length = 32) :
    Runs (surrogate P S z) fun v n ↦ v.length = N ∧ n = 1 :=
  Runs.map <| (runs_secrets 1 hP hS (adrs_length _ _ _ _)).mono fun v _ h ↦ ⟨by
    obtain ⟨x, rfl⟩ : ∃ x, v = [x] := List.length_eq_one_iff.mp h.1
    exact h.2.1 x (List.mem_singleton_self x), by rw [h.2.2]; rfl⟩

/-- The spine of `k` levels below the root: a surrogate and a node per level, `2 k` calls. -/
theorem runs_spine {P S : Bytes} (hP : P.length = N) (hS : S.length = 32) :
    ∀ (k z : ℕ) (top : Bytes), top.length ≤ N →
      Runs (spine P S z top k) fun levels n ↦ (∀ lvl ∈ levels, ∀ v ∈ lvl, v.length ≤ N) ∧
        n = 2 * k
  | 0, _, top, ht => Runs.pure _ ⟨by simpa using ht, rfl⟩
  | k + 1, z, top, ht => by
    rw [spine]
    refine (runs_surrogate z hP hS).bind fun s n hs ↦
      (runs_treeNode (z + 1) 0 hP (by rw [List.length_append, hs.1]; omega)).bind fun up m hu ↦
        (runs_spine hP hS k (z + 1) up hu.1.le).bind fun levels l hl ↦ Runs.pure _ ⟨?_, ?_⟩
    · intro lvl hlvl v hv
      rcases List.mem_cons.mp hlvl with rfl | hlvl
      · rcases List.mem_pair.mp hv with rfl | rfl
        · exact ht
        · exact hs.1.le
      · exact hl.1 lvl hlvl v hv
    · rw [hs.2, hu.2, hl.2]
      ring

/-- A climb along a path of siblings of at most `N` bytes: one call per sibling. -/
theorem runs_climb {P value : Bytes} (e : ℕ) (path : List Bytes) (hP : P.length = N)
    (hv : value.length = N) (hpath : ∀ s ∈ path, s.length ≤ N) :
    Runs (climb (treeNode P) value e path) fun v n ↦ v.length = N ∧ n = path.length := by
  unfold climb
  refine (Runs.foldlM (fun v : Bytes ↦ v.length = N) 1 _ value ?_ hv).mono fun _ _ h ↦
    ⟨h.1, by rw [h.2, List.length_zipIdx, Nat.mul_one]⟩
  rintro ⟨s, z⟩ hs v hv'
  have hs' := hpath s (List.fst_mem_of_mem_zipIdx hs)
  refine runs_treeNode _ _ hP ?_
  split <;>
  · rw [List.length_append]
    omega

end leanXMSS.Spec.Calls
