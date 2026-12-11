module

public import Proof.Spec.Counted

@[expose] public section

/-!
# The calls of the building blocks

The calls of `π` of the building blocks of `Scheme/Spec.lean`, whatever `π` answers: the tweakable
hash (one call for an input of at most 95 bytes after the parameter and the address, 10 for a leaf),
the secrets of a one-time key (10 calls: one absorbed block and 9 more blocks for 1,296 bytes), a
chain, a one-time public key (236 calls), the digits, a one-time public key from a signature, the
levels of a tree and a climb.
-/

namespace leanXMSS.Spec.Calls

open Model

/-- The tweakable hash under an `N`-byte parameter and a 22-byte address. -/
theorem runs_th_input {P address : Bytes} (x : Bytes) (hP : P.length = N)
    (ha : address.length = 22) :
    Runs (th P address x) fun h n ↦ h.length = N ∧ n = (40 + x.length) / 136 + 1 :=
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
block and `⌊(18 count − 1) / 136⌋` more. -/
theorem runs_secrets {P S address : Bytes} (count : ℕ) (hP : P.length = N) (hS : S.length = 32)
    (ha : address.length = 22) :
    Runs (secrets P S count address) fun v n ↦
      v.length = count ∧ (∀ x ∈ v, x.length = N) ∧ n = 1 + (count * N - 1) / 136 :=
  Runs.map <| (runs_shake256 _ _).mono fun _ _ h ↦
    ⟨chunks_length count N (by decide) _ h.1, chunks_mem_length count N (by decide) _ h.1, by
      rw [h.2, List.length_append, List.length_append, hP, ha, hS]
      rfl⟩

/-- The `V` secrets of a one-time key: 10 calls. -/
theorem runs_wotsSecrets {P S : Bytes} (e : ℕ) (hP : P.length = N) (hS : S.length = 32) :
    Runs (wotsSecrets P S e) fun v n ↦ v.length = V ∧ (∀ x ∈ v, x.length = N) ∧ n = 10 :=
  (runs_secrets V hP hS (adrs_length _ _ _ _)).mono fun _ _ h ↦ ⟨h.1, h.2.1, by rw [h.2.2]; rfl⟩

/-- A surrogate node: one SHAKE256 call of 18 bytes. -/
theorem runs_surrogate {P S : Bytes} (z j : ℕ) (hP : P.length = N) (hS : S.length = 32) :
    Runs (surrogate P S z j) fun v n ↦ v.length = N ∧ n = 1 :=
  Runs.map <| (runs_secrets 1 hP hS (adrs_length _ _ _ _)).mono fun v n h ↦ by
    refine ⟨?_, by rw [h.2.2]; rfl⟩
    cases v with
    | nil => simp at h
    | cons a l => exact h.2.1 a List.mem_cons_self

/-- A chain from `start` to `stop`: one call per step. -/
theorem runs_chain {P : Bytes} (e i : ℕ) {value : Bytes} (start stop : ℕ) (hP : P.length = N)
    (hv : value.length = N) :
    Runs (chain P e i value start stop) fun v n ↦ v.length = N ∧ n = stop - start := by
  unfold chain
  refine (Runs.foldlM (fun v : Bytes ↦ v.length = N) 1 _ value (fun j _ v hv' ↦ ?_) hv).mono
    fun _ _ h ↦ ⟨h.1, by rw [h.2, List.length_range', Nat.mul_one]⟩
  exact runs_th_short hP (adrs_length _ _ _ _) (by rw [hv']; decide)

/-- The leaf of a one-time key, the hash of its `V` chain ends: 10 calls for its `40 + V N` bytes. -/
theorem runs_leaf {P : Bytes} (e : ℕ) {ends : List Bytes} (hP : P.length = N)
    (hlen : ends.length = V) (hends : ∀ x ∈ ends, x.length = N) :
    Runs (th P (adrs WOTS_PK e) ends.flatten) fun v n ↦ v.length = N ∧ n = 10 :=
  (runs_th_input _ hP (adrs_length _ _ _ _)).mono fun _ _ h ↦ ⟨h.1, by
    rw [h.2, flatten_length_const N ends hends, hlen]
    rfl⟩

/-- A one-time public key: the secrets, `V · (W − 1)` chain steps and the leaf; 236 calls. -/
theorem runs_wotsPk {P S : Bytes} (e : ℕ) (hP : P.length = N) (hS : S.length = 32) :
    Runs (wotsPk P S e) fun v n ↦ v.length = N ∧ n = 236 := by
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
they sum to `T`, the `V · (W − 1) − T = 69` steps to the chain ends and the 10 calls of the leaf; 80
calls when it returns a key, one when it does not. -/
theorem runs_wotsPkFromSig {P root m R values : Bytes} (e : ℕ) (hP : P.length = N)
    (hroot : root.length ≤ N) (hm : m.length = MSG_LEN) (hR : R.length = N)
    (hvalues : values.length = V * N) :
    Runs (wotsPkFromSig P root e m R values) fun r n ↦
      (r = none ∧ n = 1) ∨ ∃ leaf, r = some leaf ∧ leaf.length = N ∧ n = 80 := by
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

/-- The active internal nodes plus left/right surrogate calls for levels `0` to `height - 1`
over leaf range `first..=last`. -/
def merkleCallsRange (first last : ℕ) : ℕ → ℕ
  | 0 => 0
  | height + 1 =>
      merkleCallsRange first last height +
        (last / 2 ^ (height + 1) + 1 - first / 2 ^ (height + 1)) +
        (if first / 2 ^ height % 2 = 1 then 1 else 0) +
        (if last / 2 ^ height % 2 = 0 then 1 else 0)

theorem merkleCallsRange_eq_sum (first last : ℕ) : ∀ height : ℕ,
    merkleCallsRange first last height =
      ((List.range height).map fun z ↦
        (last / 2 ^ (z + 1) + 1 - first / 2 ^ (z + 1)) +
        (if first / 2 ^ z % 2 = 1 then 1 else 0) +
        (if last / 2 ^ z % 2 = 0 then 1 else 0)).sum
  | 0 => rfl
  | height + 1 => by
    rw [merkleCallsRange, merkleCallsRange_eq_sum first last height, List.range_succ, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton]
    omega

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

private theorem sum_range'_ite_eq (a b : ℕ) (hab : a ≤ b) (p : ℕ → Prop) [DecidablePred p]
    (x : ℕ) (hx : a ≤ x ∧ x ≤ b) (huniq : ∀ j, a ≤ j → j ≤ b → (p j ↔ j = x)) :
    ((List.range' a (b + 1 - a)).map fun j ↦ if p j then 1 else 0).sum = 1 := by
  have h1 : ((List.range' a (b + 1 - a)).map fun j ↦ if p j then 1 else 0) =
      (List.range' a (b + 1 - a)).map fun j ↦ if j = x then 1 else 0 := by
    refine List.map_congr_left fun j hj ↦ ?_
    rw [List.mem_range'] at hj
    have hj' : a ≤ j ∧ j ≤ b := by omega
    simp only [huniq j hj'.1 hj'.2]
  rw [h1]
  have hsplit : List.range' a (b + 1 - a) =
      List.range' a (x - a) ++ [x] ++ List.range' (x + 1) (b - x) := by
    have hA := List.range'_append (s := a) (m := x - a) (n := 1) (step := 1)
    have hB := List.range'_append (s := a) (m := x - a + 1) (n := b - x) (step := 1)
    simp only [Nat.one_mul, List.range'_one] at hA hB
    rw [show a + (x - a) = x by omega] at hA
    rw [show a + (x - a + 1) = x + 1 by omega, show x - a + 1 + (b - x) = b + 1 - a by omega] at hB
    rw [← hB, ← hA]
  rw [hsplit, List.map_append, List.map_append, List.sum_append, List.sum_append]
  have hL : ((List.range' a (x - a)).map fun j ↦ if j = x then 1 else 0).sum = 0 := by
    rw [List.sum_eq_zero_iff]
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    rw [List.mem_range'] at hj
    simp [show j ≠ x by omega]
  have hR : ((List.range' (x + 1) (b - x)).map fun j ↦ if j = x then 1 else 0).sum = 0 := by
    rw [List.sum_eq_zero_iff]
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    rw [List.mem_range'] at hj
    simp [show j ≠ x by omega]
  simp [hL, hR]

private theorem sum_range'_zero (a b : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (hnone : ∀ j, a ≤ j → j ≤ b → ¬p j) :
    ((List.range' a (b + 1 - a)).map fun j ↦ if p j then 1 else 0).sum = 0 := by
  rw [List.sum_eq_zero_iff]
  intro v hv
  rw [List.mem_map] at hv
  obtain ⟨j, hj, rfl⟩ := hv
  rw [List.mem_range'] at hj
  simp [hnone j (by omega) (by omega)]

/-- The levels `0` to `height` above `leaves` covering `first..=last`: exact call count
`merkleCallsRange first last height` and exact level widths. -/
theorem runs_merkle {P S : Bytes} {first last : ℕ} (hfl : first ≤ last)
    (hP : P.length = N) (hS : S.length = 32) :
    ∀ (height : ℕ) (leaves : List Bytes),
      leaves.length = last + 1 - first → (∀ v ∈ leaves, v.length ≤ N) →
      Runs (merkle (treeNode P) (surrogate P S) first height leaves) fun levels n ↦
        (∀ lvl ∈ levels, ∀ v ∈ lvl, v.length ≤ N) ∧
          (levels.getLastD []).length = last / 2 ^ height + 1 - first / 2 ^ height ∧
          n = merkleCallsRange first last height
  | 0, leaves, hlen, h => Runs.pure _ ⟨by simpa using h, by simpa using hlen, rfl⟩
  | height + 1, leaves, hlen, h => by
    rw [merkle]
    refine (runs_merkle hfl hP hS height leaves hlen h).bind fun levels n hl ↦ ?_
    have hlow : ∀ k, (levels.getLastD [] |>.getD k []).length ≤ N := fun k ↦ by
      rcases getD_mem_or (levels.getLastD []) k [] with hk | hk
      · rcases getLastD_mem_or levels [] with hm | hm
        · exact hl.1 _ hm _ hk
        · rw [hm] at hk
          cases hk
      · rw [hk]
        exact Nat.zero_le _
    set low := levels.getLastD []
    set lowBase := first / 2 ^ height
    set lowLast := last / 2 ^ height
    set highBase := first / 2 ^ (height + 1)
    set highLast := last / 2 ^ (height + 1)
    have hflLow : lowBase ≤ lowLast := Nat.div_le_div_right hfl
    have hflHigh : highBase ≤ highLast := Nat.div_le_div_right hfl
    have hlast_eq : first + leaves.length - 1 = last := by omega
    have hlow_end : lowBase + low.length = lowLast + 1 := by
      have := hl.2.1
      omega
    have hdiv_step : ∀ x : ℕ, x / 2 ^ (height + 1) = (x / 2 ^ height) / 2 := fun x ↦ by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have hhighBase : highBase = lowBase / 2 := hdiv_step first
    have hhighLast : highLast = lowLast / 2 := hdiv_step last
    let childCost (c : ℕ) : ℕ := if lowBase ≤ c ∧ c < lowBase + low.length then 0 else 1
    let stepCost (j : ℕ) : ℕ := childCost (2 * j) + childCost (2 * j + 1) + 1
    have hchild : ∀ c : ℕ,
        Runs (if lowBase ≤ c ∧ c < lowBase + low.length then pure (low.getD (c - lowBase) [])
              else surrogate P S height c) fun v k ↦ v.length ≤ N ∧ k = childCost c := by
      intro c
      dsimp only [childCost]
      split
      · exact Runs.pure _ ⟨hlow _, rfl⟩
      · exact (runs_surrogate height c hP hS).mono fun v k hk ↦ ⟨hk.1.le, hk.2⟩
    refine (Runs.mapM (Q := fun _ b ↦ b.length = N) stepCost _ fun j _ ↦ ?_).bind
      fun high m hh ↦ Runs.pure _ ⟨?_, ?_, ?_⟩
    · refine (hchild (2 * j)).bind fun l kl hl' ↦
        (hchild (2 * j + 1)).bind fun r kr hr' ↦
          (runs_treeNode (height + 1) j hP (by rw [List.length_append]; omega)).mono fun v kn hkn ↦
            ⟨hkn.1, by simp only [stepCost, hl'.2, hr'.2, hkn.2, Nat.add_assoc]⟩
    · intro lvl hlvl v hv
      rcases List.mem_append.mp hlvl with hlvl | hlvl
      · exact hl.1 lvl hlvl v hv
      · rw [List.mem_singleton.mp hlvl] at hv
        exact (Forall₂.mem hh.1 v hv).le
    · rw [List.getLastD_concat, ← hh.1.length_eq, List.length_range', hlast_eq]
    · rw [hl.2.2, hh.2, merkleCallsRange, hlast_eq, Nat.add_zero]
      have hsum_step :
          ((List.range' highBase (highLast + 1 - highBase)).map stepCost).sum =
            ((List.range' highBase (highLast + 1 - highBase)).map fun j ↦ childCost (2 * j)).sum +
            ((List.range' highBase (highLast + 1 - highBase)).map fun j ↦ childCost (2 * j + 1)).sum +
            (highLast + 1 - highBase) := by
        have h1 : ∀ (l : List ℕ) (f g : ℕ → ℕ),
            (l.map fun j ↦ f j + g j).sum = (l.map f).sum + (l.map g).sum := by
          intro l f g
          induction l with
          | nil => simp
          | cons a l ih => simp [ih]; omega
        rw [h1, h1, sum_map_const, List.length_range', Nat.mul_one]
      have hleft :
          ((List.range' highBase (highLast + 1 - highBase)).map fun j ↦ childCost (2 * j)).sum =
            if lowBase % 2 = 1 then 1 else 0 := by
        have hcond : ∀ j, highBase ≤ j → j ≤ highLast →
            (¬(lowBase ≤ 2 * j ∧ 2 * j < lowBase + low.length) ↔ j = highBase ∧ lowBase % 2 = 1) := by
          intro j h1 h2
          omega
        by_cases hodd : lowBase % 2 = 1
        · rw [ite_eq_left hodd]
          have : ((List.range' highBase (highLast + 1 - highBase)).map fun j ↦ childCost (2 * j)) =
              (List.range' highBase (highLast + 1 - highBase)).map fun j ↦
                if ¬(lowBase ≤ 2 * j ∧ 2 * j < lowBase + low.length) then 1 else 0 := by
            refine List.map_congr_left fun j _ ↦ by simp only [childCost]; split <;> simp_all
          rw [this]
          exact sum_range'_ite_eq highBase highLast hflHigh _ highBase ⟨le_rfl, hflHigh⟩
            fun j h1 h2 ↦ by simp [hcond j h1 h2, hodd]
        · rw [ite_eq_right hodd]
          have : ((List.range' highBase (highLast + 1 - highBase)).map fun j ↦ childCost (2 * j)) =
              (List.range' highBase (highLast + 1 - highBase)).map fun j ↦
                if ¬(lowBase ≤ 2 * j ∧ 2 * j < lowBase + low.length) then 1 else 0 := by
            refine List.map_congr_left fun j _ ↦ by simp only [childCost]; split <;> simp_all
          rw [this]
          exact sum_range'_zero highBase highLast _ fun j h1 h2 h ↦ hodd ((hcond j h1 h2).mp h).2
      have hright :
          ((List.range' highBase (highLast + 1 - highBase)).map fun j ↦ childCost (2 * j + 1)).sum =
            if lowLast % 2 = 0 then 1 else 0 := by
        have hcond : ∀ j, highBase ≤ j → j ≤ highLast →
            (¬(lowBase ≤ 2 * j + 1 ∧ 2 * j + 1 < lowBase + low.length) ↔ j = highLast ∧ lowLast % 2 = 0) := by
          intro j h1 h2
          omega
        by_cases heven : lowLast % 2 = 0
        · rw [ite_eq_left heven]
          have : ((List.range' highBase (highLast + 1 - highBase)).map fun j ↦ childCost (2 * j + 1)) =
              (List.range' highBase (highLast + 1 - highBase)).map fun j ↦
                if ¬(lowBase ≤ 2 * j + 1 ∧ 2 * j + 1 < lowBase + low.length) then 1 else 0 := by
            refine List.map_congr_left fun j _ ↦ by simp only [childCost]; split <;> simp_all
          rw [this]
          exact sum_range'_ite_eq highBase highLast hflHigh _ highLast ⟨hflHigh, le_rfl⟩
            fun j h1 h2 ↦ by simp [hcond j h1 h2, heven]
        · rw [ite_eq_right heven]
          have : ((List.range' highBase (highLast + 1 - highBase)).map fun j ↦ childCost (2 * j + 1)) =
              (List.range' highBase (highLast + 1 - highBase)).map fun j ↦
                if ¬(lowBase ≤ 2 * j + 1 ∧ 2 * j + 1 < lowBase + low.length) then 1 else 0 := by
            refine List.map_congr_left fun j _ ↦ by simp only [childCost]; split <;> simp_all
          rw [this]
          exact sum_range'_zero highBase highLast _ fun j h1 h2 h ↦ heven ((hcond j h1 h2).mp h).2
      rw [hsum_step, hleft, hright]
      dsimp only [lowBase, lowLast, highBase, highLast]
      omega

theorem sum_map_le (l : List ℕ) (f g : ℕ → ℕ) (h : ∀ z ∈ l, f z ≤ g z) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun z hz ↦ h z (List.mem_cons_of_mem _ hz))

theorem sum_map_add (l : List ℕ) (f g : ℕ → ℕ) :
    (l.map fun z ↦ f z + g z).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]; omega

theorem sum_map_two_mul (l : List ℕ) (f : ℕ → ℕ) :
    (l.map fun z ↦ 2 * f z).sum = 2 * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Nat.mul_add]

theorem sum_range_pow_sub (m : ℕ) :
    ((List.range (m + 1)).map fun z ↦ 2 ^ (m - z)).sum = 2 ^ (m + 1) - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hshift : ((List.range (k + 1)).map fun z ↦ 2 ^ (k + 1 - z)) =
        ((List.range (k + 1)).map fun z ↦ 2 * 2 ^ (k - z)) :=
      List.map_congr_left fun z hz ↦ by
        rw [List.mem_range] at hz
        rw [show k + 1 - z = (k - z) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [hshift, sum_map_two_mul, ih]
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    rw [Nat.sub_self, Nat.pow_zero, Nat.pow_succ]
    omega

/-- Division of the bottom endpoint of an aligned `2^H`-block by `2^k` (`k ≤ H`). -/
theorem aligned_block_lo_div (q H k : ℕ) (hk : k ≤ H) :
    (q * 2 ^ H) / 2 ^ k = q * 2 ^ (H - k) := by
  have hpow : 2 ^ H = 2 ^ (H - k) * 2 ^ k := by rw [← Nat.pow_add, Nat.sub_add_cancel hk]
  rw [hpow, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity)]

/-- Division of the top endpoint of an aligned `2^H`-block by `2^k` (`k ≤ H`). -/
theorem aligned_block_hi_div (q H k : ℕ) (hk : k ≤ H) :
    (q * 2 ^ H + 2 ^ H - 1) / 2 ^ k = q * 2 ^ (H - k) + 2 ^ (H - k) - 1 := by
  have hpow : 2 ^ H = 2 ^ (H - k) * 2 ^ k := by rw [← Nat.pow_add, Nat.sub_add_cancel hk]
  have h1 : 1 ≤ 2 ^ (H - k) := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hmul : (q * 2 ^ (H - k) + 2 ^ (H - k) - 1) * 2 ^ k = q * 2 ^ H + 2 ^ H - 2 ^ k := by
    rw [Nat.sub_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ← hpow]
  have hle : 2 ^ k ≤ q * 2 ^ H + 2 ^ H := by
    have : 2 ^ k ≤ 2 ^ H := Nat.pow_le_pow_right (by decide) hk
    omega
  have hrew : q * 2 ^ H + 2 ^ H - 1 =
      (2 ^ k - 1) + (q * 2 ^ (H - k) + 2 ^ (H - k) - 1) * 2 ^ k := by omega
  rw [hrew, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- Children of a node inside an aligned `2^c`-block stay inside the block one level down. -/
theorem aligned_block_children {q c z j : ℕ} (hz : z + 1 ≤ c)
    (hlo : (q * 2 ^ c) / 2 ^ (z + 1) ≤ j) (hhi : j ≤ (q * 2 ^ c + 2 ^ c - 1) / 2 ^ (z + 1)) :
    (q * 2 ^ c) / 2 ^ z ≤ 2 * j ∧ 2 * j + 1 ≤ (q * 2 ^ c + 2 ^ c - 1) / 2 ^ z := by
  rw [aligned_block_lo_div q c (z + 1) hz] at hlo
  rw [aligned_block_hi_div q c (z + 1) hz] at hhi
  rw [aligned_block_lo_div q c z (by omega), aligned_block_hi_div q c z (by omega)]
  have hpow : 2 ^ (c - z) = 2 * 2 ^ (c - (z + 1)) := by
    rw [show c - z = c - (z + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have h1 : 1 ≤ 2 ^ (c - (z + 1)) := Nat.one_le_two_pow
  rw [hpow, ← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
  omega

/-- Flipping the low bit does not change division by `2^k` (`k > 0`). -/
theorem xor_one_div_two_pow (q : ℕ) {k : ℕ} (hk : 0 < k) : Nat.xor q 1 / 2 ^ k = q / 2 ^ k := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  congr 1
  show (q ^^^ 1) / 2 = q / 2
  rw [Nat.xor_div_two]
  simp

/-- The sibling of `e / 2^z` stays inside `e`'s aligned `2^c`-block for `z < c`. -/
theorem xor_one_in_aligned_block (e c z : ℕ) (hz : z < c) :
    (e / 2 ^ c * 2 ^ c) / 2 ^ z ≤ Nat.xor (e / 2 ^ z) 1 ∧
      Nat.xor (e / 2 ^ z) 1 ≤ (e / 2 ^ c * 2 ^ c + 2 ^ c - 1) / 2 ^ z := by
  rw [aligned_block_lo_div _ c z (by omega), aligned_block_hi_div _ c z (by omega)]
  have hB : 0 < 2 ^ (c - z) := by positivity
  have hxd : Nat.xor (e / 2 ^ z) 1 / 2 ^ (c - z) = e / 2 ^ c := by
    rw [xor_one_div_two_pow _ (by omega), Nat.div_div_eq_div_mul, ← pow_add,
      Nat.add_sub_of_le (by omega)]
  have hdm := Nat.div_add_mod (Nat.xor (e / 2 ^ z) 1) (2 ^ (c - z))
  have hlt := Nat.mod_lt (Nat.xor (e / 2 ^ z) 1) hB
  rw [hxd, Nat.mul_comm] at hdm
  omega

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
