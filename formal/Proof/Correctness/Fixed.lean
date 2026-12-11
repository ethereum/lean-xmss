module

public import Proof.Signing.Generic
public import Proof.Spec.Bytes
public import Mathlib.Data.Nat.Bitwise
import all Batteries.Data.List.Basic

@[expose] public section

/-!
# A returned signature verifies, under any fixed hashes

The scheme over a fixed Keccak-256 `f` whose outputs have at least `N` bytes and a fixed SHAKE256 `g`
whose outputs have the length a call reads (in `Id`), the sponges under a fixed permutation for one
(`Gen` with `M = Id`): a signature that the signer returns under the key of a seed verifies under the
public key of that seed (`verify_signTries`). The signed chains lead to the ends of the one-time
key, whose leaf is the leaf of the tree at the leaf index; the path holds the siblings of the nodes
above it, the levels below `CACHED` rebuilt by the signer and the levels from `CACHED` up read from
the key, so climbing reaches the root. The tree is `tree`: `merkle` builds its levels
(`merkle_run`).
-/

namespace leanXMSS.Spec.Gen

open HashSig (XofRead)

section Fixed

variable (f : Bytes → Id Bytes) (g : Bytes → XofRead → Id Bytes)

/-! ### Blocks -/

theorem th_run (P a x : Bytes) : (th f P a x).run = (f (P ++ a ++ x)).run.take N := rfl

theorem th_length (hf : ∀ d, N ≤ (f d).run.length) (P a x : Bytes) :
    (th f P a x).run.length = N := by
  rw [th_run, List.length_take]
  exact Nat.min_eq_left (hf _)

theorem chain_run (P : Bytes) (e i : ℕ) (v : Bytes) (s t : ℕ) :
    (chain f P e i v s t).run = (List.range' s (t - s)).foldl
      (fun v j ↦ (th f P (adrs CHAIN e i j) v).run) v := by
  rw [chain, List.idRun_foldlM]

theorem chain_compose (P : Bytes) (e i : ℕ) (v : Bytes) {s x t : ℕ} (hs : s ≤ x) (hx : x ≤ t) :
    (chain f P e i (chain f P e i v s x).run x t).run = (chain f P e i v s t).run := by
  rw [chain_run, chain_run, chain_run, ← List.foldl_append]
  congr 1
  have h := List.range'_append (s := s) (m := x - s) (n := t - x) (step := 1)
  rw [Nat.one_mul, Nat.add_sub_cancel' hs] at h
  rw [h]
  congr 1
  omega

theorem chain_length (hf : ∀ d, N ≤ (f d).run.length) (P : Bytes) (e i : ℕ) {v : Bytes}
    (hv : v.length = N) (s t : ℕ) : (chain f P e i v s t).run.length = N := by
  rw [chain_run]
  generalize List.range' s (t - s) = l
  induction l generalizing v with
  | nil => exact hv
  | cons j l ih => exact ih (th_length f hf _ _ _)

/-- The start of chain `i` of the one-time key at `e`. -/
def start (P S : Bytes) (e i : ℕ) : Bytes := (wotsSecrets g P S e).run.getD i []

theorem zipIdx_map_range {α : Type} (h : ℕ → α) (n : ℕ) :
    ((List.range n).map h).zipIdx = (List.range n).map fun i ↦ (h i, i) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_zipIdx]

/-! ### The tree -/

/-- Node `j` of level `z` of the pruned tree over leaf range `first..=last`: active nodes
(`first / 2^z ≤ j ≤ last / 2^z`) are leaves at level `0` and hashes of their two children at higher
levels; nodes outside the active range are surrogate nodes. -/
def tree (first last : ℕ) (P S : Bytes) : ℕ → ℕ → Bytes
  | 0, j =>
      if first ≤ j ∧ j ≤ last then (wotsPk f g P S j).run
      else (surrogate g P S 0 j).run
  | z + 1, j =>
      if first / 2 ^ (z + 1) ≤ j ∧ j ≤ last / 2 ^ (z + 1) then
        (treeNode f P (z + 1) j
          (tree first last P S z (2 * j) ++ tree first last P S z (2 * j + 1))).run
      else (surrogate g P S (z + 1) j).run

theorem getD_map_range {α : Type} (h : ℕ → α) {n j : ℕ} (hj : j < n) (d : α) :
    ((List.range n).map h).getD j d = h j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

theorem getD_map_range' {α : Type} (h : ℕ → α) {s n j : ℕ} (hj : j < n) (d : α) :
    ((List.range' s n).map h).getD j d = h (s + j) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' hj]
  simp

theorem div_max_eq {a b d : ℕ} : max a b / d = max (a / d) (b / d) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Nat.div_le_div_right h)]
  · rw [max_eq_left h, max_eq_left (Nat.div_le_div_right h)]

theorem div_min_eq {a b d : ℕ} : min a b / d = min (a / d) (b / d) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (Nat.div_le_div_right h)]
  · rw [min_eq_right h, min_eq_right (Nat.div_le_div_right h)]

/-- The levels that `merkle` builds over the active leaves `first..=last`: level `z` holds the
active nodes of `tree first last` from `first / 2^z` to `last / 2^z`. -/
theorem merkle_run (P S : Bytes) {first last : ℕ} (hfl : first ≤ last) : ∀ h : ℕ,
    (merkle (treeNode f P) (surrogate g P S) first h
      ((List.range' first (last + 1 - first)).map fun j ↦ (wotsPk f g P S j).run)).run =
      (List.range (h + 1)).map fun z ↦
        (List.range' (first / 2 ^ z) (last / 2 ^ z + 1 - first / 2 ^ z)).map fun j ↦
          tree f g first last P S z j
  | 0 => by
    simp only [merkle, Id.run_pure, List.range_succ, List.range_zero, List.nil_append,
      List.map_singleton, Nat.pow_zero, Nat.div_one]
    congr 1
    refine List.map_congr_left fun j hj ↦ ?_
    rw [List.mem_range'] at hj
    obtain ⟨k, hk, rfl⟩ := hj
    rw [tree, ite_eq_left (by omega)]
  | h + 1 => by
    rw [merkle]
    simp only [Id.run_bind, Id.run_pure, List.idRun_mapM]
    rw [merkle_run P S hfl h, List.range_succ (n := h + 1), List.map_append]
    congr 1
    rw [List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat,
      List.length_map, List.length_range', List.length_map, List.length_range', List.map_singleton]
    have hlast_eq : first + (last + 1 - first) - 1 = last := by omega
    rw [hlast_eq]
    congr 1
    have hlow_le : first / 2 ^ h ≤ last / 2 ^ h := Nat.div_le_div_right hfl
    have hchild : ∀ c : ℕ,
        (if first / 2 ^ h ≤ c ∧ c < first / 2 ^ h + (last / 2 ^ h + 1 - first / 2 ^ h) then
          pure (((List.range' (first / 2 ^ h) (last / 2 ^ h + 1 - first / 2 ^ h)).map
            fun j ↦ tree f g first last P S h j).getD (c - first / 2 ^ h) [])
         else surrogate g P S h c).run = tree f g first last P S h c := by
      intro c
      split_ifs with hc
      · simp only [Id.run_pure]
        rw [getD_map_range' _ (by omega)]
        congr 1
        omega
      · cases h with
        | zero =>
          rw [tree, ite_eq_right]
          simp only [Nat.pow_zero, Nat.div_one] at hc
          omega
        | succ h' =>
          rw [tree, ite_eq_right]
          omega
    refine List.map_congr_left fun j hj ↦ ?_
    rw [List.mem_range'] at hj
    obtain ⟨k, hk, rfl⟩ := hj
    simp only [hchild]
    have hhi_le : first / 2 ^ (h + 1) ≤ last / 2 ^ (h + 1) := Nat.div_le_div_right hfl
    rw [tree, ite_eq_left (by omega)]

/-- On any aligned `2^c`-leaf block, the pruned tree restricted to the block agrees with the full
key's pruned tree at every node inside the block at level `z ≤ c`. -/
theorem tree_block_eq (P S : Bytes) {first last block c : ℕ} (hd : 2 ^ c ∣ block) :
    ∀ z ≤ c, ∀ j, block / 2 ^ z ≤ j → j ≤ (block + 2 ^ c - 1) / 2 ^ z →
      tree f g (max first block) (min last (block + 2 ^ c - 1)) P S z j =
        tree f g first last P S z j := by
  intro z
  induction z with
  | zero =>
    intro _ j hlo hhi
    simp only [Nat.pow_zero, Nat.div_one] at hlo hhi
    have hiff : (max first block ≤ j ∧ j ≤ min last (block + 2 ^ c - 1)) ↔
        (first ≤ j ∧ j ≤ last) := by omega
    simp only [tree, hiff]
  | succ z ih =>
    intro hzc j hlo hhi
    have hiff : (max first block / 2 ^ (z + 1) ≤ j ∧
        j ≤ min last (block + 2 ^ c - 1) / 2 ^ (z + 1)) ↔
        (first / 2 ^ (z + 1) ≤ j ∧ j ≤ last / 2 ^ (z + 1)) := by
      rw [div_max_eq, div_min_eq]
      omega
    obtain ⟨q, rfl⟩ := hd
    have hpow : 2 ^ c = 2 ^ (c - (z + 1)) * 2 ^ (z + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hzc]
    have hpow0 : 2 ^ c = (2 * 2 ^ (c - (z + 1))) * 2 ^ z := by
      rw [Nat.mul_assoc, ← pow_add, show c - (z + 1) + z = c - 1 by omega, ← Nat.pow_succ',
        show (c - 1).succ = c by omega]
    have hlo_eq : 2 ^ c * q / 2 ^ (z + 1) = q * 2 ^ (c - (z + 1)) := by
      rw [hpow, show 2 ^ (c - (z + 1)) * 2 ^ (z + 1) * q = (q * 2 ^ (c - (z + 1))) * 2 ^ (z + 1) by
        ring, Nat.mul_div_cancel _ (by positivity)]
    have hlo0_eq : 2 ^ c * q / 2 ^ z = 2 * (q * 2 ^ (c - (z + 1))) := by
      rw [hpow0, show 2 * 2 ^ (c - (z + 1)) * 2 ^ z * q =
        (2 * (q * 2 ^ (c - (z + 1)))) * 2 ^ z by ring, Nat.mul_div_cancel _ (by positivity)]
    have hhi_eq : (2 ^ c * q + 2 ^ c - 1) / 2 ^ (z + 1) =
        q * 2 ^ (c - (z + 1)) + 2 ^ (c - (z + 1)) - 1 := by
      have h1 : 1 ≤ 2 ^ (c - (z + 1)) := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ (z + 1) := Nat.one_le_two_pow
      have hmul : (q * 2 ^ (c - (z + 1)) + 2 ^ (c - (z + 1)) - 1) * 2 ^ (z + 1) =
          2 ^ c * q + 2 ^ c - 2 ^ (z + 1) := by
        rw [Nat.sub_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ← hpow, Nat.mul_comm q]
      have hle : 2 ^ (z + 1) ≤ 2 ^ c * q + 2 ^ c := by
        have : 2 ^ (z + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hzc
        omega
      have hrew : 2 ^ c * q + 2 ^ c - 1 =
          (2 ^ (z + 1) - 1) + (q * 2 ^ (c - (z + 1)) + 2 ^ (c - (z + 1)) - 1) * 2 ^ (z + 1) := by
        omega
      rw [hrew, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hhi0_eq : (2 ^ c * q + 2 ^ c - 1) / 2 ^ z =
        2 * (q * 2 ^ (c - (z + 1)) + 2 ^ (c - (z + 1))) - 1 := by
      have h1 : 1 ≤ 2 ^ (c - (z + 1)) := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ z := Nat.one_le_two_pow
      have hmul : (2 * (q * 2 ^ (c - (z + 1)) + 2 ^ (c - (z + 1))) - 1) * 2 ^ z =
          2 ^ c * q + 2 ^ c - 2 ^ z := by
        rw [Nat.sub_mul, Nat.one_mul, show 2 * (q * 2 ^ (c - (z + 1)) + 2 ^ (c - (z + 1))) * 2 ^ z =
          (2 * 2 ^ (c - (z + 1))) * 2 ^ z * q + (2 * 2 ^ (c - (z + 1))) * 2 ^ z by ring, ← hpow0]
      have hle : 2 ^ z ≤ 2 ^ c * q + 2 ^ c := by
        have : 2 ^ z ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hrew : 2 ^ c * q + 2 ^ c - 1 =
          (2 ^ z - 1) + (2 * (q * 2 ^ (c - (z + 1)) + 2 ^ (c - (z + 1))) - 1) * 2 ^ z := by
        omega
      rw [hrew, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    simp only [tree, hiff]
    split_ifs with hact
    · have hj_lo : q * 2 ^ (c - (z + 1)) ≤ j := by omega
      have hj_hi : j ≤ q * 2 ^ (c - (z + 1)) + 2 ^ (c - (z + 1)) - 1 := by omega
      have h1 : 1 ≤ 2 ^ (c - (z + 1)) := Nat.one_le_two_pow
      have hL := ih (by omega) (2 * j) (by omega) (by omega)
      have hR := ih (by omega) (2 * j + 1) (by omega) (by omega)
      rw [hL, hR]
    · rfl

/-! ### Key generation -/

/-- The active levels of the pruned tree of height `h` for leaf range `first..=last`. -/
def levels (first last : ℕ) (P S : Bytes) (h : ℕ) : List (List Bytes) :=
  (List.range (h + 1)).map fun z ↦
    (List.range' (first / 2 ^ z) (last / 2 ^ z + 1 - first / 2 ^ z)).map fun j ↦
      tree f g first last P S z j

theorem keygenWith_run (S : Bytes) {first last h c : ℕ} (hfl : first ≤ last) (hlast : last < 2 ^ h) :
    (keygenWith f g first last h c S).run =
      let o := (g (keysInput first last S) .keys).run
      (tree f g first last (o.take N) S h 0 ++ o.take N,
        ⟨S, o.take N, o.drop N, tree f g first last (o.take N) S h 0, first, last,
          (levels f g first last (o.take N) S h).drop c⟩) := by
  simp only [keygenWith, Id.run_bind, Id.run_pure, List.idRun_mapM]
  rw [merkle_run f g _ _ hfl h]
  have hroot : ∀ P, ((levels f g first last P S h).getD h []).getD 0 [] =
      tree f g first last P S h 0 := by
    intro P
    rw [levels, getD_map_range _ (Nat.lt_succ_self h), Nat.div_eq_of_lt (by omega : first < 2 ^ h),
      Nat.div_eq_of_lt hlast, getD_map_range' _ (by omega)]
  simp only [levels] at hroot ⊢
  rw [hroot]

/-! ### Indices -/

/-- Flipping the last bit stays in a block of even size. -/
theorem xor_one_div (a : ℕ) {b : ℕ} (hb : 0 < b) (h2 : 2 ∣ b) : Nat.xor a 1 / b = a / b := by
  have hb2 : b % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
  have hr : a % b % 2 = a % 2 := Nat.mod_mod_of_dvd a h2
  have hlt := Nat.mod_lt a hb
  have hdm := Nat.div_add_mod a b
  generalize a % b = r at hr hlt hdm
  generalize hq : a / b = q at hdm
  rcases Nat.even_or_odd a with ha | ha
  · have ha2 : a % 2 = 0 := Nat.even_iff.mp ha
    rw [show Nat.xor a 1 = a ^^^ 1 from rfl, Nat.xor_one_of_even ha]
    have : a + 1 = (r + 1) + b * q := by omega
    rw [this, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  · have ha2 : a % 2 = 1 := Nat.odd_iff.mp ha
    rw [show Nat.xor a 1 = a ^^^ 1 from rfl, Nat.xor_one_of_odd ha]
    have : a - 1 = (r - 1) + b * q := by omega
    rw [this, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem getD_drop {α : Type} (l : List α) (c i : ℕ) (d : α) :
    (l.drop c).getD i d = l.getD (c + i) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

/-! ### The path -/

/-- The path of leaf `e` in `first..=last`: the siblings of the nodes above the leaf in the pruned
tree. -/
theorem pathWith_run (P S prf root : Bytes) {first last c h e : ℕ}
    (hlo : first ≤ e) (hhi : e ≤ last) :
    (pathWith f g c h ⟨S, P, prf, root, first, last, (levels f g first last P S h).drop c⟩ e).run =
      (List.range h).map fun z ↦ tree f g first last P S z (Nat.xor (e / 2 ^ z) 1) := by
  set block := e / 2 ^ c * 2 ^ c
  set bFirst := max first block
  set bLast := min last (block + 2 ^ c - 1)
  have hbe_lo : block ≤ e := Nat.div_mul_le_self e _
  have hbe_hi : e ≤ block + 2 ^ c - 1 := by
    have hpos : 0 < 2 ^ c := by positivity
    have hdm := Nat.div_add_mod e (2 ^ c)
    rw [Nat.mul_comm] at hdm
    have := Nat.mod_lt e hpos
    dsimp only [block]
    omega
  have hbfl : bFirst ≤ bLast := by omega
  simp only [pathWith, Id.run_bind, List.idRun_mapM]
  rw [merkle_run f g P S hbfl c]
  refine List.map_congr_left fun z hz ↦ ?_
  have hz' := List.mem_range.mp hz
  split_ifs with hact hzc
  · simp only [Id.run_pure]
    rw [getD_map_range _ (by omega : z < c + 1)]
    have hB2 : 2 ∣ 2 ^ (c - z) := dvd_pow_self 2 (by omega)
    have hB : 0 < 2 ^ (c - z) := by positivity
    have hpow : 2 ^ c = 2 ^ (c - z) * 2 ^ z := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hblk_lo : block / 2 ^ z = e / 2 ^ c * 2 ^ (c - z) := by
      dsimp only [block]
      rw [hpow, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity)]
    have hblk_hi : (block + 2 ^ c - 1) / 2 ^ z = e / 2 ^ c * 2 ^ (c - z) + 2 ^ (c - z) - 1 := by
      dsimp only [block]
      have h1 : 1 ≤ 2 ^ (c - z) := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ z := Nat.one_le_two_pow
      have hmul : (e / 2 ^ c * 2 ^ (c - z) + 2 ^ (c - z) - 1) * 2 ^ z =
          e / 2 ^ c * 2 ^ c + 2 ^ c - 2 ^ z := by
        rw [Nat.sub_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ← hpow]
      have hle : 2 ^ z ≤ e / 2 ^ c * 2 ^ c + 2 ^ c := by
        have : 2 ^ z ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hrew : e / 2 ^ c * 2 ^ c + 2 ^ c - 1 =
          (2 ^ z - 1) + (e / 2 ^ c * 2 ^ (c - z) + 2 ^ (c - z) - 1) * 2 ^ z := by omega
      rw [hrew, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hxd : Nat.xor (e / 2 ^ z) 1 / 2 ^ (c - z) = e / 2 ^ c := by
      rw [xor_one_div (e / 2 ^ z) hB hB2, Nat.div_div_eq_div_mul, ← pow_add,
        Nat.add_sub_of_le (by omega)]
    have hsib_lo : block / 2 ^ z ≤ Nat.xor (e / 2 ^ z) 1 := by
      rw [hblk_lo, ← hxd]
      exact Nat.div_mul_le_self _ _
    have hsib_hi : Nat.xor (e / 2 ^ z) 1 ≤ (block + 2 ^ c - 1) / 2 ^ z := by
      rw [hblk_hi, ← hxd]
      have hdm := Nat.div_add_mod (Nat.xor (e / 2 ^ z) 1) (2 ^ (c - z))
      rw [Nat.mul_comm] at hdm
      have := Nat.mod_lt (Nat.xor (e / 2 ^ z) 1) hB
      omega
    have hbf_le : bFirst / 2 ^ z ≤ Nat.xor (e / 2 ^ z) 1 := by
      rw [show bFirst = max first block from rfl, div_max_eq]
      exact max_le hact.1 hsib_lo
    have hbl_ge : Nat.xor (e / 2 ^ z) 1 ≤ bLast / 2 ^ z := by
      rw [show bLast = min last (block + 2 ^ c - 1) from rfl, div_min_eq]
      exact le_min hact.2 hsib_hi
    rw [getD_map_range' _ (by dsimp only [bFirst, bLast, block] at hbf_le hbl_ge ⊢; omega)]
    rw [show bFirst / 2 ^ z + (Nat.xor (e / 2 ^ z) 1 - bFirst / 2 ^ z) = Nat.xor (e / 2 ^ z) 1 by
      omega]
    exact tree_block_eq f g P S (Nat.dvd_mul_left _ _) z (by omega) _ hsib_lo hsib_hi
  · simp only [Id.run_pure]
    rw [getD_drop, Nat.add_sub_cancel' (by omega), levels, getD_map_range _ (by omega : z < h + 1),
      getD_map_range' _ (by omega)]
    congr 1
    omega
  · cases z with
    | zero =>
      rw [tree, ite_eq_right]
      simpa only [Nat.pow_zero, Nat.div_one] using hact
    | succ z' =>
      rw [tree, ite_eq_right hact]

/-! ### Climbing -/

/-- Climbing from the leaf at `e` with the siblings of the nodes above it reaches the node above it
at level `n`. -/
theorem climb_run (first last : ℕ) (P S : Bytes) {e : ℕ} (hlo : first ≤ e) (hhi : e ≤ last) :
    ∀ n,
    (climb (treeNode f P) (tree f g first last P S 0 e) e
      ((List.range n).map fun z ↦ tree f g first last P S z (Nat.xor (e / 2 ^ z) 1))).run =
      tree f g first last P S n (e / 2 ^ n) := by
  intro n
  rw [climb, List.idRun_foldlM, zipIdx_map_range]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih, List.map_singleton,
      List.foldl_cons, List.foldl_nil]
    dsimp only
    have hdiv : e / 2 ^ (n + 1) = e / 2 ^ n / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    have hact : first / 2 ^ (n + 1) ≤ e / 2 ^ (n + 1) ∧ e / 2 ^ (n + 1) ≤ last / 2 ^ (n + 1) :=
      ⟨Nat.div_le_div_right hlo, Nat.div_le_div_right hhi⟩
    rw [tree, ite_eq_left hact, hdiv]
    generalize e / 2 ^ n = a
    split_ifs with ha
    · rw [show Nat.xor a 1 = a ^^^ 1 from rfl, Nat.xor_one_of_even (Nat.even_iff.mpr ha),
        show 2 * (a / 2) = a by omega]
    · rw [show Nat.xor a 1 = a ^^^ 1 from rfl,
        Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega)), show 2 * (a / 2) = a - 1 by omega,
        show a - 1 + 1 = a by omega]

/-! ### Bytes -/

theorem chunks_flatten {n : ℕ} (hn : 0 < n) :
    ∀ L : List Bytes, (∀ x ∈ L, x.length = n) → chunks L.flatten n = L
  | [], _ => by simp [chunks, List.toChunks]
  | x :: L, hL => by
    have hx := hL x List.mem_cons_self
    have hne : x ++ L.flatten ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_append, List.length_nil] at this
      omega
    rw [List.flatten_cons, chunks, Calls.toChunks_eq_cons n hn _ hne, List.take_left' hx,
      List.drop_left' hx, ← chunks, chunks_flatten hn L fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)]

theorem flatten_length (L : List Bytes) (hL : ∀ v ∈ L, v.length = N) :
    L.flatten.length = L.length * N :=
  Calls.flatten_length_const N L hL

/-! ### Searching -/

theorem digitsOf_lt (d : Bytes) : ∀ a ∈ digitsOf d, a < W := by
  intro a ha
  simp only [digitsOf, List.mem_map] at ha
  obtain ⟨i, -, rfl⟩ := ha
  exact Nat.mod_lt _ (by decide)

theorem randomizerTries_some (P root : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) :
    ∀ (a c : ℕ) {R : Bytes} {x : List ℕ}, (randomizerTries f P root e m R0 a c).run.1 = some (R, x) →
      R.length = N ∧ x = (digits f P root e m R).run ∧ x.sum = T
  | 0, c, R, x, h => by simp [randomizerTries] at h
  | a + 1, c, R, x, h => by
    simp only [randomizerTries, Id.run_bind] at h
    split_ifs at h with hs
    · simp only [Id.run_pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨Calls.be_length _ _, rfl, hs⟩
    · rw [Id.run_map] at h
      exact randomizerTries_some P root e m R0 a (c + 1) h

/-! ### Lengths -/

variable (hg : ∀ d k, (g d k).run.length = k.bytes)
include hg

theorem wotsSecrets_length (P S : Bytes) (e : ℕ) : (wotsSecrets g P S e).run.length = V :=
  Calls.chunks_length V N (by decide) _ (hg _ _)

theorem wotsSecrets_run (P S : Bytes) (e : ℕ) :
    (wotsSecrets g P S e).run = (List.range V).map (start g P S e) := by
  conv_lhs => rw [← Calls.map_range_getD (wotsSecrets g P S e).run []]
  rw [wotsSecrets_length g hg]
  rfl

theorem start_length (P S : Bytes) (e : ℕ) {i : ℕ} (hi : i < V) :
    (start g P S e i).length = N := by
  unfold start
  have hi' : i < (wotsSecrets g P S e).run.length := by rw [wotsSecrets_length g hg]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  exact Calls.chunks_mem_length V N (by decide) _ (hg _ _) _ (List.getElem_mem _)

theorem wotsPk_run (P S : Bytes) (e : ℕ) :
    (wotsPk f g P S e).run = (th f P (adrs WOTS_PK e) ((List.range V).map fun i ↦
      (chain f P e i (start g P S e i) 0 (W - 1)).run).flatten).run := by
  simp only [wotsPk, Id.run_bind, List.idRun_mapM]
  rw [wotsSecrets_run g hg, zipIdx_map_range, List.map_map]
  rfl

theorem surrogate_length (P S : Bytes) (z j : ℕ) : (surrogate g P S z j).run.length = N := by
  simp only [surrogate, Id.run_map]
  have ho : (g (P ++ adrs SURROGATE 0 z j ++ S) .surrogate).run.length = 1 * N := by
    simpa [XofRead.bytes, N] using hg _ .surrogate
  have hlen : (chunks (g (P ++ adrs SURROGATE 0 z j ++ S) .surrogate).run N).length = 1 :=
    Calls.chunks_length 1 N (by decide) _ ho
  have h0 : 0 < (chunks (g (P ++ adrs SURROGATE 0 z j ++ S) .surrogate).run N).length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
  exact Calls.chunks_mem_length 1 N (by decide) _ ho _ (List.getElem_mem h0)

theorem tree_length (hf : ∀ d, N ≤ (f d).run.length) (first last : ℕ) (P S : Bytes) (z j : ℕ) :
    (tree f g first last P S z j).length = N := by
  cases z with
  | zero =>
    rw [tree]
    split_ifs
    · rw [wotsPk_run f g hg]; exact th_length f hf _ _ _
    · exact surrogate_length g hg _ _ _ _
  | succ z =>
    rw [tree]
    split_ifs
    · exact th_length f hf _ _ _
    · exact surrogate_length g hg _ _ _ _

/-! ### Signing -/

/-- A signature that the signer returns under the key of key generation: the randomizer, the opened
chains and the path. -/
theorem signTriesWith_some {A c h first last : ℕ} (P S prf : Bytes) {e : ℕ} {m sig : Bytes}
    (hsig : (signTriesWith f g A c h (2 ^ h)
      ⟨S, P, prf, tree f g first last P S h 0, first, last,
        (levels f g first last P S h).drop c⟩ e m).run.1 = some sig) :
    first ≤ e ∧ e ≤ last ∧ e < 2 ^ h ∧ m.length = MSG_LEN ∧ ∃ R x, R.length = N ∧
      x = (digits f P (tree f g first last P S h 0) e m R).run ∧ x.sum = T ∧ sig = le 4 e ++ R ++
        ((List.range V).map fun i ↦ (chain f P e i (start g P S e i) 0 (x.getD i 0)).run).flatten ++
        ((List.range h).map fun z ↦ tree f g first last P S z (Nat.xor (e / 2 ^ z) 1)).flatten := by
  unfold signTriesWith at hsig
  split_ifs at hsig with hcond
  · simp at hsig
  · push Not at hcond
    obtain ⟨hm, hlo, hhi, he⟩ := hcond
    simp only [Id.run_bind] at hsig
    generalize hr : (randomizerTries f P (tree f g first last P S h 0) e m _ A 0).run = r at hsig
    rcases r with ⟨_ | ⟨R, x⟩, tries⟩
    · simp at hsig
    · obtain ⟨hR, hx, hs⟩ := randomizerTries_some f P _ e m _ A 0 (by rw [hr])
      simp only [Id.run_bind, Id.run_pure, List.idRun_mapM, Option.some.injEq] at hsig
      rw [pathWith_run f g P S prf _ hlo hhi, wotsSecrets_run g hg, zipIdx_map_range, List.map_map]
        at hsig
      exact ⟨hlo, hhi, he, hm, R, x, hR, hx, hs, hsig.symm⟩

/-! ### Verifying -/

variable (hf : ∀ d, N ≤ (f d).run.length)
include hf

/-- The one-time public key from the opened chains is the leaf. -/
theorem wotsPkFromSig_parts (first last : ℕ) (P S root : Bytes) {e : ℕ}
    (hlo : first ≤ e) (hhi : e ≤ last) {m R : Bytes} {x : List ℕ}
    (hx : x = (digits f P root e m R).run) (hs : x.sum = T) :
    (wotsPkFromSig f P root e m R
      ((List.range V).map fun i ↦ (chain f P e i (start g P S e i) 0 (x.getD i 0)).run).flatten).run =
      some (tree f g first last P S 0 e) := by
  have hvl : ∀ v ∈ (List.range V).map fun i ↦ (chain f P e i (start g P S e i) 0 (x.getD i 0)).run,
      v.length = N := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    exact chain_length f hf _ _ _ (start_length g hg _ _ _ (List.mem_range.mp hi)) _ _
  have hxd : ∀ i, x.getD i 0 ≤ W - 1 := by
    intro i
    rw [List.getD_eq_getElem?_getD]
    cases hxi : x[i]? with
    | none => exact Nat.zero_le _
    | some a =>
      have hxD : x = digitsOf (f (digestInput P root e m R)).run := hx
      have := digitsOf_lt _ a (hxD ▸ List.mem_of_getElem? hxi)
      simp only [Option.getD_some]
      unfold W at this ⊢
      omega
  unfold wotsPkFromSig
  simp only [Id.run_bind, ← hx]
  rw [ite_eq_right (by rw [hs]; simp)]
  simp only [Id.run_bind, Id.run_map, List.idRun_mapM]
  rw [chunks_flatten (by decide) _ hvl, zipIdx_map_range, List.map_map, tree,
    ite_eq_left ⟨hlo, hhi⟩, wotsPk_run f g hg]
  refine congrArg (fun L ↦ some (th f P (adrs WOTS_PK e) (List.flatten L)).run) ?_
  refine List.map_congr_left fun i _ ↦ ?_
  exact chain_compose f P e i _ (Nat.zero_le _) (hxd i)

/-- The parts of a signature that the signer returns verify under the root and the parameter. -/
theorem verify_parts (first last : ℕ) (P S : Bytes) (hP : P.length = N) {e : ℕ}
    (hlo : first ≤ e) (hhi : e ≤ last) (he : e < 2 ^ H) {m R : Bytes}
    (hm : m.length = MSG_LEN) (hR : R.length = N) {x : List ℕ}
    (hx : x = (digits f P (tree f g first last P S H 0) e m R).run) (hs : x.sum = T) :
    (verify f (tree f g first last P S H 0 ++ P) m (le 4 e ++ R ++
      ((List.range V).map fun i ↦ (chain f P e i (start g P S e i) 0 (x.getD i 0)).run).flatten ++
      ((List.range H).map fun z ↦ tree f g first last P S z (Nat.xor (e / 2 ^ z) 1)).flatten)).run =
      true := by
  have hleaf := wotsPkFromSig_parts f g hg hf first last P S (tree f g first last P S H 0)
    hlo hhi hx hs
  generalize hvals : ((List.range V).map fun i ↦
    (chain f P e i (start g P S e i) 0 (x.getD i 0)).run) = vals at hleaf
  generalize hpth : ((List.range H).map fun z ↦ tree f g first last P S z (Nat.xor (e / 2 ^ z) 1)) =
    pth
  have hroot := tree_length f g hg hf first last P S H 0
  have hvl : ∀ v ∈ vals, v.length = N := by
    rw [← hvals]
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    exact chain_length f hf _ _ _ (start_length g hg _ _ _ (List.mem_range.mp hi)) _ _
  have hpl : ∀ v ∈ pth, v.length = N := by
    rw [← hpth]
    intro v hv
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hv
    exact tree_length f g hg hf _ _ _ _ _ _
  have hvlen : vals.flatten.length = V * N := by
    rw [flatten_length vals hvl, ← hvals, List.length_map, List.length_range]
  have hplen : pth.flatten.length = H * N := by
    rw [flatten_length pth hpl, ← hpth, List.length_map, List.length_range]
  have hsig : (le 4 e ++ R ++ vals.flatten ++ pth.flatten).length = SIG := by
    simp only [List.length_append, Calls.le_length, hR, hvlen, hplen]
    rfl
  have hpk : (tree f g first last P S H 0 ++ P).length = 2 * N := by
    rw [List.length_append, hroot, hP, Nat.two_mul]
  have h4 : (le 4 e ++ R ++ vals.flatten ++ pth.flatten).take 4 = le 4 e := by
    rw [List.append_assoc, List.append_assoc, List.take_left' (Calls.le_length 4 e)]
  have hR' : ((le 4 e ++ R ++ vals.flatten ++ pth.flatten).drop 4).take N = R := by
    rw [List.append_assoc, List.append_assoc, List.drop_left' (Calls.le_length 4 e),
      List.take_left' hR]
  have hv' : ((le 4 e ++ R ++ vals.flatten ++ pth.flatten).drop (4 + N)).take (V * N) =
      vals.flatten := by
    rw [List.append_assoc (le 4 e ++ R),
      List.drop_left' (by rw [List.length_append, Calls.le_length, hR]), List.take_left' hvlen]
  have hp' : (le 4 e ++ R ++ vals.flatten ++ pth.flatten).drop (4 + N + V * N) = pth.flatten :=
    List.drop_left' (by rw [List.length_append, List.length_append, Calls.le_length, hR, hvlen])
  have he' : ofLe (le 4 e) = e := by
    rw [ofLe_le, Nat.mod_eq_of_lt]
    exact he.trans_eq (by norm_num [H])
  have hclimb : (climb (treeNode f P) (tree f g first last P S 0 e) e (chunks pth.flatten N)).run =
      tree f g first last P S H 0 := by
    rw [chunks_flatten (by decide) pth hpl, ← hpth, climb_run f g first last P S hlo hhi,
      Nat.div_eq_of_lt he]
  unfold verify
  rw [ite_eq_right (by rw [hpk, hm, hsig]; simp)]
  simp only [Id.run_bind, List.take_left' hroot, List.drop_left' hroot, h4, hR', hv', hp', he',
    hleaf, hclimb, Id.run_pure, beq_self_eq_true]

/-- **A signature that the signer returns verifies**, under the keys of the seed for any valid leaf
range `first..=last`, whatever the hashes (Keccak-256 of outputs of at least `N` bytes, SHAKE256 of
outputs of the length read). -/
theorem verify_signTries (S : Bytes) {first last : ℕ} (hfl : first ≤ last) (hlast : last < 2 ^ H)
    (e : ℕ) (m sig : Bytes)
    (h : (signTries f g (keygen f g first last S).run.2 e m).run.1 = some sig) :
    (verify f (keygen f g first last S).run.1 m sig).run = true := by
  rw [keygen, keygenWith_run f g S hfl hlast] at h ⊢
  rw [signTries] at h
  obtain ⟨hlo, hhi, he, hm, R, x, hR, hx, hs, rfl⟩ := signTriesWith_some f g hg _ _ _ h
  refine verify_parts f g hg hf first last _ _ ?_ hlo hhi he hm hR hx hs
  rw [List.length_take, hg]
  rfl

end Fixed

end leanXMSS.Spec.Gen
