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
public key of that seed (`verify_signTries`), for every pruning `b ≤ H`. The signed chains lead to
the ends of the one-time key, whose leaf is the leaf of the tree at the leaf index; the path holds
the siblings of the nodes above it, the levels below `min CACHED b` rebuilt by the signer and the
levels from there up read from the key (from level `b` up, the surrogates), so climbing reaches the
root. The tree is `tree`, its node `1` of each level from `b` up the surrogate: `merkle` builds its
levels below `b` (`merkle_run`), `spine` the levels from `b` up (`spine_run`).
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

/-- Node `j` of level `z` of the tree over the one-time keys of `P` and `S`, pruned to the leaf
indices below `2^b`: node `1` of a level from `b` up is the surrogate. -/
def tree (b : ℕ) (P S : Bytes) : ℕ → ℕ → Bytes
  | 0, j => if b = 0 ∧ j = 1 then (surrogate g P S 0).run else (wotsPk f g P S j).run
  | z + 1, j =>
    if b ≤ z + 1 ∧ j = 1 then (surrogate g P S (z + 1)).run
    else (treeNode f P (z + 1) j (tree b P S z (2 * j) ++ tree b P S z (2 * j + 1))).run

theorem tree_zero {b j : ℕ} (P S : Bytes) (hj : j < 2 ^ b) : tree f g b P S 0 j = (wotsPk f g P S j).run := by
  rw [tree, ite_eq_right]
  rintro ⟨rfl, rfl⟩
  simp at hj

theorem tree_succ {b z j : ℕ} (P S : Bytes) (hj : ¬(b ≤ z + 1 ∧ j = 1)) :
    tree f g b P S (z + 1) j =
      (treeNode f P (z + 1) j (tree f g b P S z (2 * j) ++ tree f g b P S z (2 * j + 1))).run := by
  rw [tree, ite_eq_right hj]

theorem tree_surrogate {b z : ℕ} (P S : Bytes) (hz : b ≤ z) :
    tree f g b P S z 1 = (surrogate g P S z).run := by
  cases z with
  | zero => rw [tree, ite_eq_left ⟨by omega, rfl⟩]
  | succ z => rw [tree, ite_eq_left ⟨hz, rfl⟩]

/-- Inside the leaf indices below `2^b`, no node of a level below `h ≤ b` is a surrogate. -/
theorem not_surrogate {b h first len z j : ℕ} (hd : 2 ^ h ∣ first) (hr : first + len ≤ 2 ^ b)
    (hh : h ≤ b) (hz : z < h) (hj : j < len / 2 ^ (z + 1)) :
    ¬(b ≤ z + 1 ∧ first / 2 ^ (z + 1) + j = 1) := by
  rintro ⟨hb, hi⟩
  have hzb : z + 1 = b := by omega
  have hhb : h = b := by omega
  subst hhb
  rw [hzb] at hj hi
  have hlen : 2 ^ h ≤ len := by
    by_contra hc
    rw [Nat.div_eq_of_lt (by omega)] at hj
    omega
  have hfirst : first = 0 := by
    obtain ⟨q, rfl⟩ := hd
    rcases q with _ | q
    · rfl
    · have : 2 ^ h * (q + 1) ≥ 2 ^ h := Nat.le_mul_of_pos_right _ (by omega)
      omega
  subst hfirst
  have : len / 2 ^ h ≤ 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
    omega
  simp only [Nat.zero_div, Nat.zero_add] at hi
  omega

theorem two_mul_div_pow {first h : ℕ} (hd : 2 ^ (h + 1) ∣ first) :
    2 * (first / 2 ^ (h + 1)) = first / 2 ^ h := by
  obtain ⟨q, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ (by positivity), pow_succ, Nat.mul_assoc,
    Nat.mul_div_cancel_left _ (by positivity)]

theorem getD_map_range {α : Type} (h : ℕ → α) {n j : ℕ} (hj : j < n) (d : α) :
    ((List.range n).map h).getD j d = h j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

/-- The levels that `merkle` builds over the leaves of the tree from `first` on, below `2^b`, `first`
a multiple of `2^h`, `h ≤ b`: level `z` holds the nodes of level `z` from `first / 2^z` on. -/
theorem merkle_run {b : ℕ} (P S : Bytes) : ∀ (h first len : ℕ), 2 ^ h ∣ first →
    first + len ≤ 2 ^ b → h ≤ b →
    (merkle (treeNode f P) first h ((List.range len).map fun j ↦ tree f g b P S 0 (first + j))).run =
      (List.range (h + 1)).map fun z ↦
        (List.range (len / 2 ^ z)).map fun j ↦ tree f g b P S z (first / 2 ^ z + j)
  | 0, first, len, _, _, _ => by
    simp [merkle]
  | h + 1, first, len, hd, hr, hh => by
    have hd' : 2 ^ h ∣ first := (pow_dvd_pow 2 (Nat.le_succ h)).trans hd
    rw [merkle]
    simp only [Id.run_bind, Id.run_pure, List.idRun_mapM]
    rw [merkle_run P S h first len hd' hr (by omega), List.range_succ (n := h + 1), List.map_append]
    congr 1
    rw [List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat,
      List.length_map, List.length_range, Nat.div_div_eq_div_mul, ← pow_succ,
      List.map_singleton]
    congr 1
    refine List.map_congr_left fun j hj ↦ ?_
    have hj' := List.mem_range.mp hj
    have hlt : 2 * j + 1 < len / 2 ^ h := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul] at hj'
      omega
    rw [getD_map_range _ (by omega), getD_map_range _ hlt,
      tree_succ f g P S (not_surrogate hd hr hh (Nat.lt_succ_self h) hj'), Nat.mul_add,
      two_mul_div_pow hd]
    rfl

/-! ### Key generation -/

/-- The width of level `z` of the key: the nodes above the leaf indices below `2^b` at the levels
below `b`, the node at `0` and the surrogate at `1` from `b` to `H - 1`, the root at `H`. -/
def levelWidth (b z : ℕ) : ℕ := if z < b then 2 ^ b / 2 ^ z else if z < H then 2 else 1

/-- The levels of the key's tree pruned to the leaf indices below `2^b`. -/
def levels (b : ℕ) (P S : Bytes) : List (List Bytes) :=
  (List.range (H + 1)).map fun z ↦ (List.range (levelWidth b z)).map fun j ↦ tree f g b P S z j

/-- The levels of the spine from level `z ≥ b` up, `k = H - z` levels below the root. -/
theorem spine_run {b : ℕ} (P S : Bytes) : ∀ (k z : ℕ), z + k = H → b ≤ z →
    (spine f g P S z (tree f g b P S z 0) k).run =
      (List.range (k + 1)).map fun i ↦
        (List.range (levelWidth b (z + i))).map fun j ↦ tree f g b P S (z + i) j
  | 0, z, hk, hz => by
    have hw : levelWidth b z = 1 := by
      simp only [levelWidth]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [spine, hw]
  | k + 1, z, hk, hz => by
    have hw : levelWidth b z = 2 := by
      simp only [levelWidth]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [spine]
    simp only [Id.run_bind, Id.run_pure]
    rw [← tree_surrogate f g P S hz, ← tree_succ f g P S (by omega : ¬(b ≤ z + 1 ∧ 0 = 1)),
      spine_run P S k (z + 1) (by omega) (by omega)]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero, hw]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, show z + (i + 1) = z + 1 + i by ring]

theorem keygenWith_run (S : Bytes) {b : ℕ} (hb : b ≤ H) (c : ℕ) :
    (keygenWith f g b c S).run =
      let o := (g (keysInput S b) .keys).run
      (o.take N ++ tree f g b (o.take N) S H 0,
        ⟨S, o.take N, o.drop N, tree f g b (o.take N) S H 0, b,
          (levels f g b (o.take N) S).drop (min c b)⟩) := by
  simp only [keygenWith, Id.run_bind, Id.run_pure, List.idRun_mapM]
  have hleaves : ∀ (P : Bytes), ((List.range (2 ^ b)).map fun e ↦ (wotsPk f g P S e).run) =
      (List.range (2 ^ b)).map fun j ↦ tree f g b P S 0 (0 + j) := by
    intro P
    refine List.map_congr_left fun j hj ↦ ?_
    rw [Nat.zero_add, tree_zero f g P S (List.mem_range.mp hj)]
  rw [hleaves, merkle_run f g _ _ b 0 (2 ^ b) (dvd_zero _) (by omega) le_rfl]
  have htop : ∀ P, (((List.range (b + 1)).map fun z ↦
      (List.range (2 ^ b / 2 ^ z)).map fun j ↦ tree f g b P S z (0 / 2 ^ z + j)).getD b []).getD 0 [] =
      tree f g b P S b 0 := by
    intro P
    rw [getD_map_range _ (Nat.lt_succ_self b), Nat.div_self (by positivity),
      getD_map_range _ Nat.one_pos, Nat.zero_div, Nat.zero_add]
  have hl : ∀ P, ((List.range (b + 1)).map fun z ↦
      (List.range (2 ^ b / 2 ^ z)).map fun j ↦ tree f g b P S z (0 / 2 ^ z + j)).dropLast ++
      (List.range (H - b + 1)).map (fun i ↦
        (List.range (levelWidth b (b + i))).map fun j ↦ tree f g b P S (b + i) j) =
      levels f g b P S := by
    intro P
    rw [List.range_succ, List.map_append, List.map_singleton, List.dropLast_concat, levels,
      show H + 1 = b + (H - b + 1) by omega]
    conv_rhs => rw [List.range_add, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun z hz ↦ ?_
    have hz' := List.mem_range.mp hz
    simp only [levelWidth, ite_eq_left hz', Nat.zero_div, Nat.zero_add]
  have hroot : ∀ P, ((levels f g b P S).getD H []).getD 0 [] = tree f g b P S H 0 := by
    intro P
    rw [levels, getD_map_range _ (Nat.lt_succ_self H), getD_map_range _ (by
      simp only [levelWidth]; split_ifs <;> omega)]
  simp only [htop, spine_run f g _ S (H - b) b (by omega) le_rfl, hl, hroot]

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

theorem xor_one_lt {a b : ℕ} (hab : a < b) (h2 : 2 ∣ b) : Nat.xor a 1 < b := by
  have hb : 0 < b := by omega
  have h := xor_one_div a hb h2
  rw [Nat.div_eq_of_lt hab] at h
  by_contra hc
  have := Nat.div_pos (Nat.le_of_not_lt hc) hb
  omega

theorem getD_drop {α : Type} (l : List α) (c i : ℕ) (d : α) :
    (l.drop c).getD i d = l.getD (c + i) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

/-! ### The path -/

/-- The block of `2^c` leaves from `e / 2^c · 2^c`, `c ≤ b`, lies below `2^b` with `e`. -/
theorem block_le {b c e : ℕ} (hc : c ≤ b) (he : e < 2 ^ b) : e / 2 ^ c * 2 ^ c + 2 ^ c ≤ 2 ^ b := by
  have hpow : (2 : ℕ) ^ b = 2 ^ c * 2 ^ (b - c) := by
    rw [← pow_add]; congr 1; omega
  have hq : e / 2 ^ c < 2 ^ (b - c) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hpow]; exact he
  rw [hpow, ← Nat.succ_mul, mul_comm]
  exact Nat.mul_le_mul_left _ hq

/-- The path of leaf `e < 2^b`: the siblings of the nodes above the leaf. -/
theorem pathWith_run (P S prf root : Bytes) {b c e : ℕ} (_hb : b ≤ H) (he : e < 2 ^ b) :
    (pathWith f g c H ⟨S, P, prf, root, b, (levels f g b P S).drop (min c b)⟩ e).run =
      (List.range H).map fun z ↦ tree f g b P S z (Nat.xor (e / 2 ^ z) 1) := by
  simp only [pathWith, Id.run_bind, Id.run_pure, List.idRun_mapM]
  set c' := min c b with hc'
  have hcb : c' ≤ b := min_le_right _ _
  have hleaves : ((List.range (2 ^ c')).map fun j ↦ (wotsPk f g P S (e / 2 ^ c' * 2 ^ c' + j)).run) =
      (List.range (2 ^ c')).map fun j ↦ tree f g b P S 0 (e / 2 ^ c' * 2 ^ c' + j) :=
    List.map_congr_left fun j hj ↦ by
      rw [tree_zero f g P S (by have := block_le hcb he; have := List.mem_range.mp hj; omega)]
  rw [hleaves, merkle_run f g P S c' _ (2 ^ c') (Nat.dvd_mul_left _ _) (block_le hcb he) hcb]
  clear_value c'
  rename' c' => c
  refine List.map_congr_left fun z hz ↦ ?_
  have hz' := List.mem_range.mp hz
  split_ifs with hzc
  · rw [getD_map_range _ (by omega : z < c + 1)]
    have hB2 : 2 ∣ 2 ^ (c - z) := dvd_pow_self 2 (by omega)
    have hB : 0 < 2 ^ (c - z) := by positivity
    have hpow : 2 ^ c = 2 ^ z * 2 ^ (c - z) := by rw [← pow_add]; congr 1; omega
    have hfirst : e / 2 ^ c * 2 ^ c / 2 ^ z = e / 2 ^ z / 2 ^ (c - z) * 2 ^ (c - z) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, show e / 2 ^ z / 2 ^ (c - z) * (2 ^ z * 2 ^ (c - z)) =
        2 ^ z * (e / 2 ^ z / 2 ^ (c - z) * 2 ^ (c - z)) by ring,
        Nat.mul_div_cancel_left _ (by positivity)]
    have h2c : 2 ^ c / 2 ^ z = 2 ^ (c - z) := Nat.pow_div (by omega) (by norm_num)
    rw [h2c, hfirst]
    have hxd := xor_one_div (e / 2 ^ z) hB hB2
    have hmod := Nat.div_add_mod (Nat.xor (e / 2 ^ z) 1) (2 ^ (c - z))
    have hml := Nat.mod_lt (Nat.xor (e / 2 ^ z) 1) hB
    rw [hxd] at hmod
    generalize Nat.xor (e / 2 ^ z) 1 % 2 ^ (c - z) = r at hmod hml
    rw [Nat.mul_comm] at hmod
    generalize e / 2 ^ z / 2 ^ (c - z) * 2 ^ (c - z) = t at hmod ⊢
    rw [getD_map_range _ (by omega)]
    congr 1
    omega
  · rw [getD_drop, Nat.add_sub_cancel' (by omega), levels, getD_map_range _ (by omega : z < H + 1)]
    by_cases hzb : z < b
    · have hw : levelWidth b z = 2 ^ (b - z) := by
        rw [levelWidth, ite_eq_left hzb, Nat.pow_div (by omega) (by norm_num)]
      have hlt : e / 2 ^ z < 2 ^ (b - z) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]
        exact he
      rw [hw, getD_map_range _ (xor_one_lt hlt (dvd_pow_self 2 (by omega)))]
    · have hw : levelWidth b z = 2 := by
        rw [levelWidth, ite_eq_right hzb, ite_eq_left (by omega)]
      have he0 : e / 2 ^ z = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le he (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [hw, he0, show Nat.xor 0 1 = 1 from rfl, getD_map_range _ (by norm_num)]

/-! ### Climbing -/

/-- Climbing from the leaf at `e < 2^b` with the siblings of the nodes above it reaches the node
above it at level `n`. -/
theorem climb_run {b : ℕ} (P S : Bytes) {e : ℕ} (he : e < 2 ^ b) : ∀ n,
    (climb (treeNode f P) (tree f g b P S 0 e) e
      ((List.range n).map fun z ↦ tree f g b P S z (Nat.xor (e / 2 ^ z) 1))).run =
      tree f g b P S n (e / 2 ^ n) := by
  intro n
  rw [climb, List.idRun_foldlM, zipIdx_map_range]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih, List.map_singleton,
      List.foldl_cons, List.foldl_nil]
    dsimp only
    have hdiv : e / 2 ^ (n + 1) = e / 2 ^ n / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    have hnot : ¬(b ≤ n + 1 ∧ e / 2 ^ (n + 1) = 1) := by
      rintro ⟨hb, h1⟩
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le he (Nat.pow_le_pow_right (by norm_num) hb))] at h1
      omega
    rw [tree_succ f g P S hnot, hdiv]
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

theorem surrogate_length (P S : Bytes) (z : ℕ) : (surrogate g P S z).run.length = N := by
  have h := Calls.chunks_mem_length 1 N (by decide) _ (hg (P ++ adrs SURROGATE 0 z 1 ++ S) .surrogate)
  have hl := Calls.chunks_length 1 N (by decide) _ (hg (P ++ adrs SURROGATE 0 z 1 ++ S) .surrogate)
  simp only [surrogate, Id.run_map]
  generalize chunks (g (P ++ adrs SURROGATE 0 z 1 ++ S) .surrogate).run N = l at h hl
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl
  exact h x (List.mem_singleton_self x)

theorem tree_length (hf : ∀ d, N ≤ (f d).run.length) (b : ℕ) (P S : Bytes) (z j : ℕ) :
    (tree f g b P S z j).length = N := by
  cases z with
  | zero =>
    rw [tree]
    split
    · exact surrogate_length g hg _ _ _
    · rw [wotsPk_run f g hg]; exact th_length f hf _ _ _
  | succ z =>
    rw [tree]
    split
    · exact surrogate_length g hg _ _ _
    · exact th_length f hf _ _ _

/-! ### Signing -/

/-- A signature that the signer returns under the key of key generation: the randomizer, the opened
chains and the path. -/
theorem signTriesWith_some {A c b : ℕ} (hb : b ≤ H) (P S prf : Bytes) {e : ℕ} {m sig : Bytes}
    (hsig : (signTriesWith f g A c H (2 ^ b)
      ⟨S, P, prf, tree f g b P S H 0, b, (levels f g b P S).drop (min c b)⟩ e m).run.1 = some sig) :
    e < 2 ^ b ∧ m.length = MSG_LEN ∧ ∃ R x, R.length = N ∧
      x = (digits f P (tree f g b P S H 0) e m R).run ∧ x.sum = T ∧ sig = be 4 e ++ R ++
        ((List.range V).map fun i ↦ (chain f P e i (start g P S e i) 0 (x.getD i 0)).run).flatten ++
        ((List.range H).map fun z ↦ tree f g b P S z (Nat.xor (e / 2 ^ z) 1)).flatten := by
  unfold signTriesWith at hsig
  split_ifs at hsig with hcond
  · simp at hsig
  · have hm : m.length = MSG_LEN := by
      by_contra hc
      exact hcond (Or.inl hc)
    have he : e < 2 ^ b := by
      by_contra hc
      exact hcond (Or.inr (Nat.le_of_not_lt hc))
    simp only [Id.run_bind] at hsig
    generalize hr : (randomizerTries f P (tree f g b P S H 0) e m _ A 0).run = r at hsig
    rcases r with ⟨_ | ⟨R, x⟩, tries⟩
    · simp at hsig
    · obtain ⟨hR, hx, hs⟩ := randomizerTries_some f P _ e m _ A 0 (by rw [hr])
      simp only [Id.run_bind, Id.run_pure, List.idRun_mapM, Option.some.injEq] at hsig
      rw [pathWith_run f g P S prf _ hb he, wotsSecrets_run g hg, zipIdx_map_range, List.map_map]
        at hsig
      exact ⟨he, hm, R, x, hR, hx, hs, hsig.symm⟩

/-! ### Verifying -/

variable (hf : ∀ d, N ≤ (f d).run.length)
include hf

/-- The one-time public key from the opened chains is the leaf. -/
theorem wotsPkFromSig_parts {b : ℕ} (P S root : Bytes) {e : ℕ} (he : e < 2 ^ b) {m R : Bytes}
    {x : List ℕ} (hx : x = (digits f P root e m R).run) (hs : x.sum = T) :
    (wotsPkFromSig f P root e m R
      ((List.range V).map fun i ↦ (chain f P e i (start g P S e i) 0 (x.getD i 0)).run).flatten).run =
      some (tree f g b P S 0 e) := by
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
  rw [chunks_flatten (by decide) _ hvl, zipIdx_map_range, List.map_map, tree_zero f g P S he,
    wotsPk_run f g hg]
  refine congrArg (fun L ↦ some (th f P (adrs WOTS_PK e) (List.flatten L)).run) ?_
  refine List.map_congr_left fun i _ ↦ ?_
  exact chain_compose f P e i _ (Nat.zero_le _) (hxd i)

/-- The parts of a signature that the signer returns verify under the root and the parameter. -/
theorem verify_parts {b : ℕ} (hb : b ≤ H) (P S : Bytes) (hP : P.length = N) {e : ℕ}
    (he : e < 2 ^ b) {m R : Bytes} (hm : m.length = MSG_LEN) (hR : R.length = N) {x : List ℕ}
    (hx : x = (digits f P (tree f g b P S H 0) e m R).run) (hs : x.sum = T) :
    (verify f (P ++ tree f g b P S H 0) m (be 4 e ++ R ++
      ((List.range V).map fun i ↦ (chain f P e i (start g P S e i) 0 (x.getD i 0)).run).flatten ++
      ((List.range H).map fun z ↦ tree f g b P S z (Nat.xor (e / 2 ^ z) 1)).flatten)).run = true := by
  have hleaf := wotsPkFromSig_parts f g hg hf P S (tree f g b P S H 0) he hx hs
  have heH : e < 2 ^ H := lt_of_lt_of_le he (Nat.pow_le_pow_right (by norm_num) hb)
  generalize hvals : ((List.range V).map fun i ↦
    (chain f P e i (start g P S e i) 0 (x.getD i 0)).run) = vals at hleaf
  generalize hpth : ((List.range H).map fun z ↦ tree f g b P S z (Nat.xor (e / 2 ^ z) 1)) = pth
  have hroot := tree_length f g hg hf b P S H 0
  have hvl : ∀ v ∈ vals, v.length = N := by
    rw [← hvals]
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    exact chain_length f hf _ _ _ (start_length g hg _ _ _ (List.mem_range.mp hi)) _ _
  have hpl : ∀ v ∈ pth, v.length = N := by
    rw [← hpth]
    intro v hv
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hv
    exact tree_length f g hg hf _ _ _ _ _
  have hvlen : vals.flatten.length = V * N := by
    rw [flatten_length vals hvl, ← hvals, List.length_map, List.length_range]
  have hplen : pth.flatten.length = H * N := by
    rw [flatten_length pth hpl, ← hpth, List.length_map, List.length_range]
  have hsig : (be 4 e ++ R ++ vals.flatten ++ pth.flatten).length = SIG := by
    simp only [List.length_append, Calls.be_length, hR, hvlen, hplen]
    rfl
  have hpk : (P ++ tree f g b P S H 0).length = 2 * N := by
    rw [List.length_append, hP, hroot, Nat.two_mul]
  have h4 : (be 4 e ++ R ++ vals.flatten ++ pth.flatten).take 4 = be 4 e := by
    rw [List.append_assoc, List.append_assoc, List.take_left' (Calls.be_length 4 e)]
  have hR' : ((be 4 e ++ R ++ vals.flatten ++ pth.flatten).drop 4).take N = R := by
    rw [List.append_assoc, List.append_assoc, List.drop_left' (Calls.be_length 4 e),
      List.take_left' hR]
  have hv' : ((be 4 e ++ R ++ vals.flatten ++ pth.flatten).drop (4 + N)).take (V * N) =
      vals.flatten := by
    rw [List.append_assoc (be 4 e ++ R),
      List.drop_left' (by rw [List.length_append, Calls.be_length, hR]), List.take_left' hvlen]
  have hp' : (be 4 e ++ R ++ vals.flatten ++ pth.flatten).drop (4 + N + V * N) = pth.flatten :=
    List.drop_left' (by rw [List.length_append, List.length_append, Calls.be_length, hR, hvlen])
  have he' : toNat (be 4 e) = e := by
    rw [toNat_be, Nat.mod_eq_of_lt]
    exact heH.trans_eq (by norm_num [H])
  have hclimb : (climb (treeNode f P) (tree f g b P S 0 e) e (chunks pth.flatten N)).run =
      tree f g b P S H 0 := by
    rw [chunks_flatten (by decide) pth hpl, ← hpth, climb_run f g P S he, Nat.div_eq_of_lt heH]
  unfold verify
  rw [ite_eq_right (by rw [hpk, hm, hsig]; simp)]
  simp only [Id.run_bind, List.take_left' hP, List.drop_left' hP, h4, hR', hv', hp', he',
    hleaf, hclimb, Id.run_pure, beq_self_eq_true]

/-- **A signature that the signer returns verifies**, under the keys of the seed, whatever the
hashes (Keccak-256 of outputs of at least `N` bytes, SHAKE256 of outputs of the length read). -/
theorem verify_signTries (S : Bytes) {b : ℕ} (hb : b ≤ H) (e : ℕ) (m sig : Bytes)
    (h : (signTries f g (keygen f g S b).run.2 e m).run.1 = some sig) :
    (verify f (keygen f g S b).run.1 m sig).run = true := by
  rw [keygen, keygenWith_run f g S hb] at h ⊢
  rw [signTries] at h
  obtain ⟨he, hm, R, x, hR, hx, hs, rfl⟩ := signTriesWith_some f g hg hb _ _ _ h
  refine verify_parts f g hg hf hb _ _ ?_ he hm hR hx hs
  rw [List.length_take, hg]
  rfl

end Fixed

end leanXMSS.Spec.Gen
