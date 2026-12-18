module

public import Proof.Quantum.Xmss.SpongeLayout
public import Proof.Quantum.Xmss.Detached

@[expose] public section

/-!
# Exhaustive forgery classification on the detached XMSS world

Bridges `detachedHonest b` (`treeFromStarts b`, `pathFromStarts b`, `detachedSign b`,
`Spec.verify`) to pure sponge-backed definitions (`H160`, `chainVal`, `leafVal`, `nodeVal b`,
`rootVal b`, `honestPath b`, `climbWord`) over `φ = spongeView σ`, and proves the exhaustive
6-case classification of every valid, fresh, no-reuse strong forgery (`classify_detached_win`):

1. `TreeCollision`: 1-block `TREE` second preimage against an active static Merkle node.
2. `LeafCollision`: 13-block `WOTS_PK` second preimage against an active static WOTS public key leaf.
3. `ChainCollision`: 1-block `CHAIN` second preimage against an active static chain value `chainVal u e i (j+1)`.
4. `UnopenedChainHit`: signature reveals an active hidden chain value `chainVal u* e* i d` (`d < 3`)
   strictly below the digit opened by signing at `(u*, e*, i)` (or at an unsigned active leaf `(u*, e*)`).
5. `DigitsCollision`: at a signed leaf `(u*, e*)`, distinct `(m*, R*) ≠ (m_s, R_s)` yield equal
   1-block `DIGITS` hashes.
6. `SurrogateHit`: on a pruned tree (`b < H`), a forged leaf index `e* ≥ 2^b` climbs to the
   random surrogate sibling `surr u* z₀` at `z₀ = Nat.log 2 e*` (`b ≤ z₀ < H`).
-/

namespace leanXMSS.QuantumGame.Xmss

open Model Spec Keccak _root_.Quantum.Sponge QuantumBridge

/-! ## Pure sponge-backed 160-bit hash and WOTS/Merkle tree values -/

/-- The 20-byte (160-bit) Keccak-256 hash read directly from `spongeHash φ`. -/
def H160 (φ : Equiv.Perm (X × Z)) (input : Bytes) : Word :=
  wordOf160 (truncate160 (spongeHash φ (blocks input)))

theorem runFixed_th_eq_H160 (σ : Equiv.Perm KeccakState) (P address x : Bytes) :
    Spec.runFixed σ (Spec.th P address x) = (H160 (spongeView σ) (P ++ address ++ x)).toList :=
  runFixed_th_eq σ P address x

theorem runFixed_digits_eq_H160 (σ : Equiv.Perm KeccakState) (P root : Bytes) (e : ℕ) (m R : Bytes) :
    Spec.runFixed σ (Spec.digits P root e m R) =
      digitsOfWord (H160 (spongeView σ) (digitsInput R P root m e)) :=
  runFixed_digits_eq σ P root e m R

theorem digitsOfWord_length (w : Word) : (digitsOfWord w).length = V := by
  simp [digitsOfWord]

theorem digitsOfWord_getD_lt (w : Word) {i : ℕ} (hi : i < V) :
    (digitsOfWord w).getD i 0 < 4 := by
  rw [List.getD_eq_getElem _ _ (by rw [digitsOfWord_length]; exact hi)]
  simp only [digitsOfWord, List.getElem_map, List.getElem_range]
  exact Nat.mod_lt _ (by decide)

theorem digitsOfWord_getD_eq (w : Word) {i : ℕ} (hi : i < V) :
    (digitsOfWord w).getD i 0 = (w.toList.getD (i / 4) 0).toNat / 4 ^ (3 - i % 4) % 4 := by
  rw [List.getD_eq_getElem _ _ (by rw [digitsOfWord_length]; exact hi)]
  simp only [digitsOfWord, List.getElem_map, List.getElem_range]

/-- `digitsOfWord` is injective: 80 two-bit digits uniquely determine the 20-byte word. -/
theorem digitsOfWord_injective : Function.Injective digitsOfWord := by
  intro w₁ w₂ h
  apply Vector.ext; intro j hj
  have hjN : j < 20 := hj
  have hd (r : ℕ) (hr : r < 4) :
      (w₁[j]'hj).toNat / 4 ^ (3 - r) % 4 = (w₂[j]'hj).toNat / 4 ^ (3 - r) % 4 := by
    have hi : 4 * j + r < V := by simp only [V]; omega
    have h1 := congrArg (fun l : List ℕ ↦ l.getD (4 * j + r) 0) h
    rw [digitsOfWord_getD_eq w₁ hi, digitsOfWord_getD_eq w₂ hi] at h1
    have hq : (4 * j + r) / 4 = j := by omega
    have hmod : (4 * j + r) % 4 = r := by omega
    rw [hq, hmod, List.getD_eq_getElem _ _ (by rw [Vector.length_toList]; exact hj),
      List.getD_eq_getElem _ _ (by rw [Vector.length_toList]; exact hj),
      Vector.getElem_toList, Vector.getElem_toList] at h1
    exact h1
  have h0 := hd 0 (by decide)
  have h1 := hd 1 (by decide)
  have h2 := hd 2 (by decide)
  have h3 := hd 3 (by decide)
  have hb₁ : (w₁[j]'hj).toNat < 256 := (w₁[j]'hj).toNat_lt
  have hb₂ : (w₂[j]'hj).toNat < 256 := (w₂[j]'hj).toNat_lt
  apply UInt8.toNat_inj.mp
  change (w₁[j]'hj).toNat / 64 % 4 = (w₂[j]'hj).toNat / 64 % 4 at h0
  change (w₁[j]'hj).toNat / 16 % 4 = (w₂[j]'hj).toNat / 16 % 4 at h1
  change (w₁[j]'hj).toNat / 4 % 4 = (w₂[j]'hj).toNat / 4 % 4 at h2
  change (w₁[j]'hj).toNat / 1 % 4 = (w₂[j]'hj).toNat / 1 % 4 at h3
  omega

/-- Flatten `k` words of length `N` into a `k * N`-byte list. -/
def wordsBytes {k : ℕ} (f : Fin k → Word) : Bytes :=
  (List.ofFn fun i : Fin k ↦ (f i).toList).flatten

theorem wordsBytes_length {k : ℕ} (f : Fin k → Word) : (wordsBytes f).length = k * N := by
  unfold wordsBytes
  rw [List.length_flatten, List.map_ofFn]
  have h1 : (List.ofFn (List.length ∘ fun i : Fin k ↦ (f i).toList)) = List.replicate k N := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ _; simp [Vector.length_toList]
  rw [h1, List.sum_replicate, smul_eq_mul]

theorem chunks_wordsBytes {k : ℕ} (f : Fin k → Word) :
    chunks (wordsBytes f) N = List.ofFn fun i : Fin k ↦ (f i).toList := by
  have hlen : ∀ (l : List Word),
      chunks (l.map Vector.toList).flatten N = l.map Vector.toList := fun l ↦ by
    have hfl : (l.map Vector.toList).flatten.length = l.length * N := by
      induction l with
      | nil => simp
      | cons w ws ih => simp [ih, Vector.length_toList, Nat.add_mul, Nat.add_comm]
    rw [chunks, Spec.Calls.toChunks_mul N (by decide) l.length _ (by rw [hfl, Nat.mul_comm])]
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      have hi : i < l.length := by simp at hi₂; exact hi₂
      rw [List.getElem_map, List.getElem_range, List.getElem_map]
      have hgo : ∀ (l : List Word) (i : ℕ) (hi : i < l.length),
          ((l.map Vector.toList).flatten.drop (i * N)).take N = (l[i]'hi).toList := fun l ↦ by
        induction l with
        | nil => intro i hi; simp at hi
        | cons w ws ih =>
            intro i hi
            cases i with
            | zero =>
                simp only [Nat.zero_mul, List.drop_zero, List.map_cons, List.flatten_cons,
                  List.getElem_cons_zero]
                rw [List.take_append_of_le_length (by rw [Vector.length_toList]),
                  List.take_of_length_le (by rw [Vector.length_toList])]
            | succ i =>
                simp only [List.map_cons, List.flatten_cons, List.getElem_cons_succ]
                rw [show (i + 1) * N = N + i * N by ring, List.drop_append]
                have hlen_w : w.toList.length = N := Vector.length_toList
                rw [List.drop_eq_nil_of_le (by omega), List.nil_append,
                  show N + i * N - w.toList.length = i * N by omega]
                exact ih i (by simpa using hi)
      exact hgo l i hi
  have h1 : (List.ofFn fun i : Fin k ↦ (f i).toList) = (List.ofFn f).map Vector.toList := by
    rw [List.map_ofFn]; rfl
  unfold wordsBytes
  rw [h1]
  exact hlen (List.ofFn f)

theorem wordsBytes_injective {k : ℕ} : Function.Injective (wordsBytes (k := k)) := by
  intro f₁ f₂ h
  have hc := congrArg (fun b ↦ chunks b N) h
  rw [chunks_wordsBytes, chunks_wordsBytes] at hc
  funext i
  have hi := congrArg (fun l : List Bytes ↦ l.getD i.val []) hc
  rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp),
    List.getElem_ofFn, List.getElem_ofFn] at hi
  exact Vector.ext fun j hj ↦ by
    have := congrArg (fun l : Bytes ↦ l.getD j 0) hi
    rw [List.getD_eq_getElem _ _ (by rw [Vector.length_toList]; exact hj),
      List.getD_eq_getElem _ _ (by rw [Vector.length_toList]; exact hj),
      Vector.getElem_toList, Vector.getElem_toList] at this
    exact this

abbrev endsBytes (f : Fin V → Word) : Bytes := wordsBytes f
abbrev pathBytes (f : Fin H → Word) : Bytes := wordsBytes f

/-! ## Pure sponge-backed chains, WOTS leaves, and Merkle tree -/

/-- One WOTS+C chain step `CHAIN(P, e, i, j, w)`. -/
def chainStep (φ : Equiv.Perm (X × Z)) (P : Word) (e i j : ℕ) (w : Word) : Word :=
  H160 φ (chainInput P e i j w.toList)

/-- Walk `steps` chain steps starting from position `start`. -/
def walkChain (φ : Equiv.Perm (X × Z)) (P : Word) (e i : ℕ) : ℕ → ℕ → Word → Word
  | _, 0, w => w
  | start, k + 1, w => chainStep φ P e i (start + k) (walkChain φ P e i start k w)

theorem walkChain_add (φ : Equiv.Perm (X × Z)) (P : Word) (e i start a b : ℕ) (w : Word) :
    walkChain φ P e i start (a + b) w = walkChain φ P e i (start + a) b (walkChain φ P e i start a w) := by
  induction b with
  | zero => rfl
  | succ b ih =>
      rw [Nat.add_succ, walkChain, ih, walkChain, Nat.add_assoc]

theorem walkChain_split (φ : Equiv.Perm (X × Z)) (P : Word) (e i start mid stop : ℕ) (w : Word)
    (h1 : start ≤ mid) (h2 : mid ≤ stop) :
    walkChain φ P e i start (stop - start) w =
      walkChain φ P e i mid (stop - mid) (walkChain φ P e i start (mid - start) w) := by
  rw [show stop - start = (mid - start) + (stop - mid) by omega, walkChain_add,
    show start + (mid - start) = mid by omega]

theorem runFixed_chain_eq (σ : Equiv.Perm KeccakState) (P : Word) (e i start stop : ℕ) (w : Word) :
    Spec.runFixed σ (Spec.chain P.toList e i w.toList start stop) =
      (walkChain (spongeView σ) P e i start (stop - start) w).toList := by
  unfold Spec.chain
  have hgo : ∀ (k : ℕ) (s : ℕ) (v : Word),
      Spec.runFixed σ ((List.range' s k).foldlM (fun val j ↦ th P.toList (adrs CHAIN e i j) val) v.toList) =
        (walkChain (spongeView σ) P e i s k v).toList := fun k ↦ by
    induction k with
    | zero => intro s v; simp [walkChain, Spec.runFixed_pure]
    | succ k ih =>
        intro s v
        rw [List.range'_succ, List.foldlM_cons, Spec.runFixed_bind, runFixed_th_eq_H160]
        change Spec.runFixed σ ((List.range' (s + 1) k).foldlM
            (fun val j ↦ th P.toList (adrs CHAIN e i j) val) (chainStep (spongeView σ) P e i s v).toList) = _
        rw [ih (s + 1) (chainStep (spongeView σ) P e i s v)]
        have hstep : walkChain (spongeView σ) P e i s (1 + k) v =
            walkChain (spongeView σ) P e i (s + 1) k (chainStep (spongeView σ) P e i s v) := by
          rw [walkChain_add]; rfl
        rw [Nat.add_comm 1 k] at hstep
        exact congrArg Vector.toList hstep.symm
  exact hgo (stop - start) start w

/-- The honest WOTS chain value at position `j` of chain `i` at leaf `e`. -/
def chainVal (φ : Equiv.Perm (X × Z)) (P : Word) (starts : Idx → Fin V → Word)
    (e : Idx) (i : Fin V) (j : ℕ) : Word :=
  walkChain φ P e.val i.val 0 j (starts e i)

theorem chainVal_zero (φ : Equiv.Perm (X × Z)) (P : Word) (starts : Idx → Fin V → Word)
    (e : Idx) (i : Fin V) : chainVal φ P starts e i 0 = starts e i := rfl

theorem chainVal_succ (φ : Equiv.Perm (X × Z)) (P : Word) (starts : Idx → Fin V → Word)
    (e : Idx) (i : Fin V) (j : ℕ) :
    chainVal φ P starts e i (j + 1) = chainStep φ P e.val i.val j (chainVal φ P starts e i j) := by
  simp [chainVal, walkChain]

/-- The honest WOTS public key (leaf value) at leaf `e`. -/
def leafVal (φ : Equiv.Perm (X × Z)) (P : Word) (starts : Idx → Fin V → Word) (e : Idx) : Word :=
  H160 φ (wotsPkInput P e.val (endsBytes fun i ↦ chainVal φ P starts e i 3))

theorem runFixed_mapM_zipIdx_ofFn {k : ℕ} (σ : Equiv.Perm KeccakState)
    (f : Fin k → Bytes) (g : Bytes → ℕ → Perm Bytes) (h : Fin k → Bytes)
    (hstep : ∀ i : Fin k, Spec.runFixed σ (g (f i) i.val) = h i) :
    Spec.runFixed σ ((List.ofFn f).zipIdx.mapM fun (x, i) ↦ g x i) = List.ofFn h := by
  have hgo : ∀ (l : List Bytes) (off : ℕ) (r : List Bytes),
      l.length = r.length →
      (∀ (j : ℕ) (hj₁ : j < l.length) (hj₂ : j < r.length),
        Spec.runFixed σ (g (l[j]'hj₁) (off + j)) = r[j]'hj₂) →
      Spec.runFixed σ ((l.zipIdx off).mapM fun (x, i) ↦ g x i) = r := fun l ↦ by
    induction l with
    | nil =>
        intro off r hlen _
        cases r with
        | nil => rfl
        | cons _ _ => simp at hlen
    | cons a ls ih =>
        intro off r hlen hpt
        cases r with
        | nil => simp at hlen
        | cons b rs =>
            simp only [List.zipIdx_cons, List.mapM_cons, Spec.runFixed_bind, Spec.runFixed_pure]
            have h0 := hpt 0 (by simp) (by simp)
            simp only [Nat.add_zero, List.getElem_cons_zero] at h0
            rw [h0]
            congr 1
            refine ih (off + 1) rs (by simpa using hlen) fun j hj₁ hj₂ ↦ ?_
            have hj := hpt (j + 1) (by simp; omega) (by simp; omega)
            simp only [List.getElem_cons_succ, show off + (j + 1) = off + 1 + j by omega] at hj
            exact hj
  refine hgo (List.ofFn f) 0 (List.ofFn h) (by simp) fun j hj₁ hj₂ ↦ ?_
  have hj : j < k := by rw [List.length_ofFn] at hj₁; exact hj₁
  simp only [Nat.zero_add, List.getElem_ofFn]
  exact hstep ⟨j, hj⟩

theorem runFixed_wotsPkFromStarts_eq (σ : Equiv.Perm KeccakState) (P : Word)
    (starts : Idx → Fin V → Word) (e : Idx) :
    Spec.runFixed σ (wotsPkFromStarts P.toList (starts e) e.val) =
      (leafVal (spongeView σ) P starts e).toList := by
  unfold wotsPkFromStarts leafVal
  rw [Spec.runFixed_bind]
  have hends : Spec.runFixed σ (((List.ofFn fun i : Fin V ↦ (starts e i).toList).zipIdx).mapM
      fun (x, i) ↦ chain P.toList e.val i x 0 (W - 1)) =
      List.ofFn fun i : Fin V ↦ (chainVal (spongeView σ) P starts e i 3).toList :=
    runFixed_mapM_zipIdx_ofFn σ (fun i : Fin V ↦ (starts e i).toList)
      (fun x i ↦ chain P.toList e.val i x 0 (W - 1))
      (fun i : Fin V ↦ (chainVal (spongeView σ) P starts e i 3).toList)
      (fun i ↦ runFixed_chain_eq σ P e.val i.val 0 3 (starts e i))
  rw [hends, runFixed_th_eq_H160]
  rfl

/-- Node `(lvl, j)` is a real Merkle node evaluated by keygen at pruning `b`:
either inside the kept subtree (`lvl ≤ b`, `j < 2 ^ (b - lvl)`) or on the pruned spine
above it (`b < lvl ≤ H`, `j = 0`). -/
def IsActiveNode (b : Fin (H + 1)) (lvl j : ℕ) : Prop :=
  (lvl ≤ b.val ∧ j < 2 ^ (b.val - lvl)) ∨ (b.val < lvl ∧ lvl ≤ H ∧ j = 0)

/-- Node `(lvl, j)` is a random surrogate sibling at pruning `b` (`b ≤ lvl < H`, `j = 1`). -/
def IsSurrogateNode (b : Fin (H + 1)) (lvl j : ℕ) : Prop :=
  b.val ≤ lvl ∧ lvl < H ∧ j = 1

theorem isActiveNode_not_isSurrogateNode {b : Fin (H + 1)} {lvl j : ℕ}
    (ha : IsActiveNode b lvl j) : ¬IsSurrogateNode b lvl j := by
  intro ⟨hbl, _, hj1⟩
  rcases ha with ⟨hlb, hlt⟩ | ⟨_, _, hj0⟩
  · have heq : lvl = b.val := by omega
    subst heq
    rw [Nat.sub_self, pow_zero] at hlt
    omega
  · omega

/-- The honest Merkle tree node at height `z` and horizontal index `j` for pruning `b`.
Active kept leaves (`z = 0, j < 2^b`) hold `leafVal`; surrogate siblings (`b ≤ z < H, j = 1`)
hold `surr z`; internal active nodes hash their two children. -/
def nodeVal (b : Fin (H + 1)) (φ : Equiv.Perm (X × Z)) (P : Word)
    (starts : Idx → Fin V → Word) (surr : Fin H → Word) : ℕ → ℕ → Word
  | 0, j =>
      if h : j < 2 ^ b.val then
        leafVal φ P starts ⟨j, lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ b.isLt))⟩
      else if b.val = 0 ∧ j = 1 then surr ⟨0, by decide⟩
      else Vector.replicate N 0
  | z + 1, j =>
      if hs : b.val ≤ z + 1 ∧ z + 1 < H ∧ j = 1 then surr ⟨z + 1, hs.2.1⟩
      else H160 φ (treeInput P (z + 1) j
        ((nodeVal b φ P starts surr z (2 * j)).toList ++
         (nodeVal b φ P starts surr z (2 * j + 1)).toList))

theorem nodeVal_zero (b : Fin (H + 1)) (φ : Equiv.Perm (X × Z)) (P : Word)
    (starts : Idx → Fin V → Word) (surr : Fin H → Word) (j : ℕ) :
    nodeVal b φ P starts surr 0 j =
      if h : j < 2 ^ b.val then
        leafVal φ P starts ⟨j, lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ b.isLt))⟩
      else if b.val = 0 ∧ j = 1 then surr ⟨0, by decide⟩
      else Vector.replicate N 0 := rfl

theorem nodeVal_succ (b : Fin (H + 1)) (φ : Equiv.Perm (X × Z)) (P : Word)
    (starts : Idx → Fin V → Word) (surr : Fin H → Word) (z j : ℕ) :
    nodeVal b φ P starts surr (z + 1) j =
      if hs : b.val ≤ z + 1 ∧ z + 1 < H ∧ j = 1 then surr ⟨z + 1, hs.2.1⟩
      else H160 φ (treeInput P (z + 1) j
        ((nodeVal b φ P starts surr z (2 * j)).toList ++
         (nodeVal b φ P starts surr z (2 * j + 1)).toList)) := rfl

theorem nodeVal_succ_active {b : Fin (H + 1)} (φ : Equiv.Perm (X × Z)) (P : Word)
    (starts : Idx → Fin V → Word) (surr : Fin H → Word) {z j : ℕ}
    (ha : IsActiveNode b (z + 1) j) :
    nodeVal b φ P starts surr (z + 1) j =
      H160 φ (treeInput P (z + 1) j
        ((nodeVal b φ P starts surr z (2 * j)).toList ++
         (nodeVal b φ P starts surr z (2 * j + 1)).toList)) := by
  have hns : ¬(b.val ≤ z + 1 ∧ z + 1 < H ∧ j = 1) := isActiveNode_not_isSurrogateNode ha
  rw [nodeVal_succ, dite_eq_right_iff.mpr fun h ↦ absurd h hns]

theorem nodeVal_surr {b : Fin (H + 1)} (φ : Equiv.Perm (X × Z)) (P : Word)
    (starts : Idx → Fin V → Word) (surr : Fin H → Word) {z : ℕ}
    (hb : b.val ≤ z) (hz : z < H) :
    nodeVal b φ P starts surr z 1 = surr ⟨z, hz⟩ := by
  cases z with
  | zero =>
      have hb0 : b.val = 0 := by omega
      rw [nodeVal_zero]
      simp only [hb0, pow_zero, Nat.lt_irrefl, ↓reduceDIte, and_self, ↓reduceIte]
  | succ z =>
      rw [nodeVal_succ]
      simp only [hb, hz, and_self, ↓reduceDIte]

attribute [irreducible] nodeVal

private theorem nat_xor_one (a : ℕ) : a.xor 1 = if a % 2 = 0 then a + 1 else a - 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  change (a ^^^ 1).testBit k = _
  rw [Nat.testBit_xor]
  cases k with
  | zero =>
      simp only [Nat.testBit_zero, Nat.one_mod, decide_true, Bool.xor_true]
      split_ifs with h
      · simp [show (a + 1) % 2 = 1 by omega, h]
      · simp [show (a - 1) % 2 = 0 by omega, show a % 2 = 1 by omega]
  | succ k =>
      have h1 : (1 : ℕ).testBit (k + 1) = false := by
        rw [Nat.testBit_succ]; simp
      rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
      split_ifs with h
      · rw [show (a + 1) / 2 = a / 2 by omega]
      · rw [show (a - 1) / 2 = a / 2 by omega]

/-- The honest Merkle root at pruning `b`. -/
def rootVal (b : Fin (H + 1)) (φ : Equiv.Perm (X × Z)) (P : Word)
    (starts : Idx → Fin V → Word) (surr : Fin H → Word) : Word :=
  nodeVal b φ P starts surr H 0

/-- The honest authentication path for leaf `e` at pruning `b`. -/
def honestPath (b : Fin (H + 1)) (φ : Equiv.Perm (X × Z)) (P : Word)
    (starts : Idx → Fin V → Word) (surr : Fin H → Word) (e : Idx) : Fin H → Word :=
  fun z ↦ nodeVal b φ P starts surr z.val ((e.val / 2 ^ z.val).xor 1)

/-- Generalized Merkle level evaluation inside the kept subtree (`m ≤ b`, `first + 2^m ≤ 2^b`). -/
private theorem runFixed_merkle_gen (b : Fin (H + 1)) (σ : Equiv.Perm KeccakState) (P : Word)
    (starts : Idx → Fin V → Word) (surr : Fin H → Word) (m first : ℕ) (leaves : List Bytes)
    (hmb : m ≤ b.val) (hbound : first + 2 ^ m ≤ 2 ^ b.val)
    (hlen : leaves.length = 2 ^ m)
    (hleaves : ∀ k (hk : k < 2 ^ m),
      leaves[k]'(by omega) = (nodeVal b (spongeView σ) P starts surr 0 (first + k)).toList) :
    ∀ (height : ℕ), height ≤ m → 2 ^ height ∣ first →
      let levels := Spec.runFixed σ (Spec.merkle (treeNode P.toList) first height leaves)
      levels.length = height + 1 ∧
      ∀ z (hz : z ≤ height),
        (levels.getD z []).length = 2 ^ (m - z) ∧
        ∀ k, k < 2 ^ (m - z) →
          (levels.getD z []).getD k [] =
            (nodeVal b (spongeView σ) P starts surr z (first / 2 ^ z + k)).toList := by
  intro height
  induction height with
  | zero =>
      intro _ _
      simp only [Spec.merkle, Spec.runFixed_pure, List.length_singleton, true_and]
      intro z hz
      have hz0 : z = 0 := by omega
      subst hz0
      have h0 : [leaves].getD 0 [] = leaves := rfl
      rw [h0, Nat.sub_zero, pow_zero, Nat.div_one]
      refine ⟨hlen, fun k hk ↦ ?_⟩
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hleaves k hk
  | succ height ih =>
      intro hm hdvd
      have hdvd' : 2 ^ height ∣ first := dvd_trans (pow_dvd_pow 2 (Nat.le_succ height)) hdvd
      obtain ⟨hih_len, hih_z⟩ := ih (by omega) hdvd'
      set levels := Spec.runFixed σ (Spec.merkle (treeNode P.toList) first height leaves)
      have hlast : levels.getLastD [] = levels.getD height [] := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, hih_len]
        simp
      have hlow := hih_z height le_rfl
      have hdiv2 : (levels.getLastD []).length / 2 = 2 ^ (m - (height + 1)) := by
        rw [hlast, hlow.1]
        have heq : m - height = (m - (height + 1)) + 1 := by omega
        rw [heq, pow_succ, Nat.mul_div_cancel _ (by decide)]
      have hmap : ∀ (l : List ℕ) (hl : ∀ j ∈ l, j < 2 ^ (m - (height + 1))),
          Spec.runFixed σ (l.mapM fun j ↦ treeNode P.toList (height + 1)
            (first / 2 ^ (height + 1) + j)
            ((levels.getLastD []).getD (2 * j) [] ++ (levels.getLastD []).getD (2 * j + 1) [])) =
          l.map fun j ↦ (nodeVal b (spongeView σ) P starts surr (height + 1)
            (first / 2 ^ (height + 1) + j)).toList := fun l ↦ by
        induction l with
        | nil => intro _; rfl
        | cons j rest ih_l =>
            intro hl
            have hj := hl j List.mem_cons_self
            simp only [List.mapM_cons, List.map_cons, Spec.runFixed_bind, Spec.runFixed_pure]
            rw [ih_l fun j' hj' ↦ hl j' (List.mem_cons_of_mem _ hj')]
            congr 1
            have hlt1 : 2 * j < 2 ^ (m - height) := by
              have : 2 ^ (m - height) = 2 * 2 ^ (m - (height + 1)) := by
                rw [show m - height = (m - (height + 1)) + 1 by omega, pow_succ']
              omega
            have hlt2 : 2 * j + 1 < 2 ^ (m - height) := by
              have : 2 ^ (m - height) = 2 * 2 ^ (m - (height + 1)) := by
                rw [show m - height = (m - (height + 1)) + 1 by omega, pow_succ']
              omega
            rw [hlast, hlow.2 (2 * j) hlt1, hlow.2 (2 * j + 1) hlt2]
            obtain ⟨q, hq⟩ := hdvd
            have hq1 : first / 2 ^ (height + 1) = q := by
              rw [hq, Nat.mul_div_cancel_left _ (by positivity)]
            have hq2 : first / 2 ^ height = 2 * q := by
              rw [hq, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
            have ha : first / 2 ^ height + 2 * j = 2 * (first / 2 ^ (height + 1) + j) := by omega
            have hb : first / 2 ^ height + (2 * j + 1) = 2 * (first / 2 ^ (height + 1) + j) + 1 := by omega
            have hact : IsActiveNode b (height + 1) (first / 2 ^ (height + 1) + j) := by
              left
              refine ⟨by omega, ?_⟩
              have hmul : (q + j + 1) * 2 ^ (height + 1) ≤ 2 ^ (b.val - (height + 1)) * 2 ^ (height + 1) := by
                have hpow_m : 2 ^ (m - (height + 1)) * 2 ^ (height + 1) = 2 ^ m := by
                  rw [← pow_add, Nat.sub_add_cancel hm]
                have hpow_b : 2 ^ (b.val - (height + 1)) * 2 ^ (height + 1) = 2 ^ b.val := by
                  rw [← pow_add, Nat.sub_add_cancel (by omega)]
                calc (q + j + 1) * 2 ^ (height + 1)
                    = first + (j + 1) * 2 ^ (height + 1) := by rw [hq]; ring
                  _ ≤ first + 2 ^ (m - (height + 1)) * 2 ^ (height + 1) :=
                      Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) first
                  _ = first + 2 ^ m := by rw [hpow_m]
                  _ ≤ 2 ^ b.val := hbound
                  _ = 2 ^ (b.val - (height + 1)) * 2 ^ (height + 1) := hpow_b.symm
              have hlt_q : q + j < 2 ^ (b.val - (height + 1)) := by
                have := Nat.le_of_mul_le_mul_right hmul (by positivity : 0 < 2 ^ (height + 1))
                omega
              rwa [hq1]
            rw [ha, hb, nodeVal_succ_active (spongeView σ) P starts surr hact]
            unfold treeNode
            exact runFixed_th_eq_H160 σ P.toList (adrs TREE 0 (height + 1) (first / 2 ^ (height + 1) + j)) _
      have hhigh := hmap (List.range ((levels.getLastD []).length / 2)) (fun j hj ↦ by
        rw [List.mem_range, hdiv2] at hj; exact hj)
      have hstep : Spec.runFixed σ (Spec.merkle (treeNode P.toList) first (height + 1) leaves) =
          levels ++ [(List.range (2 ^ (m - (height + 1)))).map fun j ↦
            (nodeVal b (spongeView σ) P starts surr (height + 1) (first / 2 ^ (height + 1) + j)).toList] := by
        simp only [Spec.merkle, Spec.runFixed_bind, Spec.runFixed_pure]
        change levels ++ [Spec.runFixed σ ((List.range ((levels.getLastD []).length / 2)).mapM _)] = _
        rw [hhigh, hdiv2]
      rw [hstep]
      refine ⟨by simp [hih_len], fun z hz ↦ ?_⟩
      by_cases hlt : z ≤ height
      · have hgetD : (levels ++ [(List.range (2 ^ (m - (height + 1)))).map fun j ↦
              (nodeVal b (spongeView σ) P starts surr (height + 1) (first / 2 ^ (height + 1) + j)).toList]).getD z [] =
            levels.getD z [] := by
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega),
            List.getElem_append_left (by omega)]
        rw [hgetD]
        exact hih_z z hlt
      · have hz_eq : z = height + 1 := by omega
        subst hz_eq
        have hgetD : (levels ++ [(List.range (2 ^ (m - (height + 1)))).map fun j ↦
              (nodeVal b (spongeView σ) P starts surr (height + 1) (first / 2 ^ (height + 1) + j)).toList]).getD
            (height + 1) [] =
            (List.range (2 ^ (m - (height + 1)))).map fun j ↦
              (nodeVal b (spongeView σ) P starts surr (height + 1) (first / 2 ^ (height + 1) + j)).toList := by
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
          simp [hih_len]
        rw [hgetD]
        refine ⟨by simp, fun k hk ↦ ?_⟩
        rw [List.getD_eq_getElem _ _ (by simp; exact hk), List.getElem_map, List.getElem_range]

private theorem runFixed_spineFromSurr_eq (b : Fin (H + 1)) (σ : Equiv.Perm KeccakState) (P : Word)
    (starts : Idx → Fin V → Word) (surr : Fin H → Word) :
    ∀ (k z : ℕ), b.val ≤ z → z + k = H →
      let lvls := Spec.runFixed σ (spineFromSurr P.toList surr z
        (nodeVal b (spongeView σ) P starts surr z 0).toList k)
      lvls.length = k + 1 ∧
      ∀ d, d ≤ k →
        (lvls.getD d []).getD 0 [] = (nodeVal b (spongeView σ) P starts surr (z + d) 0).toList ∧
        (d < k → (lvls.getD d []).getD 1 [] = (nodeVal b (spongeView σ) P starts surr (z + d) 1).toList)
  | 0, z, _, _ => by
      simp only [spineFromSurr, Spec.runFixed_pure, List.length_singleton, true_and]
      intro d hd
      have hd0 : d = 0 := by omega
      subst hd0
      exact ⟨rfl, fun h ↦ absurd h (Nat.not_lt_zero 0)⟩
  | k + 1, z, hbz, hzk => by
      have hzH : z < H := by omega
      simp only [spineFromSurr, hzH, ↓reduceDIte, Spec.runFixed_bind, Spec.runFixed_pure]
      have hsurr : (surr ⟨z, hzH⟩).toList = (nodeVal b (spongeView σ) P starts surr z 1).toList :=
        congrArg Vector.toList (nodeVal_surr (spongeView σ) P starts surr hbz hzH).symm
      have hact : IsActiveNode b (z + 1) 0 := Or.inr ⟨by omega, by omega, rfl⟩
      have hup : Spec.runFixed σ (treeNode P.toList (z + 1) 0
          ((nodeVal b (spongeView σ) P starts surr z 0).toList ++ (surr ⟨z, hzH⟩).toList)) =
          (nodeVal b (spongeView σ) P starts surr (z + 1) 0).toList := by
        rw [hsurr, nodeVal_succ_active (spongeView σ) P starts surr hact]
        unfold treeNode
        exact runFixed_th_eq_H160 σ P.toList (adrs TREE 0 (z + 1) 0) _
      rw [hup]
      have ih := runFixed_spineFromSurr_eq b σ P starts surr k (z + 1) (by omega) (by omega)
      refine ⟨by simp [ih.1], fun d hd ↦ ?_⟩
      cases d with
      | zero =>
          refine ⟨by simp, fun _ ↦ ?_⟩
          simpa using hsurr
      | succ d =>
          have hget := ih.2 d (by omega)
          have hzd : z + 1 + d = z + (d + 1) := by omega
          rw [hzd] at hget
          exact ⟨hget.1, fun hlt ↦ hget.2 (by omega)⟩

theorem runFixed_treeFromStarts_eq (b : Fin (H + 1)) (σ : Equiv.Perm KeccakState) (P : Word)
    (starts : Idx → Fin V → Word) (surr : Fin H → Word) :
    (Spec.runFixed σ (treeFromStarts b P.toList starts surr)).1 =
      (rootVal b (spongeView σ) P starts surr).toList ∧
    ∀ z, min CACHED b.val ≤ z → z < H → ∀ k,
      (z < b.val → k < 2 ^ (b.val - z)) →
      (b.val ≤ z → k < 2) →
      ((Spec.runFixed σ (treeFromStarts b P.toList starts surr)).2.getD (z - min CACHED b.val) []).getD k [] =
        (nodeVal b (spongeView σ) P starts surr z k).toList := by
  unfold treeFromStarts
  rw [Spec.runFixed_bind, Spec.runFixed_bind, Spec.runFixed_bind, Spec.runFixed_pure]
  have hleaves_eq : Spec.runFixed σ ((List.finRange (2 ^ b.val)).mapM fun e ↦
        wotsPkFromStarts P.toList (starts (prunedIdx b e)) e.val) =
      List.ofFn fun e : Fin (2 ^ b.val) ↦ (leafVal (spongeView σ) P starts (prunedIdx b e)).toList := by
    have hmap : ∀ l : List (Fin (2 ^ b.val)),
        Spec.runFixed σ (l.mapM fun e ↦ wotsPkFromStarts P.toList (starts (prunedIdx b e)) e.val) =
        l.map fun e ↦ (leafVal (spongeView σ) P starts (prunedIdx b e)).toList := fun l ↦ by
      induction l with
      | nil => rfl
      | cons a rest ih =>
          simp only [List.mapM_cons, List.map_cons, Spec.runFixed_bind, Spec.runFixed_pure, ih]
          exact congrArg (· :: _) (runFixed_wotsPkFromStarts_eq σ P starts (prunedIdx b a))
    rw [hmap, List.ofFn_eq_map]
  rw [hleaves_eq]
  set kept := Spec.runFixed σ (merkle (treeNode P.toList) 0 b.val
    (List.ofFn fun e : Fin (2 ^ b.val) ↦ (leafVal (spongeView σ) P starts (prunedIdx b e)).toList))
  have hmer := runFixed_merkle_gen b σ P starts surr b.val 0
    (List.ofFn fun e : Fin (2 ^ b.val) ↦ (leafVal (spongeView σ) P starts (prunedIdx b e)).toList)
    le_rfl (by omega) (by simp)
    (fun k hk ↦ by
      simp only [List.getElem_ofFn, nodeVal_zero, Nat.zero_add, hk, ↓reduceDIte]
      rfl)
    b.val le_rfl (dvd_zero _)
  have htop : (kept.getD b.val []).getD 0 [] = (nodeVal b (spongeView σ) P starts surr b.val 0).toList := by
    have hb0 := (hmer.2 b.val le_rfl).2 0 (by simp)
    simpa using hb0
  rw [htop]
  set spineLvls := Spec.runFixed σ (spineFromSurr P.toList surr b.val
    (nodeVal b (spongeView σ) P starts surr b.val 0).toList (H - b.val))
  have hsp := runFixed_spineFromSurr_eq b σ P starts surr (H - b.val) b.val le_rfl
    (Nat.add_sub_of_le (Nat.le_of_lt_succ b.isLt))
  have hdl_len : kept.dropLast.length = b.val := by
    rw [List.length_dropLast, hmer.1, Nat.add_sub_cancel]
  have hlvls_ge (z : ℕ) (hbz : b.val ≤ z) (hzH : z ≤ H) :
      (kept.dropLast ++ spineLvls).getD z [] = spineLvls.getD (z - b.val) [] := by
    have hlt : z < (kept.dropLast ++ spineLvls).length := by
      rw [List.length_append, hdl_len, hsp.1]; omega
    have hlt' : z - b.val < spineLvls.length := by rw [hsp.1]; omega
    rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt',
      List.getElem_append_right (by omega)]
    simp [hdl_len]
  have hlvls_lt (z : ℕ) (hzb : z < b.val) :
      (kept.dropLast ++ spineLvls).getD z [] = kept.getD z [] := by
    have hlt : z < (kept.dropLast ++ spineLvls).length := by
      rw [List.length_append, hdl_len]; omega
    have hlt_dl : z < kept.dropLast.length := by omega
    have hlt_k : z < kept.length := by rw [hmer.1]; omega
    rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt_k,
      List.getElem_append_left hlt_dl, List.getElem_dropLast]
  refine ⟨?_, fun z hzc hzH k hkb hkb' ↦ ?_⟩
  · rw [hlvls_ge H (Nat.le_of_lt_succ b.isLt) le_rfl]
    have hH := (hsp.2 (H - b.val) le_rfl).1
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ b.isLt)] at hH
    exact hH
  · have hdrop : ((kept.dropLast ++ spineLvls).drop (min CACHED b.val)).getD (z - min CACHED b.val) [] =
        (kept.dropLast ++ spineLvls).getD z [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop,
        show min CACHED b.val + (z - min CACHED b.val) = z by omega, ← List.getD_eq_getElem?_getD]
    rw [hdrop]
    by_cases hzb : z < b.val
    · rw [hlvls_lt z hzb]
      have hz' := (hmer.2 z (le_of_lt hzb)).2 k (hkb hzb)
      simpa using hz'
    · have hbz : b.val ≤ z := by omega
      rw [hlvls_ge z hbz (le_of_lt hzH)]
      have hspz := hsp.2 (z - b.val) (by omega)
      rw [Nat.add_sub_of_le hbz] at hspz
      have hk2 : k < 2 := hkb' hbz
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · exact hspz.1
      · exact hspz.2 (by omega)

theorem runFixed_pathFromStarts_eq (b : Fin (H + 1)) (σ : Equiv.Perm KeccakState) (P : Word)
    (starts : Idx → Fin V → Word) (surr : Fin H → Word) (e : Idx) (he : e.val < 2 ^ b.val) :
    Spec.runFixed σ (pathFromStarts b P.toList
        (Spec.runFixed σ (treeFromStarts b P.toList starts surr)).2 starts e.val) =
      List.ofFn fun z : Fin H ↦ (honestPath b (spongeView σ) P starts surr e z).toList := by
  have htree := (runFixed_treeFromStarts_eq b σ P starts surr).2
  unfold pathFromStarts
  dsimp only
  rw [Spec.runFixed_bind, Spec.runFixed_bind, Spec.runFixed_pure]
  set c := min CACHED b.val
  have hcb : c ≤ b.val := Nat.min_le_right _ _
  have hcH : c ≤ H := le_trans hcb (Nat.le_of_lt_succ b.isLt)
  set first := e.val / 2 ^ c * 2 ^ c
  have hfirst_bound : first + 2 ^ c ≤ 2 ^ b.val := by
    have hdiv : 2 ^ b.val = 2 ^ (b.val - c) * 2 ^ c := by
      rw [← pow_add, Nat.sub_add_cancel hcb]
    have hq : e.val / 2 ^ c < 2 ^ (b.val - c) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact hdiv ▸ he
    have hq1 : e.val / 2 ^ c + 1 ≤ 2 ^ (b.val - c) := hq
    calc first + 2 ^ c = (e.val / 2 ^ c + 1) * 2 ^ c := by simp only [first]; ring
      _ ≤ 2 ^ (b.val - c) * 2 ^ c := Nat.mul_le_mul_right _ hq1
      _ = 2 ^ b.val := hdiv.symm
  have hfirst_lt_b (j : ℕ) (hj : j < 2 ^ c) : first + j < 2 ^ b.val := by omega
  have hfirst_lt_H (j : ℕ) (hj : j < 2 ^ c) : first + j < 2 ^ H :=
    lt_of_lt_of_le (hfirst_lt_b j hj) (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ b.isLt))
  have hleaves_eq : Spec.runFixed σ ((List.range (2 ^ c)).mapM fun j ↦
        if h : first + j < 2 ^ H then wotsPkFromStarts P.toList (starts ⟨first + j, h⟩) (first + j)
        else pure (List.replicate N 0)) =
      (List.range (2 ^ c)).map fun j ↦ (nodeVal b (spongeView σ) P starts surr 0 (first + j)).toList := by
    have hmap : ∀ l : List ℕ, (∀ j ∈ l, j < 2 ^ c) →
        Spec.runFixed σ (l.mapM fun j ↦
          if h : first + j < 2 ^ H then wotsPkFromStarts P.toList (starts ⟨first + j, h⟩) (first + j)
          else pure (List.replicate N 0)) =
        l.map fun j ↦ (nodeVal b (spongeView σ) P starts surr 0 (first + j)).toList := fun l ↦ by
      induction l with
      | nil => intro _; rfl
      | cons j rest ih =>
          intro hlt
          have hj := hlt j List.mem_cons_self
          have hfj_b := hfirst_lt_b j hj
          have hfj_H := hfirst_lt_H j hj
          simp only [List.mapM_cons, List.map_cons, Spec.runFixed_bind, Spec.runFixed_pure,
            hfj_H, ↓reduceDIte]
          refine congrArg₂ List.cons ?_ (ih fun j' hj' ↦ hlt j' (List.mem_cons_of_mem _ hj'))
          rw [nodeVal_zero]
          simp only [hfj_b, ↓reduceDIte]
          exact runFixed_wotsPkFromStarts_eq σ P starts ⟨first + j, hfj_H⟩
    exact hmap _ fun j hj ↦ List.mem_range.mp hj
  rw [hleaves_eq]
  have hmer := runFixed_merkle_gen b σ P starts surr c first
    ((List.range (2 ^ c)).map fun j ↦ (nodeVal b (spongeView σ) P starts surr 0 (first + j)).toList)
    hcb hfirst_bound (by simp) (fun k hk ↦ by simp) c le_rfl (dvd_mul_left _ _)
  apply List.ext_getElem
  · simp
  · intro z hz₁ hz₂
    have hzH : z < H := by rw [List.length_ofFn] at hz₂; exact hz₂
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, honestPath]
    split_ifs with hzc
    · have hpowc : 2 ^ c = 2 ^ (c - z) * 2 ^ z := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hzc)]
      have hfz : first / 2 ^ z = e.val / 2 ^ c * 2 ^ (c - z) := by
        simp only [first, hpowc, ← mul_assoc]
        exact Nat.mul_div_cancel _ (by positivity)
      have hdiv_e : e.val / 2 ^ z / 2 ^ (c - z) = e.val / 2 ^ c := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le (le_of_lt hzc)]
      have hle : first / 2 ^ z ≤ e.val / 2 ^ z := by
        rw [hfz, ← hdiv_e]
        exact Nat.div_mul_le_self _ _
      have hlt_top : e.val / 2 ^ z < first / 2 ^ z + 2 ^ (c - z) := by
        rw [hfz, ← hdiv_e]
        have := Nat.lt_div_mul_add (a := e.val / 2 ^ z) (b := 2 ^ (c - z)) (by positivity)
        omega
      have h2dvd : 2 ∣ 2 ^ (c - z) := dvd_pow_self 2 (by omega)
      have hxor_ge : first / 2 ^ z ≤ (e.val / 2 ^ z).xor 1 := by
        rw [nat_xor_one]
        have h2f : 2 ∣ first / 2 ^ z := by rw [hfz]; exact dvd_mul_of_dvd_right h2dvd _
        split_ifs <;> omega
      have hxor_sub : (e.val / 2 ^ z).xor 1 - first / 2 ^ z < 2 ^ (c - z) := by
        rw [nat_xor_one]
        have h2f : 2 ∣ first / 2 ^ z := by rw [hfz]; exact dvd_mul_of_dvd_right h2dvd _
        split_ifs <;> omega
      rw [(hmer.2 z (le_of_lt hzc)).2 _ hxor_sub, Nat.add_sub_of_le hxor_ge]
    · refine htree z (by omega) hzH _ ?_ ?_
      · intro hzb
        have hpow : 2 ^ b.val = 2 ^ (b.val - z) * 2 ^ z := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hzb)]
        have hq : e.val / 2 ^ z < 2 ^ (b.val - z) := by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact hpow ▸ he
        have hpos : 2 ≤ 2 ^ (b.val - z) := by
          have h1 : 1 ≤ b.val - z := by omega
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (b.val - z) := Nat.pow_le_pow_right (by decide) h1
        have heven : 2 ∣ 2 ^ (b.val - z) := dvd_pow_self 2 (by omega)
        rw [nat_xor_one]
        split_ifs <;> omega
      · intro hbz
        have hltz : e.val < 2 ^ z := lt_of_lt_of_le he (Nat.pow_le_pow_right (by decide) hbz)
        have hq0 : e.val / 2 ^ z = 0 := Nat.div_eq_of_lt hltz
        rw [hq0]; decide

/-- Pure sponge-backed Merkle climb from `leaf` up `steps` levels along `path`. -/
def climbWord (φ : Equiv.Perm (X × Z)) (P : Word) (leaf : Word) (e : Idx) (path : ℕ → Word) :
    ℕ → Word
  | 0 => leaf
  | z + 1 =>
      let cur := climbWord φ P leaf e path z
      let sib := path z
      let lr := if e.val / 2 ^ z % 2 = 0 then cur.toList ++ sib.toList else sib.toList ++ cur.toList
      H160 φ (treeInput P (z + 1) (e.val / 2 ^ (z + 1)) lr)

theorem climbWord_zero (φ : Equiv.Perm (X × Z)) (P : Word) (leaf : Word) (e : Idx) (path : ℕ → Word) :
    climbWord φ P leaf e path 0 = leaf := rfl

theorem climbWord_succ (φ : Equiv.Perm (X × Z)) (P : Word) (leaf : Word) (e : Idx) (path : ℕ → Word)
    (z : ℕ) :
    climbWord φ P leaf e path (z + 1) =
      let cur := climbWord φ P leaf e path z
      let sib := path z
      let lr := if e.val / 2 ^ z % 2 = 0 then cur.toList ++ sib.toList else sib.toList ++ cur.toList
      H160 φ (treeInput P (z + 1) (e.val / 2 ^ (z + 1)) lr) := rfl

attribute [irreducible] climbWord

theorem climbWord_honest (b : Fin (H + 1)) (φ : Equiv.Perm (X × Z)) (P : Word)
    (starts : Idx → Fin V → Word) (surr : Fin H → Word) (e : Idx) (he : e.val < 2 ^ b.val) :
    ∀ z, z ≤ H →
      climbWord φ P (leafVal φ P starts e) e
        (fun z ↦ nodeVal b φ P starts surr z ((e.val / 2 ^ z).xor 1)) z =
        nodeVal b φ P starts surr z (e.val / 2 ^ z)
  | 0, _ => by simp [climbWord_zero, nodeVal_zero, he]
  | z + 1, hz => by
      simp only [climbWord_succ, climbWord_honest b φ P starts surr e he z (by omega)]
      have hdiv : e.val / 2 ^ (z + 1) = e.val / 2 ^ z / 2 := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
      have hact : IsActiveNode b (z + 1) (e.val / 2 ^ (z + 1)) := by
        by_cases hzb : z + 1 ≤ b.val
        · left
          refine ⟨hzb, ?_⟩
          have hpow : 2 ^ b.val = 2 ^ (b.val - (z + 1)) * 2 ^ (z + 1) := by
            rw [← pow_add, Nat.sub_add_cancel hzb]
          rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact hpow ▸ he
        · right
          refine ⟨by omega, hz, ?_⟩
          exact Nat.div_eq_of_lt (lt_of_lt_of_le he (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [nat_xor_one, nodeVal_succ_active φ P starts surr hact, hdiv]
      split_ifs with hpar
      · have hL : e.val / 2 ^ z = 2 * (e.val / 2 ^ z / 2) := by omega
        rw [← hL]
      · have hL : e.val / 2 ^ z - 1 = 2 * (e.val / 2 ^ z / 2) := by omega
        have hR : e.val / 2 ^ z - 1 + 1 = e.val / 2 ^ z := by omega
        rw [← hL, hR]

theorem runFixed_climb_eq (σ : Equiv.Perm KeccakState) (P leaf : Word) (e : Idx)
    (sib : Fin H → Word) :
    Spec.runFixed σ (Spec.climb (treeNode P.toList) leaf.toList e.val
        (List.ofFn fun z : Fin H ↦ (sib z).toList)) =
      (climbWord (spongeView σ) P leaf e
        (fun z ↦ if h : z < H then sib ⟨z, h⟩ else Vector.replicate N 0) H).toList := by
  unfold Spec.climb
  have hgo : ∀ (k : ℕ) (hk : k ≤ H),
      Spec.runFixed σ (((List.ofFn fun z : Fin k ↦ (sib ⟨z.val, by omega⟩).toList).zipIdx).foldlM
        (fun value (sibling, z) ↦ treeNode P.toList (z + 1) (e.val / 2 ^ (z + 1))
          (if e.val / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value)) leaf.toList) =
        (climbWord (spongeView σ) P leaf e
          (fun z ↦ if h : z < H then sib ⟨z, h⟩ else Vector.replicate N 0) k).toList := fun k ↦ by
    induction k with
    | zero => intro _; simp [climbWord_zero, Spec.runFixed_pure]
    | succ k ih =>
        intro hk
        have hsplit : (List.ofFn fun z : Fin (k + 1) ↦ (sib ⟨z.val, by omega⟩).toList).zipIdx =
            (List.ofFn fun z : Fin k ↦ (sib ⟨z.val, by omega⟩).toList).zipIdx ++
              [((sib ⟨k, by omega⟩).toList, k)] := by
          rw [List.ofFn_succ', List.concat_eq_append, List.zipIdx_append]
          simp
        rw [hsplit, List.foldlM_append, Spec.runFixed_bind, ih (by omega)]
        simp only [List.foldlM_cons, List.foldlM_nil, Spec.runFixed_bind, Spec.runFixed_pure,
          treeNode, runFixed_th_eq_H160, climbWord_succ, show k < H by omega, ↓reduceDIte]
        rfl
  exact hgo H le_rfl

/-! ## Signature parsing and reassembly -/

theorem toNat_lt_256_pow (l : Bytes) : Spec.toNat l < 256 ^ l.length := by
  have hgo : ∀ (l : Bytes) (acc : ℕ),
      l.foldl (fun n (b : UInt8) ↦ 256 * n + b.toNat) acc < (acc + 1) * 256 ^ l.length := fun l ↦ by
    induction l with
    | nil => intro acc; simp
    | cons b rest ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons]
        have hb : b.toNat < 256 := b.toNat_lt
        calc rest.foldl (fun n (b : UInt8) ↦ 256 * n + b.toNat) (256 * acc + b.toNat)
            < (256 * acc + b.toNat + 1) * 256 ^ rest.length := ih _
          _ ≤ (256 * (acc + 1)) * 256 ^ rest.length := by
              exact Nat.mul_le_mul_right _ (by omega)
          _ = (acc + 1) * 256 ^ (rest.length + 1) := by ring
  simpa [Spec.toNat] using hgo l 0

theorem toNat_take4_lt (sig : Bytes) : Spec.toNat (sig.take 4) < 2 ^ H := by
  have h1 := toNat_lt_256_pow (sig.take 4)
  have h2 : (sig.take 4).length ≤ 4 := List.length_take_le 4 sig
  calc Spec.toNat (sig.take 4) < 256 ^ (sig.take 4).length := h1
    _ ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) h2
    _ = 2 ^ H := by decide

theorem be4_toNat_eq {l : Bytes} (hl : l.length = 4) : Spec.be 4 (Spec.toNat l) = l := by
  rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at hl
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  simp only [Spec.be, Spec.toNat, List.foldl_cons, List.foldl_nil,
    show (List.range 4).reverse = [3, 2, 1, 0] from rfl, List.map_cons, List.map_nil,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat'] <;> omega

theorem toNat_be4_eq {x : ℕ} (hx : x < 2 ^ H) : Spec.toNat (Spec.be 4 x) = x := by
  have hx' : x < 256 ^ 4 := by simpa [H] using hx
  simp only [Spec.be, Spec.toNat, show (List.range 4).reverse = [3, 2, 1, 0] from rfl,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
    Nat.toUInt8_eq, UInt8.toNat_ofNat']
  omega

/-- Parsed leaf index from a signature. -/
def sigIdx (sig : Bytes) : Idx := ⟨Spec.toNat (sig.take 4), toNat_take4_lt sig⟩

/-- Parsed randomizer `R` from a signature. -/
def sigRand (sig : Bytes) : Word :=
  Vector.ofFn fun j : Fin N ↦ ((sig.drop 4).take N).getD j.val 0

/-- Parsed `V` WOTS chain values from a signature. -/
def sigVals (sig : Bytes) : Fin V → Word :=
  fun i ↦ Vector.ofFn fun j : Fin N ↦ ((sig.drop (4 + N)).take (V * N)).getD (N * i.val + j.val) 0

/-- Parsed `H` Merkle siblings from a signature. -/
def sigPath (sig : Bytes) : Fin H → Word :=
  fun z ↦ Vector.ofFn fun j : Fin N ↦ (sig.drop (4 + N + V * N)).getD (N * z.val + j.val) 0

theorem sigRand_getElem (sig : Bytes) (j : ℕ) (hj : j < N) :
    (sigRand sig)[j]'hj = ((sig.drop 4).take N).getD j 0 := by
  unfold sigRand; exact Vector.getElem_ofFn _

theorem sigVals_getElem (sig : Bytes) (i : Fin V) (j : ℕ) (hj : j < N) :
    (sigVals sig i)[j]'hj = ((sig.drop (4 + N)).take (V * N)).getD (N * i.val + j) 0 := by
  unfold sigVals; exact Vector.getElem_ofFn _

theorem sigPath_getElem (sig : Bytes) (z : Fin H) (j : ℕ) (hj : j < N) :
    (sigPath sig z)[j]'hj = (sig.drop (4 + N + V * N)).getD (N * z.val + j) 0 := by
  unfold sigPath; exact Vector.getElem_ofFn _

attribute [irreducible] sigRand sigVals sigPath

theorem sigRand_toList {sig : Bytes} (h : sig.length = SIG) :
    (sigRand sig).toList = (sig.drop 4).take N := by
  have hlen : ((sig.drop 4).take N).length = N := by
    rw [List.length_take, List.length_drop, h]; rfl
  apply List.ext_getElem
  · rw [Vector.length_toList, hlen]
  · intro j hj₁ hj₂
    have hj : j < N := by rw [Vector.length_toList] at hj₁; exact hj₁
    rw [Vector.getElem_toList, sigRand_getElem sig j hj,
      List.getD_eq_getElem _ _ (by rw [hlen]; exact hj)]

theorem chunks_sigVals {sig : Bytes} (h : sig.length = SIG) :
    chunks ((sig.drop (4 + N)).take (V * N)) N = List.ofFn fun i : Fin V ↦ (sigVals sig i).toList := by
  have hlen : ((sig.drop (4 + N)).take (V * N)).length = V * N := by
    rw [List.length_take, List.length_drop, h]; rfl
  rw [chunks, Spec.Calls.toChunks_mul N (by decide) V _ hlen]
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    have hiV : i < V := by rw [List.length_ofFn] at hi₂; exact hi₂
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    apply List.ext_getElem
    · rw [List.length_take, List.length_drop, hlen, Vector.length_toList]
      simp only [N, V] at hiV ⊢; omega
    · intro j hj₁ hj₂
      have hjN : j < N := by rw [Vector.length_toList] at hj₂; exact hj₂
      rw [List.getElem_take, List.getElem_drop, Vector.getElem_toList,
        sigVals_getElem sig ⟨i, hiV⟩ j hjN,
        List.getD_eq_getElem _ _ (by rw [hlen]; simp only [N, V] at hiV hjN ⊢; omega)]
      simp only [Nat.mul_comm i N]

theorem chunks_sigPath {sig : Bytes} (h : sig.length = SIG) :
    chunks (sig.drop (4 + N + V * N)) N = List.ofFn fun z : Fin H ↦ (sigPath sig z).toList := by
  have hlen : (sig.drop (4 + N + V * N)).length = H * N := by
    rw [List.length_drop, h]; rfl
  rw [chunks, Spec.Calls.toChunks_mul N (by decide) H _ hlen]
  apply List.ext_getElem
  · simp
  · intro z hz₁ hz₂
    have hzH : z < H := by rw [List.length_ofFn] at hz₂; exact hz₂
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    apply List.ext_getElem
    · rw [List.length_take, List.length_drop, hlen, Vector.length_toList]
      simp only [N, H] at hzH ⊢; omega
    · intro j hj₁ hj₂
      have hjN : j < N := by rw [Vector.length_toList] at hj₂; exact hj₂
      rw [List.getElem_take, List.getElem_drop, Vector.getElem_toList,
        sigPath_getElem sig ⟨z, hzH⟩ j hjN,
        List.getD_eq_getElem _ _ (by rw [hlen]; simp only [N, H] at hzH hjN ⊢; omega)]
      simp only [Nat.mul_comm z N]

private theorem flatten_chunks_mul {k : ℕ} (l : Bytes) (hl : l.length = k * N) :
    (chunks l N).flatten = l := by
  induction k generalizing l with
  | zero =>
      have hnil : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      subst hnil
      rw [chunks, Spec.Calls.toChunks_mul N (by decide) 0 [] rfl]
      rfl
  | succ k ih =>
      have hdrop_len : (l.drop N).length = k * N := by
        rw [List.length_drop, hl, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
      have hsplit : chunks l N = l.take N :: chunks (l.drop N) N := by
        rw [chunks, chunks, Spec.Calls.toChunks_mul N (by decide) (k + 1) l hl,
          Spec.Calls.toChunks_mul N (by decide) k (l.drop N) hdrop_len]
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.zero_mul, List.drop_zero]
        congr 1
        refine List.map_congr_left fun i _ ↦ ?_
        simp only [Function.comp_apply, List.drop_drop, show i.succ * N = N + i * N by
          rw [Nat.succ_mul, Nat.add_comm]]
      rw [hsplit, List.flatten_cons, ih (l.drop N) hdrop_len, List.take_append_drop]

theorem sig_reassemble {sig : Bytes} (h : sig.length = SIG) :
    sig = be 4 (sigIdx sig).val ++ (sigRand sig).toList ++
      endsBytes (sigVals sig) ++ pathBytes (sigPath sig) := by
  have h1 : be 4 (sigIdx sig).val = sig.take 4 :=
    be4_toNat_eq (by rw [List.length_take, h]; rfl)
  have h2 : (sigRand sig).toList = (sig.drop 4).take N := sigRand_toList h
  have h3 : endsBytes (sigVals sig) = (sig.drop (4 + N)).take (V * N) := by
    have hch := chunks_sigVals h
    have hfl := congrArg List.flatten hch
    have hlen : ((sig.drop (4 + N)).take (V * N)).length = V * N := by
      rw [List.length_take, List.length_drop, h]; rfl
    exact hfl.symm.trans (flatten_chunks_mul _ hlen)
  have h4 : pathBytes (sigPath sig) = sig.drop (4 + N + V * N) := by
    have hch := chunks_sigPath h
    have hfl := congrArg List.flatten hch
    have hlen : (sig.drop (4 + N + V * N)).length = H * N := by
      rw [List.length_drop, h]; rfl
    exact hfl.symm.trans (flatten_chunks_mul _ hlen)
  rw [h1, h2, h3, h4]
  have ha : sig.take 4 ++ (sig.drop 4).take N ++ (sig.drop (4 + N)).take (V * N) ++
      sig.drop (4 + N + V * N) = sig := by
    have hd1 : sig.drop (4 + N + V * N) = (sig.drop (4 + N)).drop (V * N) :=
      (List.drop_drop (i := V * N) (j := 4 + N) (l := sig)).symm
    have hd2 : sig.drop (4 + N) = (sig.drop 4).drop N :=
      (List.drop_drop (i := N) (j := 4) (l := sig)).symm
    have hs1 : (sig.drop (4 + N)).take (V * N) ++ sig.drop (4 + N + V * N) = sig.drop (4 + N) := by
      rw [hd1, List.take_append_drop]
    have hs2 : (sig.drop 4).take N ++ sig.drop (4 + N) = sig.drop 4 := by
      rw [hd2, List.take_append_drop]
    rw [List.append_assoc, List.append_assoc, hs1, hs2, List.take_append_drop]
  exact ha.symm

/-! ## Soundness of `detachedSign` and `Spec.verify` -/

theorem randomizer_eq_some (σ : Equiv.Perm KeccakState) (P root : Word) (e : Idx) (m : Msg)
    (R0 attempts c : ℕ) {R : Bytes} {x : List ℕ}
    (h : Spec.runFixed σ (Spec.randomizer P.toList root.toList e.val m.toList R0 attempts c) =
      some (R, x)) :
    R.length = N ∧
    x = digitsOfWord (H160 (spongeView σ) (digitsInput R P.toList root.toList m.toList e.val)) ∧
    x.sum = T := by
  induction attempts generalizing c with
  | zero => simp [Spec.randomizer, Spec.runFixed_pure] at h
  | succ attempts ih =>
      simp only [Spec.randomizer, Spec.runFixed_bind, runFixed_digits_eq_H160] at h
      split_ifs at h with hsum
      · simp only [Spec.runFixed_pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨Spec.Calls.be_length N _, rfl, hsum⟩
      · exact ih (c + 1) h

theorem detachedSign_eq_some (b : Fin (H + 1)) {n : ℕ} (k : DetachedKey n)
    (σ : Equiv.Perm KeccakState) (u : Fin n) (e : Idx) (m : Msg) {sig : Bytes}
    (hsig : (detachedHonest b n k σ).sign u (e, m) = some sig) :
    e.val < 2 ^ b.val ∧
    ∃ R : Word,
      let φ := spongeView σ
      let x := digitsOfWord (H160 φ (digitsInput R.toList (k.1 u).toList
        (rootVal b φ (k.1 u) (k.2.1 u) (k.2.2.1 u)).toList m.toList e.val))
      x.sum = T ∧
      sig = be 4 e.val ++ R.toList ++
        endsBytes (fun i ↦ chainVal φ (k.1 u) (k.2.1 u) e i (x.getD i.val 0)) ++
        pathBytes (honestPath b φ (k.1 u) (k.2.1 u) (k.2.2.1 u) e) := by
  simp only [detachedHonest, detachedSign] at hsig
  by_cases hge : 2 ^ b.val ≤ e.val
  · simp [hge, Spec.runFixed_pure] at hsig
  have he : e.val < 2 ^ b.val := Nat.lt_of_not_ge hge
  simp only [hge, ↓reduceIte] at hsig
  rw [Spec.runFixed_bind] at hsig
  have hrt := (runFixed_treeFromStarts_eq b σ (k.1 u) (k.2.1 u) (k.2.2.1 u)).1
  rw [hrt] at hsig
  cases hr : Spec.runFixed σ (Spec.randomizer (k.1 u).toList
      (rootVal b (spongeView σ) (k.1 u) (k.2.1 u) (k.2.2.1 u)).toList
      e.val m.toList (toNat (k.2.2.2 u e m).toList) ATTEMPTS 0) with
  | none => rw [hr] at hsig; simp [Spec.runFixed_pure] at hsig
  | some p =>
      rcases p with ⟨Rb, x⟩
      rw [hr] at hsig
      obtain ⟨hRlen, hx_eq, hx_sum⟩ := randomizer_eq_some σ (k.1 u)
        (rootVal b (spongeView σ) (k.1 u) (k.2.1 u) (k.2.2.1 u)) e m _ ATTEMPTS 0 hr
      let R : Word := Vector.ofFn fun j : Fin N ↦ Rb.getD j.val 0
      have hRlist : R.toList = Rb := by
        apply List.ext_getElem
        · rw [Vector.length_toList, hRlen]
        · intro j hj₁ hj₂
          dsimp only [R]
          rw [Vector.getElem_toList, Vector.getElem_ofFn, List.getD_eq_getElem _ _ hj₂]
      refine ⟨he, R, ?_, ?_⟩
      · simpa [hRlist, ← hx_eq] using hx_sum
      · rw [Spec.runFixed_bind, Spec.runFixed_bind, Spec.runFixed_pure] at hsig
        simp only [Option.some.injEq] at hsig
        have hvals : Spec.runFixed σ (((List.ofFn fun i : Fin V ↦ (k.2.1 u e i).toList).zipIdx).mapM
            fun (start, i) ↦ chain (k.1 u).toList e.val i start 0 (x.getD i 0)) =
            List.ofFn fun i : Fin V ↦
              (chainVal (spongeView σ) (k.1 u) (k.2.1 u) e i (x.getD i.val 0)).toList :=
          runFixed_mapM_zipIdx_ofFn σ (fun i : Fin V ↦ (k.2.1 u e i).toList)
            (fun start i ↦ chain (k.1 u).toList e.val i start 0 (x.getD i 0))
            (fun i : Fin V ↦ (chainVal (spongeView σ) (k.1 u) (k.2.1 u) e i (x.getD i.val 0)).toList)
            (fun i ↦ runFixed_chain_eq σ (k.1 u) e.val i.val 0 (x.getD i.val 0) (k.2.1 u e i))
        rw [hvals, runFixed_pathFromStarts_eq b σ (k.1 u) (k.2.1 u) (k.2.2.1 u) e he] at hsig
        rw [← hsig, hRlist]
        simp only [hx_eq, endsBytes, pathBytes, wordsBytes]

private theorem verify_eq_true (σ : Equiv.Perm KeccakState) (P rt : Word) (m : Msg) (sig : Bytes)
    (hver : Spec.runFixed σ (Spec.verify (P.toList ++ rt.toList) m.toList sig) = true) :
    let φ := spongeView σ
    let e := sigIdx sig
    let R := sigRand sig
    let x := digitsOfWord (H160 φ (digitsInput R.toList P.toList rt.toList m.toList e.val))
    let ends := fun i : Fin V ↦ walkChain φ P e.val i.val (x.getD i.val 0) (3 - x.getD i.val 0) (sigVals sig i)
    let leaf := H160 φ (wotsPkInput P e.val (endsBytes ends))
    sig.length = SIG ∧
    x.sum = T ∧
    climbWord φ P leaf e
      (fun z ↦ if h : z < H then sigPath sig ⟨z, h⟩ else Vector.replicate N 0) H = rt := by
  unfold Spec.verify at hver
  have hpklen : (P.toList ++ rt.toList).length = 2 * N := by
    rw [List.length_append, Vector.length_toList, Vector.length_toList]; omega
  have hmlen : m.toList.length = MSG_LEN := Vector.length_toList
  have hsiglen : sig.length = SIG := by
    by_contra hne
    have hcond : (P.toList ++ rt.toList).length ≠ 2 * N ∨ m.toList.length ≠ MSG_LEN ∨
        sig.length ≠ SIG := Or.inr (Or.inr hne)
    simp only [hcond, ↓reduceIte, Spec.runFixed_pure] at hver
    exact absurd hver (by decide)
  have hcond : ¬((P.toList ++ rt.toList).length ≠ 2 * N ∨ m.toList.length ≠ MSG_LEN ∨
      sig.length ≠ SIG) := by omega
  simp only [hcond, ↓reduceIte] at hver
  have htakeP : (P.toList ++ rt.toList).take N = P.toList := by
    rw [List.take_append_of_le_length (by rw [Vector.length_toList]),
      List.take_of_length_le (by rw [Vector.length_toList])]
  have hdropRt : (P.toList ++ rt.toList).drop N = rt.toList := by
    rw [List.drop_append_of_le_length (by rw [Vector.length_toList]),
      List.drop_of_length_le (by rw [Vector.length_toList]), List.nil_append]
  rw [htakeP, hdropRt, Spec.runFixed_bind] at hver
  dsimp only [Spec.wotsPkFromSig] at hver
  rw [Spec.runFixed_bind, runFixed_digits_eq_H160, ← sigRand_toList hsiglen] at hver
  set x := digitsOfWord (H160 (spongeView σ) (digitsInput (sigRand sig).toList P.toList
    rt.toList m.toList (sigIdx sig).val))
  have hxsum : x.sum = T := by
    by_contra hne
    have hif : (digitsOfWord (H160 (spongeView σ) (digitsInput (sigRand sig).toList P.toList
        rt.toList m.toList (toNat (sig.take 4))))).sum ≠ T := hne
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hif h, Spec.runFixed_pure] at hver
    simp only [Spec.runFixed_pure] at hver
    exact absurd hver (by decide)
  have hxs' : (digitsOfWord (H160 (spongeView σ) (digitsInput (sigRand sig).toList P.toList
      rt.toList m.toList (toNat (sig.take 4))))).sum = T := hxsum
  simp only [hxs', ne_eq, not_true_eq_false, ↓reduceIte, Spec.runFixed_bind, Spec.runFixed_map,
    Spec.runFixed_pure] at hver
  rw [chunks_sigVals hsiglen] at hver
  have hends : Spec.runFixed σ (((List.ofFn fun i : Fin V ↦ (sigVals sig i).toList).zipIdx).mapM
      fun (value, i) ↦ chain P.toList (toNat (sig.take 4)) i value (x.getD i 0) (W - 1)) =
      List.ofFn fun i : Fin V ↦
        (walkChain (spongeView σ) P (sigIdx sig).val i.val (x.getD i.val 0)
          (3 - x.getD i.val 0) (sigVals sig i)).toList :=
    runFixed_mapM_zipIdx_ofFn σ (fun i : Fin V ↦ (sigVals sig i).toList)
      (fun value i ↦ chain P.toList (sigIdx sig).val i value (x.getD i 0) (W - 1))
      (fun i : Fin V ↦ (walkChain (spongeView σ) P (sigIdx sig).val i.val (x.getD i.val 0)
        (3 - x.getD i.val 0) (sigVals sig i)).toList)
      (fun i ↦ runFixed_chain_eq σ P (sigIdx sig).val i.val (x.getD i.val 0) 3 (sigVals sig i))
  have hends' : Spec.runFixed σ (((List.ofFn fun i : Fin V ↦ (sigVals sig i).toList).zipIdx).mapM
      fun p ↦ chain P.toList (toNat (sig.take 4)) p.2 p.1
        ((digitsOfWord (H160 (spongeView σ) (digitsInput (sigRand sig).toList P.toList
          rt.toList m.toList (toNat (sig.take 4))))).getD p.2 0) (W - 1)) =
      List.ofFn fun i : Fin V ↦
        (walkChain (spongeView σ) P (sigIdx sig).val i.val (x.getD i.val 0)
          (3 - x.getD i.val 0) (sigVals sig i)).toList := hends
  rw [hends', runFixed_th_eq_H160, chunks_sigPath hsiglen] at hver
  have hcl := runFixed_climb_eq σ P
    (H160 (spongeView σ) (wotsPkInput P (sigIdx sig).val
      (endsBytes fun i : Fin V ↦ walkChain (spongeView σ) P (sigIdx sig).val i.val
        (x.getD i.val 0) (3 - x.getD i.val 0) (sigVals sig i)))) (sigIdx sig) (sigPath sig)
  change (Spec.runFixed σ (climb (treeNode P.toList)
    (H160 (spongeView σ) (wotsPkInput P (sigIdx sig).val
      (endsBytes fun i : Fin V ↦ walkChain (spongeView σ) P (sigIdx sig).val i.val
        (x.getD i.val 0) (3 - x.getD i.val 0) (sigVals sig i)))).toList
    (sigIdx sig).val (List.ofFn fun z : Fin H ↦ (sigPath sig z).toList)) == rt.toList) = true at hver
  rw [hcl, beq_iff_eq] at hver
  refine ⟨hsiglen, hxsum, ?_⟩
  exact Vector.ext fun j hj ↦ by
    have := congrArg (fun l : Bytes ↦ l.getD j 0) hver
    rw [List.getD_eq_getElem _ _ (by rw [Vector.length_toList]; exact hj),
      List.getD_eq_getElem _ _ (by rw [Vector.length_toList]; exact hj),
      Vector.getElem_toList, Vector.getElem_toList] at this
    exact this

theorem detachedVerify_eq_true (b : Fin (H + 1)) {n : ℕ} (k : DetachedKey n)
    (σ : Equiv.Perm KeccakState) (u : Fin n) (m : Msg) (sig : Bytes)
    (hver : (detachedHonest b n k σ).verify u m sig = true) :
    let φ := spongeView σ
    let P := k.1 u
    let starts := k.2.1 u
    let surr := k.2.2.1 u
    let rt := rootVal b φ P starts surr
    let e := sigIdx sig
    let R := sigRand sig
    let x := digitsOfWord (H160 φ (digitsInput R.toList P.toList rt.toList m.toList e.val))
    let ends := fun i : Fin V ↦ walkChain φ P e.val i.val (x.getD i.val 0) (3 - x.getD i.val 0) (sigVals sig i)
    let leaf := H160 φ (wotsPkInput P e.val (endsBytes ends))
    sig.length = SIG ∧
    x.sum = T ∧
    climbWord φ P leaf e
      (fun z ↦ if h : z < H then sigPath sig ⟨z, h⟩ else Vector.replicate N 0) H = rt := by
  simp only [detachedHonest] at hver
  rw [(runFixed_treeFromStarts_eq b σ (k.1 u) (k.2.1 u) (k.2.2.1 u)).1] at hver
  exact verify_eq_true σ (k.1 u) (rootVal b (spongeView σ) (k.1 u) (k.2.1 u) (k.2.2.1 u)) m sig hver

/-! ## Verification-derived values and the 6 exhaustive forgery events -/

/-- The 80 verification digits computed from a forgery `(u, m, sig)` at pruning `b`. -/
def verDigits {n : ℕ} (b : Fin (H + 1)) (φ : Equiv.Perm (X × Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word) (o : Output n) : List ℕ :=
  let u := o.1.1
  let m := o.1.2.1
  let sig := o.1.2.2
  digitsOfWord (H160 φ (digitsInput (sigRand sig).toList (P u).toList
    (rootVal b φ (P u) (starts u) (surr u)).toList m.toList (sigIdx sig).val))

/-- The 80 WOTS chain endpoints computed during verification of `o` at pruning `b`. -/
def verEnds {n : ℕ} (b : Fin (H + 1)) (φ : Equiv.Perm (X × Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word) (o : Output n) : Fin V → Word :=
  let u := o.1.1
  let sig := o.1.2.2
  let e := sigIdx sig
  let x := verDigits b φ P starts surr o
  fun i ↦ walkChain φ (P u) e.val i.val (x.getD i.val 0) (3 - x.getD i.val 0) (sigVals sig i)

/-- The WOTS public key leaf computed during verification of `o` at pruning `b`. -/
def verLeaf {n : ℕ} (b : Fin (H + 1)) (φ : Equiv.Perm (X × Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word) (o : Output n) : Word :=
  H160 φ (wotsPkInput (P o.1.1) (sigIdx o.1.2.2).val (endsBytes (verEnds b φ P starts surr o)))

/-- The Merkle climb value at height `z` during verification of `o` at pruning `b`. -/
def verClimb {n : ℕ} (b : Fin (H + 1)) (φ : Equiv.Perm (X × Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word) (o : Output n) (z : ℕ) : Word :=
  climbWord φ (P o.1.1) (verLeaf b φ P starts surr o) (sigIdx o.1.2.2)
    (fun k ↦ if h : k < H then sigPath o.1.2.2 ⟨k, h⟩ else Vector.replicate N 0) z

/-- Case 1: 1-block `TREE` second preimage computed during verification of `o` against an active
static Merkle node. -/
def TreeCollision {n : ℕ} (b : Fin (H + 1)) (φ : Equiv.Perm (X × Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word) (o : Output n) : Prop :=
  let u := o.1.1
  let e := sigIdx o.1.2.2
  ∃ (z : Fin H),
    let j := e.val / 2 ^ (z.val + 1)
    let cur := verClimb b φ P starts surr o z.val
    let sib := sigPath o.1.2.2 z
    let l : Word := if e.val / 2 ^ z.val % 2 = 0 then cur else sib
    let r : Word := if e.val / 2 ^ z.val % 2 = 0 then sib else cur
    IsActiveNode b (z.val + 1) j ∧
    (l, r) ≠ (nodeVal b φ (P u) (starts u) (surr u) z.val (2 * j),
              nodeVal b φ (P u) (starts u) (surr u) z.val (2 * j + 1)) ∧
    H160 φ (treeInput (P u) (z.val + 1) j (l.toList ++ r.toList)) =
      nodeVal b φ (P u) (starts u) (surr u) (z.val + 1) j

/-- Case 2: 13-block `WOTS_PK` second preimage computed during verification of `o` against an active
static WOTS leaf (`e < 2^b`). -/
def LeafCollision {n : ℕ} (b : Fin (H + 1)) (φ : Equiv.Perm (X × Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word) (o : Output n) : Prop :=
  let u := o.1.1
  let e := sigIdx o.1.2.2
  let ends := verEnds b φ P starts surr o
  e.val < 2 ^ b.val ∧
  ends ≠ (fun i ↦ chainVal φ (P u) (starts u) e i 3) ∧
  H160 φ (wotsPkInput (P u) e.val (endsBytes ends)) = leafVal φ (P u) (starts u) e

/-- Case 3: 1-block `CHAIN` second preimage computed during verification of `o` against an active
static chain value `chainVal u e i (j+1)` (`e < 2^b`). -/
def ChainCollision {n : ℕ} (b : Fin (H + 1)) (φ : Equiv.Perm (X × Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word) (o : Output n) : Prop :=
  let u := o.1.1
  let sig := o.1.2.2
  let e := sigIdx sig
  let x := verDigits b φ P starts surr o
  e.val < 2 ^ b.val ∧
  ∃ (i : Fin V) (j : Fin 3),
    x.getD i.val 0 ≤ j.val ∧
    let w := walkChain φ (P u) e.val i.val (x.getD i.val 0) (j.val - x.getD i.val 0) (sigVals sig i)
    w ≠ chainVal φ (P u) (starts u) e i j.val ∧
    chainStep φ (P u) e.val i.val j.val w = chainVal φ (P u) (starts u) e i (j.val + 1)

/-- Case 4: the forged signature outputs an active hidden chain value `chainVal u* e* i d`
(`e* < 2^b`, `d < 3`) strictly below the digit opened at `(u*, e*, i)` (or at an unsigned active
leaf `(u*, e*)`). -/
def UnopenedChainHit {n : ℕ} (b : Fin (H + 1)) (φ : Equiv.Perm (X × Z)) (k : DetachedKey n)
    (o : Output n) : Prop :=
  let u := o.1.1
  let e := sigIdx o.1.2.2
  e.val < 2 ^ b.val ∧
  ∃ (i : Fin V) (d : Fin 3),
    sigVals o.1.2.2 i = chainVal φ (k.1 u) (k.2.1 u) e i d.val ∧
    ∀ entry ∈ o.2, entry.1.1 = u → entry.1.2.1 = e → ∀ sig_s, entry.2 = some sig_s →
      d.val < (digitsOfWord (H160 φ (digitsInput (sigRand sig_s).toList (k.1 u).toList
        (rootVal b φ (k.1 u) (k.2.1 u) (k.2.2.1 u)).toList entry.1.2.2.toList e.val))).getD i.val 0

/-- Case 5: at a signed leaf `(u*, e*)`, distinct `(m*, R*) ≠ (m_s, R_s)` collide under `DIGITS`. -/
def DigitsCollision {n : ℕ} (b : Fin (H + 1)) (φ : Equiv.Perm (X × Z)) (k : DetachedKey n)
    (o : Output n) : Prop :=
  let u := o.1.1
  let m := o.1.2.1
  let sig := o.1.2.2
  let e := sigIdx sig
  let R := sigRand sig
  let rt := rootVal b φ (k.1 u) (k.2.1 u) (k.2.2.1 u)
  ∃ entry ∈ o.2, entry.1.1 = u ∧ entry.1.2.1 = e ∧
    ∃ sig_s, entry.2 = some sig_s ∧
      (m, R) ≠ (entry.1.2.2, sigRand sig_s) ∧
      H160 φ (digitsInput R.toList (k.1 u).toList rt.toList m.toList e.val) =
        H160 φ (digitsInput (sigRand sig_s).toList (k.1 u).toList rt.toList entry.1.2.2.toList e.val)

/-- Case 6 (pruned trees `b < H` only): forged leaf index `e ≥ 2^b` climbs to the random
surrogate sibling `surr u z₀` at `z₀ = Nat.log 2 e` (`b ≤ z₀ < H`, `e / 2^z₀ = 1`). -/
def SurrogateHit {n : ℕ} (b : Fin (H + 1)) (φ : Equiv.Perm (X × Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word) (o : Output n) : Prop :=
  let u := o.1.1
  let e := sigIdx o.1.2.2
  2 ^ b.val ≤ e.val ∧
  ∃ (z₀ : Fin H),
    b.val ≤ z₀.val ∧
    e.val / 2 ^ z₀.val = 1 ∧
    verClimb b φ P starts surr o z₀.val = surr u z₀

/-! ## Pure combinatorial step lemmas -/

private theorem walkChain_eq_or_collision (φ : Equiv.Perm (X × Z)) (P : Word)
    (starts : Idx → Fin V → Word) (e : Idx) (i : Fin V) (d : ℕ) (hd : d ≤ 3) (w : Word)
    (hend : walkChain φ P e.val i.val d (3 - d) w = chainVal φ P starts e i 3) :
    w = chainVal φ P starts e i d ∨
    ∃ j : Fin 3, d ≤ j.val ∧
      walkChain φ P e.val i.val d (j.val - d) w ≠ chainVal φ P starts e i j.val ∧
      chainStep φ P e.val i.val j.val (walkChain φ P e.val i.val d (j.val - d) w) =
        chainVal φ P starts e i (j.val + 1) := by
  have hgo : ∀ (k : ℕ) (hk : d + k ≤ 3),
      walkChain φ P e.val i.val d k w = chainVal φ P starts e i (d + k) →
      w = chainVal φ P starts e i d ∨
      ∃ j : Fin 3, d ≤ j.val ∧
        walkChain φ P e.val i.val d (j.val - d) w ≠ chainVal φ P starts e i j.val ∧
        chainStep φ P e.val i.val j.val (walkChain φ P e.val i.val d (j.val - d) w) =
          chainVal φ P starts e i (j.val + 1) := fun k ↦ by
    induction k with
    | zero => intro _ h; exact Or.inl (by simpa [walkChain] using h)
    | succ k ih =>
        intro hk h
        by_cases hmid : walkChain φ P e.val i.val d k w = chainVal φ P starts e i (d + k)
        · exact ih (by omega) hmid
        · right
          refine ⟨⟨d + k, by omega⟩, Nat.le_add_right d k, ?_, ?_⟩
          · simpa only [Nat.add_sub_cancel_left] using hmid
          · simpa only [Nat.add_sub_cancel_left, walkChain, chainVal_succ, Nat.add_assoc] using h
  exact hgo (3 - d) (by omega) (by simpa [Nat.add_sub_of_le hd] using hend)

private theorem climbWord_descend {n : ℕ} (b : Fin (H + 1)) (φ : Equiv.Perm (X × Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (o : Output n) (lo : ℕ) (hlo : lo ≤ H)
    (hact : ∀ z, lo ≤ z → z < H → IsActiveNode b (z + 1) ((sigIdx o.1.2.2).val / 2 ^ (z + 1))) :
    ∀ (z : ℕ), lo ≤ z → z ≤ H →
      verClimb b φ P starts surr o z =
        nodeVal b φ (P o.1.1) (starts o.1.1) (surr o.1.1) z ((sigIdx o.1.2.2).val / 2 ^ z) →
      (verClimb b φ P starts surr o lo =
          nodeVal b φ (P o.1.1) (starts o.1.1) (surr o.1.1) lo ((sigIdx o.1.2.2).val / 2 ^ lo) ∧
        ∀ k, lo ≤ k → k < z →
          (if h : k < H then sigPath o.1.2.2 ⟨k, h⟩ else Vector.replicate N 0) =
            nodeVal b φ (P o.1.1) (starts o.1.1) (surr o.1.1) k (((sigIdx o.1.2.2).val / 2 ^ k).xor 1)) ∨
      TreeCollision b φ P starts surr o := fun z ↦ by
  set u := o.1.1
  set e := sigIdx o.1.2.2
  set leaf := verLeaf b φ P starts surr o
  set path : ℕ → Word := fun k ↦ if h : k < H then sigPath o.1.2.2 ⟨k, h⟩ else Vector.replicate N 0
  induction z with
  | zero =>
      intro hlo0 _ h
      have hlo_eq : lo = 0 := by omega
      subst hlo_eq
      exact Or.inl ⟨h, fun k _ hk ↦ absurd hk (Nat.not_lt_zero k)⟩
  | succ z ih =>
      intro hloz hz h
      by_cases hbase : lo = z + 1
      · subst hbase
        exact Or.inl ⟨h, fun k hk1 hk2 ↦ by omega⟩
      have hlo_le : lo ≤ z := by omega
      change climbWord φ (P u) leaf e path (z + 1) = _ at h
      rw [climbWord_succ] at h
      set j := e.val / 2 ^ (z + 1)
      have hxor : (e.val / 2 ^ z).xor 1 =
          if e.val / 2 ^ z % 2 = 0 then e.val / 2 ^ z + 1 else e.val / 2 ^ z - 1 :=
        nat_xor_one (e.val / 2 ^ z)
      have hdiv : j = e.val / 2 ^ z / 2 := by simp only [j, pow_succ, ← Nat.div_div_eq_div_mul]
      set cur := climbWord φ (P u) leaf e path z
      set sib := path z
      let l : Word := if e.val / 2 ^ z % 2 = 0 then cur else sib
      let r : Word := if e.val / 2 ^ z % 2 = 0 then sib else cur
      by_cases hpair : (l, r) = (nodeVal b φ (P u) (starts u) (surr u) z (2 * j),
                                 nodeVal b φ (P u) (starts u) (surr u) z (2 * j + 1))
      · have hcur : cur = nodeVal b φ (P u) (starts u) (surr u) z (e.val / 2 ^ z) := by
          have hl := congrArg Prod.fst hpair
          have hr := congrArg Prod.snd hpair
          dsimp only [l, r] at hl hr
          split_ifs at hl hr with hpar
          · rw [show e.val / 2 ^ z = 2 * j by omega]; exact hl
          · rw [show e.val / 2 ^ z = 2 * j + 1 by omega]; exact hr
        have hsib : sib = nodeVal b φ (P u) (starts u) (surr u) z ((e.val / 2 ^ z).xor 1) := by
          have hl := congrArg Prod.fst hpair
          have hr := congrArg Prod.snd hpair
          dsimp only [l, r] at hl hr
          rw [hxor]
          split_ifs at hl hr ⊢ with hpar
          · rw [show e.val / 2 ^ z + 1 = 2 * j + 1 by omega]; exact hr
          · rw [show e.val / 2 ^ z - 1 = 2 * j by omega]; exact hl
        rcases ih hlo_le (by omega) hcur with ⟨hbot, hpath⟩ | hcoll
        · left
          refine ⟨hbot, fun k hlk hkz ↦ ?_⟩
          by_cases hkz' : k < z
          · exact hpath k hlk hkz'
          · have hkeq : k = z := by omega
            subst hkeq; exact hsib
        · exact Or.inr hcoll
      · right
        have hzlt : z < H := by omega
        have hsib_eq : sib = sigPath o.1.2.2 ⟨z, hzlt⟩ := by
          simp only [sib, path, hzlt, ↓reduceDIte]
        refine ⟨⟨z, hzlt⟩, hact z hlo_le hzlt, ?_, ?_⟩
        · simpa only [l, r, cur, verClimb, hsib_eq] using hpair
        · have hlr : l.toList ++ r.toList =
              if e.val / 2 ^ z % 2 = 0 then cur.toList ++ sib.toList else sib.toList ++ cur.toList := by
            dsimp only [l, r]; split_ifs <;> rfl
          change H160 φ (treeInput (P u) (z + 1) j _) = _
          rw [← hsib_eq]
          change H160 φ (treeInput (P u) (z + 1) j (l.toList ++ r.toList)) = _
          rw [hlr]
          exact h

private theorem exists_lt_of_same_sum {a b : List ℕ} (ha : a.length = V) (hb : b.length = V)
    (hsum : a.sum = b.sum) (hne : a ≠ b) :
    ∃ i : Fin V, a.getD i.val 0 < b.getD i.val 0 := by
  by_contra h
  push Not at h
  have hge : ∀ i (hi : i < V), b[i]'(by omega) ≤ a[i]'(by omega) := fun i hi ↦ by
    have h1 := h ⟨i, hi⟩
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h1
    exact h1
  have hall : ∀ (l₁ l₂ : List ℕ), l₁.length = l₂.length →
      (∀ i (hi₁ : i < l₁.length) (hi₂ : i < l₂.length), l₂[i]'hi₂ ≤ l₁[i]'hi₁) →
      l₁.sum = l₂.sum → l₁ = l₂ := fun l₁ ↦ by
    induction l₁ with
    | nil => intro l₂ hl _ _; cases l₂ <;> simp_all
    | cons x xs ih =>
        intro l₂ hl hle hs
        cases l₂ with
        | nil => simp at hl
        | cons y ys =>
            have h0 : y ≤ x := hle 0 (by simp) (by simp)
            have hrest : ∀ i (hi₁ : i < xs.length) (hi₂ : i < ys.length), ys[i]'hi₂ ≤ xs[i]'hi₁ :=
              fun i hi₁ hi₂ ↦ hle (i + 1) (by simp; omega) (by simp; omega)
            have hsum_ge : ∀ (u v : List ℕ), u.length = v.length →
                (∀ i (hi₁ : i < u.length) (hi₂ : i < v.length), v[i]'hi₂ ≤ u[i]'hi₁) →
                v.sum ≤ u.sum := fun u ↦ by
              induction u with
              | nil => intro v hv _; cases v <;> simp_all
              | cons p ps ihu =>
                  intro v hv hpv
                  cases v with
                  | nil => simp at hv
                  | cons q qs =>
                      simp only [List.sum_cons]
                      exact Nat.add_le_add (hpv 0 (by simp) (by simp))
                        (ihu qs (by simpa using hv) fun i hi₁ hi₂ ↦
                          hpv (i + 1) (by simp; omega) (by simp; omega))
            have htail_ge := hsum_ge xs ys (by simpa using hl) hrest
            simp only [List.sum_cons] at hs
            have hxy : x = y := by omega
            have htail_sum : xs.sum = ys.sum := by omega
            rw [hxy, ih ys (by simpa using hl) hrest htail_sum]
  exact hne (hall a b (by omega) (fun i hi₁ hi₂ ↦ hge i (by omega)) hsum)

private theorem exists_lt_three_of_sum_T {x : List ℕ} (hlen : x.length = V) (hsum : x.sum = T) :
    ∃ i : Fin V, x.getD i.val 0 < 3 := by
  by_contra h
  push Not at h
  have hge : ∀ i (hi : i < x.length), 3 ≤ x[i]'hi := fun i hi ↦ by
    have h1 := h ⟨i, by omega⟩
    rw [List.getD_eq_getElem _ _ hi] at h1
    exact h1
  have hsum_ge : ∀ l : List ℕ, (∀ i (hi : i < l.length), 3 ≤ l[i]'hi) → 3 * l.length ≤ l.sum := fun l ↦ by
    induction l with
    | nil => intro _; simp
    | cons a ls ih =>
        intro ha
        have h0 : 3 ≤ a := ha 0 (by simp)
        have ht := ih fun i hi ↦ ha (i + 1) (by simp; omega)
        simp only [List.length_cons, List.sum_cons]
        omega
  have hbound := hsum_ge x hge
  rw [hlen, hsum] at hbound
  simp only [V, T] at hbound
  omega

/-! ## Main exhaustive classification theorem -/

/-- **Exhaustive 6-case classification** of any winning output on the detached world at pruning `b`:
every valid, fresh, no-reuse strong forgery implies one of the 6 explicit bad events. -/
theorem classify_detached_win (b : Fin (H + 1)) {n : ℕ} (k : DetachedKey n)
    (σ : Equiv.Perm KeccakState) (o : Output n)
    (hlog : ∀ entry ∈ o.2, entry.2 = (detachedHonest b n k σ).sign entry.1.1 entry.1.2)
    (hwin : Wins (detachedHonest b n k σ) o) :
    TreeCollision b (spongeView σ) k.1 k.2.1 k.2.2.1 o ∨
    LeafCollision b (spongeView σ) k.1 k.2.1 k.2.2.1 o ∨
    ChainCollision b (spongeView σ) k.1 k.2.1 k.2.2.1 o ∨
    UnopenedChainHit b (spongeView σ) k o ∨
    DigitsCollision b (spongeView σ) k o ∨
    SurrogateHit b (spongeView σ) k.1 k.2.1 k.2.2.1 o := by
  rcases o with ⟨⟨u, m, sig⟩, log⟩
  obtain ⟨hver, hnodup, hfresh⟩ := hwin
  obtain ⟨hsiglen, hxsum, hclimb⟩ := detachedVerify_eq_true b k σ u m sig hver
  set φ := spongeView σ
  set P := k.1 u
  set starts := k.2.1 u
  set surr := k.2.2.1 u
  set rt := rootVal b φ P starts surr
  set e := sigIdx sig
  set R := sigRand sig
  set x := digitsOfWord (H160 φ (digitsInput R.toList P.toList rt.toList m.toList e.val))
  set ends := fun i : Fin V ↦
    walkChain φ P e.val i.val (x.getD i.val 0) (3 - x.getD i.val 0) (sigVals sig i)
  set leaf := H160 φ (wotsPkInput P e.val (endsBytes ends))
  have hclimb' : verClimb b φ k.1 k.2.1 k.2.2.1 ⟨⟨u, m, sig⟩, log⟩ H =
      nodeVal b φ P starts surr H (e.val / 2 ^ H) := by
    have he0 : e.val / 2 ^ H = 0 := Nat.div_eq_of_lt e.isLt
    rw [he0]
    exact hclimb
  by_cases he : e.val < 2 ^ b.val
  · -- Active leaf `e < 2^b`: climb all the way down to level 0
    have hact0 : ∀ z, 0 ≤ z → z < H → IsActiveNode b (z + 1) (e.val / 2 ^ (z + 1)) := by
      intro z _ hzH
      by_cases hzb : z + 1 ≤ b.val
      · left
        refine ⟨hzb, ?_⟩
        have hpow : 2 ^ b.val = 2 ^ (b.val - (z + 1)) * 2 ^ (z + 1) := by
          rw [← pow_add, Nat.sub_add_cancel hzb]
        rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact hpow ▸ he
      · right
        refine ⟨by omega, by omega, ?_⟩
        exact Nat.div_eq_of_lt (lt_of_lt_of_le he (Nat.pow_le_pow_right (by decide) (by omega)))
    rcases climbWord_descend b φ k.1 k.2.1 k.2.2.1 ⟨⟨u, m, sig⟩, log⟩ 0 (Nat.zero_le H) hact0 H
        (Nat.zero_le H) le_rfl hclimb' with ⟨hleaf0, hpath⟩ | htree
    · have hleaf : verLeaf b φ k.1 k.2.1 k.2.2.1 ⟨⟨u, m, sig⟩, log⟩ = leafVal φ P starts e := by
        rw [verClimb, climbWord_zero, pow_zero, Nat.div_one, nodeVal_zero] at hleaf0
        have he' : (sigIdx sig).val < 2 ^ b.val := he
        simp only [he', ↓reduceDIte] at hleaf0
        exact hleaf0
      -- Step 2: leaf collision or equal WOTS endpoints
      by_cases hends : ends = (fun i ↦ chainVal φ P starts e i 3)
      · -- Step 3: chain collision or every forged chain value equals `chainVal u e i (x[i])`
        by_cases hvals : ∀ i : Fin V, sigVals sig i = chainVal φ P starts e i (x.getD i.val 0)
        · -- Step 4: check whether `(u, e)` was signed with `some sig_s` in `log`
          by_cases hsigned : ∃ entry ∈ log, entry.1.1 = u ∧ entry.1.2.1 = e ∧ ∃ sig_s, entry.2 = some sig_s
          · obtain ⟨entry, hmem, hu_eq, he_eq, sig_s, hsig_s⟩ := hsigned
            have hsign_eq : (detachedHonest b n k σ).sign u (e, entry.1.2.2) = some sig_s := by
              have := hlog entry hmem
              rw [← hu_eq, ← he_eq]
              exact this.symm.trans hsig_s
            obtain ⟨_, R_s, hx_s_sum, hsig_s_eq⟩ :=
              detachedSign_eq_some b k σ u e entry.1.2.2 hsign_eq
            have hsig_s_len : sig_s.length = SIG := by
              rw [hsig_s_eq]
              simp only [List.length_append, Spec.Calls.be_length, Vector.length_toList,
                wordsBytes_length, SIG]
            have hR_s_eq : sigRand sig_s = R_s := by
              apply Vector.ext; intro j hj
              have h1 := sigRand_toList hsig_s_len
              have h2 : (sig_s.drop 4).take N = R_s.toList := by
                rw [hsig_s_eq, List.append_assoc, List.append_assoc]
                have hbe : (be 4 e.val).length = 4 := Spec.Calls.be_length 4 e.val
                rw [List.drop_append_of_le_length (le_of_eq hbe.symm), List.drop_of_length_le (le_of_eq hbe),
                  List.nil_append, List.take_append_of_le_length (by rw [Vector.length_toList]),
                  List.take_of_length_le (by rw [Vector.length_toList])]
              have h3 := congrArg (fun l : Bytes ↦ l.getD j 0) (h1.trans h2)
              rw [List.getD_eq_getElem _ _ (by rw [Vector.length_toList]; exact hj),
                List.getD_eq_getElem _ _ (by rw [Vector.length_toList]; exact hj),
                Vector.getElem_toList, Vector.getElem_toList] at h3
              exact h3
            set x_s := digitsOfWord (H160 φ (digitsInput R_s.toList P.toList rt.toList entry.1.2.2.toList e.val))
            by_cases hx_eq : x = x_s
            · -- Step 5: same digits ⇒ `(m, R) ≠ (m_s, R_s)` ⇒ `DigitsCollision`!
              have hne_mr : (m, R) ≠ (entry.1.2.2, R_s) := by
                intro hmr
                have hm_eq : m = entry.1.2.2 := congrArg Prod.fst hmr
                have hR_eq : R = R_s := congrArg Prod.snd hmr
                have hpath_eq : sigPath sig = honestPath b φ P starts surr e := by
                  funext z
                  have hz := hpath z.val (Nat.zero_le _) z.isLt
                  simp only [z.isLt, ↓reduceDIte] at hz
                  exact hz
                have hvals_eq : sigVals sig = fun i ↦ chainVal φ P starts e i (x_s.getD i.val 0) := by
                  funext i
                  rw [hvals i, hx_eq]
                have hsig_eq : sig = sig_s := by
                  have hR_eq' : sigRand sig = R_s := hR_eq
                  rw [sig_reassemble hsiglen, hsig_s_eq, hR_eq', hvals_eq, hpath_eq]
                exact hfresh ⟨entry, hmem, hu_eq, hm_eq.symm, hsig_s.trans (congrArg some hsig_eq.symm)⟩
              have hH_eq : H160 φ (digitsInput R.toList P.toList rt.toList m.toList e.val) =
                  H160 φ (digitsInput R_s.toList P.toList rt.toList entry.1.2.2.toList e.val) :=
                digitsOfWord_injective hx_eq
              exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
                ⟨entry, hmem, hu_eq, he_eq, sig_s, hsig_s, by rwa [hR_s_eq], by rwa [hR_s_eq]⟩
            · -- Distinct digits with equal sum `T` ⇒ ∃ i, `x[i] < x_s[i] ≤ 3` ⇒ `UnopenedChainHit`!
              obtain ⟨i, hi⟩ := exists_lt_of_same_sum (digitsOfWord_length _) (digitsOfWord_length _)
                (hxsum.trans hx_s_sum.symm) hx_eq
              have hxi_lt3 : x.getD i.val 0 < 3 := by
                have hi' : x.getD i.val 0 < x_s.getD i.val 0 := hi
                have hxs_lt4 : x_s.getD i.val 0 < 4 := digitsOfWord_getD_lt _ i.isLt
                omega
              refine Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨he, i, ⟨x.getD i.val 0, hxi_lt3⟩, hvals i, ?_⟩
              -- By `NoTargetIndexReused`, any other entry in `log` for `(u, e)` is THIS entry!
              intro entry' hmem' hu' he' sig_s' hsig_s'
              have hsame : entry' = entry := by
                have huniq : ∀ l : Log n,
                    ((l.filter fun a ↦ a.1.1 = u).map fun a ↦ a.1.2.1).Nodup →
                    ∀ a b, a ∈ l → b ∈ l → a.1.1 = u → b.1.1 = u → a.1.2.1 = b.1.2.1 → a = b := fun l ↦ by
                  induction l with
                  | nil => intro _ _ _ ha; cases ha
                  | cons hd tl ih =>
                      intro hnd a b ha hb hau hbu hab
                      simp only [List.mem_cons] at ha hb
                      by_cases hhd : hd.1.1 = u
                      · simp only [List.filter_cons, hhd, decide_true, ↓reduceIte, List.map_cons,
                          List.nodup_cons] at hnd
                        rcases ha with rfl | ha <;> rcases hb with rfl | hb
                        · rfl
                        · exfalso
                          apply hnd.1
                          rw [hab]
                          exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, by simp [hbu]⟩, rfl⟩
                        · exfalso
                          apply hnd.1
                          rw [← hab]
                          exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, by simp [hau]⟩, rfl⟩
                        · exact ih hnd.2 a b ha hb hau hbu hab
                      · simp only [List.filter_cons, hhd, decide_false, Bool.false_eq_true, ↓reduceIte] at hnd
                        rcases ha with rfl | ha
                        · exact absurd hau hhd
                        · rcases hb with rfl | hb
                          · exact absurd hbu hhd
                          · exact ih hnd a b ha hb hau hbu hab
                exact huniq log hnodup entry' entry hmem' hmem hu' hu_eq (he'.trans he_eq.symm)
              subst hsame
              have hsig_eq : sig_s' = sig_s := Option.some.inj (hsig_s'.symm.trans hsig_s)
              subst hsig_eq
              simpa only [hR_s_eq] using hi
          · -- Unsigned active leaf `(u, e)`: ∃ i, `x[i] < 3` ⇒ `UnopenedChainHit`!
            obtain ⟨i, hi⟩ := exists_lt_three_of_sum_T (digitsOfWord_length _) hxsum
            refine Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨he, i, ⟨x.getD i.val 0, hi⟩, hvals i, ?_⟩
            intro entry hmem hu' he' sig_s hsig_s
            exact absurd ⟨entry, hmem, hu', he', sig_s, hsig_s⟩ hsigned
        · -- Some chain `i` fails `sigVals sig i = chainVal u e i (x[i])` ⇒ `ChainCollision`!
          push Not at hvals
          obtain ⟨i, hi⟩ := hvals
          have hxi_le3 : x.getD i.val 0 ≤ 3 := by
            have hlt4 : x.getD i.val 0 < 4 := digitsOfWord_getD_lt _ i.isLt
            omega
          have hend_i : walkChain φ P e.val i.val (x.getD i.val 0) (3 - x.getD i.val 0) (sigVals sig i) =
              chainVal φ P starts e i 3 := congrFun hends i
          rcases walkChain_eq_or_collision φ P starts e i (x.getD i.val 0) hxi_le3 (sigVals sig i) hend_i with
            heq | ⟨j, hle, hne, hstep⟩
          · exact absurd heq hi
          · exact Or.inr <| Or.inr <| Or.inl ⟨he, i, j, hle, hne, hstep⟩
      · exact Or.inr <| Or.inl ⟨he, hends, hleaf⟩
    · exact Or.inl htree
  · -- Pruned-away leaf `e ≥ 2^b`: climb down the spine from `H` to `z₀ = Nat.log 2 e`
    have hge : 2 ^ b.val ≤ e.val := Nat.le_of_not_lt he
    have he_pos : e.val ≠ 0 := by
      have : 1 ≤ 2 ^ b.val := Nat.one_le_two_pow
      omega
    set z₀ := Nat.log 2 e.val
    have hlo_pow : 2 ^ z₀ ≤ e.val := Nat.pow_log_le_self 2 he_pos
    have hhi_pow : e.val < 2 ^ (z₀ + 1) := Nat.lt_pow_succ_log_self (by decide) e.val
    have hbz₀ : b.val ≤ z₀ := by
      by_contra hlt
      have hle : z₀ + 1 ≤ b.val := by omega
      have : 2 ^ (z₀ + 1) ≤ 2 ^ b.val := Nat.pow_le_pow_right (by decide) hle
      omega
    have hz₀H : z₀ < H := by
      by_contra hgeH
      have : 2 ^ H ≤ 2 ^ z₀ := Nat.pow_le_pow_right (by decide) (by omega)
      have := e.isLt
      omega
    have hdiv_z₀ : e.val / 2 ^ z₀ = 1 := by
      have hpos : 0 < 2 ^ z₀ := by positivity
      have hlt2 : e.val < 2 * 2 ^ z₀ := by simpa [pow_succ'] using hhi_pow
      have hge1 : 1 ≤ e.val / 2 ^ z₀ := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hlo_pow)
      have hlt2' : e.val / 2 ^ z₀ < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [mul_comm] using hlt2)
      omega
    have hact_spine : ∀ z, z₀ ≤ z → z < H → IsActiveNode b (z + 1) (e.val / 2 ^ (z + 1)) := by
      intro z hzz hzH
      right
      refine ⟨by omega, by omega, ?_⟩
      exact Nat.div_eq_of_lt (lt_of_lt_of_le hhi_pow (Nat.pow_le_pow_right (by decide) (by omega)))
    rcases climbWord_descend b φ k.1 k.2.1 k.2.2.1 ⟨⟨u, m, sig⟩, log⟩ z₀ (le_of_lt hz₀H) hact_spine
        H (le_of_lt hz₀H) le_rfl hclimb' with ⟨hhit, _⟩ | htree
    · rw [hdiv_z₀, nodeVal_surr φ P starts surr hbz₀ hz₀H] at hhit
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨hge, ⟨z₀, hz₀H⟩, hbz₀, hdiv_z₀, hhit⟩
    · exact Or.inl htree

end leanXMSS.QuantumGame.Xmss
