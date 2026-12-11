module

public import Scheme.Spec
public import Proof.Generic.Definitions

@[expose] public section

/-!
# Active and pruned nodes for an arbitrary leaf range

For a leaf range `r : Spec.LeafRange` (`0 ≤ r.first ≤ r.last < 2^32`), a tree node `(level, node)`
is active (`ActiveNode r level node`) iff its leaf span intersects `r.first..=r.last`, equivalently
`r.first / 2^level ≤ node ≤ r.last / 2^level`. A node is a maximal pruned subtree
(`MaximalPruned r level node`) iff it is inactive while its parent is active. At each level
`z < 32` there are at most two maximal pruned nodes: the left boundary `r.first / 2^z - 1` (when
`r.first / 2^z` is odd) and the right boundary `r.last / 2^z + 1` (when `r.last / 2^z` is even),
indexed by `SurrogateSlot := Fin 32 × Bool`.
-/

namespace leanXMSS.Pruned

open leanXMSS.Spec (LeafRange)
open leanXMSS.Generic (LeafIndex logLifetime lifetime)

/-- Node `node` at height `level` is active for leaf range `r`. -/
def ActiveNode (r : LeafRange) (level node : ℕ) : Prop :=
  r.first / 2 ^ level ≤ node ∧ node ≤ r.last / 2 ^ level

instance (r : LeafRange) (level node : ℕ) : Decidable (ActiveNode r level node) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Leaf `e` lies in the active range `r`. -/
def ActiveLeaf (r : LeafRange) (e : LeafIndex) : Prop :=
  r.first ≤ e.val ∧ e.val ≤ r.last

instance (r : LeafRange) (e : LeafIndex) : Decidable (ActiveLeaf r e) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- An active leaf index of range `r` in the proofs' `LeafIndex` type. -/
abbrev ActiveLeafIndex (r : LeafRange) := { e : LeafIndex // ActiveLeaf r e }

/-- Node `(level, node)` is the root of a maximal pruned subtree: inactive itself, with an active
parent. -/
def MaximalPruned (r : LeafRange) (level node : ℕ) : Prop :=
  level < logLifetime ∧ ¬ActiveNode r level node ∧ ActiveNode r (level + 1) (node / 2)

instance (r : LeafRange) (level node : ℕ) : Decidable (MaximalPruned r level node) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The at most `2 · 32 = 64` surrogate slots: at each level `z < 32`, `false` is the left
boundary surrogate and `true` is the right boundary surrogate. -/
abbrev SurrogateSlot := Fin logLifetime × Bool

/-- Whether a surrogate slot is present for leaf range `r`. -/
def slotActive (r : LeafRange) (slot : SurrogateSlot) : Prop :=
  match slot.2 with
  | false => r.first / 2 ^ slot.1.val % 2 = 1
  | true => r.last / 2 ^ slot.1.val % 2 = 0

instance (r : LeafRange) (slot : SurrogateSlot) : Decidable (slotActive r slot) := by
  unfold slotActive
  cases slot.2 <;> infer_instance

/-- The node index of a surrogate slot at level `slot.1`. -/
def slotNode (r : LeafRange) (slot : SurrogateSlot) : ℕ :=
  match slot.2 with
  | false => r.first / 2 ^ slot.1.val - 1
  | true => r.last / 2 ^ slot.1.val + 1

/-! ## Basic properties of `ActiveNode` -/

theorem activeNode_zero_iff (r : LeafRange) (e : LeafIndex) :
    ActiveNode r 0 e.val ↔ ActiveLeaf r e := by
  simp [ActiveNode, ActiveLeaf]

theorem activeNode_top (r : LeafRange) : ActiveNode r logLifetime 0 := by
  have hlast : r.last < 2 ^ logLifetime := r.last_lt
  have hfirst : r.first < 2 ^ logLifetime := lt_of_le_of_lt r.first_le_last hlast
  simp only [ActiveNode, Nat.div_eq_of_lt hfirst, Nat.div_eq_of_lt hlast, le_refl, and_self]

theorem activeNode_parent {r : LeafRange} {level node : ℕ} (h : ActiveNode r level node) :
    ActiveNode r (level + 1) (node / 2) := by
  rcases h with ⟨hlo, hhi⟩
  refine ⟨?_, ?_⟩ <;> rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  · exact Nat.div_le_div_right hlo
  · exact Nat.div_le_div_right hhi

theorem activeNode_of_child_left {r : LeafRange} {level node : ℕ}
    (h : ActiveNode r level (2 * node)) : ActiveNode r (level + 1) node := by
  have := activeNode_parent h
  rwa [Nat.mul_div_right _ (by decide)] at this

theorem activeNode_of_child_right {r : LeafRange} {level node : ℕ}
    (h : ActiveNode r level (2 * node + 1)) : ActiveNode r (level + 1) node := by
  have := activeNode_parent h
  rwa [show (2 * node + 1) / 2 = node by omega] at this

theorem activeNode_succ_iff (r : LeafRange) (level node : ℕ) :
    ActiveNode r (level + 1) node ↔
      ActiveNode r level (2 * node) ∨ ActiveNode r level (2 * node + 1) := by
  constructor
  · rintro ⟨hlo, hhi⟩
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul] at hlo hhi
    have hfl : r.first / 2 ^ level ≤ r.last / 2 ^ level := Nat.div_le_div_right r.first_le_last
    by_cases h0 : r.first / 2 ^ level ≤ 2 * node
    · left
      exact ⟨h0, by omega⟩
    · right
      exact ⟨by omega, by omega⟩
  · rintro (h | h)
    · exact activeNode_of_child_left h
    · exact activeNode_of_child_right h

theorem not_activeNode_left_of_not_active {r : LeafRange} {level node : ℕ}
    (h : ¬ActiveNode r (level + 1) node) : ¬ActiveNode r level (2 * node) :=
  fun hc ↦ h (activeNode_of_child_left hc)

theorem not_activeNode_right_of_not_active {r : LeafRange} {level node : ℕ}
    (h : ¬ActiveNode r (level + 1) node) : ¬ActiveNode r level (2 * node + 1) :=
  fun hc ↦ h (activeNode_of_child_right hc)

theorem activeNode_lt_pow {r : LeafRange} {level node : ℕ} (hlevel : level ≤ logLifetime)
    (h : ActiveNode r level node) : node < 2 ^ (logLifetime - level) := by
  have hlast : r.last < 2 ^ logLifetime := r.last_lt
  have hpow : 2 ^ logLifetime = 2 ^ (logLifetime - level) * 2 ^ level := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hlevel]
  have hdiv : r.last / 2 ^ level < 2 ^ (logLifetime - level) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← hpow]
    exact hlast
  exact lt_of_le_of_lt h.2 hdiv

theorem activeNode_ancestor {r : LeafRange} {z k node : ℕ} (h : ActiveNode r z node) :
    ActiveNode r (z + k) (node / 2 ^ k) := by
  induction k generalizing node with
  | zero => simpa using h
  | succ k ih =>
    rw [show z + (k + 1) = (z + k) + 1 by omega, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    exact activeNode_parent (ih h)

/-! ## Bijection between `MaximalPruned` and active `SurrogateSlot`s -/

theorem slotNode_maximalPruned {r : LeafRange} {slot : SurrogateSlot} (h : slotActive r slot) :
    MaximalPruned r slot.1.val (slotNode r slot) := by
  rcases slot with ⟨⟨z, hz⟩, side⟩
  have hfl : r.first / 2 ^ z ≤ r.last / 2 ^ z := Nat.div_le_div_right r.first_le_last
  cases side with
  | false =>
    change r.first / 2 ^ z % 2 = 1 at h
    simp only [slotNode, MaximalPruned, ActiveNode, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    generalize r.first / 2 ^ z = a at h hfl ⊢
    generalize r.last / 2 ^ z = b at hfl ⊢
    exact ⟨hz, by omega, by omega, by omega⟩
  | true =>
    change r.last / 2 ^ z % 2 = 0 at h
    simp only [slotNode, MaximalPruned, ActiveNode, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    generalize r.first / 2 ^ z = a at hfl ⊢
    generalize r.last / 2 ^ z = b at h hfl ⊢
    exact ⟨hz, by omega, by omega, by omega⟩

theorem slotNode_lt_pow {r : LeafRange} {slot : SurrogateSlot} (h : slotActive r slot) :
    slotNode r slot < 2 ^ (logLifetime - slot.1.val) := by
  have hm := slotNode_maximalPruned h
  have hparent := activeNode_lt_pow (by omega : slot.1.val + 1 ≤ logLifetime) hm.2.2
  have hpow : 2 ^ (logLifetime - slot.1.val) = 2 * 2 ^ (logLifetime - (slot.1.val + 1)) := by
    rw [← Nat.pow_succ', show (logLifetime - (slot.1.val + 1)).succ = logLifetime - slot.1.val by omega]
  omega

theorem slotNode_lt_lifetime {r : LeafRange} {slot : SurrogateSlot} (h : slotActive r slot) :
    slotNode r slot < lifetime := by
  have h1 := slotNode_lt_pow h
  have h2 : 2 ^ (logLifetime - slot.1.val) ≤ 2 ^ logLifetime :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  exact lt_of_lt_of_le h1 h2

theorem maximalPruned_cases {r : LeafRange} {level node : ℕ} (h : MaximalPruned r level node) :
    (r.first / 2 ^ level % 2 = 1 ∧ node = r.first / 2 ^ level - 1) ∨
      (r.last / 2 ^ level % 2 = 0 ∧ node = r.last / 2 ^ level + 1) := by
  rcases h with ⟨_, hnot, hlo, hhi⟩
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul] at hlo hhi
  simp only [ActiveNode, not_and_or, not_le] at hnot
  rcases hnot with hlt | hgt
  · left
    omega
  · right
    omega

theorem maximalPruned_iff_exists_slot (r : LeafRange) (level node : ℕ) :
    MaximalPruned r level node ↔
      ∃ slot : SurrogateSlot, slotActive r slot ∧ slot.1.val = level ∧ slotNode r slot = node := by
  constructor
  · intro h
    rcases maximalPruned_cases h with ⟨hmod, rfl⟩ | ⟨hmod, rfl⟩
    · exact ⟨(⟨level, h.1⟩, false), hmod, rfl, rfl⟩
    · exact ⟨(⟨level, h.1⟩, true), hmod, rfl, rfl⟩
  · rintro ⟨slot, hact, rfl, rfl⟩
    exact slotNode_maximalPruned hact

theorem slot_inj_of_active {r : LeafRange} {s₁ s₂ : SurrogateSlot}
    (h₁ : slotActive r s₁) (h₂ : slotActive r s₂)
    (hlvl : s₁.1 = s₂.1) (hnode : slotNode r s₁ = slotNode r s₂) : s₁ = s₂ := by
  rcases s₁ with ⟨z₁, b₁⟩
  rcases s₂ with ⟨z₂, b₂⟩
  simp only at hlvl
  subst hlvl
  have hfl : r.first / 2 ^ z₁.val ≤ r.last / 2 ^ z₁.val := Nat.div_le_div_right r.first_le_last
  cases b₁ <;> cases b₂
  · rfl
  · simp only [slotActive, slotNode] at h₁ h₂ hnode; omega
  · simp only [slotActive, slotNode] at h₁ h₂ hnode; omega
  · rfl

/-- Look up the unique surrogate slot of a node `(level, node)`, if it is maximal pruned. -/
def surrogateSlot? (r : LeafRange) (level node : ℕ) : Option SurrogateSlot :=
  if h : level < logLifetime then
    if r.first / 2 ^ level % 2 = 1 ∧ node = r.first / 2 ^ level - 1 then some (⟨level, h⟩, false)
    else if r.last / 2 ^ level % 2 = 0 ∧ node = r.last / 2 ^ level + 1 then some (⟨level, h⟩, true)
    else none
  else none

theorem surrogateSlot?_eq_some_iff (r : LeafRange) (level node : ℕ) (slot : SurrogateSlot) :
    surrogateSlot? r level node = some slot ↔
      slotActive r slot ∧ slot.1.val = level ∧ slotNode r slot = node := by
  have hfl : r.first / 2 ^ level ≤ r.last / 2 ^ level := Nat.div_le_div_right r.first_le_last
  unfold surrogateSlot?
  split_ifs with hlt hL hR
  · constructor
    · intro h
      have := Option.some.inj h
      subst this
      exact ⟨hL.1, rfl, hL.2.symm⟩
    · rintro ⟨hact, hlvl, hnd⟩
      rcases slot with ⟨z, b⟩
      simp only at hlvl
      have hz : z = ⟨level, hlt⟩ := Fin.ext hlvl
      subst hz
      cases b
      · rfl
      · simp only [slotActive, slotNode] at hact hnd; omega
  · constructor
    · intro h
      have := Option.some.inj h
      subst this
      exact ⟨hR.1, rfl, hR.2.symm⟩
    · rintro ⟨hact, hlvl, hnd⟩
      rcases slot with ⟨z, b⟩
      simp only at hlvl
      have hz : z = ⟨level, hlt⟩ := Fin.ext hlvl
      subst hz
      cases b
      · exfalso; exact hL ⟨hact, hnd.symm⟩
      · rfl
  · constructor
    · intro h; cases h
    · rintro ⟨hact, hlvl, hnd⟩
      rcases slot with ⟨z, b⟩
      simp only at hlvl
      have hz : z = ⟨level, hlt⟩ := Fin.ext hlvl
      subst hz
      cases b
      · exact (hL ⟨hact, hnd.symm⟩).elim
      · exact (hR ⟨hact, hnd.symm⟩).elim
  · constructor
    · intro h; cases h
    · rintro ⟨_, hlvl, _⟩
      exact absurd (hlvl ▸ slot.1.isLt) hlt

theorem surrogateSlot?_slotNode {r : LeafRange} {slot : SurrogateSlot} (h : slotActive r slot) :
    surrogateSlot? r slot.1.val (slotNode r slot) = some slot :=
  (surrogateSlot?_eq_some_iff r _ _ slot).2 ⟨h, rfl, rfl⟩

theorem surrogateSlot?_isSome_iff (r : LeafRange) (level node : ℕ) :
    (surrogateSlot? r level node).isSome ↔ MaximalPruned r level node := by
  rw [Option.isSome_iff_exists, maximalPruned_iff_exists_slot]
  exact exists_congr fun slot ↦ surrogateSlot?_eq_some_iff r level node slot

/-! ## Every inactive node descends from a unique maximal pruned node -/

theorem exists_maximalPruned_ancestor {r : LeafRange} {level node : ℕ}
    (hlevel : level < logLifetime) (hnot : ¬ActiveNode r level node)
    (hlt : node < 2 ^ (logLifetime - level)) :
    ∃ k, level + k < logLifetime ∧ MaximalPruned r (level + k) (node / 2 ^ k) := by
  induction hn : logLifetime - 1 - level generalizing level node with
  | zero =>
    have htop : level + 1 = logLifetime := by omega
    refine ⟨0, by omega, by omega, by simpa using hnot, ?_⟩
    simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one, htop]
    have hnd : node < 2 := by
      have : logLifetime - level = 1 := by omega
      rw [this] at hlt
      exact hlt
    have : node / 2 = 0 := by omega
    rw [this]
    exact activeNode_top r
  | succ m ih =>
    by_cases hp : ActiveNode r (level + 1) (node / 2)
    · exact ⟨0, by omega, by omega, by simpa using hnot, by simpa using hp⟩
    · have hlt' : node / 2 < 2 ^ (logLifetime - (level + 1)) := by
        rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ,
          show (logLifetime - (level + 1)).succ = logLifetime - level by omega]
        exact hlt
      obtain ⟨k, hk1, hk2⟩ := ih (by omega) hp hlt' (by omega)
      refine ⟨k + 1, by omega, ?_⟩
      rw [show level + (k + 1) = (level + 1) + k by omega, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      exact hk2

end leanXMSS.Pruned
