module

public import Proof.Pruned.SeedGame
public import Proof.Keygen.TreeNodes

set_option linter.constructorNameAsVariable false

section

@[expose] public section

/-!
# Splitting full honest key generation into pruned subtrees and the active tree

For any leaf range `r`, every query made by `Concrete.honestKeygen` lies in either:
- `ActiveTweakable r P` (active leaves and active internal Merkle nodes),
- `PrunedChainOrLeaf r P` (chain steps and leaf hashes of inactive leaves), or
- `PrunedMerkle r P` (Merkle nodes whose parent-level index is inactive).

Because maximal pruned subtrees (`ActiveSlot r`) occupy pairwise disjoint query regions that are
also disjoint from `ActiveTweakable r P`, full `Concrete.honestKeygen P secret` decomposes into:
1. `prunedSubtreesBelow r P secret`: runs every maximal pruned subtree except its final top hash,
   returning `(topIn : ActiveSlot r → Option HashInput, cache_below)` depending only on `secret` at
   inactive leaves;
2. an independent uniform draw `out ← sampleSurr r` answering every top query `topIn s`, whose
   truncations `truncateHash ∘ out` supply the boundary surrogates;
3. `prunedHonestKeygen r P secret (truncateHash ∘ out)` run from `∅`, depending only on `secret` at
   active leaves.

Consequences proved here:
- `evalDist_honestKeygen_split`: the exact distribution equality for full vs split key generation.
- `prEvent_prunedDomain_merkle_le`: conditioned on `P`, for every fixed `x : HashInput`,
  `Pr[prunedDomain r fc.1 fc.2 x ∧ PrunedMerkle r P x] ≤ 1 / 2^288`.
- `gameRest_eq_of_agrees_active`: for any adversary satisfying `SignsOnlyInRange r`, `Seeded.gameRest`
  is identical under `prunedSecretKey` and `Concrete.precomputedSecretKey`.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Pruned

open leanXMSS.Spec (LeafRange)
open leanXMSS.Security leanXMSS.Security.Seeded leanXMSS.Security.Bridge
open DeterministicSigning

/-! ## Subtree, active, and pruned query predicates -/

/-- Queries made inside the subtree rooted at `(level, node)` for parameter `P`. -/
def InSubtree (level node : ℕ) (P : PublicParameter) (x : HashInput) : Prop :=
  (∃ e chain step v, e.val / 2 ^ level = node ∧
    x = Concrete.CacheView.keyChainInput P e chain step v) ∨
  (∃ e endpoints, e.val / 2 ^ level = node ∧
    x = Concrete.CacheView.keyLeafInput P e endpoints) ∨
  (∃ (l : MerkleLevel) (nd : MerkleNode) (left right : Digest), l.val < level ∧
    nd.val / 2 ^ (level - (l.val + 1)) = node ∧
    x = Concrete.CacheView.merkleInput P l nd left right)

/-- Queries made strictly below the top hash of `(level, node)`. -/
def StrictInSubtree : ℕ → ℕ → PublicParameter → HashInput → Prop
  | 0, node, P, x =>
      ∃ e chain step v, e.val = node ∧ x = Concrete.CacheView.keyChainInput P e chain step v
  | level + 1, node, P, x =>
      InSubtree level (2 * node) P x ∨ InSubtree level (2 * node + 1) P x

/-- Queries belonging to the active tree of range `r`. -/
def ActiveTweakable (r : LeafRange) (P : PublicParameter) (x : HashInput) : Prop :=
  (∃ e chain step v, ActiveLeaf r e ∧
    x = Concrete.CacheView.keyChainInput P e chain step v) ∨
  (∃ e endpoints, ActiveLeaf r e ∧
    x = Concrete.CacheView.keyLeafInput P e endpoints) ∨
  (∃ (l : MerkleLevel) (nd : MerkleNode) (left right : Digest), ActiveNode r (l.val + 1) nd.val ∧
    x = Concrete.CacheView.merkleInput P l nd left right)

/-- Chain or leaf queries belonging to inactive leaves of range `r`. -/
def PrunedChainOrLeaf (r : LeafRange) (P : PublicParameter) (x : HashInput) : Prop :=
  (∃ e chain step v, ¬ActiveLeaf r e ∧
    x = Concrete.CacheView.keyChainInput P e chain step v) ∨
  (∃ e endpoints, ¬ActiveLeaf r e ∧
    x = Concrete.CacheView.keyLeafInput P e endpoints)

/-- Merkle node queries belonging to inactive internal nodes of range `r`. -/
def PrunedMerkle (r : LeafRange) (P : PublicParameter) (x : HashInput) : Prop :=
  ∃ (l : MerkleLevel) (nd : MerkleNode) (left right : Digest), ¬ActiveNode r (l.val + 1) nd.val ∧
    x = Concrete.CacheView.merkleInput P l nd left right

/-- All queries belonging to pruned subtrees of range `r`. -/
def PrunedTweakable (r : LeafRange) (P : PublicParameter) (x : HashInput) : Prop :=
  PrunedChainOrLeaf r P x ∨ PrunedMerkle r P x

theorem merkleInput_eq_tweakable (P : PublicParameter) (l : MerkleLevel) (nd : MerkleNode)
    (left right : Digest) :
    Concrete.CacheView.merkleInput P l nd left right =
      tweakableHashInput P (.merkle l nd) (Concrete.nodePayload left right) := rfl

theorem inSubtree_tweakable {level node : ℕ} {P : PublicParameter} {x : HashInput}
    (hx : InSubtree level node P x) : Tweakable x := by
  rcases hx with ⟨e, ch, st, v, -, rfl⟩ | ⟨e, ep, -, rfl⟩ | ⟨l, nd, L, R, -, -, rfl⟩
  · exact ⟨P, _, _, .inl (by simp [Concrete.digestBytes]), rfl⟩
  · exact ⟨P, _, _, .inr (.inr (length_leafPayload _)), rfl⟩
  · exact ⟨P, _, _, .inr (.inl (by simp [Concrete.nodePayload])), rfl⟩

theorem prunedMerkle_tweakable {r : LeafRange} {P : PublicParameter} {x : HashInput}
    (hx : PrunedMerkle r P x) : Tweakable x := by
  rcases hx with ⟨l, nd, L, R, -, rfl⟩
  exact ⟨P, _, _, .inr (.inl (by simp [Concrete.nodePayload])), rfl⟩

theorem prunedChainOrLeaf_tweakable {r : LeafRange} {P : PublicParameter} {x : HashInput}
    (hx : PrunedChainOrLeaf r P x) : Tweakable x := by
  rcases hx with ⟨e, ch, st, v, -, rfl⟩ | ⟨e, ep, -, rfl⟩
  · exact ⟨P, _, _, .inl (by simp [Concrete.digestBytes]), rfl⟩
  · exact ⟨P, _, _, .inr (.inr (length_leafPayload _)), rfl⟩

theorem prunedTweakable_tweakable {r : LeafRange} {P : PublicParameter} {x : HashInput}
    (hx : PrunedTweakable r P x) : Tweakable x :=
  hx.elim prunedChainOrLeaf_tweakable prunedMerkle_tweakable

theorem activeTweakable_disjoint_prunedTweakable {r : LeafRange} {P : PublicParameter}
    {x : HashInput} (ha : ActiveTweakable r P x) (hp : PrunedTweakable r P x) : False := by
  rcases ha with ⟨e, ch, st, v, he, rfl⟩ | ⟨e, ep, he, rfl⟩ | ⟨l, nd, L, R, hnd, rfl⟩
  · rcases hp with (⟨e', ch', st', v', he', h⟩ | ⟨e', ep', -, h⟩) | ⟨l', nd', L', R', -, h⟩
    · have hd := domain_eq_of_tweakableHashInput_eq P h
      obtain ⟨rfl, -, -⟩ := ChainKey.chainDomain_injective hd
      exact he' he
    · have hd := domain_eq_of_tweakableHashInput_eq P h
      simp [ChainKey.chainDomain, ChainKey.leafDomain] at hd
    · have hd := domain_eq_of_tweakableHashInput_eq P h
      simp [ChainKey.chainDomain] at hd
  · rcases hp with (⟨e', ch', st', v', -, h⟩ | ⟨e', ep', he', h⟩) | ⟨l', nd', L', R', -, h⟩
    · have hd := domain_eq_of_tweakableHashInput_eq P h
      simp [ChainKey.chainDomain, ChainKey.leafDomain] at hd
    · have hd := domain_eq_of_tweakableHashInput_eq P h
      have heeq : e = e' := by cases hd; rfl
      subst heeq; exact he' he
    · have hd := domain_eq_of_tweakableHashInput_eq P h
      simp [ChainKey.leafDomain] at hd
  · rcases hp with (⟨e', ch', st', v', -, h⟩ | ⟨e', ep', -, h⟩) | ⟨l', nd', L', R', hnd', h⟩
    · have hd := domain_eq_of_tweakableHashInput_eq P h
      simp [ChainKey.chainDomain] at hd
    · have hd := domain_eq_of_tweakableHashInput_eq P h
      simp [ChainKey.leafDomain] at hd
    · have hd := domain_eq_of_tweakableHashInput_eq P h
      obtain ⟨rfl, rfl⟩ := by simpa using hd
      exact hnd' hnd

theorem prunedChainOrLeaf_disjoint_prunedMerkle {r : LeafRange} {P : PublicParameter}
    {x : HashInput} (hc : PrunedChainOrLeaf r P x) (hm : PrunedMerkle r P x) : False := by
  rcases hm with ⟨l, nd, L, R, -, rfl⟩
  rcases hc with ⟨e, ch, st, v, -, h⟩ | ⟨e, ep, -, h⟩
  · have hd := domain_eq_of_tweakableHashInput_eq P h
    simp [ChainKey.chainDomain] at hd
  · have hd := domain_eq_of_tweakableHashInput_eq P h
    simp [ChainKey.leafDomain] at hd

theorem inSubtree_child_left {level node : ℕ} {P : PublicParameter} {x : HashInput}
    (hx : InSubtree level (2 * node) P x) : InSubtree (level + 1) node P x := by
  rcases hx with ⟨e, ch, st, v, he, rfl⟩ | ⟨e, ep, he, rfl⟩ | ⟨l, nd, L, R, hl, hnd, rfl⟩
  · refine Or.inl ⟨e, ch, st, v, ?_, rfl⟩
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, he]; omega
  · refine Or.inr (Or.inl ⟨e, ep, ?_, rfl⟩)
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, he]; omega
  · refine Or.inr (Or.inr ⟨l, nd, L, R, by omega, ?_, rfl⟩)
    rw [show level + 1 - (l.val + 1) = (level - (l.val + 1)) + 1 by omega,
      Nat.pow_succ, ← Nat.div_div_eq_div_mul, hnd]; omega

theorem inSubtree_child_right {level node : ℕ} {P : PublicParameter} {x : HashInput}
    (hx : InSubtree level (2 * node + 1) P x) : InSubtree (level + 1) node P x := by
  rcases hx with ⟨e, ch, st, v, he, rfl⟩ | ⟨e, ep, he, rfl⟩ | ⟨l, nd, L, R, hl, hnd, rfl⟩
  · refine Or.inl ⟨e, ch, st, v, ?_, rfl⟩
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, he]; omega
  · refine Or.inr (Or.inl ⟨e, ep, ?_, rfl⟩)
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, he]; omega
  · refine Or.inr (Or.inr ⟨l, nd, L, R, by omega, ?_, rfl⟩)
    rw [show level + 1 - (l.val + 1) = (level - (l.val + 1)) + 1 by omega,
      Nat.pow_succ, ← Nat.div_div_eq_div_mul, hnd]; omega

theorem strictInSubtree_imp_inSubtree {level node : ℕ} {P : PublicParameter} {x : HashInput}
    (hx : StrictInSubtree level node P x) : InSubtree level node P x := by
  cases level with
  | zero =>
      rcases hx with ⟨e, ch, st, v, he, rfl⟩
      exact Or.inl ⟨e, ch, st, v, by simpa using he, rfl⟩
  | succ l =>
      exact hx.elim inSubtree_child_left inSubtree_child_right

theorem inSubtree_disjoint_same_level {level j₁ j₂ : ℕ} {P : PublicParameter} {x : HashInput}
    (hne : j₁ ≠ j₂) (h₁ : InSubtree level j₁ P x) (h₂ : InSubtree level j₂ P x) : False := by
  rcases h₁ with ⟨e, ch, st, v, he, rfl⟩ | ⟨e, ep, he, rfl⟩ | ⟨l, nd, L, R, hl, hnd, rfl⟩
  · rcases h₂ with ⟨e', ch', st', v', he', h⟩ | ⟨e', ep', -, h⟩ | ⟨l', nd', L', R', -, -, h⟩
    · obtain ⟨rfl, -, -⟩ := ChainKey.chainDomain_injective (domain_eq_of_tweakableHashInput_eq P h)
      exact hne (he.symm.trans he')
    · have := domain_eq_of_tweakableHashInput_eq P h
      simp [ChainKey.chainDomain, ChainKey.leafDomain] at this
    · have := domain_eq_of_tweakableHashInput_eq P h
      simp [ChainKey.chainDomain] at this
  · rcases h₂ with ⟨e', ch', st', v', -, h⟩ | ⟨e', ep', he', h⟩ | ⟨l', nd', L', R', -, -, h⟩
    · have := domain_eq_of_tweakableHashInput_eq P h
      simp [ChainKey.chainDomain, ChainKey.leafDomain] at this
    · have hd := domain_eq_of_tweakableHashInput_eq P h
      have heeq : e = e' := by cases hd; rfl
      subst heeq; exact hne (he.symm.trans he')
    · have := domain_eq_of_tweakableHashInput_eq P h
      simp [ChainKey.leafDomain] at this
  · rcases h₂ with ⟨e', ch', st', v', -, h⟩ | ⟨e', ep', -, h⟩ | ⟨l', nd', L', R', -, hnd', h⟩
    · have := domain_eq_of_tweakableHashInput_eq P h
      simp [ChainKey.chainDomain] at this
    · have := domain_eq_of_tweakableHashInput_eq P h
      simp [ChainKey.leafDomain] at this
    · obtain ⟨rfl, rfl⟩ := by simpa using domain_eq_of_tweakableHashInput_eq P h
      exact hne (hnd.symm.trans hnd')

theorem not_strictInSubtree_zero_leaf (node : ℕ) (P : PublicParameter) (e : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    ¬StrictInSubtree 0 node P (Concrete.CacheView.keyLeafInput P e endpoints) := by
  rintro ⟨e', ch, st, v, -, h⟩
  have := domain_eq_of_tweakableHashInput_eq P h
  simp [ChainKey.chainDomain, ChainKey.leafDomain] at this

theorem not_strictInSubtree_succ_merkle (level node : ℕ) (hlt : level < treeHeight)
    (P : PublicParameter) (nd : MerkleNode) (L R : Digest) :
    ¬StrictInSubtree (level + 1) node P (Concrete.CacheView.merkleInput P ⟨level, hlt⟩ nd L R) := by
  have haux : ∀ k, ¬InSubtree level k P (Concrete.CacheView.merkleInput P ⟨level, hlt⟩ nd L R) := by
    intro k hk
    rcases hk with ⟨e', ch, st, v, -, h⟩ | ⟨e', ep, -, h⟩ | ⟨l', nd', L', R', hl', -, h⟩
    · have := domain_eq_of_tweakableHashInput_eq P h; simp [ChainKey.chainDomain] at this
    · have := domain_eq_of_tweakableHashInput_eq P h; simp [ChainKey.leafDomain] at this
    · obtain ⟨hleq, -⟩ := by simpa using domain_eq_of_tweakableHashInput_eq P h
      have : level = l'.val := congrArg Fin.val hleq
      omega
  rintro (hL | hR)
  · exact haux _ hL
  · exact haux _ hR

theorem inSubtree_of_not_active {r : LeafRange} {level node : ℕ} {P : PublicParameter} {x : HashInput}
    (hnot : ¬ActiveNode r level node) (hx : InSubtree level node P x) : PrunedTweakable r P x := by
  rcases hx with ⟨e, ch, st, v, he, rfl⟩ | ⟨e, ep, he, rfl⟩ | ⟨l, nd, L, R, hl, hnd, rfl⟩
  · refine Or.inl (Or.inl ⟨e, ch, st, v, fun hact ↦ hnot ?_, rfl⟩)
    have h0 : ActiveNode r 0 e.val := (activeNode_zero_iff r e).2 hact
    simpa [he] using activeNode_ancestor (k := level) h0
  · refine Or.inl (Or.inr ⟨e, ep, fun hact ↦ hnot ?_, rfl⟩)
    have h0 : ActiveNode r 0 e.val := (activeNode_zero_iff r e).2 hact
    simpa [he] using activeNode_ancestor (k := level) h0
  · refine Or.inr ⟨l, nd, L, R, fun hact ↦ hnot ?_, rfl⟩
    have hanc := activeNode_ancestor (k := level - (l.val + 1)) hact
    rwa [show l.val + 1 + (level - (l.val + 1)) = level by omega, hnd] at hanc

theorem onlyQueries_mono {D R : Type} {S T : D → Prop}
    {α : Type} {c : OracleComp (D →ₒ R) α} (h : OnlyQueries S c) (hST : ∀ x, S x → T x) :
    OnlyQueries T c := by
  induction h with
  | pure a => exact .pure a
  | query x hx next _ ih => exact .query x (hST x hx) next ih

theorem chainWalk_onlyQueries (P : PublicParameter) (e : LeafIndex) (chain : ChainIndex) :
    ∀ (pos steps : ℕ) (v : Digest),
      OnlyQueries (fun x ↦ ∃ st val, x = Concrete.CacheView.keyChainInput P e chain st val)
        (Concrete.chainWalk P e chain pos steps v : OracleComp HashSpec Digest)
  | _, 0, _ => .pure _
  | pos, steps + 1, v => by
      simp only [Concrete.chainWalk]
      refine (chainWalk_onlyQueries P e chain pos steps v).bind fun prev ↦ ?_
      split_ifs with h
      · unfold Concrete.chainHash Concrete.tweakableHash Concrete.oracleHash
        rw [HasQuery.instOfMonadLift_query]
        exact .query _ ⟨⟨pos + steps, h⟩, prev, rfl⟩ _ fun _ ↦ .pure _
      · exact .pure _

theorem sequenceFin_onlyQueries {n : ℕ} {S : HashInput → Prop} {α : Type}
    (f : Fin n → OracleComp HashSpec α) (hf : ∀ i, OnlyQueries S (f i)) :
    OnlyQueries S (Concrete.sequenceFin f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih =>
      simp only [Concrete.sequenceFin]
      refine (hf 0).bind fun _ ↦ (ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)).bind fun _ ↦ .pure _

theorem oneTimePublicKey_onlyQueries (P : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (e : LeafIndex) :
    OnlyQueries (StrictInSubtree 0 e.val P)
      (Concrete.oneTimePublicKey P secret e : OracleComp HashSpec (ChainIndex → Digest)) := by
  unfold Concrete.oneTimePublicKey
  exact sequenceFin_onlyQueries _ fun ch ↦
    onlyQueries_mono (chainWalk_onlyQueries P e ch 0 (chainLength - 1) (secret e ch))
      fun _ ⟨st, val, hx⟩ ↦ ⟨e, ch, st, val, rfl, hx⟩

theorem leafAt_onlyQueries (P : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (e : LeafIndex) :
    OnlyQueries (InSubtree 0 e.val P)
      (Concrete.leafAt P secret e : OracleComp HashSpec Digest) := by
  unfold Concrete.leafAt
  refine (onlyQueries_mono (oneTimePublicKey_onlyQueries P secret e)
    (fun _ hx ↦ strictInSubtree_imp_inSubtree hx)).bind fun endpoints ↦ ?_
  unfold Concrete.leafHash Concrete.tweakableHash Concrete.oracleHash
  rw [HasQuery.instOfMonadLift_query]
  exact OnlyQueries.query (S := InSubtree 0 e.val P) _
    (Or.inr (Or.inl ⟨e, endpoints, by simp, rfl⟩)) _ fun _ ↦ .pure _

theorem merkleNodeOfNat_val_of_lt {j : ℕ} (hj : j < lifetime) :
    (Concrete.merkleNodeOfNat j).val = j := by
  change j % lifetime = j
  exact Nat.mod_eq_of_lt hj

theorem childNode_merkleNodeOfNat (j : ℕ) (b : Bool) (hj : j < lifetime) :
    Concrete.childNode (Concrete.merkleNodeOfNat j) b =
      Concrete.merkleNodeOfNat (2 * j + if b then 1 else 0) := by
  simp only [Concrete.childNode, merkleNodeOfNat_val_of_lt hj]

theorem treeNode_onlyQueries_inSubtree (P : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) :
    ∀ (level : ℕ), level ≤ 32 → ∀ (j : ℕ), j < 2 ^ (32 - level) →
      OnlyQueries (InSubtree level j P)
        (Concrete.treeNode P secret level (Concrete.merkleNodeOfNat j) : OracleComp HashSpec Digest)
  | 0, _, j, hj => by
      have hjlt : j < lifetime := by simpa [lifetime, treeHeight] using hj
      rw [Concrete.treeNode_zero_eq]
      have hval := merkleNodeOfNat_val_of_lt hjlt
      simpa [hval] using leafAt_onlyQueries P secret (Concrete.merkleNodeOfNat j)
  | level + 1, hlevel, j, hj => by
      have hjlt : j < lifetime :=
        lt_of_lt_of_le hj (by
          show 2 ^ (32 - (level + 1)) ≤ 2 ^ 32
          exact Nat.pow_le_pow_right (by decide) (by omega))
      have h2j : 2 * j < 2 ^ (32 - level) := by
        rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']
        omega
      have h2j1 : 2 * j + 1 < 2 ^ (32 - level) := by
        rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']
        omega
      rw [Concrete.treeNode_succ_eq]
      rw [childNode_merkleNodeOfNat j false hjlt, childNode_merkleNodeOfNat j true hjlt]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine (onlyQueries_mono (treeNode_onlyQueries_inSubtree P secret level (by omega) (2 * j) h2j)
        (fun _ hx ↦ inSubtree_child_left hx)).bind fun left ↦ ?_
      refine (onlyQueries_mono (treeNode_onlyQueries_inSubtree P secret level (by omega) (2 * j + 1) h2j1)
        (fun _ hx ↦ inSubtree_child_right hx)).bind fun right ↦ ?_
      have hlt : level < treeHeight := by simp only [treeHeight]; omega
      rw [dite_eq_left hlt]
      unfold Concrete.nodeHash Concrete.tweakableHash Concrete.oracleHash
      rw [HasQuery.instOfMonadLift_query]
      refine OnlyQueries.query (S := InSubtree (level + 1) j P) _
        (Or.inr (Or.inr ⟨⟨level, hlt⟩, Concrete.merkleNodeOfNat j, left, right,
          Nat.lt_succ_self _, ?_, rfl⟩)) _ fun _ ↦ .pure _
      rw [merkleNodeOfNat_val_of_lt hjlt, Nat.sub_self, Nat.pow_zero, Nat.div_one]

theorem prunedTreeNode_onlyQueries_active (r : LeafRange) (P : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (surr : ActiveSlot r → Digest) :
    ∀ (level : ℕ), level ≤ 32 → ∀ (j : ℕ), j < 2 ^ (32 - level) →
      OnlyQueries (ActiveTweakable r P) (prunedTreeNode r P secret surr level j)
  | 0, _, j, hj => by
      unfold prunedTreeNode
      by_cases hact : ActiveNode r 0 j
      · rw [ite_eq_left hact]
        have hjlt : j < lifetime := by simpa [lifetime, treeHeight] using hj
        have hval := merkleNodeOfNat_val_of_lt hjlt
        refine onlyQueries_mono (treeNode_onlyQueries_inSubtree P secret 0 (by omega) j hj) ?_
        rintro x (⟨e, ch, st, v, he, rfl⟩ | ⟨e, ep, he, rfl⟩ | ⟨l, nd, L, R, hl, -, rfl⟩)
        · have hej : e.val = j := by simpa using he
          exact Or.inl ⟨e, ch, st, v, (activeNode_zero_iff r e).1 (hej ▸ hact), rfl⟩
        · have hej : e.val = j := by simpa using he
          exact Or.inr (Or.inl ⟨e, ep, (activeNode_zero_iff r e).1 (hej ▸ hact), rfl⟩)
        · omega
      · rw [ite_eq_right hact]
        split <;> exact .pure _
  | level + 1, hlevel, j, hj => by
      unfold prunedTreeNode
      by_cases hact : ActiveNode r (level + 1) j
      · rw [ite_eq_left hact]
        have hjlt : j < lifetime :=
          lt_of_lt_of_le hj (by
            show 2 ^ (32 - (level + 1)) ≤ 2 ^ 32
            exact Nat.pow_le_pow_right (by decide) (by omega))
        have h2j : 2 * j < 2 ^ (32 - level) := by
          rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
        have h2j1 : 2 * j + 1 < 2 ^ (32 - level) := by
          rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
        refine (prunedTreeNode_onlyQueries_active r P secret surr level (by omega) (2 * j) h2j).bind
          fun left ↦ (prunedTreeNode_onlyQueries_active r P secret surr level (by omega)
            (2 * j + 1) h2j1).bind fun right ↦ ?_
        have hlt : level < treeHeight := by simp only [treeHeight]; omega
        rw [dite_eq_left hlt]
        unfold Concrete.nodeHash Concrete.tweakableHash Concrete.oracleHash
        rw [HasQuery.instOfMonadLift_query]
        refine OnlyQueries.query (S := ActiveTweakable r P) _
          (Or.inr (Or.inr ⟨⟨level, hlt⟩, Concrete.merkleNodeOfNat j, left, right,
            ?_, rfl⟩)) _ fun _ ↦ .pure _
        rwa [merkleNodeOfNat_val_of_lt hjlt]
      · rw [ite_eq_right hact]
        split <;> exact .pure _

theorem prunedTreeNode_onlyQueries_inSubtree (r : LeafRange) (P : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (surr : ActiveSlot r → Digest) :
    ∀ (level : ℕ), level ≤ 32 → ∀ (j : ℕ), j < 2 ^ (32 - level) →
      OnlyQueries (InSubtree level j P) (prunedTreeNode r P secret surr level j)
  | 0, _, j, hj => by
      unfold prunedTreeNode
      by_cases hact : ActiveNode r 0 j
      · rw [ite_eq_left hact]
        exact treeNode_onlyQueries_inSubtree P secret 0 (by omega) j hj
      · rw [ite_eq_right hact]
        split <;> exact .pure _
  | level + 1, hlevel, j, hj => by
      unfold prunedTreeNode
      by_cases hact : ActiveNode r (level + 1) j
      · rw [ite_eq_left hact]
        have hjlt : j < lifetime :=
          lt_of_lt_of_le hj (by
            show 2 ^ (32 - (level + 1)) ≤ 2 ^ 32
            exact Nat.pow_le_pow_right (by decide) (by omega))
        have h2j : 2 * j < 2 ^ (32 - level) := by
          rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
        have h2j1 : 2 * j + 1 < 2 ^ (32 - level) := by
          rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
        refine (onlyQueries_mono (prunedTreeNode_onlyQueries_inSubtree r P secret surr level
            (by omega) (2 * j) h2j) (fun _ hx ↦ inSubtree_child_left hx)).bind fun left ↦
          (onlyQueries_mono (prunedTreeNode_onlyQueries_inSubtree r P secret surr level
            (by omega) (2 * j + 1) h2j1) (fun _ hx ↦ inSubtree_child_right hx)).bind fun right ↦ ?_
        have hlt : level < treeHeight := by simp only [treeHeight]; omega
        rw [dite_eq_left hlt]
        unfold Concrete.nodeHash Concrete.tweakableHash Concrete.oracleHash
        rw [HasQuery.instOfMonadLift_query]
        refine OnlyQueries.query (S := InSubtree (level + 1) j P) _
          (Or.inr (Or.inr ⟨⟨level, hlt⟩, Concrete.merkleNodeOfNat j, left, right,
            Nat.lt_succ_self _, ?_, rfl⟩)) _ fun _ ↦ .pure _
        rw [merkleNodeOfNat_val_of_lt hjlt, Nat.sub_self, Nat.pow_zero, Nat.div_one]
      · rw [ite_eq_right hact]
        split <;> exact .pure _

/-! ## Cache overlay and support properties of `OnlyQueries` -/

theorem onlyQueries_support_cache {S : HashInput → Prop} {α : Type} {c : OracleComp HashSpec α}
    (hc : OnlyQueries S c) {initial final : QueryCache HashSpec} {v : α}
    (hmem : (v, final) ∈ support ((simulateQ randomOracle c).run initial)) :
    ∀ x, ¬S x → final x = initial x := by
  induction hc generalizing initial v final with
  | pure a =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hmem
      intro x _; rw [hmem.2]
  | query y hy next _ ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨a, mid⟩, hmid, hrest⟩ := hmem
      have hmid_eq := randomOracle_run_cache_eq y initial mid a hmid
      intro x hx
      have hne : x ≠ y := fun heq ↦ hx (heq ▸ hy)
      rw [ih a hrest x hx, hmid_eq, QueryCache.cacheQuery_of_ne _ _ hne]

theorem overlay_of_some {D R : Type} {E C : QueryCache (D →ₒ R)} {x : D} {a : R}
    (hx : E x = some a) : overlay E C x = some a := by
  simp [overlay, hx]

theorem overlay_assoc {D R : Type} (A B C : QueryCache (D →ₒ R)) :
    overlay (overlay A B) C = overlay A (overlay B C) := by
  refine QueryCache.ext fun x ↦ ?_
  simp only [overlay, QueryCache.ofFn_apply]
  cases A x <;> rfl

theorem overlay_comm_of_disjoint {D R : Type} {A B : QueryCache (D →ₒ R)}
    (h : ∀ x, A x = none ∨ B x = none) :
    overlay A B = overlay B A := by
  refine QueryCache.ext fun x ↦ ?_
  rcases h x with hA | hB
  · cases hB' : B x <;> simp [overlay, hA, hB']
  · cases hA' : A x <;> simp [overlay, hA', hB]

theorem empty_overlay {D R : Type} (C : QueryCache (D →ₒ R)) :
    overlay ∅ C = C := by
  refine QueryCache.ext fun x ↦ ?_
  simp [overlay]

/-! ## Splitting a single subtree at its top hash query -/

/-- All queries of `Concrete.treeNode P secret level (merkleNodeOfNat j)` except its final top hash,
returning the input to that top hash. -/
def treeNodeTopInput (P : PublicParameter) (secret : LeafIndex → ChainIndex → Digest) :
    ℕ → ℕ → OracleComp HashSpec HashInput
  | 0, j => do
      let endpoints ← Concrete.oneTimePublicKey P secret (Concrete.merkleNodeOfNat j)
      pure (Concrete.CacheView.keyLeafInput P (Concrete.merkleNodeOfNat j) endpoints)
  | level + 1, j => do
      let left ← Concrete.treeNode P secret level (Concrete.merkleNodeOfNat (2 * j))
      let right ← Concrete.treeNode P secret level (Concrete.merkleNodeOfNat (2 * j + 1))
      if h : level < treeHeight then
        pure (Concrete.CacheView.merkleInput P ⟨level, h⟩ (Concrete.merkleNodeOfNat j) left right)
      else
        pure []

theorem treeNodeTopInput_onlyQueries (P : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) :
    ∀ (level : ℕ), level ≤ 32 → ∀ (j : ℕ), j < 2 ^ (32 - level) →
      OnlyQueries (StrictInSubtree level j P) (treeNodeTopInput P secret level j)
  | 0, _, j, hj => by
      have hjlt : j < lifetime := by simpa [lifetime, treeHeight] using hj
      have hval := merkleNodeOfNat_val_of_lt hjlt
      unfold treeNodeTopInput
      have h1 : OnlyQueries (StrictInSubtree 0 j P)
          (Concrete.oneTimePublicKey P secret (Concrete.merkleNodeOfNat j) :
            OracleComp HashSpec (ChainIndex → Digest)) := by
        simpa [hval] using oneTimePublicKey_onlyQueries P secret (Concrete.merkleNodeOfNat j)
      exact h1.bind fun _ ↦ .pure _
  | level + 1, hlevel, j, hj => by
      have h2j : 2 * j < 2 ^ (32 - level) := by
        rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
      have h2j1 : 2 * j + 1 < 2 ^ (32 - level) := by
        rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
      unfold treeNodeTopInput
      refine (onlyQueries_mono (treeNode_onlyQueries_inSubtree P secret level (by omega) (2 * j) h2j)
        (fun _ hx ↦ Or.inl hx)).bind fun _ ↦
        (onlyQueries_mono (treeNode_onlyQueries_inSubtree P secret level (by omega) (2 * j + 1) h2j1)
          (fun _ hx ↦ Or.inr hx)).bind fun _ ↦ ?_
      split_ifs <;> exact .pure _

theorem treeNodeTopInput_support (P : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) {level j : ℕ} (hlevel : level ≤ 32)
    (hj : j < 2 ^ (32 - level)) {topIn : HashInput} {cache : QueryCache HashSpec}
    (hmem : (topIn, cache) ∈ support ((simulateQ randomOracle (treeNodeTopInput P secret level j)).run ∅)) :
    InSubtree level j P topIn ∧ ¬StrictInSubtree level j P topIn ∧
      ∀ x, ¬StrictInSubtree level j P x → cache x = none := by
  have hcache : ∀ x, ¬StrictInSubtree level j P x → cache x = none := fun x hx ↦
    (onlyQueries_support_cache (treeNodeTopInput_onlyQueries P secret level hlevel j hj) hmem x hx)
  refine ⟨?_, ?_, hcache⟩
  · cases level with
    | zero =>
        have hjlt : j < lifetime := by simpa [lifetime, treeHeight] using hj
        have hval := merkleNodeOfNat_val_of_lt hjlt
        unfold treeNodeTopInput at hmem
        simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨ep, mid⟩, _, hpure⟩ := hmem
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at hpure
        rw [hpure.1]
        exact Or.inr (Or.inl ⟨Concrete.merkleNodeOfNat j, ep, by simp [hval], rfl⟩)
    | succ l =>
        have hlt : l < treeHeight := by simp only [treeHeight]; omega
        have hjlt : j < lifetime :=
          lt_of_lt_of_le hj (by
            show 2 ^ (32 - (l + 1)) ≤ 2 ^ 32
            exact Nat.pow_le_pow_right (by decide) (by omega))
        have hval := merkleNodeOfNat_val_of_lt hjlt
        unfold treeNodeTopInput at hmem
        simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨L, m1⟩, _, hmem⟩ := hmem
        obtain ⟨⟨R, m2⟩, _, hpure⟩ := hmem
        rw [dite_eq_left hlt] at hpure
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at hpure
        rw [hpure.1]
        exact Or.inr (Or.inr ⟨⟨l, hlt⟩, Concrete.merkleNodeOfNat j, L, R, Nat.lt_succ_self _,
          by rw [hval, Nat.sub_self, Nat.pow_zero, Nat.div_one], rfl⟩)
  · cases level with
    | zero =>
        unfold treeNodeTopInput at hmem
        simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨ep, mid⟩, _, hpure⟩ := hmem
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at hpure
        rw [hpure.1]
        exact not_strictInSubtree_zero_leaf j P _ ep
    | succ l =>
        have hlt : l < treeHeight := by simp only [treeHeight]; omega
        unfold treeNodeTopInput at hmem
        simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨L, m1⟩, _, hmem⟩ := hmem
        obtain ⟨⟨R, m2⟩, _, hpure⟩ := hmem
        rw [dite_eq_left hlt] at hpure
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at hpure
        rw [hpure.1]
        exact not_strictInSubtree_succ_merkle l j hlt P _ L R

/-- `Concrete.treeNode` equals `treeNodeTopInput` followed by hashing its top input. -/
theorem treeNode_eq_topInput_bind (P : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    {level j : ℕ} (hlevel : level ≤ 32) (hj : j < 2 ^ (32 - level)) :
    (Concrete.treeNode P secret level (Concrete.merkleNodeOfNat j) : OracleComp HashSpec Digest) =
      (treeNodeTopInput P secret level j >>= fun topIn ↦
        truncateHash <$> (Concrete.oracleHash topIn : OracleComp HashSpec HashOutput)) := by
  cases level with
  | zero =>
      rw [Concrete.treeNode_zero_eq]
      unfold Concrete.leafAt treeNodeTopInput Concrete.leafHash Concrete.tweakableHash
      simp only [bind_assoc, pure_bind]
      rfl
  | succ l =>
      have hlt : l < treeHeight := by simp only [treeHeight]; omega
      have hjlt : j < lifetime :=
        lt_of_lt_of_le hj (by
          show 2 ^ (32 - (l + 1)) ≤ 2 ^ 32
          exact Nat.pow_le_pow_right (by decide) (by omega))
      rw [Concrete.treeNode_succ_eq]
      rw [childNode_merkleNodeOfNat j false hjlt, childNode_merkleNodeOfNat j true hjlt]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, dite_eq_left hlt]
      unfold treeNodeTopInput Concrete.nodeHash Concrete.tweakableHash
      simp only [dite_eq_left hlt, bind_assoc, pure_bind]
      rfl

/-- Splitting a single subtree into its below-top run and an independent uniform top hash output. -/
theorem evalDist_treeNode_splitTop (P : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    {level j : ℕ} (hlevel : level ≤ 32) (hj : j < 2 ^ (32 - level)) :
    ((simulateQ randomOracle (Concrete.treeNode P secret level
        (Concrete.merkleNodeOfNat j) : OracleComp HashSpec Digest)).run ∅) =ᵈ
      (do
        let res ← (simulateQ randomOracle (treeNodeTopInput P secret level j)).run ∅
        let out ← ($ᵗ HashOutput : ProbComp HashOutput)
        pure (truncateHash out, res.2.cacheQuery res.1 out)) := by
  rw [treeNode_eq_topInput_bind P secret hlevel hj, simulateQ_bind, StateT.run_bind]
  apply OracleComp.EvalDistEq.bind_congr_of_support
  intro res hres
  have ⟨_, hnotStrict, hnone⟩ := treeNodeTopInput_support P secret hlevel hj hres
  have hfresh : res.2 res.1 = none := hnone res.1 hnotStrict
  rw [simulateQ_map, StateT.run_map, Concrete.oracleHash, HasQuery.instOfMonadLift_query,
    simulateQ_spec_query, QueryImpl.withCaching_run_none _ hfresh, Functor.map_map,
    map_eq_bind_pure_comp]
  rfl

/-- The output of any honest subtree run from `∅` is uniform on `Digest`. -/
theorem evalDist_treeNode_output_uniform (P : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest)
    {level j : ℕ} (hlevel : level ≤ 32) (hj : j < 2 ^ (32 - level)) :
    (Prod.fst <$> (simulateQ randomOracle (Concrete.treeNode P secret level
        (Concrete.merkleNodeOfNat j) : OracleComp HashSpec Digest)).run ∅) =ᵈ
      ($ᵗ Digest : ProbComp Digest) := by
  refine ((evalDist_treeNode_splitTop P secret hlevel hj).map Prod.fst).trans ?_
  simp only [map_bind, map_pure]
  refine (OracleComp.EvalDistEq.bind_const _ _).trans ?_
  have h1 : (do let out ← ($ᵗ HashOutput : ProbComp HashOutput); pure (truncateHash out)) =
      truncateHash <$> ($ᵗ HashOutput : ProbComp HashOutput) := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [h1]
  exact Rom.evalDist_truncate_uniformHashOutput

/-- The pair of child outputs of any honest internal Merkle node is uniform on `Digest × Digest`. -/
theorem evalDist_treeNode_children_uniform (P : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest)
    {l : MerkleLevel} {nd : MerkleNode} (hnd : nd.val < 2 ^ (32 - (l.val + 1))) :
    ((do
        let left ← (simulateQ randomOracle (Concrete.treeNode P secret l.val
          (Concrete.merkleNodeOfNat (2 * nd.val)) : OracleComp HashSpec Digest)).run ∅
        let right ← (simulateQ randomOracle (Concrete.treeNode P secret l.val
          (Concrete.merkleNodeOfNat (2 * nd.val + 1)) : OracleComp HashSpec Digest)).run left.2
        pure (left.1, right.1)) : ProbComp (Digest × Digest)) =ᵈ
      (do
        let left ← ($ᵗ Digest : ProbComp Digest)
        let right ← ($ᵗ Digest : ProbComp Digest)
        pure (left, right)) := by
  have hl_lt : l.val < 32 := by have := l.isLt; simp only [treeHeight] at this; omega
  have hl : l.val ≤ 32 := le_of_lt hl_lt
  have h2j : 2 * nd.val < 2 ^ (32 - l.val) := by
    rw [show 32 - l.val = (32 - (l.val + 1)) + 1 by omega, Nat.pow_succ']; omega
  have h2j1 : 2 * nd.val + 1 < 2 ^ (32 - l.val) := by
    rw [show 32 - l.val = (32 - (l.val + 1)) + 1 by omega, Nat.pow_succ']; omega
  have hstep : ∀ left ∈ support ((simulateQ randomOracle (Concrete.treeNode P secret l.val
      (Concrete.merkleNodeOfNat (2 * nd.val)) : OracleComp HashSpec Digest)).run ∅),
      ((simulateQ randomOracle (Concrete.treeNode P secret l.val
        (Concrete.merkleNodeOfNat (2 * nd.val + 1)) : OracleComp HashSpec Digest)).run left.2 >>=
          fun right ↦ pure (left.1, right.1)) =ᵈ
      (($ᵗ Digest : ProbComp Digest) >>= fun right ↦ pure (left.1, right)) := by
    intro left hleft
    have hdisj : ∀ x, InSubtree l.val (2 * nd.val + 1) P x → left.2 x = none := fun x hx ↦
      onlyQueries_support_cache (treeNode_onlyQueries_inSubtree P secret l.val hl (2 * nd.val) h2j)
        hleft x (fun hL ↦ inSubtree_disjoint_same_level (by omega) hL hx)
    have hrun := OnlyQueries.run_overlay (treeNode_onlyQueries_inSubtree P secret l.val hl
      (2 * nd.val + 1) h2j1) hdisj ∅
    rw [overlay_empty] at hrun
    rw [hrun, bind_map_left]
    have hmap : ((fun right : Digest × QueryCache HashSpec ↦ (left.1, right.1)) <$>
        (simulateQ randomOracle (Concrete.treeNode P secret l.val
          (Concrete.merkleNodeOfNat (2 * nd.val + 1)) : OracleComp HashSpec Digest)).run ∅) =ᵈ
        ((fun r : Digest ↦ (left.1, r)) <$> ($ᵗ Digest : ProbComp Digest)) := by
      have hu := evalDist_treeNode_output_uniform P secret hl h2j1
      simpa only [Functor.map_map] using hu.map (fun r ↦ (left.1, r))
    refine (EvalDistEq.of_eq ?_).trans (hmap.trans (.of_eq ?_))
    · rw [map_eq_bind_pure_comp]; rfl
    · rw [map_eq_bind_pure_comp]; rfl
  refine (OracleComp.EvalDistEq.bind_congr_of_support _ hstep).trans ?_
  have hL := evalDist_treeNode_output_uniform P secret hl h2j
  simpa only [bind_map_left] using hL.bind_left (fun left ↦ ($ᵗ Digest : ProbComp Digest) >>=
    fun right ↦ pure (left, right))

/-! ## Splitting `sampleSurr` across disjoint slot sets -/

/-- The cache placing `out s` at `x` whenever `t s = some x`. -/
noncomputable def slotCache (r : LeafRange) (t : ActiveSlot r → Option HashInput)
    (out : ActiveSlot r → HashOutput) : QueryCache HashSpec :=
  QueryCache.ofFn fun x ↦
    if h : ∃ s : ActiveSlot r, t s = some x then some (out h.choose) else none

theorem slotCache_empty (r : LeafRange) (out : ActiveSlot r → HashOutput) :
    slotCache r (fun _ ↦ none) out = ∅ := by
  refine QueryCache.ext fun x ↦ ?_
  simp [slotCache]

theorem slotCache_apply_of_some {r : LeafRange} {t : ActiveSlot r → Option HashInput}
    (hinj : ∀ s₁ s₂ x, t s₁ = some x → t s₂ = some x → s₁ = s₂)
    (out : ActiveSlot r → HashOutput) {s : ActiveSlot r} {x : HashInput} (hs : t s = some x) :
    slotCache r t out x = some (out s) := by
  have hex : ∃ s' : ActiveSlot r, t s' = some x := ⟨s, hs⟩
  simp only [slotCache, QueryCache.ofFn_apply, dite_eq_left hex]
  congr 1
  exact congrArg out (hinj hex.choose s x hex.choose_spec hs)

theorem slotCache_apply_of_none {r : LeafRange} {t : ActiveSlot r → Option HashInput}
    (out : ActiveSlot r → HashOutput) {x : HashInput} (hx : ∀ s, t s ≠ some x) :
    slotCache r t out x = none := by
  have hnot : ¬∃ s : ActiveSlot r, t s = some x := fun ⟨s, hs⟩ ↦ hx s hs
  simp only [slotCache, QueryCache.ofFn_apply, dite_eq_right hnot]

theorem slotCache_single (r : LeafRange) (s : ActiveSlot r) (topIn : HashInput)
    (out : ActiveSlot r → HashOutput) (c : QueryCache HashSpec) (hfresh : c topIn = none) :
    overlay (slotCache r (Function.update (fun _ ↦ none) s (some topIn)) out) c =
      c.cacheQuery topIn (out s) := by
  have hinj : ∀ s₁ s₂ x, Function.update (fun _ ↦ none) s (some topIn) s₁ = some x →
      Function.update (fun _ ↦ none) s (some topIn) s₂ = some x → s₁ = s₂ := by
    intro s₁ s₂ x h₁ h₂
    by_cases hs₁ : s₁ = s <;> by_cases hs₂ : s₂ = s
    · exact hs₁.trans hs₂.symm
    · simp [Function.update, hs₂] at h₂
    · simp [Function.update, hs₁] at h₁
    · simp [Function.update, hs₁] at h₁
  refine QueryCache.ext fun x ↦ ?_
  by_cases hx : x = topIn
  · subst hx
    have hself : Function.update (fun _ ↦ none) s (some x) s = some x := by simp
    rw [QueryCache.cacheQuery_self, overlay_of_some (slotCache_apply_of_some hinj out hself)]
  · rw [QueryCache.cacheQuery_of_ne _ _ hx]
    have hnone : ∀ s', Function.update (fun _ ↦ none) s (some topIn) s' ≠ some x := by
      intro s'
      by_cases hs' : s' = s
      · subst hs'; simp [Ne.symm hx]
      · simp [Function.update, hs']
    rw [overlay_of_none (slotCache_apply_of_none out hnone)]

theorem slotCache_union {r : LeafRange} {tL tR : ActiveSlot r → Option HashInput}
    (hL : ∀ s₁ s₂ x, tL s₁ = some x → tL s₂ = some x → s₁ = s₂)
    (hR : ∀ s₁ s₂ x, tR s₁ = some x → tR s₂ = some x → s₁ = s₂)
    (hdisjS : ∀ s, tL s = none ∨ tR s = none)
    (hdisjX : ∀ s₁ s₂ x, tL s₁ = some x → tR s₂ = some x → False)
    (out : ActiveSlot r → HashOutput) :
    overlay (slotCache r tL out) (slotCache r tR out) =
      slotCache r (fun s ↦ (tL s).or (tR s)) out := by
  have hU : ∀ s₁ s₂ x, (tL s₁).or (tR s₁) = some x → (tL s₂).or (tR s₂) = some x → s₁ = s₂ := by
    intro s₁ s₂ x h₁ h₂
    rcases hdisjS s₁ with hL1 | hR1 <;> rcases hdisjS s₂ with hL2 | hR2
    · simp [hL1] at h₁; simp [hL2] at h₂; exact hR s₁ s₂ x h₁ h₂
    · simp [hL1] at h₁; simp [hR2] at h₂; exact (hdisjX s₂ s₁ x h₂ h₁).elim
    · simp [hR1] at h₁; simp [hL2] at h₂; exact (hdisjX s₁ s₂ x h₁ h₂).elim
    · simp [hR1] at h₁; simp [hR2] at h₂; exact hL s₁ s₂ x h₁ h₂
  refine QueryCache.ext fun x ↦ ?_
  by_cases hxL : ∃ s, tL s = some x
  · obtain ⟨s, hs⟩ := hxL
    have hsU : (tL s).or (tR s) = some x := by simp [hs]
    rw [overlay_of_some (slotCache_apply_of_some hL out hs), slotCache_apply_of_some hU out hsU]
  · push Not at hxL
    rw [overlay_of_none (slotCache_apply_of_none out hxL)]
    by_cases hxR : ∃ s, tR s = some x
    · obtain ⟨s, hs⟩ := hxR
      have hsL : tL s = none := (hdisjS s).resolve_right (by simp [hs])
      have hsU : (tL s).or (tR s) = some x := by simp [hsL, hs]
      rw [slotCache_apply_of_some hR out hs, slotCache_apply_of_some hU out hsU]
    · push Not at hxR
      rw [slotCache_apply_of_none out hxR, slotCache_apply_of_none out]
      intro s
      rcases hdisjS s with hLs | hRs
      · simpa [hLs] using hxR s
      · simpa [hRs] using hxL s

set_option linter.style.haveILetI false in
/-- Sampling one `out ← sampleSurr r` is the same as sampling a single coordinate `s` independently
from the remaining coordinates. -/
theorem evalDist_sampleSurr_single (r : LeafRange) (s : ActiveSlot r) {α : Type}
    (k : HashOutput → ProbComp α) :
    (sampleSurr r >>= fun out ↦ k (out s)) =ᵈ (($ᵗ HashOutput : ProbComp HashOutput) >>= k) := by
  let e : (ActiveSlot r → HashOutput) ≃ HashOutput × ({ s' : ActiveSlot r // s' ≠ s } → HashOutput) :=
    { toFun := fun f ↦ (f s, fun s' ↦ f s'.val)
      invFun := fun p s' ↦ if h : s' = s then p.1 else p.2 ⟨s', h⟩
      left_inv := fun f ↦ by
        funext s'
        by_cases h : s' = s
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨a, g⟩ ↦ by
        refine Prod.ext (by simp) (funext fun ⟨s', hs'⟩ ↦ by simp [hs']) }
  letI := surrSampleable r
  letI : SampleableType ({ s' : ActiveSlot r // s' ≠ s } → HashOutput) := SampleableType.ofFintype _
  have hbij := SampleableType.map_uniformSample_evalDistEq_of_bijective
    (α := ActiveSlot r → HashOutput) e.bijective
  have hfst : ((fun out : ActiveSlot r → HashOutput ↦ out s) <$> sampleSurr r) =ᵈ
      ($ᵗ HashOutput : ProbComp HashOutput) := by
    have hcomp : (fun out : ActiveSlot r → HashOutput ↦ out s) <$> sampleSurr r =
        Prod.fst <$> (e <$> ($ᵗ (ActiveSlot r → HashOutput))) := by
      rw [Functor.map_map]; rfl
    rw [hcomp]
    refine (hbij.map Prod.fst).trans ?_
    rw [SampleableType.uniformSample_prod_eq_bind]
    simp only [map_bind, map_pure]
    have hconst : ∀ a : HashOutput, (($ᵗ ({ s' : ActiveSlot r // s' ≠ s } → HashOutput)) >>=
        fun _ ↦ (pure a : ProbComp HashOutput)) =ᵈ pure a := fun a ↦
      OracleComp.EvalDistEq.bind_const _ _
    exact (EvalDistEq.bind_right _ hconst).trans (by simp)
  exact ((EvalDistEq.of_eq (bind_map_left _ _ _).symm).trans (hfst.bind_left k))

set_option linter.style.haveILetI false in
/-- Splitting a uniform function `ActiveSlot r → HashOutput` along any decidable predicate `P`. -/
theorem evalDist_sampleSurr_split (r : LeafRange) (P : ActiveSlot r → Prop) [DecidablePred P] :
    (do
      let a ← sampleSurr r
      let b ← sampleSurr r
      pure (fun s ↦ if P s then a s else b s)) =ᵈ sampleSurr r := by
  let swap : (ActiveSlot r → HashOutput) × (ActiveSlot r → HashOutput) →
      (ActiveSlot r → HashOutput) × (ActiveSlot r → HashOutput) :=
    fun p ↦ (fun s ↦ if P s then p.1 s else p.2 s, fun s ↦ if P s then p.2 s else p.1 s)
  have hinv : Function.Involutive swap := by
    rintro ⟨a, b⟩
    refine Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_) <;>
      by_cases h : P s <;> simp [swap, h]
  letI := surrSampleable r
  have hbij := SampleableType.map_uniformSample_evalDistEq_of_bijective hinv.bijective
  have hprod : (Prod.fst <$> (swap <$> ($ᵗ ((ActiveSlot r → HashOutput) × (ActiveSlot r → HashOutput))))) =ᵈ
      sampleSurr r := by
    refine (hbij.map Prod.fst).trans ?_
    rw [SampleableType.uniformSample_prod_eq_bind]
    simp only [map_bind, map_pure]
    have hconst : ∀ a : ActiveSlot r → HashOutput,
        (($ᵗ (ActiveSlot r → HashOutput)) >>= fun _ ↦ pure a) =ᵈ pure a :=
      fun a ↦ OracleComp.EvalDistEq.bind_const _ _
    exact (EvalDistEq.bind_right _ hconst).trans (by simp [sampleSurr])
  refine (EvalDistEq.of_eq ?_).trans hprod
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [map_bind, map_pure]
  rfl

/-! ## Recursive decomposition of `Concrete.honestKeygen` -/

/-- Run every maximal pruned subtree below `(level, j)` except its final top hash, returning the
map of top-hash inputs and the combined below-top cache. -/
noncomputable def prunedSubtreesBelow (r : LeafRange) (P : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) :
    ℕ → ℕ → ProbComp ((ActiveSlot r → Option HashInput) × QueryCache HashSpec)
  | 0, j =>
      if ActiveNode r 0 j then
        pure (fun _ ↦ none, ∅)
      else
        match h : surrogateSlot? r 0 j with
        | some slot => do
            let res ← (simulateQ randomOracle (treeNodeTopInput P secret 0 j)).run ∅
            pure (Function.update (fun _ ↦ none)
              ⟨slot, ((surrogateSlot?_eq_some_iff r 0 j slot).1 h).1⟩ (some res.1), res.2)
        | none => pure (fun _ ↦ none, ∅)
  | level + 1, j =>
      if ActiveNode r (level + 1) j then do
        let left ← prunedSubtreesBelow r P secret level (2 * j)
        let right ← prunedSubtreesBelow r P secret level (2 * j + 1)
        pure (fun s ↦ (left.1 s).or (right.1 s), overlay left.2 right.2)
      else
        match h : surrogateSlot? r (level + 1) j with
        | some slot => do
            let res ← (simulateQ randomOracle (treeNodeTopInput P secret (level + 1) j)).run ∅
            pure (Function.update (fun _ ↦ none)
              ⟨slot, ((surrogateSlot?_eq_some_iff r (level + 1) j slot).1 h).1⟩ (some res.1), res.2)
        | none => pure (fun _ ↦ none, ∅)

/-- Predicate stating that slot `s` lies inside subtree `(level, j)`. -/
def SlotInSubtree (r : LeafRange) (level j : ℕ) (s : ActiveSlot r) : Prop :=
  s.val.1.val ≤ level ∧ slotNode r s.val / 2 ^ (level - s.val.1.val) = j

instance (r : LeafRange) (level j : ℕ) : DecidablePred (SlotInSubtree r level j) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

theorem slotInSubtree_child_disjoint {r : LeafRange} {level j : ℕ} {s : ActiveSlot r}
    (hL : SlotInSubtree r level (2 * j) s) (hR : SlotInSubtree r level (2 * j + 1) s) : False := by
  have := hL.2.symm.trans hR.2
  omega

theorem slotInSubtree_left_imp {r : LeafRange} {level j : ℕ} {s : ActiveSlot r}
    (hL : SlotInSubtree r level (2 * j) s) : SlotInSubtree r (level + 1) j s := by
  have hle := hL.1
  refine ⟨by omega, ?_⟩
  rw [show level + 1 - s.val.1.val = (level - s.val.1.val) + 1 by omega,
    Nat.pow_succ, ← Nat.div_div_eq_div_mul, hL.2]; omega

theorem slotInSubtree_right_imp {r : LeafRange} {level j : ℕ} {s : ActiveSlot r}
    (hR : SlotInSubtree r level (2 * j + 1) s) : SlotInSubtree r (level + 1) j s := by
  have hle := hR.1
  refine ⟨by omega, ?_⟩
  rw [show level + 1 - s.val.1.val = (level - s.val.1.val) + 1 by omega,
    Nat.pow_succ, ← Nat.div_div_eq_div_mul, hR.2]; omega

/-- Structural invariant on `(t, c) ∈ support (prunedSubtreesBelow r P secret level j)`. -/
structure BelowInv (r : LeafRange) (P : PublicParameter) (level j : ℕ)
    (t : ActiveSlot r → Option HashInput) (c : QueryCache HashSpec) : Prop where
  slot_in : ∀ s x, t s = some x → SlotInSubtree r level j s
  top_inSubtree : ∀ s x, t s = some x → InSubtree level j P x
  top_pruned : ∀ s x, t s = some x → PrunedTweakable r P x
  top_fresh : ∀ s x, t s = some x → c x = none
  top_inj : ∀ s₁ s₂ x, t s₁ = some x → t s₂ = some x → s₁ = s₂
  cache_inSubtree : ∀ x, ¬InSubtree level j P x → c x = none
  cache_pruned : ∀ x, ¬PrunedTweakable r P x → c x = none

theorem prunedSubtreesBelow_inv (r : LeafRange) (P : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) :
    ∀ (level : ℕ), level ≤ 32 → ∀ (j : ℕ), j < 2 ^ (32 - level) →
      (ActiveNode r level j ∨ MaximalPruned r level j) →
      ∀ p ∈ support (prunedSubtreesBelow r P secret level j), BelowInv r P level j p.1 p.2
  | 0, _, j, hj, hor, p, hp => by
      unfold prunedSubtreesBelow at hp
      by_cases hact : ActiveNode r 0 j
      · rw [ite_eq_left hact, support_pure, Set.mem_singleton_iff] at hp
        subst hp
        exact ⟨(fun _ _ h ↦ nomatch h), (fun _ _ h ↦ nomatch h), (fun _ _ h ↦ nomatch h),
          (fun _ _ h ↦ nomatch h), (fun _ _ _ h ↦ nomatch h), (fun _ _ ↦ rfl), (fun _ _ ↦ rfl)⟩
      · rw [ite_eq_right hact] at hp
        split at hp
        · next slot hs =>
          have ⟨hsa, hlv, hnd⟩ := (surrogateSlot?_eq_some_iff r 0 j slot).1 hs
          rw [mem_support_bind_iff] at hp
          obtain ⟨res, hres, hpure⟩ := hp
          simp only [support_pure, Set.mem_singleton_iff] at hpure
          subst hpure
          have ⟨hIn, hNotStrict, hNone⟩ := treeNodeTopInput_support P secret (by omega) hj hres
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro s x hx
            by_cases hseq : s = ⟨slot, hsa⟩
            · subst hseq; exact ⟨by simp [hlv], by simp [hlv, hnd]⟩
            · simp [Function.update, hseq] at hx
          · intro s x hx
            by_cases hseq : s = ⟨slot, hsa⟩
            · subst hseq; simp at hx; rwa [← hx]
            · simp [Function.update, hseq] at hx
          · intro s x hx
            by_cases hseq : s = ⟨slot, hsa⟩
            · subst hseq; simp at hx; rw [← hx]; exact inSubtree_of_not_active hact hIn
            · simp [Function.update, hseq] at hx
          · intro s x hx
            by_cases hseq : s = ⟨slot, hsa⟩
            · subst hseq; simp at hx; rw [← hx]; exact hNone _ hNotStrict
            · simp [Function.update, hseq] at hx
          · intro s₁ s₂ x h₁ h₂
            by_cases hs1 : s₁ = ⟨slot, hsa⟩ <;> by_cases hs2 : s₂ = ⟨slot, hsa⟩
            · exact hs1.trans hs2.symm
            · simp [Function.update, hs2] at h₂
            · simp [Function.update, hs1] at h₁
            · simp [Function.update, hs1] at h₁
          · intro x hx
            exact hNone x (fun hs' ↦ hx (strictInSubtree_imp_inSubtree hs'))
          · intro x hx
            exact hNone x (fun hs' ↦ hx (inSubtree_of_not_active hact (strictInSubtree_imp_inSubtree hs')))
        · next hs =>
          rw [support_pure, Set.mem_singleton_iff] at hp
          subst hp
          exact ⟨(fun _ _ h ↦ nomatch h), (fun _ _ h ↦ nomatch h), (fun _ _ h ↦ nomatch h),
            (fun _ _ h ↦ nomatch h), (fun _ _ _ h ↦ nomatch h), (fun _ _ ↦ rfl), (fun _ _ ↦ rfl)⟩
  | level + 1, hlevel, j, hj, hor, p, hp => by
      unfold prunedSubtreesBelow at hp
      by_cases hact : ActiveNode r (level + 1) j
      · rw [ite_eq_left hact, mem_support_bind_iff] at hp
        obtain ⟨L, hL, hp⟩ := hp
        rw [mem_support_bind_iff] at hp
        obtain ⟨R, hR, hpure⟩ := hp
        simp only [support_pure, Set.mem_singleton_iff] at hpure
        subst hpure
        have h2j : 2 * j < 2 ^ (32 - level) := by
          rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
        have h2j1 : 2 * j + 1 < 2 ^ (32 - level) := by
          rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
        have hLor : ActiveNode r level (2 * j) ∨ MaximalPruned r level (2 * j) := by
          by_cases h : ActiveNode r level (2 * j)
          · exact Or.inl h
          · exact Or.inr ⟨by show level < 32; omega, h, by rw [Nat.mul_div_right _ (by decide)]; exact hact⟩
        have hRor : ActiveNode r level (2 * j + 1) ∨ MaximalPruned r level (2 * j + 1) := by
          by_cases h : ActiveNode r level (2 * j + 1)
          · exact Or.inl h
          · exact Or.inr ⟨by show level < 32; omega, h, by rw [show (2 * j + 1) / 2 = j by omega]; exact hact⟩
        have invL := prunedSubtreesBelow_inv r P secret level (by omega) (2 * j) h2j hLor L hL
        have invR := prunedSubtreesBelow_inv r P secret level (by omega) (2 * j + 1) h2j1 hRor R hR
        have hdisjS : ∀ s, L.1 s = none ∨ R.1 s = none := by
          intro s
          cases hLs : L.1 s with
          | none => exact Or.inl rfl
          | some x =>
            cases hRs : R.1 s with
            | none => exact Or.inr rfl
            | some y => exact (slotInSubtree_child_disjoint (invL.slot_in s x hLs)
                (invR.slot_in s y hRs)).elim
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro s x hx
          rcases hdisjS s with hLs | hRs
          · simp [hLs] at hx; exact slotInSubtree_right_imp (invR.slot_in s x hx)
          · simp [hRs] at hx; exact slotInSubtree_left_imp (invL.slot_in s x hx)
        · intro s x hx
          rcases hdisjS s with hLs | hRs
          · simp [hLs] at hx; exact inSubtree_child_right (invR.top_inSubtree s x hx)
          · simp [hRs] at hx; exact inSubtree_child_left (invL.top_inSubtree s x hx)
        · intro s x hx
          rcases hdisjS s with hLs | hRs
          · simp [hLs] at hx; exact invR.top_pruned s x hx
          · simp [hRs] at hx; exact invL.top_pruned s x hx
        · intro s x hx
          rcases hdisjS s with hLs | hRs
          · simp [hLs] at hx
            rw [overlay_of_none (invL.cache_inSubtree x fun hInL ↦
              inSubtree_disjoint_same_level (by omega) hInL (invR.top_inSubtree s x hx))]
            exact invR.top_fresh s x hx
          · simp [hRs] at hx
            rw [overlay_of_none (invL.top_fresh s x hx)]
            exact invR.cache_inSubtree x fun hInR ↦
              inSubtree_disjoint_same_level (by omega) (invL.top_inSubtree s x hx) hInR
        · intro s₁ s₂ x h₁ h₂
          rcases hdisjS s₁ with hL1 | hR1 <;> rcases hdisjS s₂ with hL2 | hR2
          · simp [hL1] at h₁; simp [hL2] at h₂; exact invR.top_inj s₁ s₂ x h₁ h₂
          · simp [hL1] at h₁; simp [hR2] at h₂
            exact (inSubtree_disjoint_same_level (by omega)
              (invL.top_inSubtree s₂ x h₂) (invR.top_inSubtree s₁ x h₁)).elim
          · simp [hR1] at h₁; simp [hL2] at h₂
            exact (inSubtree_disjoint_same_level (by omega)
              (invL.top_inSubtree s₁ x h₁) (invR.top_inSubtree s₂ x h₂)).elim
          · simp [hR1] at h₁; simp [hR2] at h₂; exact invL.top_inj s₁ s₂ x h₁ h₂
        · intro x hx
          rw [overlay_of_none (invL.cache_inSubtree x fun h ↦ hx (inSubtree_child_left h)),
            invR.cache_inSubtree x fun h ↦ hx (inSubtree_child_right h)]
        · intro x hx
          rw [overlay_of_none (invL.cache_pruned x hx), invR.cache_pruned x hx]
      · rw [ite_eq_right hact] at hp
        split at hp
        · next slot hs =>
          have ⟨hsa, hlv, hnd⟩ := (surrogateSlot?_eq_some_iff r (level + 1) j slot).1 hs
          rw [mem_support_bind_iff] at hp
          obtain ⟨res, hres, hpure⟩ := hp
          simp only [support_pure, Set.mem_singleton_iff] at hpure
          subst hpure
          have ⟨hIn, hNotStrict, hNone⟩ := treeNodeTopInput_support P secret hlevel hj hres
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro s x hx
            by_cases hseq : s = ⟨slot, hsa⟩
            · subst hseq; exact ⟨by simp [hlv], by simp [hlv, hnd]⟩
            · simp [Function.update, hseq] at hx
          · intro s x hx
            by_cases hseq : s = ⟨slot, hsa⟩
            · subst hseq; simp at hx; rwa [← hx]
            · simp [Function.update, hseq] at hx
          · intro s x hx
            by_cases hseq : s = ⟨slot, hsa⟩
            · subst hseq; simp at hx; rw [← hx]; exact inSubtree_of_not_active hact hIn
            · simp [Function.update, hseq] at hx
          · intro s x hx
            by_cases hseq : s = ⟨slot, hsa⟩
            · subst hseq; simp at hx; rw [← hx]; exact hNone _ hNotStrict
            · simp [Function.update, hseq] at hx
          · intro s₁ s₂ x h₁ h₂
            by_cases hs1 : s₁ = ⟨slot, hsa⟩ <;> by_cases hs2 : s₂ = ⟨slot, hsa⟩
            · exact hs1.trans hs2.symm
            · simp [Function.update, hs2] at h₂
            · simp [Function.update, hs1] at h₁
            · simp [Function.update, hs1] at h₁
          · intro x hx
            exact hNone x (fun hs' ↦ hx (strictInSubtree_imp_inSubtree hs'))
          · intro x hx
            exact hNone x (fun hs' ↦ hx (inSubtree_of_not_active hact (strictInSubtree_imp_inSubtree hs')))
        · next hs =>
          rw [support_pure, Set.mem_singleton_iff] at hp
          subst hp
          exact ⟨(fun _ _ h ↦ nomatch h), (fun _ _ h ↦ nomatch h), (fun _ _ h ↦ nomatch h),
            (fun _ _ h ↦ nomatch h), (fun _ _ _ h ↦ nomatch h), (fun _ _ ↦ rfl), (fun _ _ ↦ rfl)⟩

/-- `prunedTreeNode` depends on `surr` only at slots in `SlotInSubtree r level j`. -/
theorem prunedTreeNode_congr_surr (r : LeafRange) (P : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) :
    ∀ (level : ℕ), level ≤ 32 → ∀ (j : ℕ) (s₁ s₂ : ActiveSlot r → Digest),
      (∀ s, SlotInSubtree r level j s → s₁ s = s₂ s) →
      prunedTreeNode r P secret s₁ level j = prunedTreeNode r P secret s₂ level j
  | 0, _, j, s₁, s₂, h => by
      unfold prunedTreeNode
      by_cases hact : ActiveNode r 0 j
      · rw [ite_eq_left hact, ite_eq_left hact]
      · rw [ite_eq_right hact, ite_eq_right hact]
        split
        · next slot hs =>
          have ⟨hsa, hlv, hnd⟩ := (surrogateSlot?_eq_some_iff r 0 j slot).1 hs
          congr 1
          exact h ⟨slot, hsa⟩ ⟨by simp [hlv], by simp [hlv, hnd]⟩
        · rfl
  | level + 1, hlevel, j, s₁, s₂, h => by
      unfold prunedTreeNode
      by_cases hact : ActiveNode r (level + 1) j
      · rw [ite_eq_left hact, ite_eq_left hact]
        rw [prunedTreeNode_congr_surr r P secret level (by omega) (2 * j) s₁ s₂
            (fun s hs ↦ h s (slotInSubtree_left_imp hs)),
          prunedTreeNode_congr_surr r P secret level (by omega) (2 * j + 1) s₁ s₂
            (fun s hs ↦ h s (slotInSubtree_right_imp hs))]
      · rw [ite_eq_right hact, ite_eq_right hact]
        split
        · next slot hs =>
          have ⟨hsa, hlv, hnd⟩ := (surrogateSlot?_eq_some_iff r (level + 1) j slot).1 hs
          congr 1
          exact h ⟨slot, hsa⟩ ⟨by simp [hlv], by simp [hlv, hnd]⟩
        · rfl

theorem slotCache_congr {r : LeafRange} {P : ActiveSlot r → Prop} {t : ActiveSlot r → Option HashInput}
    (hslot : ∀ s x, t s = some x → P s) {out₁ out₂ : ActiveSlot r → HashOutput}
    (hout : ∀ s, P s → out₁ s = out₂ s) :
    slotCache r t out₁ = slotCache r t out₂ := by
  refine QueryCache.ext fun x ↦ ?_
  simp only [slotCache, QueryCache.ofFn_apply]
  split_ifs with hex
  · congr 1
    exact hout hex.choose (hslot hex.choose x hex.choose_spec)
  · rfl

private theorem overlay_rearrange
    (sL bL aL sR bR aR t : QueryCache HashSpec)
    (h1 : ∀ x, sL x = none ∨ aL x = none) (h2 : ∀ x, bL x = none ∨ aL x = none)
    (h3 : ∀ x, sR x = none ∨ aL x = none) (h4 : ∀ x, bR x = none ∨ aL x = none)
    (h5 : ∀ x, bL x = none ∨ sR x = none) :
    overlay (overlay (overlay (overlay sL bL) aL) (overlay (overlay sR bR) aR)) t =
      overlay (overlay (overlay sL sR) (overlay bL bR)) (overlay (overlay aL aR) t) := by
  refine QueryCache.ext fun x ↦ ?_
  have p1 := h1 x; have p2 := h2 x; have p3 := h3 x; have p4 := h4 x; have p5 := h5 x
  simp only [overlay, QueryCache.ofFn_apply]
  cases hsL : sL x <;> cases hbL : bL x <;> cases haL : aL x <;>
    cases hsR : sR x <;> cases hbR : bR x <;> simp_all

/-- **Main recursive split theorem**: running `Concrete.treeNode` at any active or maximal pruned
node `(level, j)` from `∅` has the exact same distribution as running `prunedSubtreesBelow`, drawing
independent uniform boundary outputs `out ← sampleSurr r`, and running `prunedTreeNode` from `∅`,
with the pruned cache laid over the active cache. -/
theorem evalDist_treeNode_split (r : LeafRange) (P : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) :
    ∀ (level : ℕ), level ≤ 32 → ∀ (j : ℕ), j < 2 ^ (32 - level) →
      (ActiveNode r level j ∨ MaximalPruned r level j) →
      ((simulateQ randomOracle (Concrete.treeNode P secret level
          (Concrete.merkleNodeOfNat j) : OracleComp HashSpec Digest)).run ∅) =ᵈ
        (do
          let below ← prunedSubtreesBelow r P secret level j
          let out ← sampleSurr r
          let act ← (simulateQ randomOracle (prunedTreeNode r P secret
            (fun s ↦ truncateHash (out s)) level j)).run ∅
          pure (act.1, overlay (overlay (slotCache r below.1 out) below.2) act.2))
  | 0, _, j, hj, hor => by
      by_cases hact : ActiveNode r 0 j
      · unfold prunedSubtreesBelow prunedTreeNode
        simp only [ite_eq_left hact, pure_bind, slotCache_empty, overlay_empty, empty_overlay,
          Prod.mk.eta, bind_pure]
        exact (OracleComp.EvalDistEq.bind_const (sampleSurr r) _).symm
      · have hm : MaximalPruned r 0 j := hor.resolve_left hact
        obtain ⟨slot, hsa, hlv, hnd⟩ := (maximalPruned_iff_exists_slot r 0 j).1 hm
        have hs : surrogateSlot? r 0 j = some slot := by
          rw [surrogateSlot?_eq_some_iff]; exact ⟨hsa, hlv, hnd⟩
        refine (evalDist_treeNode_splitTop P secret (by omega) hj).trans ?_
        unfold prunedSubtreesBelow prunedTreeNode
        simp only [ite_eq_right hact]
        split
        · next slot' hs' =>
          have hseq : slot' = slot := Option.some.inj (hs'.symm.trans hs)
          subst hseq
          simp only [bind_assoc, pure_bind]
          apply OracleComp.EvalDistEq.bind_congr_of_support
          intro res hres
          have ⟨_, hnotStrict, hnone⟩ := treeNodeTopInput_support P secret (by omega) hj hres
          have hfresh : res.2 res.1 = none := hnone res.1 hnotStrict
          refine (evalDist_sampleSurr_single r ⟨slot', hsa⟩ fun o ↦
            pure (truncateHash o, res.2.cacheQuery res.1 o)).symm.trans (.of_eq ?_)
          refine bind_congr fun out ↦ ?_
          split
          · next sl2 hs2 =>
            have h2 : sl2 = slot' := Option.some.inj (hs2.symm.trans hs')
            subst h2
            simp only [simulateQ_pure, StateT.run_pure, pure_bind, overlay_empty]
            rw [slotCache_single r ⟨sl2, hsa⟩ res.1 out res.2 hfresh]
          · next hs2 => rw [hs'] at hs2; cases hs2
        · next hs' => rw [hs] at hs'; cases hs'
  | level + 1, hlevel, j, hj, hor => by
      by_cases hact : ActiveNode r (level + 1) j
      · have hlt : level < treeHeight := by simp only [treeHeight]; omega
        have hjlt : j < lifetime :=
          lt_of_lt_of_le hj (by
            show 2 ^ (32 - (level + 1)) ≤ 2 ^ 32
            exact Nat.pow_le_pow_right (by decide) (by omega))
        have h2j : 2 * j < 2 ^ (32 - level) := by
          rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
        have h2j1 : 2 * j + 1 < 2 ^ (32 - level) := by
          rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
        have hLor : ActiveNode r level (2 * j) ∨ MaximalPruned r level (2 * j) := by
          by_cases h : ActiveNode r level (2 * j)
          · exact Or.inl h
          · exact Or.inr ⟨by show level < 32; omega, h, by rw [Nat.mul_div_right _ (by decide)]; exact hact⟩
        have hRor : ActiveNode r level (2 * j + 1) ∨ MaximalPruned r level (2 * j + 1) := by
          by_cases h : ActiveNode r level (2 * j + 1)
          · exact Or.inl h
          · exact Or.inr ⟨by show level < 32; omega, h, by rw [show (2 * j + 1) / 2 = j by omega]; exact hact⟩
        -- Unfold LHS `treeNode` and strip left cache from right subtree + nodeHash.
        have hlhs : ((simulateQ randomOracle (Concrete.treeNode P secret (level + 1)
              (Concrete.merkleNodeOfNat j) : OracleComp HashSpec Digest)).run ∅) =ᵈ
            (do
              let left ← (simulateQ randomOracle (Concrete.treeNode P secret level
                (Concrete.merkleNodeOfNat (2 * j)) : OracleComp HashSpec Digest)).run ∅
              let right ← (simulateQ randomOracle (Concrete.treeNode P secret level
                (Concrete.merkleNodeOfNat (2 * j + 1)) : OracleComp HashSpec Digest)).run ∅
              let top ← (simulateQ randomOracle (Concrete.nodeHash P ⟨level, hlt⟩
                (Concrete.merkleNodeOfNat j) left.1 right.1 : OracleComp HashSpec Digest)).run ∅
              pure (top.1, overlay (overlay left.2 right.2) top.2)) := by
          rw [Concrete.treeNode_succ_eq]
          rw [childNode_merkleNodeOfNat j false hjlt, childNode_merkleNodeOfNat j true hjlt]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, dite_eq_left hlt,
            simulateQ_bind, StateT.run_bind]
          apply OracleComp.EvalDistEq.bind_congr_of_support
          intro left hleft
          have hdisjLR : ∀ x, InSubtree level (2 * j + 1) P x → left.2 x = none := fun x hx ↦
            onlyQueries_support_cache (treeNode_onlyQueries_inSubtree P secret level (by omega)
              (2 * j) h2j) hleft x (fun hL ↦ inSubtree_disjoint_same_level (by omega) hL hx)
          have hrunR := OnlyQueries.run_overlay (treeNode_onlyQueries_inSubtree P secret level
            (by omega) (2 * j + 1) h2j1) hdisjLR ∅
          rw [overlay_empty] at hrunR
          rw [hrunR, bind_map_left]
          apply OracleComp.EvalDistEq.bind_congr_of_support
          intro right hright
          have htop_oq : OnlyQueries (fun x ↦ x = Concrete.CacheView.merkleInput P ⟨level, hlt⟩
              (Concrete.merkleNodeOfNat j) left.1 right.1)
              (Concrete.nodeHash P ⟨level, hlt⟩ (Concrete.merkleNodeOfNat j) left.1 right.1 :
                OracleComp HashSpec Digest) := by
            unfold Concrete.nodeHash Concrete.tweakableHash Concrete.oracleHash
            rw [HasQuery.instOfMonadLift_query]
            exact OnlyQueries.query (S := fun x ↦ x = Concrete.CacheView.merkleInput P ⟨level, hlt⟩
              (Concrete.merkleNodeOfNat j) left.1 right.1) _ rfl _ fun _ ↦ .pure _
          have hdisjT : ∀ x, x = Concrete.CacheView.merkleInput P ⟨level, hlt⟩
              (Concrete.merkleNodeOfNat j) left.1 right.1 → overlay left.2 right.2 x = none := by
            rintro x rfl
            have hnot := not_strictInSubtree_succ_merkle level j hlt P (Concrete.merkleNodeOfNat j)
              left.1 right.1
            rw [overlay_of_none (onlyQueries_support_cache (treeNode_onlyQueries_inSubtree P secret
                level (by omega) (2 * j) h2j) hleft _ fun hL ↦ hnot (Or.inl hL)),
              onlyQueries_support_cache (treeNode_onlyQueries_inSubtree P secret level (by omega)
                (2 * j + 1) h2j1) hright _ fun hR ↦ hnot (Or.inr hR)]
            rfl
          have hrunT := OnlyQueries.run_overlay htop_oq hdisjT ∅
          rw [overlay_empty] at hrunT
          rw [hrunT, map_eq_bind_pure_comp]
          rfl
        -- Apply IH on both children.
        have ihL := evalDist_treeNode_split r P secret level (by omega) (2 * j) h2j hLor
        have ihR := evalDist_treeNode_split r P secret level (by omega) (2 * j + 1) h2j1 hRor
        have hstep1 : ((simulateQ randomOracle (Concrete.treeNode P secret (level + 1)
              (Concrete.merkleNodeOfNat j) : OracleComp HashSpec Digest)).run ∅) =ᵈ
            (do
              let belowL ← prunedSubtreesBelow r P secret level (2 * j)
              let outL ← sampleSurr r
              let actL ← (simulateQ randomOracle (prunedTreeNode r P secret
                (fun s ↦ truncateHash (outL s)) level (2 * j))).run ∅
              let belowR ← prunedSubtreesBelow r P secret level (2 * j + 1)
              let outR ← sampleSurr r
              let actR ← (simulateQ randomOracle (prunedTreeNode r P secret
                (fun s ↦ truncateHash (outR s)) level (2 * j + 1))).run ∅
              let top ← (simulateQ randomOracle (Concrete.nodeHash P ⟨level, hlt⟩
                (Concrete.merkleNodeOfNat j) actL.1 actR.1 : OracleComp HashSpec Digest)).run ∅
              pure (top.1, overlay (overlay (overlay (overlay (slotCache r belowL.1 outL) belowL.2) actL.2)
                (overlay (overlay (slotCache r belowR.1 outR) belowR.2) actR.2)) top.2)) := by
          refine hlhs.trans ((ihL.bind_left _).trans ?_)
          simp only [bind_assoc, pure_bind]
          refine EvalDistEq.bind_right _ fun _ ↦ EvalDistEq.bind_right _ fun _ ↦
            EvalDistEq.bind_right _ fun _ ↦ (ihR.bind_left _).trans (.of_eq ?_)
          simp only [bind_assoc, pure_bind]
        -- Now swap independent draws to bring `belowL`, `belowR`, then `outL`, `outR`, then `actL`, `actR`, `top`.
        -- Actually even cleaner: combine `(outL, outR)` into a single `out ← sampleSurr r` using
        -- `evalDist_sampleSurr_split` on `SlotInSubtree r level (2 * j)`!
        have hstep2 :
            (do
              let belowL ← prunedSubtreesBelow r P secret level (2 * j)
              let outL ← sampleSurr r
              let actL ← (simulateQ randomOracle (prunedTreeNode r P secret
                (fun s ↦ truncateHash (outL s)) level (2 * j))).run ∅
              let belowR ← prunedSubtreesBelow r P secret level (2 * j + 1)
              let outR ← sampleSurr r
              let actR ← (simulateQ randomOracle (prunedTreeNode r P secret
                (fun s ↦ truncateHash (outR s)) level (2 * j + 1))).run ∅
              let top ← (simulateQ randomOracle (Concrete.nodeHash P ⟨level, hlt⟩
                (Concrete.merkleNodeOfNat j) actL.1 actR.1 : OracleComp HashSpec Digest)).run ∅
              pure (top.1, overlay (overlay (overlay (overlay (slotCache r belowL.1 outL) belowL.2) actL.2)
                (overlay (overlay (slotCache r belowR.1 outR) belowR.2) actR.2)) top.2)) =ᵈ
            (do
              let belowL ← prunedSubtreesBelow r P secret level (2 * j)
              let belowR ← prunedSubtreesBelow r P secret level (2 * j + 1)
              let outL ← sampleSurr r
              let outR ← sampleSurr r
              let actL ← (simulateQ randomOracle (prunedTreeNode r P secret
                (fun s ↦ truncateHash (outL s)) level (2 * j))).run ∅
              let actR ← (simulateQ randomOracle (prunedTreeNode r P secret
                (fun s ↦ truncateHash (outR s)) level (2 * j + 1))).run ∅
              let top ← (simulateQ randomOracle (Concrete.nodeHash P ⟨level, hlt⟩
                (Concrete.merkleNodeOfNat j) actL.1 actR.1 : OracleComp HashSpec Digest)).run ∅
              pure (top.1, overlay (overlay (overlay (overlay (slotCache r belowL.1 outL) belowL.2) actL.2)
                (overlay (overlay (slotCache r belowR.1 outR) belowR.2) actR.2)) top.2)) := by
          refine EvalDistEq.bind_right _ fun belowL ↦ ?_
          refine (EvalDistEq.bind_right _ fun outL ↦
            (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans
              (EvalDistEq.bind_right _ fun belowR ↦
                OracleComp.EvalDistEq.bind_bind_swap _ _ _)).trans ?_
          refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
          exact EvalDistEq.bind_right _ fun belowR ↦
            EvalDistEq.bind_right _ fun outL ↦ EvalDistEq.rfl
        -- Replace `(outL, outR)` with a single `out ← sampleSurr r`.
        have hstep3 :
            (do
              let belowL ← prunedSubtreesBelow r P secret level (2 * j)
              let belowR ← prunedSubtreesBelow r P secret level (2 * j + 1)
              let outL ← sampleSurr r
              let outR ← sampleSurr r
              let actL ← (simulateQ randomOracle (prunedTreeNode r P secret
                (fun s ↦ truncateHash (outL s)) level (2 * j))).run ∅
              let actR ← (simulateQ randomOracle (prunedTreeNode r P secret
                (fun s ↦ truncateHash (outR s)) level (2 * j + 1))).run ∅
              let top ← (simulateQ randomOracle (Concrete.nodeHash P ⟨level, hlt⟩
                (Concrete.merkleNodeOfNat j) actL.1 actR.1 : OracleComp HashSpec Digest)).run ∅
              pure (top.1, overlay (overlay (overlay (overlay (slotCache r belowL.1 outL) belowL.2) actL.2)
                (overlay (overlay (slotCache r belowR.1 outR) belowR.2) actR.2)) top.2)) =ᵈ
            (do
              let belowL ← prunedSubtreesBelow r P secret level (2 * j)
              let belowR ← prunedSubtreesBelow r P secret level (2 * j + 1)
              let out ← sampleSurr r
              let actL ← (simulateQ randomOracle (prunedTreeNode r P secret
                (fun s ↦ truncateHash (out s)) level (2 * j))).run ∅
              let actR ← (simulateQ randomOracle (prunedTreeNode r P secret
                (fun s ↦ truncateHash (out s)) level (2 * j + 1))).run ∅
              let top ← (simulateQ randomOracle (Concrete.nodeHash P ⟨level, hlt⟩
                (Concrete.merkleNodeOfNat j) actL.1 actR.1 : OracleComp HashSpec Digest)).run ∅
              pure (top.1, overlay (overlay (slotCache r (fun s ↦ (belowL.1 s).or (belowR.1 s)) out)
                (overlay belowL.2 belowR.2)) (overlay (overlay actL.2 actR.2) top.2))) := by
          apply OracleComp.EvalDistEq.bind_congr_of_support
          intro belowL hbelowL
          apply OracleComp.EvalDistEq.bind_congr_of_support
          intro belowR hbelowR
          have invL := prunedSubtreesBelow_inv r P secret level (by omega) (2 * j) h2j hLor belowL hbelowL
          have invR := prunedSubtreesBelow_inv r P secret level (by omega) (2 * j + 1) h2j1 hRor belowR hbelowR
          have hdisjS : ∀ s, belowL.1 s = none ∨ belowR.1 s = none := fun s ↦ by
            cases hLs : belowL.1 s with
            | none => exact Or.inl rfl
            | some x =>
              cases hRs : belowR.1 s with
              | none => exact Or.inr rfl
              | some y => exact (slotInSubtree_child_disjoint (invL.slot_in s x hLs)
                  (invR.slot_in s y hRs)).elim
          have hdisjX : ∀ s₁ s₂ x, belowL.1 s₁ = some x → belowR.1 s₂ = some x → False :=
            fun s₁ s₂ x h₁ h₂ ↦ inSubtree_disjoint_same_level (by omega)
              (invL.top_inSubtree s₁ x h₁) (invR.top_inSubtree s₂ x h₂)
          let F : (ActiveSlot r → HashOutput) → ProbComp (Digest × QueryCache HashSpec) := fun out ↦ do
            let actL ← (simulateQ randomOracle (prunedTreeNode r P secret
              (fun s ↦ truncateHash (out s)) level (2 * j))).run ∅
            let actR ← (simulateQ randomOracle (prunedTreeNode r P secret
              (fun s ↦ truncateHash (out s)) level (2 * j + 1))).run ∅
            let top ← (simulateQ randomOracle (Concrete.nodeHash P ⟨level, hlt⟩
              (Concrete.merkleNodeOfNat j) actL.1 actR.1 : OracleComp HashSpec Digest)).run ∅
            pure (top.1, overlay (overlay (slotCache r (fun s ↦ (belowL.1 s).or (belowR.1 s)) out)
              (overlay belowL.2 belowR.2)) (overlay (overlay actL.2 actR.2) top.2))
          refine EvalDistEq.trans ?_
            ((evalDist_sampleSurr_split r (SlotInSubtree r level (2 * j))).bind_left F)
          simp only [bind_assoc, pure_bind, F]
          apply EvalDistEq.bind_right; intro outL
          apply EvalDistEq.bind_right; intro outR
          let out : ActiveSlot r → HashOutput := fun s ↦ if SlotInSubtree r level (2 * j) s then outL s else outR s
          have htreeL : prunedTreeNode r P secret (fun s ↦ truncateHash (outL s)) level (2 * j) =
              prunedTreeNode r P secret (fun s ↦ truncateHash (out s)) level (2 * j) :=
            prunedTreeNode_congr_surr r P secret level (by omega) (2 * j) _ _ fun s hs ↦ by
              simp [out, hs]
          have htreeR : prunedTreeNode r P secret (fun s ↦ truncateHash (outR s)) level (2 * j + 1) =
              prunedTreeNode r P secret (fun s ↦ truncateHash (out s)) level (2 * j + 1) :=
            prunedTreeNode_congr_surr r P secret level (by omega) (2 * j + 1) _ _ fun s hs ↦ by
              have hnot : ¬SlotInSubtree r level (2 * j) s := fun hL ↦ slotInSubtree_child_disjoint hL hs
              simp [out, hnot]
          have hscL : slotCache r belowL.1 outL = slotCache r belowL.1 out :=
            slotCache_congr invL.slot_in fun s hs ↦ by simp [out, hs]
          have hscR : slotCache r belowR.1 outR = slotCache r belowR.1 out :=
            slotCache_congr invR.slot_in fun s hs ↦ by
              have hnot : ¬SlotInSubtree r level (2 * j) s := fun hL ↦ slotInSubtree_child_disjoint hL hs
              simp [out, hnot]
          rw [htreeL, htreeR, hscL, hscR]
          apply OracleComp.EvalDistEq.bind_congr_of_support; intro actL hactL
          apply OracleComp.EvalDistEq.bind_congr_of_support; intro actR hactR
          apply OracleComp.EvalDistEq.bind_congr_of_support; intro top _
          refine .of_eq (congrArg (pure ∘ Prod.mk top.1) ?_)
          -- All four sub-caches (`slotCache L`, `belowL.2`, `slotCache R`, `belowR.2`) are
          -- pairwise disjoint from `actL.2` and `actR.2`!
          have hSL_aL : ∀ x, slotCache r belowL.1 out x = none ∨ actL.2 x = none := fun x ↦ by
            by_cases h : ∃ s, belowL.1 s = some x
            · obtain ⟨s, hs⟩ := h
              exact Or.inr (onlyQueries_support_cache (prunedTreeNode_onlyQueries_active r P secret
                _ level (by omega) (2 * j) h2j) hactL x fun hA ↦
                  activeTweakable_disjoint_prunedTweakable hA (invL.top_pruned s x hs))
            · push Not at h; exact Or.inl (slotCache_apply_of_none out h)
          have hbL_aL : ∀ x, belowL.2 x = none ∨ actL.2 x = none := fun x ↦ by
            by_cases h : PrunedTweakable r P x
            · exact Or.inr (onlyQueries_support_cache (prunedTreeNode_onlyQueries_active r P secret
                _ level (by omega) (2 * j) h2j) hactL x fun hA ↦
                  activeTweakable_disjoint_prunedTweakable hA h)
            · exact Or.inl (invL.cache_pruned x h)
          have hSR_aL : ∀ x, slotCache r belowR.1 out x = none ∨ actL.2 x = none := fun x ↦ by
            by_cases h : ∃ s, belowR.1 s = some x
            · obtain ⟨s, hs⟩ := h
              exact Or.inr (onlyQueries_support_cache (prunedTreeNode_onlyQueries_active r P secret
                _ level (by omega) (2 * j) h2j) hactL x fun hA ↦
                  activeTweakable_disjoint_prunedTweakable hA (invR.top_pruned s x hs))
            · push Not at h; exact Or.inl (slotCache_apply_of_none out h)
          have hbR_aL : ∀ x, belowR.2 x = none ∨ actL.2 x = none := fun x ↦ by
            by_cases h : PrunedTweakable r P x
            · exact Or.inr (onlyQueries_support_cache (prunedTreeNode_onlyQueries_active r P secret
                _ level (by omega) (2 * j) h2j) hactL x fun hA ↦
                  activeTweakable_disjoint_prunedTweakable hA h)
            · exact Or.inl (invR.cache_pruned x h)
          have hbL_SR : ∀ x, belowL.2 x = none ∨ slotCache r belowR.1 out x = none := fun x ↦ by
            by_cases h : ∃ s, belowR.1 s = some x
            · obtain ⟨s, hs⟩ := h
              exact Or.inl (invL.cache_inSubtree x fun hInL ↦
                inSubtree_disjoint_same_level (by omega) hInL (invR.top_inSubtree s x hs))
            · push Not at h; exact Or.inr (slotCache_apply_of_none out h)
          rw [← slotCache_union invL.top_inj invR.top_inj hdisjS hdisjX out]
          exact overlay_rearrange _ _ _ _ _ _ _ hSL_aL hbL_aL hSR_aL hbR_aL hbL_SR
        -- Finally fold `(actL, actR, top)` back into `prunedTreeNode (level + 1) j`!
        have hstep4 :
            (do
              let belowL ← prunedSubtreesBelow r P secret level (2 * j)
              let belowR ← prunedSubtreesBelow r P secret level (2 * j + 1)
              let out ← sampleSurr r
              let actL ← (simulateQ randomOracle (prunedTreeNode r P secret
                (fun s ↦ truncateHash (out s)) level (2 * j))).run ∅
              let actR ← (simulateQ randomOracle (prunedTreeNode r P secret
                (fun s ↦ truncateHash (out s)) level (2 * j + 1))).run ∅
              let top ← (simulateQ randomOracle (Concrete.nodeHash P ⟨level, hlt⟩
                (Concrete.merkleNodeOfNat j) actL.1 actR.1 : OracleComp HashSpec Digest)).run ∅
              pure (top.1, overlay (overlay (slotCache r (fun s ↦ (belowL.1 s).or (belowR.1 s)) out)
                (overlay belowL.2 belowR.2)) (overlay (overlay actL.2 actR.2) top.2))) =ᵈ
            (do
              let below ← prunedSubtreesBelow r P secret (level + 1) j
              let out ← sampleSurr r
              let act ← (simulateQ randomOracle (prunedTreeNode r P secret
                (fun s ↦ truncateHash (out s)) (level + 1) j)).run ∅
              pure (act.1, overlay (overlay (slotCache r below.1 out) below.2) act.2)) := by
          conv_rhs => unfold prunedSubtreesBelow prunedTreeNode
          simp only [ite_eq_left hact, dite_eq_left hlt, simulateQ_bind, StateT.run_bind, bind_assoc,
            pure_bind]
          refine EvalDistEq.bind_right _ fun belowL ↦ EvalDistEq.bind_right _ fun belowR ↦
            EvalDistEq.bind_right _ fun out ↦ ?_
          apply OracleComp.EvalDistEq.bind_congr_of_support; intro actL hactL
          have hdisjLR : ∀ x, InSubtree level (2 * j + 1) P x → actL.2 x = none := fun x hx ↦
            onlyQueries_support_cache (prunedTreeNode_onlyQueries_inSubtree r P secret _ level
              (by omega) (2 * j) h2j) hactL x (fun hL ↦ inSubtree_disjoint_same_level (by omega) hL hx)
          have hrunR := OnlyQueries.run_overlay (prunedTreeNode_onlyQueries_inSubtree r P secret
            (fun s ↦ truncateHash (out s)) level (by omega) (2 * j + 1) h2j1) hdisjLR ∅
          rw [overlay_empty] at hrunR
          rw [hrunR, bind_map_left]
          apply OracleComp.EvalDistEq.bind_congr_of_support; intro actR hactR
          have htop_oq : OnlyQueries (fun x ↦ x = Concrete.CacheView.merkleInput P ⟨level, hlt⟩
              (Concrete.merkleNodeOfNat j) actL.1 actR.1)
              (Concrete.nodeHash P ⟨level, hlt⟩ (Concrete.merkleNodeOfNat j) actL.1 actR.1 :
                OracleComp HashSpec Digest) := by
            unfold Concrete.nodeHash Concrete.tweakableHash Concrete.oracleHash
            rw [HasQuery.instOfMonadLift_query]
            exact OnlyQueries.query (S := fun x ↦ x = Concrete.CacheView.merkleInput P ⟨level, hlt⟩
              (Concrete.merkleNodeOfNat j) actL.1 actR.1) _ rfl _ fun _ ↦ .pure _
          have hdisjT : ∀ x, x = Concrete.CacheView.merkleInput P ⟨level, hlt⟩
              (Concrete.merkleNodeOfNat j) actL.1 actR.1 → overlay actL.2 actR.2 x = none := by
            rintro x rfl
            have hnot := not_strictInSubtree_succ_merkle level j hlt P (Concrete.merkleNodeOfNat j)
              actL.1 actR.1
            rw [overlay_of_none (onlyQueries_support_cache (prunedTreeNode_onlyQueries_inSubtree r P
                secret _ level (by omega) (2 * j) h2j) hactL _ fun hL ↦ hnot (Or.inl hL)),
              onlyQueries_support_cache (prunedTreeNode_onlyQueries_inSubtree r P secret _ level
                (by omega) (2 * j + 1) h2j1) hactR _ fun hR ↦ hnot (Or.inr hR)]
            rfl
          have hrunT := OnlyQueries.run_overlay htop_oq hdisjT ∅
          rw [overlay_empty] at hrunT
          rw [hrunT, bind_map_left]
        exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))
      · have hm : MaximalPruned r (level + 1) j := hor.resolve_left hact
        obtain ⟨slot, hsa, hlv, hnd⟩ := (maximalPruned_iff_exists_slot r (level + 1) j).1 hm
        have hs : surrogateSlot? r (level + 1) j = some slot := by
          rw [surrogateSlot?_eq_some_iff]; exact ⟨hsa, hlv, hnd⟩
        refine (evalDist_treeNode_splitTop P secret hlevel hj).trans ?_
        unfold prunedSubtreesBelow prunedTreeNode
        simp only [ite_eq_right hact]
        split
        · next slot' hs' =>
          have hseq : slot' = slot := Option.some.inj (hs'.symm.trans hs)
          subst hseq
          simp only [bind_assoc, pure_bind]
          apply OracleComp.EvalDistEq.bind_congr_of_support
          intro res hres
          have ⟨_, hnotStrict, hnone⟩ := treeNodeTopInput_support P secret hlevel hj hres
          have hfresh : res.2 res.1 = none := hnone res.1 hnotStrict
          refine (evalDist_sampleSurr_single r ⟨slot', hsa⟩ fun o ↦
            pure (truncateHash o, res.2.cacheQuery res.1 o)).symm.trans (.of_eq ?_)
          refine bind_congr fun out ↦ ?_
          split
          · next sl2 hs2 =>
            have h2 : sl2 = slot' := Option.some.inj (hs2.symm.trans hs')
            subst h2
            simp only [simulateQ_pure, StateT.run_pure, pure_bind, overlay_empty]
            rw [slotCache_single r ⟨sl2, hsa⟩ res.1 out res.2 hfresh]
          · next hs2 => rw [hs'] at hs2; cases hs2
        · next hs' => rw [hs] at hs'; cases hs'

/-- Top-level pruned forest below-top computation for range `r`. -/
noncomputable def prunedForestBelow (r : LeafRange) (P : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) :
    ProbComp ((ActiveSlot r → Option HashInput) × QueryCache HashSpec) :=
  prunedSubtreesBelow r P secret treeHeight 0

/-- The pruned cache built from a `prunedForestBelow` output and boundary answers `out`. -/
noncomputable def prunedCacheOf (r : LeafRange)
    (below : (ActiveSlot r → Option HashInput) × QueryCache HashSpec)
    (out : ActiveSlot r → HashOutput) : QueryCache HashSpec :=
  overlay (slotCache r below.1 out) below.2

/-- The domain of `prunedCacheOf` — independent of `out`! -/
def prunedDomain (r : LeafRange)
    (below : (ActiveSlot r → Option HashInput) × QueryCache HashSpec) (x : HashInput) : Prop :=
  below.2 x ≠ none ∨ ∃ s : ActiveSlot r, below.1 s = some x

theorem prunedCacheOf_ne_none_iff {r : LeafRange} {P : PublicParameter}
    {below : (ActiveSlot r → Option HashInput) × QueryCache HashSpec}
    (inv : BelowInv r P treeHeight 0 below.1 below.2)
    (out : ActiveSlot r → HashOutput) (x : HashInput) :
    prunedCacheOf r below out x ≠ none ↔ prunedDomain r below x := by
  unfold prunedCacheOf prunedDomain
  by_cases hs : ∃ s, below.1 s = some x
  · obtain ⟨s, h⟩ := hs
    rw [overlay_of_some (slotCache_apply_of_some inv.top_inj out h)]
    exact ⟨fun _ ↦ Or.inr ⟨s, h⟩, fun _ ↦ by simp⟩
  · push Not at hs
    rw [overlay_of_none (slotCache_apply_of_none out hs)]
    constructor
    · intro hx; exact Or.inl hx
    · rintro (hx | ⟨s, h⟩)
      · exact hx
      · exact (hs s h).elim

/-- **Splitting full `Concrete.honestKeygen` at the root**. -/
theorem evalDist_honestKeygen_split (r : LeafRange) (P : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) :
    ((simulateQ randomOracle (Concrete.honestKeygen P secret : OracleComp HashSpec Digest)).run ∅) =ᵈ
      (do
        let below ← prunedForestBelow r P secret
        let out ← sampleSurr r
        let act ← (simulateQ randomOracle (prunedHonestKeygen r P secret
          (fun s ↦ truncateHash (out s)))).run ∅
        pure (act.1, overlay (prunedCacheOf r below out) act.2)) :=
  evalDist_treeNode_split r P secret treeHeight le_rfl 0 (by simp [treeHeight]) (Or.inl (activeNode_top r))

/-! ## Splitting `secret` into active leaves and inactive leaves -/

instance (r : LeafRange) (e : LeafIndex) : Decidable (ActiveLeaf r e) := by
  unfold ActiveLeaf; infer_instance

/-- Combine active-leaf secrets `sAct` with inactive-leaf secrets `sInact`. -/
def mergeSecrets (r : LeafRange) (sAct sInact : LeafIndex → ChainIndex → Digest) :
    LeafIndex → ChainIndex → Digest :=
  fun e ↦ if ActiveLeaf r e then sAct e else sInact e

theorem treeNode_congr_secret (P : PublicParameter) :
    ∀ (level : ℕ), level ≤ 32 → ∀ (j : ℕ), j < 2 ^ (32 - level) →
      ∀ (s₁ s₂ : LeafIndex → ChainIndex → Digest),
      (∀ e : LeafIndex, e.val / 2 ^ level = j → s₁ e = s₂ e) →
      (Concrete.treeNode P s₁ level (Concrete.merkleNodeOfNat j) : OracleComp HashSpec Digest) =
        Concrete.treeNode P s₂ level (Concrete.merkleNodeOfNat j)
  | 0, _, j, hj, s₁, s₂, hs => by
      have hjlt : j < lifetime := by simpa [lifetime, treeHeight] using hj
      have hval := merkleNodeOfNat_val_of_lt hjlt
      rw [Concrete.treeNode_zero_eq, Concrete.treeNode_zero_eq]
      unfold Concrete.leafAt Concrete.oneTimePublicKey
      have heq := hs (Concrete.merkleNodeOfNat j) (by simp [hval])
      simp [heq]
  | level + 1, hlevel, j, hj, s₁, s₂, hs => by
      have hjlt : j < lifetime :=
        lt_of_lt_of_le hj (by
          show 2 ^ (32 - (level + 1)) ≤ 2 ^ 32
          exact Nat.pow_le_pow_right (by decide) (by omega))
      have h2j : 2 * j < 2 ^ (32 - level) := by
        rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
      have h2j1 : 2 * j + 1 < 2 ^ (32 - level) := by
        rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
      rw [Concrete.treeNode_succ_eq, Concrete.treeNode_succ_eq]
      rw [childNode_merkleNodeOfNat j false hjlt, childNode_merkleNodeOfNat j true hjlt]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [treeNode_congr_secret P level (by omega) (2 * j) h2j s₁ s₂ (fun e he ↦ hs e (by
            rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, he]; omega)),
          treeNode_congr_secret P level (by omega) (2 * j + 1) h2j1 s₁ s₂ (fun e he ↦ hs e (by
            rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, he]; omega))]

theorem treeNodeTopInput_congr_secret (P : PublicParameter) :
    ∀ (level : ℕ), level ≤ 32 → ∀ (j : ℕ), j < 2 ^ (32 - level) →
      ∀ (s₁ s₂ : LeafIndex → ChainIndex → Digest),
      (∀ e : LeafIndex, e.val / 2 ^ level = j → s₁ e = s₂ e) →
      treeNodeTopInput P s₁ level j = treeNodeTopInput P s₂ level j
  | 0, _, j, hj, s₁, s₂, hs => by
      have hjlt : j < lifetime := by simpa [lifetime, treeHeight] using hj
      have hval := merkleNodeOfNat_val_of_lt hjlt
      unfold treeNodeTopInput Concrete.oneTimePublicKey
      have heq := hs (Concrete.merkleNodeOfNat j) (by simp [hval])
      simp [heq]
  | level + 1, hlevel, j, hj, s₁, s₂, hs => by
      have h2j : 2 * j < 2 ^ (32 - level) := by
        rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
      have h2j1 : 2 * j + 1 < 2 ^ (32 - level) := by
        rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
      unfold treeNodeTopInput
      simp only [treeNode_congr_secret P level (by omega) (2 * j) h2j s₁ s₂ (fun e he ↦ hs e (by
            rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, he]; omega)),
          treeNode_congr_secret P level (by omega) (2 * j + 1) h2j1 s₁ s₂ (fun e he ↦ hs e (by
            rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, he]; omega))]

theorem prunedSubtreesBelow_mergeSecrets (r : LeafRange) (P : PublicParameter)
    (sAct sInact : LeafIndex → ChainIndex → Digest) :
    ∀ (level : ℕ), level ≤ 32 → ∀ (j : ℕ), j < 2 ^ (32 - level) →
      prunedSubtreesBelow r P (mergeSecrets r sAct sInact) level j =
        prunedSubtreesBelow r P sInact level j
  | 0, _, j, hj => by
      unfold prunedSubtreesBelow
      by_cases hact : ActiveNode r 0 j
      · rw [ite_eq_left hact, ite_eq_left hact]
      · rw [ite_eq_right hact, ite_eq_right hact]
        split
        · rw [treeNodeTopInput_congr_secret P 0 (by omega) j hj (mergeSecrets r sAct sInact) sInact]
          intro e he
          have hej : e.val = j := by simpa using he
          have hnot : ¬ActiveLeaf r e := fun h ↦ hact (hej ▸ (activeNode_zero_iff r e).2 h)
          simp [mergeSecrets, hnot]
        · rfl
  | level + 1, hlevel, j, hj => by
      unfold prunedSubtreesBelow
      by_cases hact : ActiveNode r (level + 1) j
      · have h2j : 2 * j < 2 ^ (32 - level) := by
          rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
        have h2j1 : 2 * j + 1 < 2 ^ (32 - level) := by
          rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
        rw [ite_eq_left hact, ite_eq_left hact,
          prunedSubtreesBelow_mergeSecrets r P sAct sInact level (by omega) (2 * j) h2j,
          prunedSubtreesBelow_mergeSecrets r P sAct sInact level (by omega) (2 * j + 1) h2j1]
      · rw [ite_eq_right hact, ite_eq_right hact]
        split
        · rw [treeNodeTopInput_congr_secret P (level + 1) hlevel j hj (mergeSecrets r sAct sInact) sInact]
          intro e he
          have hnot : ¬ActiveLeaf r e := fun h ↦ hact (by
            have h0 : ActiveNode r 0 e.val := (activeNode_zero_iff r e).2 h
            simpa [he] using activeNode_ancestor (k := level + 1) h0)
          simp [mergeSecrets, hnot]
        · rfl

theorem prunedTreeNode_mergeSecrets (r : LeafRange) (P : PublicParameter)
    (sAct sInact : LeafIndex → ChainIndex → Digest) (surr : ActiveSlot r → Digest) :
    ∀ (level : ℕ), level ≤ 32 → ∀ (j : ℕ), j < 2 ^ (32 - level) →
      prunedTreeNode r P (mergeSecrets r sAct sInact) surr level j =
        prunedTreeNode r P sAct surr level j
  | 0, _, j, hj => by
      unfold prunedTreeNode
      by_cases hact : ActiveNode r 0 j
      · rw [ite_eq_left hact, ite_eq_left hact]
        exact treeNode_congr_secret P 0 (by omega) j hj _ _ fun e he ↦ by
          have hej : e.val = j := by simpa using he
          have ha : ActiveLeaf r e := (activeNode_zero_iff r e).1 (hej ▸ hact)
          simp [mergeSecrets, ha]
      · rw [ite_eq_right hact, ite_eq_right hact]
  | level + 1, hlevel, j, hj => by
      unfold prunedTreeNode
      by_cases hact : ActiveNode r (level + 1) j
      · have h2j : 2 * j < 2 ^ (32 - level) := by
          rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
        have h2j1 : 2 * j + 1 < 2 ^ (32 - level) := by
          rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
        rw [ite_eq_left hact, ite_eq_left hact,
          prunedTreeNode_mergeSecrets r P sAct sInact surr level (by omega) (2 * j) h2j,
          prunedTreeNode_mergeSecrets r P sAct sInact surr level (by omega) (2 * j + 1) h2j1]
      · rw [ite_eq_right hact, ite_eq_right hact]

theorem prunedForestBelow_mergeSecrets (r : LeafRange) (P : PublicParameter)
    (sAct sInact : LeafIndex → ChainIndex → Digest) :
    prunedForestBelow r P (mergeSecrets r sAct sInact) = prunedForestBelow r P sInact :=
  prunedSubtreesBelow_mergeSecrets r P sAct sInact treeHeight le_rfl 0 (by simp [treeHeight])

theorem prunedHonestKeygen_mergeSecrets (r : LeafRange) (P : PublicParameter)
    (sAct sInact : LeafIndex → ChainIndex → Digest) (surr : ActiveSlot r → Digest) :
    prunedHonestKeygen r P (mergeSecrets r sAct sInact) surr = prunedHonestKeygen r P sAct surr :=
  prunedTreeNode_mergeSecrets r P sAct sInact surr treeHeight le_rfl 0 (by simp [treeHeight])

theorem evalDist_sampleSecret_split (r : LeafRange) :
    (do
      let sAct ← Concrete.sampleSecret
      let sInact ← Concrete.sampleSecret
      pure (mergeSecrets r sAct sInact)) =ᵈ Concrete.sampleSecret := by
  let swap : (LeafIndex → ChainIndex → Digest) × (LeafIndex → ChainIndex → Digest) →
      (LeafIndex → ChainIndex → Digest) × (LeafIndex → ChainIndex → Digest) :=
    fun p ↦ (mergeSecrets r p.1 p.2, mergeSecrets r p.2 p.1)
  have hinv : Function.Involutive swap := by
    rintro ⟨a, b⟩
    refine Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_) <;>
      by_cases h : ActiveLeaf r e <;> simp [swap, mergeSecrets, h]
  let : SampleableType (LeafIndex → ChainIndex → Digest) := SampleableType.ofFintype _
  have hsec : Concrete.sampleSecret =ᵈ ($ᵗ (LeafIndex → ChainIndex → Digest)) := by
    unfold Concrete.sampleSecret
    exact EvalDistEq.of_forall_prEvent_eq fun p ↦
      SampleableType.prEvent_uniformSample_inst_irrel (α := LeafIndex → ChainIndex → Digest) _ _ p
  have hbij := SampleableType.map_uniformSample_evalDistEq_of_bijective hinv.bijective
  have hprod : (Prod.fst <$> (swap <$> ($ᵗ ((LeafIndex → ChainIndex → Digest) ×
      (LeafIndex → ChainIndex → Digest))))) =ᵈ ($ᵗ (LeafIndex → ChainIndex → Digest)) := by
    refine (hbij.map Prod.fst).trans ?_
    rw [SampleableType.uniformSample_prod_eq_bind]
    simp only [map_bind, map_pure]
    have hconst : ∀ a : LeafIndex → ChainIndex → Digest,
        (($ᵗ (LeafIndex → ChainIndex → Digest)) >>= fun _ ↦ pure a) =ᵈ pure a :=
      fun a ↦ OracleComp.EvalDistEq.bind_const _ _
    exact (EvalDistEq.bind_right _ hconst).trans (by simp)
  have hlhs : (do
      let sAct ← Concrete.sampleSecret
      let sInact ← Concrete.sampleSecret
      pure (mergeSecrets r sAct sInact)) =ᵈ
      (Prod.fst <$> (swap <$> ($ᵗ ((LeafIndex → ChainIndex → Digest) ×
        (LeafIndex → ChainIndex → Digest))))) := by
    refine (hsec.bind_left _).trans ((EvalDistEq.bind_right _ fun _ ↦ hsec.bind_left _).trans (.of_eq ?_))
    rw [SampleableType.uniformSample_prod_eq_bind]
    simp only [map_bind, map_pure]
    rfl
  exact hlhs.trans (hprod.trans hsec.symm)

/-! ## The `1 / 2^288` hit bound on `PrunedMerkle` -/

/-- Running `Concrete.treeNode P secret level j` from `∅`, the cache entry at a fixed Merkle input
`merkleInput P l nd L R` is nonempty with probability at most `1 / 2^288`. -/
theorem prEvent_treeNode_merkle_hit_le (P : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (l : MerkleLevel) (nd : MerkleNode) (L R : Digest) :
    ∀ (level : ℕ), level ≤ 32 → ∀ (j : ℕ), j < 2 ^ (32 - level) →
      Pr{let res ← (simulateQ randomOracle (Concrete.treeNode P secret level
          (Concrete.merkleNodeOfNat j) : OracleComp HashSpec Digest)).run ∅}[
        res.2 (Concrete.CacheView.merkleInput P l nd L R) ≠ none] ≤
        1 / ((2 ^ 288 : Nat) : ℝ≥0∞)
  | 0, _, j, hj => by
      have hzero : Pr{let res ← (simulateQ randomOracle (Concrete.treeNode P secret 0
          (Concrete.merkleNodeOfNat j) : OracleComp HashSpec Digest)).run ∅}[
        res.2 (Concrete.CacheView.merkleInput P l nd L R) ≠ none] = 0 := by
        apply prEvent_eq_zero_of_forall_mem_support
        intro res hres hne
        apply hne
        exact onlyQueries_support_cache (treeNode_onlyQueries_inSubtree P secret 0 (by omega) j hj)
          hres _ fun hIn ↦ by
            rcases hIn with ⟨e, ch, st, v, -, h⟩ | ⟨e, ep, -, h⟩ | ⟨l', nd', L', R', hl', -, h⟩
            · have := domain_eq_of_tweakableHashInput_eq P h; simp [ChainKey.chainDomain] at this
            · have := domain_eq_of_tweakableHashInput_eq P h; simp [ChainKey.leafDomain] at this
            · omega
      rw [hzero]; exact bot_le
  | level + 1, hlevel, j, hj => by
      have hlt : level < treeHeight := by simp only [treeHeight]; omega
      have hjlt : j < lifetime :=
        lt_of_lt_of_le hj (by
          show 2 ^ (32 - (level + 1)) ≤ 2 ^ 32
          exact Nat.pow_le_pow_right (by decide) (by omega))
      have h2j : 2 * j < 2 ^ (32 - level) := by
        rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
      have h2j1 : 2 * j + 1 < 2 ^ (32 - level) := by
        rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
      by_cases hhere : l.val = level ∧ nd.val = j
      · -- At the exact node `(level + 1, j)`, the ONLY query with domain `.merkle l nd` is the
        -- top query with payload `nodePayload left right`!
        obtain ⟨hl_eq, hnd_eq⟩ := hhere
        have hlfin : l = ⟨level, hlt⟩ := Fin.ext hl_eq
        have hndfin : nd = Concrete.merkleNodeOfNat j := Fin.ext (by rw [merkleNodeOfNat_val_of_lt hjlt, hnd_eq])
        subst hlfin hndfin
        have htop : Pr{let res ← (simulateQ randomOracle (Concrete.treeNode P secret (level + 1)
            (Concrete.merkleNodeOfNat j) : OracleComp HashSpec Digest)).run ∅}[
          res.2 (Concrete.CacheView.merkleInput P ⟨level, hlt⟩ (Concrete.merkleNodeOfNat j) L R) ≠ none] ≤
            Pr{let pair ← (do
                let left ← (simulateQ randomOracle (Concrete.treeNode P secret level
                  (Concrete.merkleNodeOfNat (2 * j)) : OracleComp HashSpec Digest)).run ∅
                let right ← (simulateQ randomOracle (Concrete.treeNode P secret level
                  (Concrete.merkleNodeOfNat (2 * j + 1)) : OracleComp HashSpec Digest)).run left.2
                pure (left.1, right.1))}[pair = (L, R)] := by
          rw [Concrete.treeNode_succ_eq]
          rw [childNode_merkleNodeOfNat j false hjlt, childNode_merkleNodeOfNat j true hjlt]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, dite_eq_left hlt,
            simulateQ_bind, StateT.run_bind, OracleComp.prEvent_bind_eq_tsum]
          refine tsum_le_tsum fun left ↦ ?_
          by_cases hLsupp : left ∈ support ((simulateQ randomOracle (Concrete.treeNode P secret level
              (Concrete.merkleNodeOfNat (2 * j)) : OracleComp HashSpec Digest)).run ∅)
          · refine mul_le_mul' le_rfl ?_
            refine tsum_le_tsum fun right ↦ ?_
            by_cases hRsupp : right ∈ support ((simulateQ randomOracle (Concrete.treeNode P secret level
                (Concrete.merkleNodeOfNat (2 * j + 1)) : OracleComp HashSpec Digest)).run left.2)
            · refine mul_le_mul' le_rfl ?_
              by_cases hpair : (left.1, right.1) = (L, R)
              · simp [hpair, prEvent_le_one]
              · have hzero : Pr{let res ← (simulateQ randomOracle (Concrete.nodeHash P ⟨level, hlt⟩
                    (Concrete.merkleNodeOfNat j) left.1 right.1 : OracleComp HashSpec Digest)).run right.2}[
                  res.2 (Concrete.CacheView.merkleInput P ⟨level, hlt⟩ (Concrete.merkleNodeOfNat j) L R) ≠ none] = 0 := by
                  apply prEvent_eq_zero_of_forall_mem_support
                  intro res hres hne
                  apply hne
                  have hnotStrict := not_strictInSubtree_succ_merkle level j hlt P
                    (Concrete.merkleNodeOfNat j) L R
                  have hleft_none : left.2 (Concrete.CacheView.merkleInput P ⟨level, hlt⟩
                      (Concrete.merkleNodeOfNat j) L R) = none :=
                    onlyQueries_support_cache (treeNode_onlyQueries_inSubtree P secret level
                      (by omega) (2 * j) h2j) hLsupp _ fun h ↦ hnotStrict (Or.inl h)
                  have hright_none : right.2 (Concrete.CacheView.merkleInput P ⟨level, hlt⟩
                      (Concrete.merkleNodeOfNat j) L R) = none := by
                    rw [onlyQueries_support_cache (treeNode_onlyQueries_inSubtree P secret level
                      (by omega) (2 * j + 1) h2j1) hRsupp _ fun h ↦ hnotStrict (Or.inr h), hleft_none]
                  have hne_in : Concrete.CacheView.merkleInput P ⟨level, hlt⟩
                      (Concrete.merkleNodeOfNat j) L R ≠
                    Concrete.CacheView.merkleInput P ⟨level, hlt⟩
                      (Concrete.merkleNodeOfNat j) left.1 right.1 := by
                    intro heq
                    have hp := payload_eq_of_tweakableHashInput_eq P _ heq
                    have hpeq : (L, R) = (left.1, right.1) := Concrete.nodePayload_injective hp
                    exact hpair hpeq.symm
                  have htop_oq : OnlyQueries (fun x ↦ x = Concrete.CacheView.merkleInput P ⟨level, hlt⟩
                      (Concrete.merkleNodeOfNat j) left.1 right.1)
                      (Concrete.nodeHash P ⟨level, hlt⟩ (Concrete.merkleNodeOfNat j) left.1 right.1 :
                        OracleComp HashSpec Digest) := by
                    unfold Concrete.nodeHash Concrete.tweakableHash Concrete.oracleHash
                    rw [HasQuery.instOfMonadLift_query]
                    exact OnlyQueries.query (S := fun x ↦ x = Concrete.CacheView.merkleInput P ⟨level, hlt⟩
                      (Concrete.merkleNodeOfNat j) left.1 right.1) _ rfl _ fun _ ↦ .pure _
                  rw [onlyQueries_support_cache htop_oq hres _ hne_in, hright_none]
                rw [hzero]; exact bot_le
            · rw [(prEvent_eq_zero_of_not_mem_support _) hRsupp, zero_mul, zero_mul]
          · rw [(prEvent_eq_zero_of_not_mem_support _) hLsupp, zero_mul, zero_mul]
        refine htop.trans ?_
        have hunif := evalDist_treeNode_children_uniform P secret (l := ⟨level, hlt⟩)
          (nd := Concrete.merkleNodeOfNat j) (by rwa [merkleNodeOfNat_val_of_lt hjlt])
        have hmv := merkleNodeOfNat_val_of_lt hjlt
        simp only [hmv] at hunif
        rw [hunif.prEvent_eq (· = (L, R))]
        have hprob : Pr{let pair ← (do
            let left ← ($ᵗ Digest : ProbComp Digest)
            let right ← ($ᵗ Digest : ProbComp Digest)
            pure (left, right))}[pair = (L, R)] =
            (1 / ((2 ^ 144 : Nat) : ℝ≥0∞)) * (1 / ((2 ^ 144 : Nat) : ℝ≥0∞)) := by
          rw [OracleComp.prEvent_bind_eq_tsum]
          have hcard : (Fintype.card Digest : ℝ≥0∞) = ((2 ^ 144 : Nat) : ℝ≥0∞) := by
            rw [Fintype.card_eq_nat_card]
            have : Nat.card Digest = 2 ^ 144 := by simp [Digest, digestBits]
            exact_mod_cast this
          have hsingle : ∀ a : Digest, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = a] =
              1 / ((2 ^ 144 : Nat) : ℝ≥0∞) := fun a ↦ by
            rw [SampleableType.prEvent_uniformSample_eq_singleton, hcard, one_div]
          rw [tsum_eq_single L]
          · rw [hsingle L]
            congr 1
            rw [OracleComp.prEvent_bind_eq_tsum, tsum_eq_single R]
            · rw [prEvent_pure, ite_eq_left rfl, mul_one, hsingle R]
            · intro b hb
              have : Pr{let x ← (pure (L, b) : ProbComp (Digest × Digest))}[x = (L, R)] = 0 := by
                rw [prEvent_pure, ite_eq_right (fun h ↦ hb (congrArg Prod.snd h))]
              rw [this, mul_zero]
          · intro a ha
            have h0 : Pr{let x ← ($ᵗ Digest : ProbComp Digest) >>= fun right ↦ pure (a, right)}[x = (L, R)] = 0 := by
              apply prEvent_eq_zero_of_forall_mem_support
              intro x hx heq
              rw [mem_support_bind_iff] at hx
              obtain ⟨b, _, hp⟩ := hx
              simp only [support_pure, Set.mem_singleton_iff] at hp
              rw [hp] at heq
              exact ha (congrArg Prod.fst heq)
            rw [h0, mul_zero]
        rw [hprob]
        rw [one_div, one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (ENNReal.natCast_ne_top _))]
        rw [← Nat.cast_mul, ← pow_add]
      · -- Otherwise, either `(l, nd)` lies in the left child, the right child, or neither!
        by_cases hInL : InSubtree level (2 * j) P (Concrete.CacheView.merkleInput P l nd L R)
        · -- Can only be queried in the left child!
          have hle : Pr{let res ← (simulateQ randomOracle (Concrete.treeNode P secret (level + 1)
              (Concrete.merkleNodeOfNat j) : OracleComp HashSpec Digest)).run ∅}[
            res.2 (Concrete.CacheView.merkleInput P l nd L R) ≠ none] ≤
              Pr{let left ← (simulateQ randomOracle (Concrete.treeNode P secret level
                (Concrete.merkleNodeOfNat (2 * j)) : OracleComp HashSpec Digest)).run ∅}[
              left.2 (Concrete.CacheView.merkleInput P l nd L R) ≠ none] := by
            rw [Concrete.treeNode_succ_eq]
            rw [childNode_merkleNodeOfNat j false hjlt, childNode_merkleNodeOfNat j true hjlt]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, dite_eq_left hlt,
              simulateQ_bind, StateT.run_bind]
            rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_eq_tsum_ite]
            refine tsum_le_tsum fun left ↦ ?_
            by_cases hLnone : left.2 (Concrete.CacheView.merkleInput P l nd L R) ≠ none
            · rw [ite_eq_left hLnone]
              exact mul_le_of_le_one_right bot_le (prEvent_le_one _)
            · rw [ite_eq_right hLnone]
              push Not at hLnone
              have h0 : Pr{let res ← ((simulateQ randomOracle (Concrete.treeNode P secret level
                  (Concrete.merkleNodeOfNat (2 * j + 1)) : OracleComp HashSpec Digest)).run left.2 >>=
                    fun right ↦ (simulateQ randomOracle (Concrete.nodeHash P ⟨level, hlt⟩
                      (Concrete.merkleNodeOfNat j) left.1 right.1 : OracleComp HashSpec Digest)).run right.2)}[
                res.2 (Concrete.CacheView.merkleInput P l nd L R) ≠ none] = 0 := by
                apply prEvent_eq_zero_of_forall_mem_support
                intro res hres hne
                rw [mem_support_bind_iff] at hres
                obtain ⟨right, hright, htop⟩ := hres
                apply hne
                have hnotR : ¬InSubtree level (2 * j + 1) P (Concrete.CacheView.merkleInput P l nd L R) :=
                  fun hR ↦ inSubtree_disjoint_same_level (by omega) hInL hR
                have hRnone : right.2 (Concrete.CacheView.merkleInput P l nd L R) = none := by
                  rw [onlyQueries_support_cache (treeNode_onlyQueries_inSubtree P secret level
                    (by omega) (2 * j + 1) h2j1) hright _ hnotR, hLnone]
                have hne_top : Concrete.CacheView.merkleInput P l nd L R ≠
                    Concrete.CacheView.merkleInput P ⟨level, hlt⟩ (Concrete.merkleNodeOfNat j) left.1 right.1 := by
                  intro heq
                  have hd := domain_eq_of_tweakableHashInput_eq P heq
                  obtain ⟨hl_eq, hnd_eq⟩ := by simpa using hd
                  exact hhere ⟨congrArg Fin.val hl_eq, by
                    rw [congrArg Fin.val hnd_eq, merkleNodeOfNat_val_of_lt hjlt]⟩
                have htop_oq : OnlyQueries (fun x ↦ x = Concrete.CacheView.merkleInput P ⟨level, hlt⟩
                    (Concrete.merkleNodeOfNat j) left.1 right.1)
                    (Concrete.nodeHash P ⟨level, hlt⟩ (Concrete.merkleNodeOfNat j) left.1 right.1 :
                      OracleComp HashSpec Digest) := by
                  unfold Concrete.nodeHash Concrete.tweakableHash Concrete.oracleHash
                  rw [HasQuery.instOfMonadLift_query]
                  exact OnlyQueries.query (S := fun x ↦ x = Concrete.CacheView.merkleInput P ⟨level, hlt⟩
                    (Concrete.merkleNodeOfNat j) left.1 right.1) _ rfl _ fun _ ↦ .pure _
                rw [onlyQueries_support_cache htop_oq htop _ hne_top, hRnone]
              rw [h0, mul_zero]
          exact hle.trans (prEvent_treeNode_merkle_hit_le P secret l nd L R level (by omega) (2 * j) h2j)
        · by_cases hInR : InSubtree level (2 * j + 1) P (Concrete.CacheView.merkleInput P l nd L R)
          · -- Can only be queried in the right child!
            have hle : Pr{let res ← (simulateQ randomOracle (Concrete.treeNode P secret (level + 1)
                (Concrete.merkleNodeOfNat j) : OracleComp HashSpec Digest)).run ∅}[
              res.2 (Concrete.CacheView.merkleInput P l nd L R) ≠ none] ≤
                Pr{let right ← (simulateQ randomOracle (Concrete.treeNode P secret level
                  (Concrete.merkleNodeOfNat (2 * j + 1)) : OracleComp HashSpec Digest)).run ∅}[
                right.2 (Concrete.CacheView.merkleInput P l nd L R) ≠ none] := by
              rw [Concrete.treeNode_succ_eq]
              rw [childNode_merkleNodeOfNat j false hjlt, childNode_merkleNodeOfNat j true hjlt]
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, dite_eq_left hlt,
                simulateQ_bind, StateT.run_bind]
              rw [OracleComp.prEvent_bind_eq_tsum]
              have htsum : (∑' left, Pr{let x ← (simulateQ randomOracle (Concrete.treeNode P secret level
                    (Concrete.merkleNodeOfNat (2 * j)) : OracleComp HashSpec Digest)).run ∅}[x = left] *
                    Pr{let res ← ((simulateQ randomOracle (Concrete.treeNode P secret level
                      (Concrete.merkleNodeOfNat (2 * j + 1)) : OracleComp HashSpec Digest)).run left.2 >>=
                        fun right ↦ (simulateQ randomOracle (Concrete.nodeHash P ⟨level, hlt⟩
                          (Concrete.merkleNodeOfNat j) left.1 right.1 : OracleComp HashSpec Digest)).run right.2)}[
                      res.2 (Concrete.CacheView.merkleInput P l nd L R) ≠ none]) ≤
                  ∑' left, Pr{let x ← (simulateQ randomOracle (Concrete.treeNode P secret level
                    (Concrete.merkleNodeOfNat (2 * j)) : OracleComp HashSpec Digest)).run ∅}[x = left] *
                    Pr{let right ← (simulateQ randomOracle (Concrete.treeNode P secret level
                      (Concrete.merkleNodeOfNat (2 * j + 1)) : OracleComp HashSpec Digest)).run ∅}[
                      right.2 (Concrete.CacheView.merkleInput P l nd L R) ≠ none] := by
                refine tsum_le_tsum fun left ↦ ?_
                by_cases hLsupp : left ∈ support ((simulateQ randomOracle (Concrete.treeNode P secret level
                    (Concrete.merkleNodeOfNat (2 * j)) : OracleComp HashSpec Digest)).run ∅)
                · refine mul_le_mul' le_rfl ?_
                  have hdisjLR : ∀ x, InSubtree level (2 * j + 1) P x → left.2 x = none := fun x hx ↦
                    onlyQueries_support_cache (treeNode_onlyQueries_inSubtree P secret level
                      (by omega) (2 * j) h2j) hLsupp x (fun hL ↦ inSubtree_disjoint_same_level (by omega) hL hx)
                  have hrunR := OnlyQueries.run_overlay (treeNode_onlyQueries_inSubtree P secret level
                    (by omega) (2 * j + 1) h2j1) hdisjLR ∅
                  rw [overlay_empty] at hrunR
                  rw [hrunR, bind_map_left, OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_eq_tsum_ite]
                  refine tsum_le_tsum fun right ↦ ?_
                  by_cases hRne : right.2 (Concrete.CacheView.merkleInput P l nd L R) ≠ none
                  · rw [ite_eq_left hRne]
                    exact mul_le_of_le_one_right bot_le (prEvent_le_one _)
                  · rw [ite_eq_right hRne]
                    push Not at hRne
                    have h0 : Pr{let res ← ((simulateQ randomOracle (Concrete.nodeHash P ⟨level, hlt⟩
                        (Concrete.merkleNodeOfNat j) left.1 right.1 : OracleComp HashSpec Digest)).run
                          (overlay left.2 right.2))}[
                      res.2 (Concrete.CacheView.merkleInput P l nd L R) ≠ none] = 0 := by
                      apply prEvent_eq_zero_of_forall_mem_support
                      intro res hres hne
                      apply hne
                      have hne_top : Concrete.CacheView.merkleInput P l nd L R ≠
                          Concrete.CacheView.merkleInput P ⟨level, hlt⟩ (Concrete.merkleNodeOfNat j) left.1 right.1 := by
                        intro heq
                        have hd := domain_eq_of_tweakableHashInput_eq P heq
                        obtain ⟨hl_eq, hnd_eq⟩ := by simpa using hd
                        exact hhere ⟨congrArg Fin.val hl_eq, by
                          rw [congrArg Fin.val hnd_eq, merkleNodeOfNat_val_of_lt hjlt]⟩
                      have htop_oq : OnlyQueries (fun x ↦ x = Concrete.CacheView.merkleInput P ⟨level, hlt⟩
                          (Concrete.merkleNodeOfNat j) left.1 right.1)
                          (Concrete.nodeHash P ⟨level, hlt⟩ (Concrete.merkleNodeOfNat j) left.1 right.1 :
                            OracleComp HashSpec Digest) := by
                        unfold Concrete.nodeHash Concrete.tweakableHash Concrete.oracleHash
                        rw [HasQuery.instOfMonadLift_query]
                        exact OnlyQueries.query (S := fun x ↦ x = Concrete.CacheView.merkleInput P ⟨level, hlt⟩
                          (Concrete.merkleNodeOfNat j) left.1 right.1) _ rfl _ fun _ ↦ .pure _
                      rw [onlyQueries_support_cache htop_oq hres _ hne_top,
                        overlay_of_none (hdisjLR _ hInR), hRne]
                    rw [h0, mul_zero]
                · rw [(prEvent_eq_zero_of_not_mem_support _) hLsupp, zero_mul, zero_mul]
              refine htsum.trans ?_
              rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]
            exact hle.trans (prEvent_treeNode_merkle_hit_le P secret l nd L R level (by omega) (2 * j + 1) h2j1)
          · -- Neither child nor top query can match `(l, nd)`!
            have hzero : Pr{let res ← (simulateQ randomOracle (Concrete.treeNode P secret (level + 1)
                (Concrete.merkleNodeOfNat j) : OracleComp HashSpec Digest)).run ∅}[
              res.2 (Concrete.CacheView.merkleInput P l nd L R) ≠ none] = 0 := by
              apply prEvent_eq_zero_of_forall_mem_support
              intro res hres hne
              apply hne
              have hnotIn : ¬InSubtree (level + 1) j P (Concrete.CacheView.merkleInput P l nd L R) := by
                intro hIn
                rcases hIn with ⟨e, ch, st, v, -, h⟩ | ⟨e, ep, -, h⟩ | ⟨l', nd', L', R', hl', hnd', h⟩
                · have := domain_eq_of_tweakableHashInput_eq P h; simp [ChainKey.chainDomain] at this
                · have := domain_eq_of_tweakableHashInput_eq P h; simp [ChainKey.leafDomain] at this
                · obtain ⟨rfl, rfl⟩ := by simpa using domain_eq_of_tweakableHashInput_eq P h
                  by_cases hleq : l.val = level
                  · rw [hleq, Nat.sub_self, Nat.pow_zero, Nat.div_one] at hnd'
                    exact hhere ⟨hleq, hnd'⟩
                  · have hlt' : l.val < level := by omega
                    rcases Nat.mod_two_eq_zero_or_one (nd.val / 2 ^ (level - (l.val + 1))) with hev | hodd
                    · apply hInL
                      refine Or.inr (Or.inr ⟨l, nd, L, R, hlt', ?_, rfl⟩)
                      rw [show level + 1 - (l.val + 1) = (level - (l.val + 1)) + 1 by omega,
                        Nat.pow_succ, ← Nat.div_div_eq_div_mul] at hnd'
                      omega
                    · apply hInR
                      refine Or.inr (Or.inr ⟨l, nd, L, R, hlt', ?_, rfl⟩)
                      rw [show level + 1 - (l.val + 1) = (level - (l.val + 1)) + 1 by omega,
                        Nat.pow_succ, ← Nat.div_div_eq_div_mul] at hnd'
                      omega
              exact onlyQueries_support_cache (treeNode_onlyQueries_inSubtree P secret (level + 1)
                hlevel j hj) hres _ hnotIn
            rw [hzero]; exact bot_le

open scoped Classical in
/-- **Pruned Merkle guess bound**: for every fixed `P` and `x`, the probability that `x` is a
`PrunedMerkle` query lying in the pruned forest's domain is at most `1 / 2^288`. -/
theorem prEvent_prunedDomain_merkle_le (r : LeafRange) (P : PublicParameter) (x : HashInput) :
    Pr{let fc ← Concrete.sampleSecret >>= prunedForestBelow r P}[
      prunedDomain r fc x ∧ PrunedMerkle r P x] ≤ 1 / ((2 ^ 288 : Nat) : ℝ≥0∞) := by
  by_cases hx : PrunedMerkle r P x
  · obtain ⟨l, nd, L, R, hnd, rfl⟩ := hx
    rw [OracleComp.prEvent_bind_eq_tsum]
    calc _ ≤ ∑' secret, Pr{let s ← Concrete.sampleSecret}[s = secret] * (1 / ((2 ^ 288 : Nat) : ℝ≥0∞)) := by
          refine tsum_le_tsum fun secret ↦ mul_le_mul' le_rfl ?_
          -- Connect `prunedForestBelow` to `Concrete.honestKeygen` via `evalDist_honestKeygen_split`!
          have hsplit := evalDist_honestKeygen_split r P secret
          have heq : Pr{let fc ← prunedForestBelow r P secret}[
              prunedDomain r fc (Concrete.CacheView.merkleInput P l nd L R) ∧
                PrunedMerkle r P (Concrete.CacheView.merkleInput P l nd L R)] =
              Pr{let res ← (simulateQ randomOracle (Concrete.honestKeygen P secret :
                OracleComp HashSpec Digest)).run ∅}[
              res.2 (Concrete.CacheView.merkleInput P l nd L R) ≠ none] := by
            rw [hsplit.prEvent_eq (fun res ↦ res.2 (Concrete.CacheView.merkleInput P l nd L R) ≠ none)]
            rw [OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_eq_tsum_ite]
            refine tsum_congr fun below ↦ ?_
            by_cases hsupp : below ∈ support (prunedForestBelow r P secret)
            · have inv := prunedSubtreesBelow_inv r P secret treeHeight le_rfl 0 (by simp [treeHeight])
                (Or.inl (activeNode_top r)) below hsupp
              have hpm : PrunedMerkle r P (Concrete.CacheView.merkleInput P l nd L R) :=
                ⟨l, nd, L, R, hnd, rfl⟩
              have hiff : ∀ out (act : Digest × QueryCache HashSpec),
                  act ∈ support ((simulateQ randomOracle (prunedHonestKeygen r P secret
                    (fun s ↦ truncateHash (out s)))).run ∅) →
                  (overlay (prunedCacheOf r below out) act.2
                    (Concrete.CacheView.merkleInput P l nd L R) ≠ none ↔
                   prunedDomain r below (Concrete.CacheView.merkleInput P l nd L R) ∧
                    PrunedMerkle r P (Concrete.CacheView.merkleInput P l nd L R)) := by
                intro out act hact
                have hact_none : act.2 (Concrete.CacheView.merkleInput P l nd L R) = none :=
                  onlyQueries_support_cache (prunedTreeNode_onlyQueries_active r P secret _
                    treeHeight le_rfl 0 (by simp [treeHeight])) hact _ fun hA ↦
                      activeTweakable_disjoint_prunedTweakable hA (Or.inr hpm)
                rw [show overlay (prunedCacheOf r below out) act.2
                    (Concrete.CacheView.merkleInput P l nd L R) =
                    prunedCacheOf r below out (Concrete.CacheView.merkleInput P l nd L R) by
                  simp only [overlay, QueryCache.ofFn_apply]
                  cases prunedCacheOf r below out (Concrete.CacheView.merkleInput P l nd L R) <;>
                    simp [hact_none]]
                rw [prunedCacheOf_ne_none_iff inv out, and_iff_left hpm]
              by_cases hd : prunedDomain r below (Concrete.CacheView.merkleInput P l nd L R) ∧
                  PrunedMerkle r P (Concrete.CacheView.merkleInput P l nd L R)
              · rw [ite_eq_left hd]
                have hone : Pr{let res ← (sampleSurr r >>= fun out ↦
                    (simulateQ randomOracle (prunedHonestKeygen r P secret
                      (fun s ↦ truncateHash (out s)))).run ∅ >>= fun act ↦
                      pure (act.1, overlay (prunedCacheOf r below out) act.2))}[
                  res.2 (Concrete.CacheView.merkleInput P l nd L R) ≠ none] = 1 := by
                  have htsum := OracleComp.tsum_prEvent_eq_one (sampleSurr r >>= fun out ↦
                    (simulateQ randomOracle (prunedHonestKeygen r P secret
                      (fun s ↦ truncateHash (out s)))).run ∅ >>= fun act ↦
                      pure (act.1, overlay (prunedCacheOf r below out) act.2))
                  rw [OracleComp.prEvent_eq_tsum_ite, ← htsum]
                  refine tsum_congr fun p ↦ ?_
                  by_cases hp : p ∈ support (sampleSurr r >>= fun out ↦
                      (simulateQ randomOracle (prunedHonestKeygen r P secret
                        (fun s ↦ truncateHash (out s)))).run ∅ >>= fun act ↦
                        pure (act.1, overlay (prunedCacheOf r below out) act.2))
                  · rw [mem_support_bind_iff] at hp
                    obtain ⟨out, _, hp⟩ := hp
                    rw [mem_support_bind_iff] at hp
                    obtain ⟨act, hact, hpure⟩ := hp
                    simp only [support_pure, Set.mem_singleton_iff] at hpure
                    subst hpure
                    rw [ite_eq_left ((hiff out act hact).2 hd)]
                  · rw [(prEvent_eq_zero_of_not_mem_support _) hp]; simp
                rw [hone, mul_one]
              · rw [ite_eq_right hd]
                have hzero : Pr{let res ← (sampleSurr r >>= fun out ↦
                    (simulateQ randomOracle (prunedHonestKeygen r P secret
                      (fun s ↦ truncateHash (out s)))).run ∅ >>= fun act ↦
                      pure (act.1, overlay (prunedCacheOf r below out) act.2))}[
                  res.2 (Concrete.CacheView.merkleInput P l nd L R) ≠ none] = 0 := by
                  refine prEvent_eq_zero_of_forall_mem_support _ _ fun p hp hne ↦ ?_
                  rw [mem_support_bind_iff] at hp
                  obtain ⟨out, _, hp⟩ := hp
                  rw [mem_support_bind_iff] at hp
                  obtain ⟨act, hact, hpure⟩ := hp
                  simp only [support_pure, Set.mem_singleton_iff] at hpure
                  subst hpure
                  exact hd ((hiff out act hact).1 hne)
                rw [hzero, mul_zero]
            · have hz : Pr{let x ← prunedForestBelow r P secret}[x = below] = 0 :=
                (prEvent_eq_zero_of_not_mem_support _) hsupp
              simp only [hz, zero_mul, ite_self]
          rw [heq]
          exact prEvent_treeNode_merkle_hit_le P secret l nd L R treeHeight le_rfl 0 (by simp [treeHeight])
      _ = _ := by
          rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]
  · have h0 : Pr{let fc ← Concrete.sampleSecret >>= prunedForestBelow r P}[
        prunedDomain r fc x ∧ PrunedMerkle r P x] = 0 :=
      prEvent_eq_zero_of_forall_not _ _ fun _ h ↦ hx h.2
    rw [h0]; exact bot_le

/-! ## Secret-key agreement on active leaves -/

/-- Two `Security.SecretKey`s agree on all active leaves of range `r`. -/
structure SecretKeyAgreesActive (r : LeafRange) (sk₁ sk₂ : Security.SecretKey) : Prop where
  parameter_eq : sk₁.parameter = sk₂.parameter
  root_eq : sk₁.root = sk₂.root
  chainValue_eq : ∀ e, ActiveLeaf r e → ∀ ch d, sk₁.chainValue e ch d = sk₂.chainValue e ch d
  authPath_eq : ∀ e, ActiveLeaf r e → ∀ l : MerkleLevel,
    sk₁.treeValue l.castSucc (Concrete.authenticationPathNode e l) =
      sk₂.treeValue l.castSucc (Concrete.authenticationPathNode e l)

theorem precomputedSignAttempt_eq_of_agrees_active {r : LeafRange} {sk₁ sk₂ : Security.SecretKey}
    (hag : SecretKeyAgreesActive r sk₁ sk₂) {e : LeafIndex} (he : ActiveLeaf r e)
    (msg : Message) (rnd : Randomness) :
    (Concrete.precomputedSignAttempt sk₁ e msg rnd : OracleComp HashSpec (Option Signature)) =
      Concrete.precomputedSignAttempt sk₂ e msg rnd := by
  unfold Concrete.precomputedSignAttempt
  rw [hag.parameter_eq, hag.root_eq]
  refine bind_congr fun digest ↦ ?_
  cases TargetSum.decodeDigest digest with
  | none => rfl
  | some enc =>
      dsimp only
      congr 2
      unfold Concrete.precomputedSignWithEncoding
      congr 1
      · funext ch; exact hag.chainValue_eq e he ch (enc ch)
      · funext l; exact hag.authPath_eq e he l

theorem tableSignFrom_eq_of_agrees_active {r : LeafRange} {sk₁ sk₂ : Security.SecretKey}
    (hag : SecretKeyAgreesActive r sk₁ sk₂) {e : LeafIndex} (he : ActiveLeaf r e)
    (base : Randomness) (msg : Message) (attempts trial : ℕ) :
    (tableSignFrom base sk₁ e msg attempts trial : OracleComp HashSpec (Option Signature)) =
      tableSignFrom base sk₂ e msg attempts trial := by
  induction attempts generalizing trial with
  | zero => rfl
  | succ n ih =>
      unfold tableSignFrom
      dsimp only
      rw [precomputedSignAttempt_eq_of_agrees_active hag he]
      refine bind_congr fun res ↦ ?_
      cases res with
      | none => exact ih (trial + 1)
      | some _ => rfl

theorem tableSign_eq_of_agrees_active {r : LeafRange} {sk₁ sk₂ : Security.SecretKey}
    (hag : SecretKeyAgreesActive r sk₁ sk₂) (rnd : RandomizerOutputs) {e : LeafIndex}
    (he : ActiveLeaf r e) (msg : Message) :
    (tableSign rnd sk₁ e msg : OracleComp HashSpec (Option Signature)) =
      tableSign rnd sk₂ e msg :=
  tableSignFrom_eq_of_agrees_active hag he _ msg signingAttemptLimit 0

theorem precomputedCappedSign_eq_of_agrees_active {r : LeafRange} {sk₁ sk₂ : Security.SecretKey}
    (hag : SecretKeyAgreesActive r sk₁ sk₂) {e : LeafIndex} (he : ActiveLeaf r e) (msg : Message) :
    Concrete.scheme.sign sk₁ e msg = Concrete.scheme.sign sk₂ e msg := by
  show Concrete.precomputedCappedSign sk₁ e msg = Concrete.precomputedCappedSign sk₂ e msg
  unfold Concrete.precomputedCappedSign
  refine bind_congr fun base ↦ ?_
  have hloop : ∀ n t, (Concrete.precomputedSignBoundedAttempts sk₁ e msg base n t :
        OracleComp OracleWorld (Option Signature)) =
      Concrete.precomputedSignBoundedAttempts sk₂ e msg base n t := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ k ih =>
        intro t
        unfold Concrete.precomputedSignBoundedAttempts
        rw [precomputedSignAttempt_eq_of_agrees_active hag he]
        refine bind_congr fun res ↦ ?_
        cases res with
        | none => exact ih (t + 1)
        | some _ => rfl
  exact hloop signingAttemptLimit 0

theorem gameRest_eq_of_agrees_active {r : LeafRange} {sk₁ sk₂ : Security.SecretKey}
    (S : Scheme Security.SecretKey)
    (hsign : ∀ e, ActiveLeaf r e → ∀ msg, S.sign sk₁ e msg = S.sign sk₂ e msg)
    (adversary : Adversary) (hadv : SignsOnlyInRange r adversary) (pk : PublicKey) :
    Seeded.gameRest S adversary pk sk₁ = Seeded.gameRest S adversary pk sk₂ := by
  unfold Seeded.gameRest
  have hsim : ∀ {α : Type} (c : OracleComp (OracleWorld + SigningSpec) α),
      AllQueriesSatisfy c (fun t ↦ match t with | .inl _ => True | .inr req => ActiveLeaf r req.leafIndex) →
      simulateQ (forwardOracles + signingOracle S sk₁) c =
        simulateQ (forwardOracles + signingOracle S sk₂) c := by
    intro α c hc
    induction c using OracleComp.inductionOn with
    | pure a => simp
    | query_bind t k ih =>
        rw [allQueriesSatisfy_query_bind_iff] at hc
        simp only [simulateQ_query_bind]
        congr 1
        · cases t with
          | inl w => rfl
          | inr req =>
              change liftM (signingOracle S sk₁ req) = liftM (signingOracle S sk₂ req)
              congr 1
              apply WriterT.ext
              simp only [signingOracle, QueryImpl.run_withLogging_apply,
                hsign req.leafIndex hc.1 req.message]
        · funext a; exact ih a (hc.2 a)
  rw [hsim (adversary.main pk) (hadv pk)]

/-- Replay equality for `OnlyQueries` computations whose queries agree between two caches. -/
theorem evalWithAnswerFn_congr_onlyQueries {S : HashInput → Prop} {α : Type}
    {c : OracleComp HashSpec α} (hc : OnlyQueries S c)
    {c₁ c₂ : QueryCache HashSpec} (hagree : ∀ x, S x → c₁ x = c₂ x) :
    evalWithAnswerFn (Concrete.replayHash c₁) c = evalWithAnswerFn (Concrete.replayHash c₂) c := by
  induction hc with
  | pure a => rfl
  | query x hx next _ ih =>
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, eval_liftM_query, eval_liftM_query]
      simp only [Concrete.replayHash, hagree x hx]
      exact ih _

private theorem resolves_congr_local {S : HashInput → Prop} {α : Type}
    {c₁ c₂ : QueryCache HashSpec} {c : OracleComp HashSpec α} {v : α}
    (h : Resolves c₁ c v) (hc : OnlyQueries S c) (hagree : ∀ x, S x → c₂ x = c₁ x) :
    Resolves c₂ c v := by
  induction hc generalizing v with
  | pure a => rw [h.pure_inv]; exact .pure v
  | query x hx next _ ih =>
      obtain ⟨answer, hanswer, htail⟩ := h.query_inv
      exact .query x answer ((hagree x hx).trans hanswer) next v (ih answer htail)

/-- A `prunedSubtreesBelow` run + `out` resolves `Concrete.treeNode` at every maximal pruned node
to `truncateHash (out s)`! -/
theorem resolves_pruned_treeNode_of_below (r : LeafRange) (P : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) :
    ∀ (level : ℕ), level ≤ 32 → ∀ (j : ℕ), j < 2 ^ (32 - level) →
      (ActiveNode r level j ∨ MaximalPruned r level j) →
      ∀ below ∈ support (prunedSubtreesBelow r P secret level j),
      ∀ (out : ActiveSlot r → HashOutput) (slot : ActiveSlot r),
        below.1 slot ≠ none →
        Resolves (overlay (slotCache r below.1 out) below.2)
          (Concrete.treeNode P secret slot.val.1.val (Concrete.merkleNodeOfNat (slotNode r slot.val)) :
            OracleComp HashSpec Digest)
          (truncateHash (out slot))
  | 0, _, j, hj, hor, below, hbelow, out, slot, hne => by
      unfold prunedSubtreesBelow at hbelow
      by_cases hact : ActiveNode r 0 j
      · rw [ite_eq_left hact, support_pure, Set.mem_singleton_iff] at hbelow
        subst hbelow; simp at hne
      · rw [ite_eq_right hact] at hbelow
        split at hbelow
        · next sl hs =>
          have ⟨hsa, hlv, hnd⟩ := (surrogateSlot?_eq_some_iff r 0 j sl).1 hs
          rw [mem_support_bind_iff] at hbelow
          obtain ⟨res, hres, hpure⟩ := hbelow
          simp only [support_pure, Set.mem_singleton_iff] at hpure
          subst hpure
          have hseq : slot = ⟨sl, hsa⟩ := by
            by_contra h
            simp [Function.update, h] at hne
          subst hseq
          have ⟨_, hnotStrict, hnone⟩ := treeNodeTopInput_support P secret (by omega) hj hres
          have hfresh : res.2 res.1 = none := hnone res.1 hnotStrict
          rw [slotCache_single r ⟨sl, hsa⟩ res.1 out res.2 hfresh]
          rw [hlv, hnd, treeNode_eq_topInput_bind P secret (by omega) hj]
          have hresTop : Resolves (res.2.cacheQuery res.1 (out ⟨sl, hsa⟩))
              (treeNodeTopInput P secret 0 j) res.1 := by
            have hr := (resolves_and_le_of_run _ _ _ hres).1
            exact hr.mono fun x a hx ↦ by
              have hne' : x ≠ res.1 := fun heq ↦ by rw [heq, hfresh] at hx; cases hx
              rw [QueryCache.cacheQuery_of_ne _ _ hne', hx]
          refine hresTop.bind ?_
          rw [Concrete.oracleHash, HasQuery.instOfMonadLift_query, map_eq_bind_pure_comp]
          exact .query _ _ (QueryCache.cacheQuery_self _ _ _) _ _ (.pure _)
        · rw [support_pure, Set.mem_singleton_iff] at hbelow
          subst hbelow; simp at hne
  | level + 1, hlevel, j, hj, hor, below, hbelow, out, slot, hne => by
      unfold prunedSubtreesBelow at hbelow
      by_cases hact : ActiveNode r (level + 1) j
      · rw [ite_eq_left hact, mem_support_bind_iff] at hbelow
        obtain ⟨L, hL, hbelow⟩ := hbelow
        rw [mem_support_bind_iff] at hbelow
        obtain ⟨R, hR, hpure⟩ := hbelow
        simp only [support_pure, Set.mem_singleton_iff] at hpure
        subst hpure
        have h2j : 2 * j < 2 ^ (32 - level) := by
          rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
        have h2j1 : 2 * j + 1 < 2 ^ (32 - level) := by
          rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
        have hLor : ActiveNode r level (2 * j) ∨ MaximalPruned r level (2 * j) := by
          by_cases h : ActiveNode r level (2 * j)
          · exact Or.inl h
          · exact Or.inr ⟨by show level < 32; omega, h, by rw [Nat.mul_div_right _ (by decide)]; exact hact⟩
        have hRor : ActiveNode r level (2 * j + 1) ∨ MaximalPruned r level (2 * j + 1) := by
          by_cases h : ActiveNode r level (2 * j + 1)
          · exact Or.inl h
          · exact Or.inr ⟨by show level < 32; omega, h, by rw [show (2 * j + 1) / 2 = j by omega]; exact hact⟩
        have invL := prunedSubtreesBelow_inv r P secret level (by omega) (2 * j) h2j hLor L hL
        have invR := prunedSubtreesBelow_inv r P secret level (by omega) (2 * j + 1) h2j1 hRor R hR
        have hdisjS : ∀ s, L.1 s = none ∨ R.1 s = none := fun s ↦ by
          cases hLs : L.1 s with
          | none => exact Or.inl rfl
          | some x =>
            cases hRs : R.1 s with
            | none => exact Or.inr rfl
            | some y => exact (slotInSubtree_child_disjoint (invL.slot_in s x hLs)
                (invR.slot_in s y hRs)).elim
        have hdisjX : ∀ s₁ s₂ x, L.1 s₁ = some x → R.1 s₂ = some x → False :=
          fun s₁ s₂ x h₁ h₂ ↦ inSubtree_disjoint_same_level (by omega)
            (invL.top_inSubtree s₁ x h₁) (invR.top_inSubtree s₂ x h₂)
        have hcache_eq : overlay (slotCache r (fun s ↦ (L.1 s).or (R.1 s)) out) (overlay L.2 R.2) =
            overlay (overlay (slotCache r L.1 out) L.2) (overlay (slotCache r R.1 out) R.2) := by
          rw [← slotCache_union invL.top_inj invR.top_inj hdisjS hdisjX out]
          refine QueryCache.ext fun x ↦ ?_
          simp only [overlay, QueryCache.ofFn_apply]
          by_cases hxR : ∃ s, R.1 s = some x
          · obtain ⟨s, hs⟩ := hxR
            have hSL : slotCache r L.1 out x = none := slotCache_apply_of_none out fun s' hs' ↦
              hdisjX s' s x hs' hs
            have hL2 : L.2 x = none := invL.cache_inSubtree x fun hInL ↦
              inSubtree_disjoint_same_level (by omega) hInL (invR.top_inSubtree s x hs)
            simp [hSL, hL2]
          · push Not at hxR
            rw [slotCache_apply_of_none out hxR]
            cases slotCache r L.1 out x <;> cases L.2 x <;> rfl
        rw [hcache_eq]
        cases hLs : L.1 slot with
        | some x =>
            have hrL := resolves_pruned_treeNode_of_below r P secret level (by omega) (2 * j) h2j
              hLor L hL out slot (by simp [hLs])
            exact hrL.mono fun y a hy ↦ overlay_of_some hy
        | none =>
            have hRs : R.1 slot ≠ none := by simpa [hLs] using hne
            have hrR := resolves_pruned_treeNode_of_below r P secret level (by omega) (2 * j + 1) h2j1
              hRor R hR out slot hRs
            have hslotIn : SlotInSubtree r level (2 * j + 1) slot := by
              cases hRv : R.1 slot with
              | none => exact (hRs hRv).elim
              | some y => exact invR.slot_in slot y hRv
            have hle_sl : slot.val.1.val ≤ level := hslotIn.1
            have hoq : OnlyQueries (InSubtree level (2 * j + 1) P)
                (Concrete.treeNode P secret slot.val.1.val (Concrete.merkleNodeOfNat (slotNode r slot.val)) :
                  OracleComp HashSpec Digest) := by
              have hlt_sl : slotNode r slot.val < 2 ^ (32 - slot.val.1.val) :=
                slotNode_lt_pow slot.property
              refine onlyQueries_mono (treeNode_onlyQueries_inSubtree P secret slot.val.1.val
                (by have := slot.val.1.isLt; simp only [leanXMSS.Generic.logLifetime] at this; omega)
                (slotNode r slot.val) hlt_sl) ?_
              rintro y (⟨e, ch, st, v, he, rfl⟩ | ⟨e, ep, he, rfl⟩ | ⟨l', nd', Lv, Rv, hl', hnd', rfl⟩)
              · refine Or.inl ⟨e, ch, st, v, ?_, rfl⟩
                rw [show level = slot.val.1.val + (level - slot.val.1.val) by omega,
                  pow_add, ← Nat.div_div_eq_div_mul, he, hslotIn.2]
              · refine Or.inr (Or.inl ⟨e, ep, ?_, rfl⟩)
                rw [show level = slot.val.1.val + (level - slot.val.1.val) by omega,
                  pow_add, ← Nat.div_div_eq_div_mul, he, hslotIn.2]
              · refine Or.inr (Or.inr ⟨l', nd', Lv, Rv, by omega, ?_, rfl⟩)
                rw [show level - (l'.val + 1) = (slot.val.1.val - (l'.val + 1)) + (level - slot.val.1.val) by omega,
                  pow_add, ← Nat.div_div_eq_div_mul, hnd', hslotIn.2]
            refine resolves_congr_local hrR hoq fun y hy ↦ ?_
            have hLnone : overlay (slotCache r L.1 out) L.2 y = none := by
              rw [overlay_of_none (slotCache_apply_of_none out fun s hs ↦
                inSubtree_disjoint_same_level (by omega) (invL.top_inSubtree s y hs) hy)]
              exact invL.cache_inSubtree y fun hLIn ↦ inSubtree_disjoint_same_level (by omega) hLIn hy
            exact overlay_of_none hLnone
      · rw [ite_eq_right hact] at hbelow
        split at hbelow
        · next sl hs =>
          have ⟨hsa, hlv, hnd⟩ := (surrogateSlot?_eq_some_iff r (level + 1) j sl).1 hs
          rw [mem_support_bind_iff] at hbelow
          obtain ⟨res, hres, hpure⟩ := hbelow
          simp only [support_pure, Set.mem_singleton_iff] at hpure
          subst hpure
          have hseq : slot = ⟨sl, hsa⟩ := by
            by_contra h
            simp [Function.update, h] at hne
          subst hseq
          have ⟨_, hnotStrict, hnone⟩ := treeNodeTopInput_support P secret hlevel hj hres
          have hfresh : res.2 res.1 = none := hnone res.1 hnotStrict
          rw [slotCache_single r ⟨sl, hsa⟩ res.1 out res.2 hfresh]
          rw [hlv, hnd, treeNode_eq_topInput_bind P secret hlevel hj]
          have hresTop : Resolves (res.2.cacheQuery res.1 (out ⟨sl, hsa⟩))
              (treeNodeTopInput P secret (level + 1) j) res.1 := by
            have hr := (resolves_and_le_of_run _ _ _ hres).1
            exact hr.mono fun x a hx ↦ by
              have hne' : x ≠ res.1 := fun heq ↦ by rw [heq, hfresh] at hx; cases hx
              rw [QueryCache.cacheQuery_of_ne _ _ hne', hx]
          refine hresTop.bind ?_
          rw [Concrete.oracleHash, HasQuery.instOfMonadLift_query, map_eq_bind_pure_comp]
          exact .query _ _ (QueryCache.cacheQuery_self _ _ _) _ _ (.pure _)
        · rw [support_pure, Set.mem_singleton_iff] at hbelow
          subst hbelow; simp at hne

/-- Every active slot of `r` is populated in `prunedSubtreesBelow` at `(level, j)` whenever
`SlotInSubtree r level j slot`. -/
theorem prunedSubtreesBelow_slot_ne_none (r : LeafRange) (P : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) :
    ∀ (level : ℕ), level ≤ 32 → ∀ (j : ℕ), j < 2 ^ (32 - level) →
      (ActiveNode r level j ∨ MaximalPruned r level j) →
      ∀ below ∈ support (prunedSubtreesBelow r P secret level j),
      ∀ (slot : ActiveSlot r), SlotInSubtree r level j slot → below.1 slot ≠ none
  | 0, _, j, hj, hor, below, hbelow, slot, hslot => by
      have hle := hslot.1
      have hlv : slot.val.1.val = 0 := by omega
      have hnd : slotNode r slot.val = j := by simpa [hlv] using hslot.2
      have hmp := slotNode_maximalPruned slot.property
      have hnot : ¬ActiveNode r 0 j := by rw [← hlv, ← hnd]; exact hmp.2.1
      unfold prunedSubtreesBelow at hbelow
      rw [ite_eq_right hnot] at hbelow
      have hss : surrogateSlot? r 0 j = some slot.val := by
        rw [surrogateSlot?_eq_some_iff]; exact ⟨slot.property, hlv, hnd⟩
      split at hbelow
      · next sl' hs' =>
        have hseq : sl' = slot.val := Option.some.inj (hs'.symm.trans hss)
        rw [mem_support_bind_iff] at hbelow
        obtain ⟨res, _, hpure⟩ := hbelow
        simp only [support_pure, Set.mem_singleton_iff] at hpure
        subst hpure
        have hsub : (⟨sl', ((surrogateSlot?_eq_some_iff r 0 j sl').1 hs').1⟩ : ActiveSlot r) = slot :=
          Subtype.ext hseq
        simp [hsub]
      · next hs' => rw [hss] at hs'; cases hs'
  | level + 1, hlevel, j, hj, hor, below, hbelow, slot, hslot => by
      have hle_sl := hslot.1
      unfold prunedSubtreesBelow at hbelow
      by_cases hact : ActiveNode r (level + 1) j
      · have hne_lv : slot.val.1.val ≠ level + 1 := by
          intro heq
          have hnd : slotNode r slot.val = j := by simpa [heq] using hslot.2
          have hmp := slotNode_maximalPruned slot.property
          rw [heq, hnd] at hmp
          exact hmp.2.1 hact
        rw [ite_eq_left hact, mem_support_bind_iff] at hbelow
        obtain ⟨L, hL, hbelow⟩ := hbelow
        rw [mem_support_bind_iff] at hbelow
        obtain ⟨R, hR, hpure⟩ := hbelow
        simp only [support_pure, Set.mem_singleton_iff] at hpure
        subst hpure
        have h2j : 2 * j < 2 ^ (32 - level) := by
          rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
        have h2j1 : 2 * j + 1 < 2 ^ (32 - level) := by
          rw [show 32 - level = (32 - (level + 1)) + 1 by omega, Nat.pow_succ']; omega
        have hLor : ActiveNode r level (2 * j) ∨ MaximalPruned r level (2 * j) := by
          by_cases h : ActiveNode r level (2 * j)
          · exact Or.inl h
          · exact Or.inr ⟨by show level < 32; omega, h, by rw [Nat.mul_div_right _ (by decide)]; exact hact⟩
        have hRor : ActiveNode r level (2 * j + 1) ∨ MaximalPruned r level (2 * j + 1) := by
          by_cases h : ActiveNode r level (2 * j + 1)
          · exact Or.inl h
          · exact Or.inr ⟨by show level < 32; omega, h, by rw [show (2 * j + 1) / 2 = j by omega]; exact hact⟩
        have hlt_lv : slot.val.1.val ≤ level := by omega
        have hdiv : (slotNode r slot.val / 2 ^ (level - slot.val.1.val)) / 2 = j := by
          rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ,
            show (level - slot.val.1.val).succ = level + 1 - slot.val.1.val by omega, hslot.2]
        rcases Nat.mod_two_eq_zero_or_one (slotNode r slot.val / 2 ^ (level - slot.val.1.val)) with hev | hodd
        · have hLne := prunedSubtreesBelow_slot_ne_none r P secret level (by omega) (2 * j) h2j hLor
            L hL slot ⟨hlt_lv, by omega⟩
          cases h : L.1 slot with
          | none => exact (hLne h).elim
          | some _ => simp [h]
        · have hRne := prunedSubtreesBelow_slot_ne_none r P secret level (by omega) (2 * j + 1) h2j1 hRor
            R hR slot ⟨hlt_lv, by omega⟩
          cases h : L.1 slot with
          | none => simpa [h] using hRne
          | some _ => simp [h]
      · have hmp_j : MaximalPruned r (level + 1) j := hor.resolve_left hact
        obtain ⟨sl, hsa, hlv, hnd⟩ := (maximalPruned_iff_exists_slot r (level + 1) j).1 hmp_j
        have hslot_eq : slot = ⟨sl, hsa⟩ := by
          by_cases heq : slot.val.1.val = level + 1
          · have hnd' : slotNode r slot.val = j := by simpa [heq] using hslot.2
            exact Subtype.ext (slot_inj_of_active slot.property hsa (Fin.ext (heq.trans hlv.symm))
              (hnd'.trans hnd.symm))
          · exfalso
            have hmp_s := slotNode_maximalPruned slot.property
            have hanc := activeNode_ancestor (k := level + 1 - (slot.val.1.val + 1)) hmp_s.2.2
            have hpow : 2 * 2 ^ (level + 1 - (slot.val.1.val + 1)) = 2 ^ (level + 1 - slot.val.1.val) := by
              rw [← Nat.pow_succ']
              congr 1; omega
            rw [show slot.val.1.val + 1 + (level + 1 - (slot.val.1.val + 1)) = level + 1 by omega,
              Nat.div_div_eq_div_mul, hpow, hslot.2] at hanc
            exact hact hanc
        subst hslot_eq
        rw [ite_eq_right hact] at hbelow
        have hss : surrogateSlot? r (level + 1) j = some sl := by
          rw [surrogateSlot?_eq_some_iff]; exact ⟨hsa, hlv, hnd⟩
        split at hbelow
        · next sl' hs' =>
          have hseq : sl' = sl := Option.some.inj (hs'.symm.trans hss)
          rw [mem_support_bind_iff] at hbelow
          obtain ⟨res, _, hpure⟩ := hbelow
          simp only [support_pure, Set.mem_singleton_iff] at hpure
          subst hpure
          have hsub : (⟨sl', ((surrogateSlot?_eq_some_iff r (level + 1) j sl').1 hs').1⟩ : ActiveSlot r) =
              ⟨sl, hsa⟩ := Subtype.ext hseq
          simp [hsub]
        · next hs' => rw [hss] at hs'; cases hs'

/-- **Key agreement theorem**: for any `(below, out, act)` in the support of the split keygen,
`prunedSecretKey` (from `act.2` and `truncateHash ∘ out`) agrees on all active leaves with
`Concrete.precomputedSecretKey` (from `overlay (prunedCacheOf r below out) act.2`). -/
theorem prunedSecretKey_agrees_active (r : LeafRange) (P : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest)
    {below : (ActiveSlot r → Option HashInput) × QueryCache HashSpec}
    (hbelow : below ∈ support (prunedForestBelow r P secret))
    (out : ActiveSlot r → HashOutput)
    {act : Digest × QueryCache HashSpec} :
    SecretKeyAgreesActive r
      (prunedSecretKey r P act.1 secret (fun s ↦ truncateHash (out s)) act.2)
      (Concrete.precomputedSecretKey P act.1 secret (overlay (prunedCacheOf r below out) act.2)) := by
  have inv := prunedSubtreesBelow_inv r P secret treeHeight le_rfl 0 (by simp [treeHeight])
    (Or.inl (activeNode_top r)) below hbelow
  have hpruned_none_on_active : ∀ x, ActiveTweakable r P x → prunedCacheOf r below out x = none := by
    intro x hA
    rw [prunedCacheOf, overlay_of_none (slotCache_apply_of_none out fun s hs ↦
      activeTweakable_disjoint_prunedTweakable hA (inv.top_pruned s x hs))]
    exact inv.cache_pruned x fun hP ↦ activeTweakable_disjoint_prunedTweakable hA hP
  have htree_eq : ∀ (level : ℕ), level ≤ 32 → ∀ (j : ℕ), j < 2 ^ (32 - level) →
      (ActiveNode r level j ∨ MaximalPruned r level j) →
      evalWithAnswerFn (Concrete.replayHash act.2)
        (prunedTreeNode r P secret (fun s ↦ truncateHash (out s)) level j) =
      evalWithAnswerFn (Concrete.replayHash (overlay (prunedCacheOf r below out) act.2))
        (Concrete.treeNode P secret level (Concrete.merkleNodeOfNat j) : OracleComp HashSpec Digest) := by
    intro level
    induction level with
    | zero =>
        intro _ j hj hor
        unfold prunedTreeNode
        by_cases ha : ActiveNode r 0 j
        · rw [ite_eq_left ha]
          have hoq : OnlyQueries (ActiveTweakable r P)
              (Concrete.treeNode P secret 0 (Concrete.merkleNodeOfNat j) : OracleComp HashSpec Digest) := by
            have := prunedTreeNode_onlyQueries_active r P secret (fun s ↦ truncateHash (out s))
              0 (by omega) j hj
            rwa [prunedTreeNode, ite_eq_left ha] at this
          exact evalWithAnswerFn_congr_onlyQueries hoq fun x hx ↦
            (overlay_of_none (hpruned_none_on_active x hx)).symm
        · have hmp : MaximalPruned r 0 j := hor.resolve_left ha
          obtain ⟨sl, hsa, hlv, hnd⟩ := (maximalPruned_iff_exists_slot r 0 j).1 hmp
          have hss : surrogateSlot? r 0 j = some sl := by
            rw [surrogateSlot?_eq_some_iff]; exact ⟨hsa, hlv, hnd⟩
          rw [ite_eq_right ha]
          split
          · next sl' hs' =>
            have hseq : sl' = sl := Option.some.inj (hs'.symm.trans hss)
            subst hseq
            rw [evalWithAnswerFn_pure]
            have hslot_in : SlotInSubtree r treeHeight 0 ⟨sl', hsa⟩ := by
              refine ⟨by have := sl'.1.isLt; simp only [leanXMSS.Generic.logLifetime, treeHeight] at this ⊢; omega, ?_⟩
              have hlt_pow := slotNode_lt_pow hsa
              exact Nat.div_eq_of_lt (by simpa [treeHeight, leanXMSS.Generic.logLifetime] using hlt_pow)
            have hne := prunedSubtreesBelow_slot_ne_none r P secret treeHeight le_rfl 0
              (by simp [treeHeight]) (Or.inl (activeNode_top r)) below hbelow ⟨sl', hsa⟩ hslot_in
            have hres := resolves_pruned_treeNode_of_below r P secret treeHeight le_rfl 0
              (by simp [treeHeight]) (Or.inl (activeNode_top r)) below hbelow out ⟨sl', hsa⟩ hne
            rw [hlv, hnd] at hres
            have hres' : Resolves (overlay (prunedCacheOf r below out) act.2) _ _ :=
              hres.mono fun x a hx ↦ overlay_of_some hx
            exact (hres'.eval (Concrete.replayHash _) fun x a hx ↦ by simp [Concrete.replayHash, hx]).symm
          · next hs' => rw [hss] at hs'; cases hs'
    | succ l ih =>
        intro hlevel j hj hor
        unfold prunedTreeNode
        by_cases ha : ActiveNode r (l + 1) j
        · rw [ite_eq_left ha]
          have hlt : l < treeHeight := by simp only [treeHeight]; omega
          have hjlt : j < lifetime :=
            lt_of_lt_of_le hj (by
              show 2 ^ (32 - (l + 1)) ≤ 2 ^ 32
              exact Nat.pow_le_pow_right (by decide) (by omega))
          have h2j : 2 * j < 2 ^ (32 - l) := by
            rw [show 32 - l = (32 - (l + 1)) + 1 by omega, Nat.pow_succ']; omega
          have h2j1 : 2 * j + 1 < 2 ^ (32 - l) := by
            rw [show 32 - l = (32 - (l + 1)) + 1 by omega, Nat.pow_succ']; omega
          have hLor : ActiveNode r l (2 * j) ∨ MaximalPruned r l (2 * j) := by
            by_cases h : ActiveNode r l (2 * j)
            · exact Or.inl h
            · exact Or.inr ⟨by show l < 32; omega, h, by rw [Nat.mul_div_right _ (by decide)]; exact ha⟩
          have hRor : ActiveNode r l (2 * j + 1) ∨ MaximalPruned r l (2 * j + 1) := by
            by_cases h : ActiveNode r l (2 * j + 1)
            · exact Or.inl h
            · exact Or.inr ⟨by show l < 32; omega, h, by rw [show (2 * j + 1) / 2 = j by omega]; exact ha⟩
          rw [Concrete.treeNode_succ_eq]
          rw [childNode_merkleNodeOfNat j false hjlt, childNode_merkleNodeOfNat j true hjlt]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, dite_eq_left hlt,
            evalWithAnswerFn_bind]
          rw [ih (by omega) (2 * j) h2j hLor, ih (by omega) (2 * j + 1) h2j1 hRor]
          have hnode_act : ∀ L R : Digest, ActiveTweakable r P (Concrete.CacheView.merkleInput P ⟨l, hlt⟩
              (Concrete.merkleNodeOfNat j) L R) := fun L R ↦
            Or.inr (Or.inr ⟨⟨l, hlt⟩, Concrete.merkleNodeOfNat j, L, R,
              by rwa [merkleNodeOfNat_val_of_lt hjlt], rfl⟩)
          unfold Concrete.nodeHash Concrete.tweakableHash Concrete.oracleHash
          rw [HasQuery.instOfMonadLift_query, evalWithAnswerFn_bind,
            evalWithAnswerFn_bind, eval_liftM_query, eval_liftM_query]
          dsimp only [Concrete.replayHash]
          have hnone_node : ∀ L R : Digest, (prunedCacheOf r below out).toFn
              (tweakableHashInput P (HashDomain.merkle ⟨l, hlt⟩ (Concrete.merkleNodeOfNat j))
                (Concrete.nodePayload L R)) = none :=
            fun L R ↦ hpruned_none_on_active _ (hnode_act L R)
          rw [overlay_of_none (hnone_node _ _), evalWithAnswerFn_pure, evalWithAnswerFn_pure]
        · have hmp : MaximalPruned r (l + 1) j := hor.resolve_left ha
          obtain ⟨sl, hsa, hlv, hnd⟩ := (maximalPruned_iff_exists_slot r (l + 1) j).1 hmp
          have hss : surrogateSlot? r (l + 1) j = some sl := by
            rw [surrogateSlot?_eq_some_iff]; exact ⟨hsa, hlv, hnd⟩
          rw [ite_eq_right ha]
          split
          · next sl' hs' =>
            have hseq : sl' = sl := Option.some.inj (hs'.symm.trans hss)
            subst hseq
            rw [evalWithAnswerFn_pure]
            have hslot_in : SlotInSubtree r treeHeight 0 ⟨sl', hsa⟩ := by
              refine ⟨by have := sl'.1.isLt; simp only [leanXMSS.Generic.logLifetime, treeHeight] at this ⊢; omega, ?_⟩
              have hlt_pow := slotNode_lt_pow hsa
              exact Nat.div_eq_of_lt (by simpa [treeHeight, leanXMSS.Generic.logLifetime] using hlt_pow)
            have hne := prunedSubtreesBelow_slot_ne_none r P secret treeHeight le_rfl 0
              (by simp [treeHeight]) (Or.inl (activeNode_top r)) below hbelow ⟨sl', hsa⟩ hslot_in
            have hres := resolves_pruned_treeNode_of_below r P secret treeHeight le_rfl 0
              (by simp [treeHeight]) (Or.inl (activeNode_top r)) below hbelow out ⟨sl', hsa⟩ hne
            rw [hlv, hnd] at hres
            have hres' : Resolves (overlay (prunedCacheOf r below out) act.2) _ _ :=
              hres.mono fun x a hx ↦ overlay_of_some hx
            exact (hres'.eval (Concrete.replayHash _) fun x a hx ↦ by simp [Concrete.replayHash, hx]).symm
          · next hs' => rw [hss] at hs'; cases hs'
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro e he ch d
    simp only [prunedSecretKey, Concrete.precomputedSecretKey]
    refine evalWithAnswerFn_congr_onlyQueries
      (onlyQueries_mono (chainWalk_onlyQueries P e ch 0 d.val (secret e ch))
        fun _ ⟨st, val, hx⟩ ↦ Or.inl ⟨e, ch, st, val, he, hx⟩)
      fun x hx ↦ (overlay_of_none (hpruned_none_on_active x hx)).symm
  · intro e he l
    simp only [prunedSecretKey, Concrete.precomputedSecretKey]
    have hl : l.val < 32 := l.isLt
    have hb : e.val / 2 ^ l.val < 2 ^ (32 - l.val) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, show 32 - l.val + l.val = 32 by omega]
      exact lt_of_lt_of_eq e.isLt (by simp [leanXMSS.Generic.lifetime, leanXMSS.Generic.logLifetime])
    have hj_lt : Nat.xor (e.val / 2 ^ l.val) 1 < 2 ^ (32 - l.val) := xor_one_lt hb (by omega)
    have hj_life : Nat.xor (e.val / 2 ^ l.val) 1 < lifetime :=
      lt_of_lt_of_le hj_lt (by show 2 ^ (32 - l.val) ≤ 2 ^ 32; exact Nat.pow_le_pow_right (by decide) (by omega))
    have hanc : ActiveNode r l.val (e.val / 2 ^ l.val) := by
      simpa using activeNode_ancestor (k := l.val) ((activeNode_zero_iff r e).2 he)
    have hpar : ActiveNode r (l.val + 1) ((Nat.xor (e.val / 2 ^ l.val) 1) / 2) := by
      have hp := activeNode_parent hanc
      have hxor : (Nat.xor (e.val / 2 ^ l.val) 1) / 2 = (e.val / 2 ^ l.val) / 2 := by
        show (e.val / 2 ^ l.val ^^^ 1) / 2 = _
        rw [Nat.xor_div_two]; simp
      rwa [hxor]
    have hor : ActiveNode r l.val (Nat.xor (e.val / 2 ^ l.val) 1) ∨
        MaximalPruned r l.val (Nat.xor (e.val / 2 ^ l.val) 1) := by
      by_cases h : ActiveNode r l.val (Nat.xor (e.val / 2 ^ l.val) 1)
      · exact Or.inl h
      · exact Or.inr ⟨hl, h, hpar⟩
    have hval : (Concrete.merkleNodeOfNat (Nat.xor (e.val / 2 ^ l.val) 1)).val =
        Nat.xor (e.val / 2 ^ l.val) 1 := merkleNodeOfNat_val_of_lt hj_life
    simp only [Fin.val_castSucc, Concrete.authenticationPathNode, hval]
    exact htree_eq l.val (by omega) (Nat.xor (e.val / 2 ^ l.val) 1) hj_lt hor

end leanXMSS.Pruned
end
