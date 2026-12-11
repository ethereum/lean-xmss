module

public import Proof.SeedGame.Honest

section

@[expose] public section

/-!
# What the prepared cache resolves

Every chain prefix, leaf and in-range node resolves in the prepared cache to the value the model's
secret key stores.
-/

open OracleComp OracleSpec

namespace leanXMSS.Security.Bridge

open Seeded DeterministicSigning

set_option backward.isDefEq.respectTransparency false

theorem chainWalk_split (parameter : PublicParameter) (index : LeafIndex) (chain : ChainIndex)
    (start s1 s2 : Nat) (value : Digest) :
    (Concrete.chainWalk parameter index chain start (s1 + s2) value : OracleComp HashSpec Digest) =
      Concrete.chainWalk parameter index chain start s1 value >>=
        Concrete.chainWalk parameter index chain (start + s1) s2 := by
  induction s2 with
  | zero => simp [Concrete.chainWalk]
  | succ s2 ih =>
      rw [show s1 + (s2 + 1) = s1 + s2 + 1 from rfl, Concrete.chainWalk, ih, bind_assoc]
      apply bind_congr
      intro x
      rw [Concrete.chainWalk]
      simp only [Nat.add_assoc]

/-- The computation resolves to some value. -/
def Res {α : Type} (cache : QueryCache HashSpec) (c : OracleComp HashSpec α) : Prop :=
  ∃ v, Resolves cache c v

theorem Res.of_bind {α β : Type} {cache : QueryCache HashSpec} {c : OracleComp HashSpec α}
    {f : α → OracleComp HashSpec β} (h : Res cache (c >>= f)) : Res cache c := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨a, ha, -⟩ := hv.of_bind
  exact ⟨a, ha⟩

theorem treeNode_children {cache : QueryCache HashSpec} {parameter : PublicParameter}
    {secret : LeafIndex → ChainIndex → Digest} {levels : Nat} {node : MerkleNode}
    (h : Res cache (Concrete.treeNode parameter secret (levels + 1) node : OracleComp HashSpec Digest))
    (right : Bool) :
    Res cache (Concrete.treeNode parameter secret levels (Concrete.childNode node right) :
      OracleComp HashSpec Digest) := by
  obtain ⟨v, hv⟩ := h
  rw [Concrete.treeNode_succ_eq] at hv
  obtain ⟨left, hleft, hv⟩ := hv.of_bind
  obtain ⟨rightValue, hright, -⟩ := hv.of_bind
  cases right
  · exact ⟨left, hleft⟩
  · exact ⟨rightValue, hright⟩

theorem merkleNodeOfNat_child (j : Nat) :
    Concrete.merkleNodeOfNat j = Concrete.childNode (Concrete.merkleNodeOfNat (j / 2)) (j % 2 == 1) := by
  apply Fin.ext
  simp only [Concrete.merkleNodeOfNat, Concrete.childNode, lifetime, treeHeight]
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h] <;> omega

end leanXMSS.Security.Bridge
end

end
