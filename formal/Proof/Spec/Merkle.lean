module

public import Scheme.Spec

/-!
# Indexed equations for Merkle levels

`parents_eq` identifies the sequential traversal with the computation that reads each child by
index. `merkle_succ` gives the resulting indexed equation for a whole level.
-/

public section

open OracleComp OracleSpec

namespace leanXMSS.Spec

/-- The parents of `children`, by index: the node `j + i` over the children `2 i` and `2 i + 1`. -/
theorem parents_eq (node : ℕ → Bytes → Perm Bytes) : ∀ (j : ℕ) (children : List Bytes),
    parents node j children = (List.range (children.length / 2)).mapM fun i ↦
      node (j + i) (children.getD (2 * i) [] ++ children.getD (2 * i + 1) [])
  | _, [] => rfl
  | _, [_] => by simp [parents]
  | j, left :: right :: children => by
    have hlen : (left :: right :: children).length / 2 = children.length / 2 + 1 := by
      simp only [List.length_cons]
      omega
    have hstep (i : ℕ) :
        node (j + 1 + i) (children.getD (2 * i) [] ++ children.getD (2 * i + 1) []) =
          node (j + i.succ) ((left :: right :: children).getD (2 * i.succ) [] ++
            (left :: right :: children).getD (2 * i.succ + 1) []) := by
      rw [show 2 * i.succ = (2 * i).succ.succ by omega,
        show (2 * i).succ.succ + 1 = (2 * i + 1).succ.succ by omega,
        show j + 1 + i = j + i.succ by omega]
      simp only [List.getD_cons_succ]
    rw [parents, parents_eq node (j + 1) children, hlen, List.range_succ_eq_map]
    simp only [List.mapM_cons, Nat.add_zero, Nat.mul_zero, List.getD_cons_zero,
      List.getD_cons_succ, List.mapM_map]
    simp only [hstep]
    rfl

/-- A level of `merkle` by index: the node `first / 2^(height + 1) + j` over the children `2 j` and
`2 j + 1` of the level below. -/
theorem merkle_succ (node : ℕ → ℕ → Bytes → Perm Bytes) (first height : ℕ) (leaves : List Bytes) :
    merkle node first (height + 1) leaves = (do
      let levels ← merkle node first height leaves
      let low := levels.getLastD []
      let high ← (List.range (low.length / 2)).mapM fun j ↦
        node (height + 1) (first / 2 ^ (height + 1) + j)
          (low.getD (2 * j) [] ++ low.getD (2 * j + 1) [])
      pure (levels ++ [high])) := by
  simp only [merkle, parents_eq]

end leanXMSS.Spec
