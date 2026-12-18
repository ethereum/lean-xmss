module

public import Proof.Spec.BridgeOts

@[expose] public section

/-!
# The tree, spec and proofs

Under a fixed permutation the spec's Merkle levels (`merkle`) are the encodings of the nodes of any
tree whose nodes hash their children as the proofs' tree does (`runFixed_merkle`), and the spec's
climb from a leaf (`climb`) is the encoding of the proofs' fold of a path (`foldPath`).
-/

open OracleComp OracleSpec

namespace leanXMSS.Spec

open Model HashSig HashSig.OverPermutation Generic Generic.Verification Generic.KeyGenerationAndSigning

variable (σ : Equiv.Perm KeccakState)

theorem runFixed_node (P a b : Digest) (z j : ℕ) :
    runFixed σ (treeNode (encDigest P) z j (encDigest a ++ encDigest b)) =
      encDigest (tweakableHash (idπ σ) P (.node z j) (nodePayload a b)) := by
  rw [Spec.treeNode, adrs_eq, encDigest_eq a, encDigest_eq b, runFixed_th_enc]
  rfl

/-- The spec's levels `0` to `height` above the leaves `first + j`, `j < len`, of a tree `T` whose
nodes in that range hash their children as the proofs' tree. -/
theorem runFixed_merkle (P : Digest) (T : ℕ → ℕ → Digest) (first len : ℕ) :
    ∀ height : ℕ, 2 ^ height ∣ first →
      (∀ z j, z < height → j < len / 2 ^ (z + 1) →
        T (z + 1) (first / 2 ^ (z + 1) + j) =
          tweakableHash (idπ σ) P (.node (z + 1) (first / 2 ^ (z + 1) + j))
            (nodePayload (T z (2 * (first / 2 ^ (z + 1) + j)))
              (T z (2 * (first / 2 ^ (z + 1) + j) + 1)))) →
      ∀ leaves : List Bytes,
      leaves = (List.range len).map (fun j ↦ encDigest (T 0 (first + j))) →
      runFixed σ (merkle (treeNode (encDigest P)) first height leaves) =
        (List.range (height + 1)).map fun z ↦
          (List.range (len / 2 ^ z)).map fun j ↦ encDigest (T z (first / 2 ^ z + j))
  | 0, _, _, leaves, hl => by simp [merkle, hl]
  | h + 1, hdvd, hT, leaves, hl => by
    have ih := runFixed_merkle P T first len h (Nat.pow_dvd_of_le_of_pow_dvd (by omega) hdvd)
      (fun z j hz hj ↦ hT z j (by omega) hj) leaves hl
    simp only [merkle, runFixed_bind, runFixed_pure, runFixed_mapM, ih]
    rw [List.range_succ (n := h + 1), List.map_append, List.map_singleton]
    congr 2
    rw [List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat,
      List.length_map, List.length_range, Nat.div_div_eq_div_mul, ← pow_succ]
    refine List.map_congr_left fun j hj ↦ ?_
    have hj' : j < len / 2 ^ (h + 1) := List.mem_range.mp hj
    obtain ⟨k, hk⟩ := hdvd
    have hlen : 2 * j + 1 < len / 2 ^ h := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul] at hj'
      omega
    have hfh : first / 2 ^ h = 2 * k := by
      rw [hk, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
    have hfh1 : first / 2 ^ (h + 1) = k := by
      rw [hk, Nat.mul_div_cancel_left _ (by positivity)]
    rw [getD_eq_getElem' (by simp; omega), getD_eq_getElem' (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range]
    rw [runFixed_node, hT h j (by omega) hj', hfh, hfh1, show 2 * k + 2 * j = 2 * (k + j) by ring,
      show 2 * k + (2 * j + 1) = 2 * (k + j) + 1 by ring]

/-- The spec's climb from a leaf along `k` siblings is the proofs' fold of the path. -/
theorem runFixed_climb (P : Digest) (e : ℕ) (sib : ℕ → Digest) (v : Digest) : ∀ k : ℕ,
    runFixed σ (climb (treeNode (encDigest P)) (encDigest v) e ((List.range k).map fun z ↦ encDigest (sib z))) =
      encDigest (foldPath (m := Id) (fun l i x ↦ tweakableHash (idπ σ) P (.node (l + 1) i) x) e sib k
        v)
  | 0 => by simp [climb, foldPath]; rfl
  | k + 1 => by
    have ih := runFixed_climb P e sib v k
    simp only [climb, runFixed_foldlM, zipIdx_map_range] at ih ⊢
    rw [List.range_succ, List.map_append, List.foldl_append, ih, List.map_singleton,
      List.foldl_cons, List.foldl_nil]
    simp only [foldPath, id_bind, Nat.testBit_eq_decide_div_mod_eq]
    by_cases hb : e / 2 ^ k % 2 = 0
    · simp only [hb, ↓reduceIte, runFixed_node, zero_ne_one, decide_false, Bool.false_eq_true]
    · have hb1 : e / 2 ^ k % 2 = 1 := by omega
      simp only [hb1, one_ne_zero, ↓reduceIte, runFixed_node, decide_true]

end leanXMSS.Spec
