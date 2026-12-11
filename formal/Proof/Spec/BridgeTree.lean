module

public import Proof.Spec.BridgeOts
public import Proof.Pruned.Generic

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

theorem runFixed_surrogate (P : PublicParameter) (s : MasterSeed) (z j : ℕ) :
    runFixed σ (surrogate (encDigest P) (le 32 s.toNat) z j) =
      encDigest (Pruned.surrogateNode (m := Id) (idπ σ) P z j s) := by
  have hin : Pruned.surrogateInput P z j s =
      encDigest P ++ adrs SURROGATE 0 z j ++ le 32 s.toNat := by
    rw [Pruned.surrogateInput, thInput, hasherInput, encDigest_eq, adrs_eq, littleEndianBytes_eq]
    rfl
  set o := runFixed σ (shake256 (Pruned.surrogateInput P z j s) XofRead.surrogate.bytes) with ho
  have hlen : o.length = N := shake256_length σ _ _
  have h1 : (chunks o N).getD 0 [] = o := by
    have hne : o ≠ [] := by intro h; rw [h] at hlen; cases hlen
    rw [chunks, Calls.toChunks_eq_cons N (by decide) o hne, List.getD_cons_zero,
      List.take_of_length_le hlen.le]
  have h2 : encDigest (secretOf 0 (xofReading o)) = o := by
    have hlt : ofLe o < 2 ^ (8 * N) := by
      have := ofLe_lt o
      rw [hlen] at this
      exact this.trans_eq (by decide)
    have hlt_xof : ofLe o < 2 ^ (8 * xofBytes) :=
      lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by decide))
    rw [encDigest, secretOf, xofReading, BitVec.extractLsb'_toNat, Nat.mul_zero, Nat.shiftRight_zero,
      show o.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 = ofLe o from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_xof,
      show digestBits = 8 * N from rfl, Nat.mod_eq_of_lt hlt]
    exact le_ofLe_of_length hlen
  simp only [surrogate, secrets, runFixed_map]
  rw [← hin, show 1 * N = XofRead.surrogate.bytes from rfl, ← ho, h1]
  simp only [Pruned.surrogateNode, id_bind, id_pure, xofHash_id, ← ho]
  exact h2.symm

/-- The spec's levels `0` to `height` above the active leaves `first..=last` of a pruned tree `T`
whose active internal nodes hash their children and whose inactive boundary children come from
`other`. -/
theorem runFixed_merkle (P : Digest) (other : ℕ → ℕ → Perm Bytes) (T : ℕ → ℕ → Digest)
    {first last : ℕ} (hfl : first ≤ last)
    (hT : ∀ z j, first / 2 ^ (z + 1) ≤ j → j ≤ last / 2 ^ (z + 1) →
      T (z + 1) j =
        tweakableHash (idπ σ) P (.node (z + 1) j) (nodePayload (T z (2 * j)) (T z (2 * j + 1))))
    (hOther : ∀ z c, ¬(first / 2 ^ z ≤ c ∧ c ≤ last / 2 ^ z) →
      runFixed σ (other z c) = encDigest (T z c)) :
    ∀ height : ℕ, ∀ leaves : List Bytes,
      leaves = (List.range' first (last + 1 - first)).map (fun j ↦ encDigest (T 0 j)) →
      runFixed σ (merkle (treeNode (encDigest P)) other first height leaves) =
        (List.range (height + 1)).map fun z ↦
          (List.range' (first / 2 ^ z) (last / 2 ^ z + 1 - first / 2 ^ z)).map fun j ↦
            encDigest (T z j)
  | 0, leaves, hl => by
    simp [merkle, hl]
  | h + 1, leaves, hl => by
    have ih := runFixed_merkle P other T hfl hT hOther h leaves hl
    simp only [merkle, runFixed_bind, runFixed_pure, runFixed_mapM, ih]
    rw [List.range_succ (n := h + 1), List.map_append, List.map_singleton]
    congr 2
    rw [List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat,
      List.length_map, List.length_range', hl, List.length_map, List.length_range']
    have hlast_eq : first + (last + 1 - first) - 1 = last := by omega
    rw [hlast_eq]
    have hlow_le : first / 2 ^ h ≤ last / 2 ^ h := Nat.div_le_div_right hfl
    have hchild : ∀ c : ℕ,
        runFixed σ (if first / 2 ^ h ≤ c ∧ c < first / 2 ^ h + (last / 2 ^ h + 1 - first / 2 ^ h) then
          pure (((List.range' (first / 2 ^ h) (last / 2 ^ h + 1 - first / 2 ^ h)).map
            fun j ↦ encDigest (T h j)).getD (c - first / 2 ^ h) [])
         else other h c) = encDigest (T h c) := by
      intro c
      split_ifs with hc
      · rw [runFixed_pure, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range' (by omega)]
        simp only [Option.map_some, Option.getD_some, Nat.one_mul]
        congr 2
        omega
      · exact hOther h c (by omega)
    refine List.map_congr_left fun j hj ↦ ?_
    rw [List.mem_range'] at hj
    obtain ⟨k, hk, rfl⟩ := hj
    simp only [hchild, runFixed_node]
    have hhi_le : first / 2 ^ (h + 1) ≤ last / 2 ^ (h + 1) := Nat.div_le_div_right hfl
    rw [hT h _ (by omega) (by omega)]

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
