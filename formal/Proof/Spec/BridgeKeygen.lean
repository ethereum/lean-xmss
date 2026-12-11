module

public import Proof.Spec.BridgeTree

@[expose] public section

/-!
# Key generation, spec and proofs

Under a fixed permutation the spec's key generation (`Scheme/Spec.lean`) returns the encoding of
the proofs' public key, and the spec's secret key of the proofs' key (`encSecretKey`): the seed `S`,
the public parameter, `SK.prf`, the root, and the levels from `CACHED` up of the proofs' tree.
-/

open OracleComp OracleSpec

namespace leanXMSS.Spec

open Model HashSig HashSig.OverPermutation Generic Generic.Verification Generic.KeyGenerationAndSigning

variable (σ : Equiv.Perm KeccakState)

/-- Node `j` of level `z` of the pruned tree for range `r`, seed `s`, and parameter `P`, in `Id`. -/
abbrev treeAt (r : LeafRange) (P : PublicParameter) (s : MasterSeed) (z j : ℕ) : Digest :=
  Pruned.treeNodeRange (m := Id) (idπ σ) r P s z j

theorem treeAt_succ_active (r : LeafRange) (P : PublicParameter) (s : MasterSeed) (z j : ℕ)
    (h : Pruned.ActiveNode r (z + 1) j) :
    treeAt σ r P s (z + 1) j = tweakableHash (idπ σ) P (.node (z + 1) j)
      (nodePayload (treeAt σ r P s z (2 * j)) (treeAt σ r P s z (2 * j + 1))) := by
  show (if Pruned.ActiveNode r (z + 1) j then _ else _) = _
  rw [ite_eq_left h]
  rfl

theorem treeAt_inactive (r : LeafRange) (P : PublicParameter) (s : MasterSeed) (z j : ℕ)
    (h : ¬Pruned.ActiveNode r z j) :
    treeAt σ r P s z j = Pruned.surrogateNode (m := Id) (idπ σ) P z j s := by
  cases z with
  | zero =>
      show (if Pruned.ActiveNode r 0 j then _ else _) = _
      rw [ite_eq_right h]
  | succ z =>
      show (if Pruned.ActiveNode r (z + 1) j then _ else _) = _
      rw [ite_eq_right h]

theorem treeAt_zero_active (r : LeafRange) (P : PublicParameter) (s : MasterSeed) (key : LeafIndex)
    (h : Pruned.ActiveLeaf r key) :
    treeAt σ r P s 0 key.val = leafHash (idπ σ) P key (oneTimePublicKey (m := Id) (idπ σ) P key s) := by
  have hact : Pruned.ActiveNode r 0 key.val := (Pruned.activeNode_zero_iff r key).2 h
  have hk : (⟨key.val % lifetime, Nat.mod_lt _ (by decide)⟩ : LeafIndex) = key :=
    Fin.ext (Nat.mod_eq_of_lt key.isLt)
  show (if Pruned.ActiveNode r 0 key.val then _ else _) = _
  rw [ite_eq_left hact]
  show (do
      let key : LeafIndex := ⟨key.val % lifetime, Nat.mod_lt _ (by decide)⟩
      leafHash (idπ σ) P key (← oneTimePublicKey (idπ σ) P key s) : Id Digest) = _
  rw [hk]
  rfl

/-- The spec's leaves of the active one-time keys in `first..=last`. -/
theorem runFixed_leaves (r : LeafRange) (P : PublicParameter) (s : MasterSeed)
    {first last : ℕ} (hlo : r.first ≤ first) (hhi : last ≤ r.last) :
    (List.range' first (last + 1 - first)).map
        (fun j ↦ runFixed σ (wotsPk (encDigest P) (le 32 s.toNat) j)) =
      (List.range' first (last + 1 - first)).map (fun j ↦ encDigest (treeAt σ r P s 0 j)) := by
  refine List.map_congr_left fun j hj ↦ ?_
  rw [List.mem_range'] at hj
  obtain ⟨k, hk, rfl⟩ := hj
  simp only [Nat.one_mul]
  have hlt : first + k < lifetime := by
    have := r.last_lt
    show first + k < 2 ^ 32
    have : (2 : ℕ) ^ H = 2 ^ 32 := rfl
    omega
  have hact : Pruned.ActiveLeaf r ⟨first + k, hlt⟩ := by
    show r.first ≤ first + k ∧ first + k ≤ r.last
    omega
  have := runFixed_wotsPk σ P s ⟨first + k, hlt⟩
  rw [← treeAt_zero_active σ r P s ⟨first + k, hlt⟩ hact] at this
  exact this

/-- The active levels `0` to `H` of the pruned tree for range `r`, encoded, as the spec lists them. -/
def levelsOf (r : LeafRange) (P : PublicParameter) (s : MasterSeed) : List (List Bytes) :=
  (List.range (H + 1)).map fun z ↦
    (List.range' (r.first / 2 ^ z) (r.last / 2 ^ z + 1 - r.first / 2 ^ z)).map fun j ↦
      encDigest (treeAt σ r P s z j)

/-- The spec's secret key of the proofs' secret key for leaf range `r`. -/
def encSecretKey (r : LeafRange) (sk : Generic.SecretKey) : SecretKey :=
  ⟨le 32 sk.seed.toNat, encDigest sk.parameter, le 32 sk.prfKey.toNat, encDigest sk.root,
    r.first, r.last, (levelsOf σ r sk.parameter sk.seed).drop CACHED⟩

theorem seed_toList (seed : Vector UInt8 32) : seed.toList = littleEndianBytes 32 (decSeed seed) := by
  rw [le32_eq]
  exact (le_ofBytes (by simp)).symm

theorem keysTagRange_eq (r : LeafRange) :
    TAG ++ List.replicate 2 0 ++ be 4 r.first ++ be 4 r.last = Pruned.keysTagRange r := by
  have hprefix : TAG ++ List.replicate 2 0 = [0x6c, 0x65, 0x61, 0x6e, 0x58, 0x4d, 0x53, 0x53, 0, 0] := by
    decide +kernel
  have hbe : ∀ n : ℕ, be 4 n = bigEndianBytes 4 (BitVec.ofNat 32 n) := fun n ↦
    (be_ofNat_eq 4 n).symm
  rw [Pruned.keysTagRange, ← hprefix, ← hbe, ← hbe]

theorem keysInputRange_eq (r : LeafRange) (seed : Vector UInt8 32) :
    Pruned.keysInputRange r (decSeed seed) =
      TAG ++ List.replicate 2 0 ++ be 4 r.first ++ be 4 r.last ++ adrs KEYS ++ seed.toList := by
  rw [Pruned.keysInputRange, ← keysTagRange_eq, adrs_eq, seed_toList]
  rfl

theorem runFixed_levels (r : LeafRange) (P : PublicParameter) (s : MasterSeed) :
    runFixed σ (merkle (treeNode (encDigest P)) (surrogate (encDigest P) (le 32 s.toNat)) r.first H
        ((List.range' r.first (r.last + 1 - r.first)).map
          fun j ↦ runFixed σ (wotsPk (encDigest P) (le 32 s.toNat) j))) =
      levelsOf σ r P s := by
  rw [runFixed_leaves σ r P s le_rfl le_rfl]
  exact runFixed_merkle σ P (surrogate (encDigest P) (le 32 s.toNat)) (treeAt σ r P s)
    r.first_le_last
    (fun z j hlo hhi ↦ treeAt_succ_active σ r P s z j ⟨hlo, hhi⟩)
    (fun z c hnot ↦ by rw [treeAt_inactive σ r P s z c hnot]; exact runFixed_surrogate σ P s z c)
    H _ rfl

theorem levelsOf_getD (r : LeafRange) (P : PublicParameter) (s : MasterSeed) {z j : ℕ}
    (hz : z ≤ H) (hlo : r.first / 2 ^ z ≤ j) (hhi : j ≤ r.last / 2 ^ z) :
    ((levelsOf σ r P s).getD z []).getD (j - r.first / 2 ^ z) [] =
      encDigest (treeAt σ r P s z j) := by
  have hlen : j - r.first / 2 ^ z < r.last / 2 ^ z + 1 - r.first / 2 ^ z := by omega
  simp only [levelsOf, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show z < H + 1 by omega), Option.map_some, Option.getD_some,
    List.getElem?_range' hlen, Nat.one_mul]
  congr 2
  omega

/-- **Key generation**: under a fixed permutation the spec's keys of a seed for range `r` are the
encodings of the proofs' pruned keys of the decoded seed. -/
theorem runFixed_keygen (r : LeafRange) (seed : Vector UInt8 32) :
    runFixed σ (keygen seed.toList r.first r.last) =
      (encPublicKey (Pruned.keygenRange (m := Id) (idπ σ) r (decSeed seed)).1,
        encSecretKey σ r (Pruned.keygenRange (m := Id) (idπ σ) r (decSeed seed)).2) := by
  set o := runFixed σ (shake256 (Pruned.keysInputRange r (decSeed seed)) XofRead.keys.bytes) with ho
  have hlen : o.length = 50 := shake256_length σ _ _
  have hP : o.take N = encDigest (keyParameter (xofReading o)) := (encDigest_keyParameter hlen).symm
  have hprf : o.drop N = le 32 (keyPrf (xofReading o)).toNat := (le_keyPrf hlen).symm
  have hs : seed.toList = le 32 (decSeed seed).toNat := by rw [seed_toList, le32_eq]
  have htop := Pruned.activeNode_top r
  have hfirst0 : r.first / 2 ^ H = 0 := Nat.div_eq_of_lt (lt_of_le_of_lt r.first_le_last r.last_lt)
  have hlast0 : r.last / 2 ^ H = 0 := Nat.div_eq_of_lt r.last_lt
  simp only [keygen, runFixed_bind, runFixed_pure, runFixed_mapM]
  rw [← keysInputRange_eq, show N + 32 = XofRead.keys.bytes from rfl, ← ho, hP, hprf, hs,
    runFixed_levels]
  have hroot := levelsOf_getD σ r (keyParameter (xofReading o)) (decSeed seed) (z := H) (j := 0)
    le_rfl (by omega) (by omega)
  rw [hfirst0, Nat.sub_zero] at hroot
  rw [hroot]
  simp only [Pruned.keygenRange, Pruned.deriveKeysRange, id_bind, id_pure, xofHash_id, ← ho]
  rfl

end leanXMSS.Spec
