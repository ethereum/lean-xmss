module

public import Proof.Spec.BridgeTree

@[expose] public section

/-!
# Key generation, spec and proofs

Under a fixed permutation the spec's key generation (`Scheme/Spec.lean`), pruned to the leaf indices
below `2^b`, returns the encoding of the proofs' public key, and the spec's secret key of the proofs'
key (`encSecretKey`): the seed `S`, the public parameter, `SK.prf`, the root, `b`, and the levels
from `min CACHED b` up of the proofs' tree: the nodes above the leaf indices below `2^b` at the
levels below `b`, and from `b` up the node at `0` and the surrogate at `1` (`levelsOf`).
-/

open OracleComp OracleSpec

namespace leanXMSS.Spec

open Model HashSig HashSig.OverPermutation Generic Generic.Verification Generic.KeyGenerationAndSigning

variable (σ : Equiv.Perm KeccakState) [Pruning]

/-- Node `j` of level `z` of the proofs' tree of scheme seed `s` and parameter `P`, in `Id`. -/
abbrev treeAt (P : PublicParameter) (s : MasterSeed) (z j : ℕ) : Digest :=
  KeyGenerationAndSigning.treeNode (m := Id) (idπ σ) P s z j

theorem treeAt_succ (P : PublicParameter) (s : MasterSeed) (z j : ℕ)
    (hj : ¬(keptHeight ≤ z + 1 ∧ j = 1)) :
    treeAt σ P s (z + 1) j = tweakableHash (idπ σ) P (.node (z + 1) j)
      (nodePayload (treeAt σ P s z (2 * j)) (treeAt σ P s z (2 * j + 1))) := by
  simp only [treeAt, KeyGenerationAndSigning.treeNode]
  rw [buildTree, ite_eq_right hj]
  rfl

/-- From level `b` up, node `1` is the surrogate. -/
theorem treeAt_surrogate (P : PublicParameter) (s : MasterSeed) (z : ℕ) (hz : keptHeight ≤ z) :
    treeAt σ P s z 1 = KeyGenerationAndSigning.surrogate (m := Id) (idπ σ) P s z := by
  simp only [treeAt, KeyGenerationAndSigning.treeNode]
  cases z with
  | zero => rw [buildTree, ite_eq_left ⟨by omega, rfl⟩]
  | succ z => rw [buildTree, ite_eq_left ⟨hz, rfl⟩]

theorem treeAt_zero (P : PublicParameter) (s : MasterSeed) (key : LeafIndex)
    (hk : ¬(keptHeight = 0 ∧ key.val = 1)) :
    treeAt σ P s 0 key.val = leafHash (idπ σ) P key (oneTimePublicKey (m := Id) (idπ σ) P key s) := by
  have hkey : (⟨key.val % lifetime, Nat.mod_lt _ (by decide)⟩ : LeafIndex) = key :=
    Fin.ext (Nat.mod_eq_of_lt key.isLt)
  simp only [treeAt, KeyGenerationAndSigning.treeNode]
  rw [buildTree, ite_eq_right hk]
  show (do
      let key : LeafIndex := ⟨key.val % lifetime, Nat.mod_lt _ (by decide)⟩
      leafHash (idπ σ) P key (← oneTimePublicKey (idπ σ) P key s) : Id Digest) = _
  rw [hkey]
  rfl

/-- The spec's leaves of the proofs' one-time keys from leaf `first` on, below `2^b`. -/
theorem runFixed_leaves (P : PublicParameter) (s : MasterSeed) (first len : ℕ)
    (h : first + len ≤ 2 ^ keptHeight) :
    (List.range len).map (fun j ↦ runFixed σ (wotsPk (encDigest P) (le 32 s.toNat) (first + j))) =
      (List.range len).map (fun j ↦ encDigest (treeAt σ P s 0 (first + j))) := by
  refine List.map_congr_left fun j hj ↦ ?_
  have hj' := List.mem_range.mp hj
  have hb : 2 ^ keptHeight ≤ 2 ^ logLifetime := Nat.pow_le_pow_right (by norm_num) keptHeight_le
  have hlt : first + j < lifetime := by
    show first + j < 2 ^ logLifetime
    omega
  have hk : ¬(keptHeight = 0 ∧ (⟨first + j, hlt⟩ : LeafIndex).val = 1) := by
    rintro ⟨h0, h1⟩
    simp only [h0, pow_zero] at h
    simp only at h1
    omega
  have := runFixed_wotsPk σ P s ⟨first + j, hlt⟩
  rw [← treeAt_zero σ P s _ hk] at this
  exact this

/-- The width of level `z` of a key's tree, as the spec's key stores it: the nodes above the leaf
indices below `2^b` at the levels below `b`, the node at `0` and the surrogate at `1` from `b` to
`H - 1`, the root at `H`. -/
def levelWidth (z : ℕ) : ℕ :=
  if z < keptHeight then 2 ^ keptHeight / 2 ^ z else if z < H then 2 else 1

/-- The levels `0` to `H` of the proofs' tree, encoded, as the spec's key generation lists them. -/
def levelsOf (P : PublicParameter) (s : MasterSeed) : List (List Bytes) :=
  (List.range (H + 1)).map fun z ↦
    (List.range (levelWidth z)).map fun j ↦ encDigest (treeAt σ P s z j)

/-- The spec's secret key of the proofs' secret key. -/
def encSecretKey (sk : Generic.SecretKey) : SecretKey :=
  ⟨le 32 sk.seed.toNat, encDigest sk.parameter, le 32 sk.prfKey.toNat, encDigest sk.root,
    keptHeight, (levelsOf σ sk.parameter sk.seed).drop (min CACHED keptHeight)⟩

omit [Pruning] in
theorem seed_toList (seed : Vector UInt8 32) : seed.toList = littleEndianBytes 32 (decSeed seed) := by
  rw [le32_eq]
  exact (le_ofBytes (by simp)).symm

omit [Pruning] in
theorem tag_eq : TAG ++ List.replicate 4 0 =
    [0x6c, 0x65, 0x61, 0x6e, 0x58, 0x4d, 0x53, 0x53, 0, 0, 0, 0] := by
  decide +kernel

theorem keysTag_eq : TAG ++ List.replicate 4 0 ++ be 4 0 ++ be 4 (2 ^ keptHeight - 1) = keysTag := by
  rw [keysTag, tag_eq, ← be_ofNat_eq 4 0, ← be_ofNat_eq 4 (2 ^ keptHeight - 1)]

theorem keysInput_eq (seed : Vector UInt8 32) :
    keysInput (decSeed seed) =
      TAG ++ List.replicate 4 0 ++ be 4 0 ++ be 4 (2 ^ keptHeight - 1) ++ adrs KEYS ++ seed.toList := by
  rw [keysTag_eq, adrs_eq, seed_toList]
  rfl

omit [Pruning] in
theorem surrogateInput_eq (P : Digest) (s : MasterSeed) (z : ℕ) :
    surrogateInput P z s = encDigest P ++ adrs SURROGATE 0 z 1 ++ le 32 s.toNat := by
  rw [surrogateInput, thInput, hasherInput, ← encDigest_eq, adrs_eq, le32_eq]
  rfl

omit [Pruning] in
/-- The spec's surrogate is the encoding of the proofs'. -/
theorem runFixed_surrogate_enc (P : Digest) (s : MasterSeed) (z : ℕ) :
    runFixed σ (Spec.surrogate (encDigest P) (le 32 s.toNat) z) =
      encDigest (KeyGenerationAndSigning.surrogate (m := Id) (idπ σ) P s z) := by
  set l := runFixed σ (shake256 (surrogateInput P z s) XofRead.surrogate.bytes) with hl
  have hlen : l.length = 1 * N := shake256_length σ _ _
  rw [Spec.surrogate, secrets, runFixed_map, runFixed_map, ← surrogateInput_eq,
    show 1 * N = XofRead.surrogate.bytes from rfl, ← hl]
  simp only [KeyGenerationAndSigning.surrogate, id_bind, xofHash_id, ← hl]
  exact (encDigest_secretOf hlen (by decide) (by decide : 0 < 1)).symm

/-- The levels of the spine from level `z ≥ b` up, `k = H - z` levels below the root, from the
proofs' node at `0` of level `z`. -/
theorem runFixed_spine (P : PublicParameter) (s : MasterSeed) : ∀ (k z : ℕ), z + k = H →
    keptHeight ≤ z →
    runFixed σ (spine (encDigest P) (le 32 s.toNat) z (encDigest (treeAt σ P s z 0)) k) =
      (List.range (k + 1)).map fun i ↦
        (List.range (levelWidth (z + i))).map fun j ↦ encDigest (treeAt σ P s (z + i) j)
  | 0, z, hk, _ => by
    have hw : levelWidth z = 1 := by
      simp only [levelWidth]
      have := keptHeight_le (self := ‹Pruning›)
      rw [ite_eq_right (by simp only [H, logLifetime] at *; omega), ite_eq_right (by omega)]
    simp [spine, hw]
  | k + 1, z, hk, hz => by
    have hw : levelWidth z = 2 := by
      simp only [levelWidth]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have ih := runFixed_spine P s k (z + 1) (by omega) (by omega)
    simp only [spine, runFixed_bind, runFixed_pure, runFixed_surrogate_enc, ← treeAt_surrogate σ P s z hz]
    rw [runFixed_node, ← treeAt_succ σ P s z 0 (by omega), ih]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero, hw]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, show z + (i + 1) = z + 1 + i by ring]

theorem levelsOf_getD (P : PublicParameter) (s : MasterSeed) {z j : ℕ} (hz : z ≤ H)
    (hj : j < levelWidth z) :
    ((levelsOf σ P s).getD z []).getD j [] = encDigest (treeAt σ P s z j) := by
  simp [levelsOf, List.getD_eq_getElem?_getD, show z < H + 1 by omega, hj]

/-- **Key generation**: under a fixed permutation the spec's keys of a seed, pruned to the leaf
indices below `2^b`, are the encodings of the proofs' keys of the decoded seed. -/
theorem runFixed_keygen (seed : Vector UInt8 32) :
    runFixed σ (keygen seed.toList ⟨keptHeight, Nat.lt_succ_of_le keptHeight_le⟩) =
      (encPublicKey (keygenFromSeed (m := Id) (idπ σ) (decSeed seed)).1,
        encSecretKey σ (keygenFromSeed (m := Id) (idπ σ) (decSeed seed)).2) := by
  set o := runFixed σ (shake256 (keysInput (decSeed seed)) XofRead.keys.bytes) with ho
  have hlen : o.length = 52 := shake256_length σ _ _
  have hP : o.take N = encDigest (keyParameter (xofReading o)) := (encDigest_keyParameter hlen).symm
  have hprf : o.drop N = le 32 (keyPrf (xofReading o)).toNat := (le_keyPrf hlen).symm
  have hs : seed.toList = le 32 (decSeed seed).toNat := by rw [seed_toList, le32_eq]
  have hb := keptHeight_le (self := ‹Pruning›)
  have hbH : keptHeight ≤ H := hb
  set P := keyParameter (xofReading o)
  set S := decSeed seed
  -- the kept tree: levels `0` to `b` above the leaf indices below `2^b`
  have hkept : runFixed σ (merkle (treeNode (encDigest P)) 0 keptHeight
      ((List.range (2 ^ keptHeight)).map fun j ↦ runFixed σ (wotsPk (encDigest P) (le 32 S.toNat) j))) =
      (List.range (keptHeight + 1)).map fun z ↦
        (List.range (2 ^ keptHeight / 2 ^ z)).map fun j ↦ encDigest (treeAt σ P S z j) := by
    have hl := runFixed_leaves σ P S 0 (2 ^ keptHeight) (by omega)
    simp only [Nat.zero_add] at hl
    rw [hl]
    have := runFixed_merkle σ P (treeAt σ P S) 0 (2 ^ keptHeight) keptHeight (dvd_zero _)
      (fun z j hz hj ↦ by
        simp only [Nat.zero_div, Nat.zero_add]
        refine treeAt_succ σ P S z j fun ⟨h1, h2⟩ ↦ ?_
        have : z + 1 = keptHeight := by omega
        rw [this, Nat.div_self (by positivity)] at hj
        omega) ((List.range (2 ^ keptHeight)).map fun j ↦ encDigest (treeAt σ P S 0 j))
      (by simp only [Nat.zero_add])
    simpa only [Nat.zero_div, Nat.zero_add] using this
  -- the kept levels below `b`, then the spine from `b` up, are the levels of `levelsOf`
  have hlevels : ((List.range (keptHeight + 1)).map fun z ↦
        (List.range (2 ^ keptHeight / 2 ^ z)).map fun j ↦ encDigest (treeAt σ P S z j)).dropLast ++
      (List.range (H - keptHeight + 1)).map (fun i ↦
        (List.range (levelWidth (keptHeight + i))).map fun j ↦
          encDigest (treeAt σ P S (keptHeight + i) j)) = levelsOf σ P S := by
    rw [List.range_succ, List.map_append, List.map_singleton, List.dropLast_concat, levelsOf,
      show H + 1 = keptHeight + (H - keptHeight + 1) by omega]
    conv_rhs => rw [List.range_add, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun z hz ↦ ?_
    have hz' := List.mem_range.mp hz
    simp only [levelWidth, ite_eq_left hz']
  have htop : (((List.range (keptHeight + 1)).map fun z ↦
        (List.range (2 ^ keptHeight / 2 ^ z)).map fun j ↦ encDigest (treeAt σ P S z j)).getD
        keptHeight []).getD 0 [] = encDigest (treeAt σ P S keptHeight 0) := by
    simp [List.getD_eq_getElem?_getD, Nat.div_self (Nat.two_pow_pos _)]
  simp only [keygen, runFixed_bind, runFixed_pure, runFixed_mapM]
  rw [← keysInput_eq, show N + 32 = XofRead.keys.bytes from rfl, ← ho, hP, hprf, hs, hkept, htop,
    runFixed_spine σ P S (H - keptHeight) keptHeight (by omega) le_rfl, hlevels,
    levelsOf_getD σ _ _ le_rfl (by simp only [levelWidth]; split_ifs <;> omega)]
  simp only [keygenFromSeed, deriveKeys, id_bind, id_pure, xofHash_id, ← ho]
  rfl

end leanXMSS.Spec
