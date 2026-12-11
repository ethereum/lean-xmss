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

/-- Node `j` of level `z` of the proofs' tree of scheme seed `s` and parameter `P`, in `Id`. -/
abbrev treeAt (P : PublicParameter) (s : MasterSeed) (z j : ℕ) : Digest :=
  KeyGenerationAndSigning.treeNode (m := Id) (idπ σ) P s z j

theorem treeAt_succ (P : PublicParameter) (s : MasterSeed) (z j : ℕ) :
    treeAt σ P s (z + 1) j = tweakableHash (idπ σ) P (.node (z + 1) j)
      (nodePayload (treeAt σ P s z (2 * j)) (treeAt σ P s z (2 * j + 1))) := rfl

theorem treeAt_zero (P : PublicParameter) (s : MasterSeed) (key : LeafIndex) :
    treeAt σ P s 0 key.val = leafHash (idπ σ) P key (oneTimePublicKey (m := Id) (idπ σ) P key s) := by
  have hk : (⟨key.val % lifetime, Nat.mod_lt _ (by decide)⟩ : LeafIndex) = key :=
    Fin.ext (Nat.mod_eq_of_lt key.isLt)
  show (do
      let key : LeafIndex := ⟨key.val % lifetime, Nat.mod_lt _ (by decide)⟩
      leafHash (idπ σ) P key (← oneTimePublicKey (idπ σ) P key s) : Id Digest) = _
  rw [hk]
  rfl

/-- The spec's leaves of the proofs' one-time keys from leaf `first` on. -/
theorem runFixed_leaves (P : PublicParameter) (s : MasterSeed) (first len : ℕ)
    (h : first + len ≤ 2 ^ H) :
    (List.range len).map (fun j ↦ runFixed σ (wotsPk (encDigest P) (le 32 s.toNat) (first + j))) =
      (List.range len).map (fun j ↦ encDigest (treeAt σ P s 0 (first + j))) := by
  refine List.map_congr_left fun j hj ↦ ?_
  have hlt : first + j < lifetime := by
    have := List.mem_range.mp hj
    show first + j < 2 ^ 32
    have : (2 : ℕ) ^ H = 2 ^ 32 := rfl
    omega
  have := runFixed_wotsPk σ P s ⟨first + j, hlt⟩
  rw [← treeAt_zero] at this
  exact this

/-- The levels `0` to `H` of the proofs' tree, encoded, as the spec lists them. -/
def levelsOf (P : PublicParameter) (s : MasterSeed) : List (List Bytes) :=
  (List.range (H + 1)).map fun z ↦
    (List.range (2 ^ H / 2 ^ z)).map fun j ↦ encDigest (treeAt σ P s z (0 / 2 ^ z + j))

/-- The spec's secret key of the proofs' secret key. -/
def encSecretKey (sk : Generic.SecretKey) : SecretKey :=
  ⟨le 32 sk.seed.toNat, encDigest sk.parameter, le 32 sk.prfKey.toNat, encDigest sk.root,
    (levelsOf σ sk.parameter sk.seed).drop CACHED⟩

theorem seed_toList (seed : Vector UInt8 32) : seed.toList = littleEndianBytes 32 (decSeed seed) := by
  rw [le32_eq]
  exact (le_ofBytes (by simp)).symm

theorem keysTag_eq : TAG ++ List.replicate 4 0 ++ be 4 0 ++ be 4 (2 ^ H - 1) = keysTag := by
  decide +kernel

theorem keysInput_eq (seed : Vector UInt8 32) :
    keysInput (decSeed seed) =
      TAG ++ List.replicate 4 0 ++ be 4 0 ++ be 4 (2 ^ H - 1) ++ adrs KEYS ++ seed.toList := by
  rw [keysTag_eq, adrs_eq, seed_toList]
  rfl

theorem runFixed_levels (P : PublicParameter) (s : MasterSeed) :
    runFixed σ (merkle (treeNode (encDigest P)) 0 H
        ((List.range (2 ^ H)).map fun j ↦ runFixed σ (wotsPk (encDigest P) (le 32 s.toNat) j))) =
      levelsOf σ P s := by
  have hl := runFixed_leaves σ P s 0 (2 ^ H) (by omega)
  simp only [Nat.zero_add] at hl
  rw [hl]
  exact runFixed_merkle σ P (treeAt σ P s) (treeAt_succ σ P s) 0 (2 ^ H) H (dvd_zero _) _
    (by simp only [Nat.zero_add])

theorem levelsOf_getD (P : PublicParameter) (s : MasterSeed) {z j : ℕ} (hz : z ≤ H)
    (hj : j < 2 ^ H / 2 ^ z) :
    ((levelsOf σ P s).getD z []).getD j [] = encDigest (treeAt σ P s z j) := by
  simp [levelsOf, List.getD_eq_getElem?_getD, show z < H + 1 by omega, hj]

/-- **Key generation**: under a fixed permutation the spec's keys of a seed are the encodings of
the proofs' keys of the decoded seed. -/
theorem runFixed_keygen (seed : Vector UInt8 32) :
    runFixed σ (keygen seed.toList) =
      (encPublicKey (keygenFromSeed (m := Id) (idπ σ) (decSeed seed)).1,
        encSecretKey σ (keygenFromSeed (m := Id) (idπ σ) (decSeed seed)).2) := by
  set o := runFixed σ (shake256 (keysInput (decSeed seed)) XofRead.keys.bytes) with ho
  have hlen : o.length = 52 := shake256_length σ _ _
  have hP : o.take N = encDigest (keyParameter (xofReading o)) := (encDigest_keyParameter hlen).symm
  have hprf : o.drop N = le 32 (keyPrf (xofReading o)).toNat := (le_keyPrf hlen).symm
  have hs : seed.toList = le 32 (decSeed seed).toNat := by rw [seed_toList, le32_eq]
  simp only [keygen, runFixed_bind, runFixed_pure, runFixed_mapM]
  rw [← keysInput_eq, show N + 32 = XofRead.keys.bytes from rfl, ← ho, hP, hprf, hs,
    runFixed_levels, levelsOf_getD σ _ _ le_rfl (by simp)]
  simp only [keygenFromSeed, deriveKeys, id_bind, id_pure, xofHash_id, ← ho]
  rfl

end leanXMSS.Spec
