module

public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import Proof.Generic.Definitions
public import Proof.Generic.Compat
public import Proof.Generic.WithHash
public import Proof.Transfer.Signature

/-!
# leanXMSS with a hash oracle

The hash-query form of the scheme (`Proof/Generic/WithHash.lean`), the hash `H` a query of its own
(`HashSpec`) that a random oracle answers: the oracles of the random-oracle game (`OracleWorld`), and
the step-by-step equations of the chains, the path fold and the tree.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Generic

open leanXMSS.HashSig

@[expose] public section

/-! ## The instance: parameters, types, and hash-input layout -/

/-! ### The codeword -/

/-! ## The algorithms

`Concrete` contains the hash and verification routines; `Seeded` contains key generation and
signing. Hashing routines work in any monad with access to `HashSpec`. -/

/-- Private uniform sampling and the two random oracles, Keccak-256 and SHAKE256. Only hash calls
count toward the query budget. -/
abbrev OracleWorld := Transfer.World HashOutput XofOutput

/-! ## The chains and the tree, in their own recursion

`Proof/Generic/Definitions.lean` writes the chains, the path fold and the tree as instances of
`walkChain`, `foldPath` and `buildTree`; their equations here are the proofs' unfolding of each,
step by step. -/

namespace Verification

open leanXMSS.HashSig.OverPermutation

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m] (parameter : PublicParameter)
  (key : LeafIndex)

theorem chainWalk_eq_zero (chainIdx : ChainIndex) (start : Nat) (value : Digest) :
    chainWalkWithHash (m := m) parameter key chainIdx start 0 value = pure value := rfl

theorem chainWalk_eq_succ (chainIdx : ChainIndex) (start steps : Nat) (value : Digest) :
    chainWalkWithHash (m := m) parameter key chainIdx start (steps + 1) value = (do
      let previous ← chainWalkWithHash parameter key chainIdx start steps value
      if hstep : start + steps < chainLength - 1 then
        tweakableHashWithHash parameter (.chain key chainIdx ⟨start + steps, hstep⟩)
          (littleEndianBytes 20 previous)
      else
        pure 0) := rfl

theorem treeFold_eq_zero (path : Fin logLifetime → Digest) (value : Digest) :
    treeFoldWithHash (m := m) parameter key path 0 value = pure value := rfl

theorem treeFold_eq_succ (path : Fin logLifetime → Digest) (levels : Nat) (value : Digest) :
    treeFoldWithHash (m := m) parameter key path (levels + 1) value = (do
      let current ← treeFoldWithHash parameter key path levels value
      let sibling := if hlevel : levels < logLifetime then path ⟨levels, hlevel⟩ else 0
      let nodeIdx := key.val / 2 ^ (levels + 1)
      if key.val.testBit levels then
        tweakableHashWithHash parameter (.node (levels + 1) nodeIdx) (nodePayload sibling current)
      else
        tweakableHashWithHash parameter (.node (levels + 1) nodeIdx) (nodePayload current sibling)) := by
  show _ >>= _ = _ >>= _
  congr 1
  funext current
  split <;> rfl

end Verification

namespace KeyGenerationAndSigning

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m] [HasQuery XofCallSpec m] [Pruning]
  (parameter : PublicParameter) (seed : MasterSeed)

theorem treeNode_eq_zero (nodeIdx : Nat) (h : ¬(keptHeight = 0 ∧ nodeIdx = 1)) :
    treeNodeWithHash (m := m) parameter seed 0 nodeIdx = (do
      let key : LeafIndex := ⟨nodeIdx % lifetime, Nat.mod_lt _ (by decide)⟩
      let endpoints ← oneTimePublicKeyWithHash parameter key seed
      Verification.leafHashWithHash parameter key endpoints) := by
  simp only [treeNodeWithHash, OverPermutation.buildTree, ite_eq_right h]

theorem treeNode_eq_succ (level nodeIdx : Nat) (h : ¬(keptHeight ≤ level + 1 ∧ nodeIdx = 1)) :
    treeNodeWithHash (m := m) parameter seed (level + 1) nodeIdx = (do
      let left ← treeNodeWithHash parameter seed level (2 * nodeIdx)
      let right ← treeNodeWithHash parameter seed level (2 * nodeIdx + 1)
      Verification.tweakableHashWithHash parameter (.node (level + 1) nodeIdx)
        (OverPermutation.nodePayload left right)) := by
  simp only [treeNodeWithHash, OverPermutation.buildTree, ite_eq_right h]

/-- From level `b` up, node `1` is the surrogate. -/
theorem treeNode_eq_surrogate (level : Nat) (h : keptHeight ≤ level) :
    treeNodeWithHash (m := m) parameter seed level 1 = surrogateWithHash parameter seed level := by
  cases level with
  | zero =>
    simp only [treeNodeWithHash, OverPermutation.buildTree, and_true]
    rw [ite_eq_left (by omega)]
  | succ level =>
    simp only [treeNodeWithHash, OverPermutation.buildTree, and_true]
    rw [ite_eq_left h]

end KeyGenerationAndSigning

end

end leanXMSS.Generic
