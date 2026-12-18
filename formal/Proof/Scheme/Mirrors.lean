module

public import Proof.Monitor.Steps
import all Init.Data.Sum.Basic

section

@[expose] public section

/-!
Proof-side mirrors of the sealed statement definitions, and rewrite lemmas restating them so proofs can unfold them without unsealing.

The statement stores the precomputed secret key as `evalWithAnswerFn (replayHash cache)` runs of its own oracle algorithms. `Wots.walk`, `CacheView`, and `CacheReplay` are the equivalent first-order forms of those replays that the proof works with; `Proof.CacheReplayEval` bridges the two.
-/

open OracleComp OracleSpec

namespace leanXMSS.Security

@[simp]
theorem truncateHash_zero : truncateHash 0 = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp [truncateHash]

namespace Concrete

namespace CacheView

def digestAt (cache : QueryCache HashSpec) (input : HashInput) : Digest :=
  match cache input with
  | some output => truncateHash output
  | none => 0

def tweakableHash (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (domain : HashDomain) (payload : HashInput) : Digest :=
  digestAt cache (leanXMSS.Security.tweakableHashInput parameter domain payload)

def encodingInput (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex)
    (input : Message × Randomness) : HashInput :=
  Concrete.encodingHashInput parameter root leafIndex input.1 input.2

def chainInput (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (position : ChainStep) (value : Digest) : HashInput :=
  leanXMSS.Security.tweakableHashInput parameter (.chain leafIndex chain position)
    (Concrete.digestBytes value)

def leafInput (parameter : PublicParameter) (leafIndex : LeafIndex)
    (endpoints : ChainIndex → Digest) : HashInput :=
  leanXMSS.Security.tweakableHashInput parameter (.leaf leafIndex)
    (Concrete.leafPayload endpoints)

def merkleInput (parameter : PublicParameter) (level : MerkleLevel)
    (node : MerkleNode) (left right : Digest) : HashInput :=
  leanXMSS.Security.tweakableHashInput parameter (.merkle level node)
    (Concrete.nodePayload left right)

def encodingHash (cache : QueryCache HashSpec) (parameter : PublicParameter) (root : Digest)
    (leafIndex : LeafIndex) (input : Message × Randomness) : Digest :=
  digestAt cache (encodingInput parameter root leafIndex input)

def chainStep (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (leafIndex : LeafIndex) (chain : ChainIndex) (position : Nat) (value : Digest) : Digest :=
  if hposition : position < chainLength - 1 then
    digestAt cache (chainInput parameter leafIndex chain ⟨position, hposition⟩ value)
  else
    0

def leafHash (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (leafIndex : LeafIndex) (endpoints : ChainIndex → Digest) : Digest :=
  digestAt cache (leafInput parameter leafIndex endpoints)

def merkleHash (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (level : MerkleLevel) (node : MerkleNode) (left right : Digest) : Digest :=
  digestAt cache (merkleInput parameter level node left right)

abbrev nodeIndex (leafIndex : LeafIndex) (level : Nat) : MerkleNode :=
  Concrete.nodeIndex leafIndex level

def authenticationNodePayload (leafIndex : LeafIndex) (level : Nat)
    (current sibling : Digest) : HashInput :=
  if leafIndex.val.testBit level then
    Concrete.nodePayload sibling current
  else
    Concrete.nodePayload current sibling

def nodeInput (parameter : PublicParameter) (leafIndex : LeafIndex) (level : MerkleLevel)
    (current sibling : Digest) : HashInput :=
  leanXMSS.Security.tweakableHashInput parameter (.merkle level (nodeIndex leafIndex level.val))
    (authenticationNodePayload leafIndex level.val current sibling)

def nodeHash (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (leafIndex : LeafIndex) (level : Nat) (left right : Digest) : Digest :=
  if hlevel : level < treeHeight then
    digestAt cache (nodeInput parameter leafIndex ⟨level, hlevel⟩ left right)
  else
    0

end CacheView

namespace CacheReplay

def oneTimePublicKey (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (leafIndex : LeafIndex) : ChainIndex → Digest :=
  fun chain => Wots.walk (CacheView.chainStep cache parameter leafIndex chain) 0
    (chainLength - 1) (secret leafIndex chain)

def leafAt (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (leafIndex : LeafIndex) : Digest :=
  CacheView.leafHash cache parameter leafIndex
    (oneTimePublicKey cache parameter secret leafIndex)

def treeNodeAux (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) : Nat → MerkleNode → Digest
  | 0, node => leafAt cache parameter secret node
  | levels + 1, node =>
      if hlevel : levels < treeHeight then
        CacheView.merkleHash cache parameter ⟨levels, hlevel⟩ node
          (treeNodeAux cache parameter secret levels (Concrete.childNode node false))
          (treeNodeAux cache parameter secret levels (Concrete.childNode node true))
      else
        0

noncomputable def treeNode (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) : Nat → MerkleNode → Digest :=
  Concrete.kernelOpaque (treeNodeAux cache parameter secret)

attribute [irreducible] treeNode

end CacheReplay

attribute [local semireducible] treeNode CacheReplay.treeNode samplePublicParameter sampleSecret signingRandomness

noncomputable local instance : SampleableType PublicParameter :=
  SampleableType.ofFintype PublicParameter

noncomputable local instance : SampleableType (LeafIndex → ChainIndex → Digest) :=
  SampleableType.ofFintype (LeafIndex → ChainIndex → Digest)

noncomputable local instance : SampleableType Randomness :=
  SampleableType.ofFintype Randomness

theorem treeNode_eq_aux {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest) :
    treeNode (m := m) parameter secret = treeNodeAux (m := m) parameter secret :=
  kernelOpaque_eq _

@[simp]
theorem treeNode_zero_eq {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (node : MerkleNode) :
    treeNode (m := m) parameter secret 0 node =
      leafAt (m := m) parameter secret node := by
  rw [treeNode_eq_aux]; rfl

theorem treeNode_succ_eq {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (levels : Nat) (node : MerkleNode) :
    treeNode (m := m) parameter secret (levels + 1) node = (do
      let left ← treeNode (m := m) parameter secret levels (childNode node false)
      let right ← treeNode (m := m) parameter secret levels (childNode node true)
      if hlevel : levels < treeHeight then
        nodeHash (m := m) parameter ⟨levels, hlevel⟩ node left right
      else
        pure 0) := by
  simp only [treeNode_eq_aux]; rfl

theorem samplePublicParameter_eq : samplePublicParameter = $ᵗ PublicParameter :=
  kernelOpaque_eq _

theorem sampleSecret_eq : sampleSecret = $ᵗ (LeafIndex → ChainIndex → Digest) :=
  kernelOpaque_eq _

theorem signingRandomness_eq : signingRandomness = $ᵗ Randomness :=
  kernelOpaque_eq _

namespace CacheReplay

theorem treeNode_eq_aux (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) :
    treeNode cache parameter secret = treeNodeAux cache parameter secret :=
  Concrete.kernelOpaque_eq _

@[simp]
theorem treeNode_zero_eq (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (node : MerkleNode) :
    treeNode cache parameter secret 0 node = leafAt cache parameter secret node := by
  rw [treeNode_eq_aux]; rfl

theorem treeNode_succ_eq (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (levels : Nat) (node : MerkleNode) :
    treeNode cache parameter secret (levels + 1) node =
      if hlevel : levels < treeHeight then
        CacheView.merkleHash cache parameter ⟨levels, hlevel⟩ node
          (treeNode cache parameter secret levels (Concrete.childNode node false))
          (treeNode cache parameter secret levels (Concrete.childNode node true))
      else
        0 := by
  simp only [treeNode_eq_aux]; rfl

end CacheReplay

end Concrete

end leanXMSS.Security
end

end
