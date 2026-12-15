module

public import Proof.Classification.ConcreteForgery

section

@[expose] public section

/-!
# Verification read from a cache

`verifyFromCache` runs the verifier with every hash answer read from a query cache (`CacheView`):
`rootFromCache` recomputes the root a signature reaches, which it compares with the public key.
`verifyFromCache_eq_true_iff` unfolds acceptance.
-/

open OracleSpec

namespace leanXMSS.Security.Concrete

/-- The root a signature reaches from the message, if its digest decodes. -/
noncomputable def rootFromCache (cache : QueryCache HashSpec)
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message)
    (signature : Signature) : Option Digest :=
  match TargetSum.decodeDigest
      (CacheView.encodingHash cache publicKey.parameter publicKey.root leafIndex
        (message, signature.randomness)) with
  | none => none
  | some encoding =>
      some (Merkle.ascend (CacheView.nodeHash cache publicKey.parameter leafIndex)
        (signaturePath signature) 0 treeHeight
        (CacheView.leafHash cache publicKey.parameter leafIndex
          (leanXMSS.Security.recoveredEndpoints
            (fun chain => CacheView.chainStep cache publicKey.parameter leafIndex chain)
            encoding signature.chainValue)))

noncomputable def verifyFromCache (cache : QueryCache HashSpec)
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message)
    (signature : Signature) : Bool :=
  match rootFromCache cache publicKey leafIndex message signature with
  | none => false
  | some root => decide (root = publicKey.root)

theorem verifyFromCache_eq_true_iff (cache : QueryCache HashSpec)
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message)
    (signature : Signature) :
    verifyFromCache cache publicKey leafIndex message signature = true ↔
      ∃ encoding,
        TargetSum.decodeDigest
          (CacheView.encodingHash cache publicKey.parameter publicKey.root leafIndex
            (message, signature.randomness)) = some encoding ∧
        Merkle.ascend (CacheView.nodeHash cache publicKey.parameter leafIndex)
          (signaturePath signature) 0 treeHeight
          (CacheView.leafHash cache publicKey.parameter leafIndex
            (leanXMSS.Security.recoveredEndpoints
              (fun chain => CacheView.chainStep cache publicKey.parameter leafIndex chain)
              encoding signature.chainValue)) = publicKey.root := by
  unfold verifyFromCache rootFromCache
  split <;> rename_i hroot
  · split at hroot <;> rename_i hdecode
    · simp only [Bool.false_eq_true, false_iff]
      rintro ⟨encoding, hencoding, _⟩
      rw [hdecode] at hencoding
      cases hencoding
    · cases hroot
  · split at hroot <;> rename_i hdecode
    · cases hroot
    · cases hroot
      simp only [decide_eq_true_eq]
      constructor
      · intro htop
        exact ⟨_, hdecode, htop⟩
      · rintro ⟨encoding, hencoding, htop⟩
        rw [hdecode] at hencoding
        cases hencoding
        exact htop

end leanXMSS.Security.Concrete
end

end
