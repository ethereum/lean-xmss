module

public import Proof.Classification.Wots
import all Init.Data.Sum.Basic

section

@[expose] public section

/-!
# The forgery cases, over arbitrary hash functions

The bad events of a forgery, with the hash functions given as plain functions, each named by one
indexed `BadEvent`. At a signed leaf index (`SameLeafIndexBadEventOccurs`): an encoding collision,
a backward chain witness, a suffix collision, a leaf collision or a Merkle path collision; at a leaf
index never signed (`FreshLeafIndexBadEventOccurs`): a fresh chain value, a suffix collision, a leaf
collision with the honest WOTS public key or a Merkle path collision.
-/

namespace leanXMSS.Security

def recoveredEndpoints (step : ChainIndex → Nat → Digest → Digest)
    (encoding : Encoding) (values : ChainIndex → Digest) : ChainIndex → Digest :=
  fun i => Wots.recoverChain (step i) (encoding i) (values i)

noncomputable def SameLeafIndexBadEventOccurs {EncodingInput : Type}
    (encodingHash : EncodingInput → Digest)
    (step : ChainIndex → Nat → Digest → Digest)
    (leafHash : (ChainIndex → Digest) → Digest)
    (nodeHash : Nat → Digest → Digest → Digest)
    (signedInput forgedInput : EncodingInput)
    (signedEncoding forgedEncoding : Encoding)
    (signedValue forgedValue : ChainIndex → Digest)
    (signedPath forgedPath : Nat → Digest)
    (hsignedValid : TargetSum.Valid signedEncoding) : BadEvent → Prop
  | .encoding => signedInput ≠ forgedInput ∧ encodingHash signedInput = encodingHash forgedInput
  | .chain chain =>
      Wots.IsBackwardWitnessAt step signedEncoding forgedEncoding signedValue forgedValue chain
  | .suffixCollision slot =>
      ∃ position : TargetSum.SuffixPosition signedEncoding,
        TargetSum.enumerateSuffixPositions signedEncoding hsignedValid position = slot ∧
        Wots.IsSuffixCollisionAt step signedEncoding forgedEncoding signedValue forgedValue position
  | .leaf => Wots.HasLeafCollision leafHash
      (recoveredEndpoints step forgedEncoding forgedValue)
      (recoveredEndpoints step signedEncoding signedValue)
  | .merkle level => Merkle.IsXmssPathCollisionAt nodeHash forgedPath signedPath
      (leafHash (recoveredEndpoints step forgedEncoding forgedValue))
      (leafHash (recoveredEndpoints step signedEncoding signedValue)) level

noncomputable def FreshLeafIndexBadEventOccurs
    (step : ChainIndex → Nat → Digest → Digest)
    (leafHash : (ChainIndex → Digest) → Digest)
    (nodeHash : Nat → Digest → Digest → Digest)
    (forgedEncoding : Encoding)
    (forgedValue secret : ChainIndex → Digest)
    (forgedPath honestPath : Nat → Digest)
    (hforgedValid : TargetSum.Valid forgedEncoding) : BadEvent → Prop
  | .encoding => False
  | .chain chain => Wots.IsFreshChainValueAt step forgedEncoding forgedValue secret chain
  | .suffixCollision slot =>
      ∃ position : TargetSum.SuffixPosition forgedEncoding,
        TargetSum.enumerateSuffixPositions forgedEncoding hforgedValid position = slot ∧
        Wots.IsSuffixCollisionAt step forgedEncoding forgedEncoding
          (fun i => Wots.signChain (step i) (forgedEncoding i) (secret i)) forgedValue position
  | .leaf => Wots.HasLeafCollision leafHash
      (recoveredEndpoints step forgedEncoding forgedValue)
      (fun i => Wots.publicChain (step i) (secret i))
  | .merkle level => Merkle.IsXmssPathCollisionAt nodeHash forgedPath honestPath
      (leafHash (recoveredEndpoints step forgedEncoding forgedValue))
      (leafHash (fun i => Wots.publicChain (step i) (secret i))) level

end leanXMSS.Security
end

end
