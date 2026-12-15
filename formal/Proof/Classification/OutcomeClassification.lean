module

public import Proof.Replay.EncodingDigest

section

@[expose] public section

/-!
# A winning outcome has a cache-level bad event

`ConcreteOutcomeConsistent cache outcome` says that the outcome's public key, verdict and returned
signatures are what `cache` replays. `OutcomeBadEventOccurs` is an accepted forgery's bad event read
in a cache, at a signed or an unsigned leaf index.
-/

open OracleComp OracleSpec ENNReal
open scoped BigOperators

namespace leanXMSS.Security

def SigningTranscript.Returned (log : QueryLog SigningSpec)
    (request : SignRequest) (signature : Signature) : Prop :=
  ∃ entry ∈ log, entry.1 = request ∧ entry.2 = some signature

structure ConcreteOutcomeConsistent (cache : QueryCache HashSpec)
    (outcome : GameOutcome) : Prop where
  key : outcome.publicKey =
    Concrete.CacheReplay.publicKeyFromCache cache outcome.secretKey
  secretRoot : outcome.secretKey.root = outcome.publicKey.root
  verification : outcome.verified = Concrete.verifyFromCache cache outcome.publicKey
    outcome.forgery.leafIndex outcome.forgery.message outcome.forgery.signature
  signing : ∀ request signature, SigningTranscript.Returned outcome.signingLog request signature →
    ∃ encoding,
      TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash cache outcome.secretKey.parameter outcome.secretKey.root request.leafIndex
          (request.message, signature.randomness)) = some encoding ∧
      signature = Concrete.CacheReplay.signWithEncoding cache outcome.secretKey
        request.leafIndex signature.randomness encoding

noncomputable def OutcomeBadEventOccurs (cache : QueryCache HashSpec)
    (outcome : GameOutcome) (event : BadEvent) : Prop :=
  outcome.verified = true ∧
  ((∃ request signature signedEncoding forgedEncoding,
    ∃ hsignedEncoding : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash cache outcome.secretKey.parameter outcome.secretKey.root request.leafIndex
        (request.message, signature.randomness)) = some signedEncoding,
    TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash cache outcome.secretKey.parameter outcome.secretKey.root request.leafIndex
        (outcome.forgery.message, outcome.forgery.signature.randomness)) = some forgedEncoding ∧
    SigningTranscript.Returned outcome.signingLog request signature ∧
    request.leafIndex = outcome.forgery.leafIndex ∧
    Concrete.SameLeafIndexBadEventOccurs cache outcome.secretKey.parameter outcome.secretKey.root request.leafIndex
      request.message outcome.forgery.message signedEncoding forgedEncoding
      signature outcome.forgery.signature
      (TargetSum.decodeDigest_eq_some_iff.mp hsignedEncoding).2 event) ∨
  (∃ forgedEncoding,
    ∃ hforgedValid : TargetSum.Valid forgedEncoding,
    (¬ ∃ request signature,
      SigningTranscript.Returned outcome.signingLog request signature ∧
        request.leafIndex = outcome.forgery.leafIndex) ∧
    TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash cache outcome.secretKey.parameter outcome.secretKey.root outcome.forgery.leafIndex
        (outcome.forgery.message, outcome.forgery.signature.randomness)) = some forgedEncoding ∧
    Concrete.FreshLeafIndexBadEventOccurs cache outcome.secretKey.parameter
      outcome.forgery.leafIndex forgedEncoding outcome.forgery.signature
      (outcome.secretKey.chainStart outcome.forgery.leafIndex)
      (Concrete.signaturePath
        (Concrete.CacheReplay.signWithEncoding cache outcome.secretKey
          outcome.forgery.leafIndex outcome.forgery.signature.randomness forgedEncoding))
      hforgedValid event))

end leanXMSS.Security
end

end
