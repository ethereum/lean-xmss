module

public import Proof.Game.EncodingHits

section

@[expose] public section

/-!
# Encoding hash queries and the capped source implementation

`IsEncodingHashQuery parameter` holds the hash queries at an encoding input of some leaf index
(`encodingInputLeafIndex?`). The capped adversary's implementation
`cappedUnloggedMappedAdversaryImpl` is `romImpl` composed with
`cappedSourceUnloggedMappedAdversaryImpl` (`cappedUnloggedMappedAdversaryImpl_eq_source_compose`,
`cappedUnloggedMappedAdversary_simulateQ_run_eq_source`). `Proof/SecondLane/StructuralBound.lean` and
the `Proof/ScanSigner/` modules use them.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security.CappedEncodingMonitor

def IsEncodingHashQuery (parameter : PublicParameter) (root : Digest) :
    OracleWorld.Domain → Prop
  | .inr input => (encodingInputLeafIndex? parameter root input).isSome
  | _ => False

theorem IsEncodingHashQuery_inr (parameter : PublicParameter) (root : Digest) (input : HashInput) :
    IsEncodingHashQuery parameter root (.inr input) =
      (encodingInputLeafIndex? parameter root input).isSome := rfl

noncomputable instance (parameter : PublicParameter) (root : Digest) :
    DecidablePred (IsEncodingHashQuery parameter root) :=
  Classical.decPred _

theorem cappedUnloggedMappedAdversaryImpl_eq_source_compose
    (publicKey : PublicKey) (secretKey : SecretKey) :
    cappedUnloggedMappedAdversaryImpl publicKey secretKey =
      romImpl ∘ₛ
        cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey := by
  funext input
  cases input with
  | inl worldInput =>
      simp [cappedUnloggedMappedAdversaryImpl,
        cappedSourceUnloggedMappedAdversaryImpl]
  | inr request => rfl

theorem cappedUnloggedMappedAdversary_simulateQ_run_eq_source {α : Type _}
    (publicKey : PublicKey) (secretKey : SecretKey)
    (computation : OracleComp (OracleWorld + SigningSpec) α)
    (cache : QueryCache HashSpec) :
    (simulateQ (cappedUnloggedMappedAdversaryImpl publicKey secretKey)
        computation).run cache =
      (simulateQ romImpl
        (simulateQ (cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey)
          computation)).run cache := by
  rw [cappedUnloggedMappedAdversaryImpl_eq_source_compose,
    QueryImpl.simulateQ_compose]

end leanXMSS.Security.CappedEncodingMonitor
end

end
