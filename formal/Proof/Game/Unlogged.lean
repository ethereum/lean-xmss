module

public import Proof.Game.SigningCaches

section

@[expose] public section

/-!
# The adversary's oracles without a signing log

`cappedSourceUnloggedMappedAdversaryImpl` forwards the adversary's oracle queries and answers its
signing requests with the scheme's signer, without a log; with the signing log appended it is
`forwardOracles + signingOracle` (`cappedSourceUnloggedMappedAdversaryImpl_withTraceAppend_eq`).
-/

open OracleComp OracleSpec

namespace leanXMSS.Security

noncomputable def cappedSourceUnloggedMappedAdversaryImpl
    (_publicKey : PublicKey) (secretKey : SecretKey) :
    QueryImpl (OracleWorld + SigningSpec) (OracleComp OracleWorld) := by
  intro input
  cases input with
  | inl worldInput => exact liftM (OracleWorld.query worldInput)
  | inr request =>
      exact Concrete.scheme.sign secretKey request.leafIndex request.message

theorem cappedSourceUnloggedMappedAdversaryImpl_withTraceAppend_eq
    (publicKey : PublicKey) (secretKey : SecretKey) :
    (cappedSourceUnloggedMappedAdversaryImpl publicKey secretKey).withTraceAppend
        signingLogFragment =
      (forwardOracles + signingOracle Concrete.scheme secretKey) := by
  funext input
  cases input with
  | inl worldInput =>
      apply WriterT.ext
      simp [cappedSourceUnloggedMappedAdversaryImpl, signingLogFragment, forwardOracles]
      rfl
  | inr request =>
      simp [cappedSourceUnloggedMappedAdversaryImpl, signingLogFragment, signingOracle]

end leanXMSS.Security
end

end
