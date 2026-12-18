module

public import Proof.Generic.Definitions
public import Proof.Generic.WithHash

/-!
# The hash inputs by name

`Proof/Generic/Definitions.lean` states leanXMSS's hashes as `Scheme/Spec.lean` does (`thInput`,
`keysInput`, `secretsInput`, `digestInput`, `randomizerInput`). The proofs name the input of a call at
a hash domain's address, `P || A || payload`, and the signing transcript's forgery test.
-/

@[expose] public section

namespace leanXMSS.Generic

open leanXMSS.HashSig

/-- The 22 address bytes of a hash domain. -/
def tweakBytes (domain : HashDomain) : HashInput :=
  addressBytes (hashDomainFields domain)

/-- The hash input `P || A || payload` of every tweakable hash call. -/
def tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) : HashInput :=
  littleEndianBytes 20 parameter ++ tweakBytes domain ++ payload

theorem thInput_hashDomainFields (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    thInput parameter (hashDomainFields domain) payload =
      tweakableHashInput parameter domain payload := rfl

/-- The signer returned the forgery (`leanXMSS.Transfer.SufCma.SignerReturnedForgery` at the requests'
messages). -/
abbrev SigningTranscript.Contains (log : OracleSpec.QueryLog SigningOracleSpec) (forgery : Forgery) : Prop :=
  leanXMSS.Transfer.SufCma.SignerReturnedForgery SigningRequest.message log forgery.message forgery.signature

end leanXMSS.Generic
