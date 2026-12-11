module

public import Proof.SecondLane.ExpectedTarget
import all Init.Data.Sum.Basic

section

@[expose] public section

/-!
# Hash addresses

`AtHashAddress parameter domain` holds of the inputs whose 43-byte prefix is the tag, the parameter
and the domain's address, and whose length is not an encoding input's `125` bytes: an encoding
input lies at no address (`not_atHashAddress_encodingHashInput`). An input lies at one address at
most (`atHashAddress_unique`), a tweakable hash input whose payload is not `82` bytes long at its
own domain's, so one tweakable-hash call makes one query at its address and none at any other.
-/

open OracleComp OracleSpec

namespace leanXMSS.Security

/-- Inputs of one concrete hash address: the 43-byte prefix `tag || P || A`, of a length other
than an encoding input's. -/
def AtHashAddress (parameter : PublicParameter) (domain : HashDomain)
    (input : HashInput) : Prop :=
  input.take 43 = keccakTag ++ bytesLE 20 parameter ++ tweakBytes domain ∧ input.length ≠ 125

noncomputable instance (parameter : PublicParameter) (domain : HashDomain) :
    DecidablePred (AtHashAddress parameter domain) :=
  Classical.decPred _

theorem atHashAddress_unique
    (parameter : PublicParameter) (left right : HashDomain)
    (input : HashInput)
    (hleft : AtHashAddress parameter left input)
    (hright : AtHashAddress parameter right input) :
    left = right := by
  have htweaks : tweakBytes left = tweakBytes right :=
    List.append_right_injective (keccakTag ++ bytesLE 20 parameter)
      (hleft.1.symm.trans hright.1)
  exact domain_eq_of_hashDomainFields_eq (fieldBytes_injective htweaks)

theorem not_atHashAddress_encodingHashInput (parameter : PublicParameter) (domain : HashDomain)
    (parameter' : PublicParameter) (root : Digest) (leafIndex : LeafIndex) (message : Message)
    (randomness : Randomness) :
    ¬ AtHashAddress parameter domain
      (Concrete.encodingHashInput parameter' root leafIndex message randomness) :=
  fun h => h.2 (length_encodingHashInput _ _ _ _ _)

@[simp]
theorem atHashAddress_tweakableHashInput_iff (parameter : PublicParameter)
    (targetDomain calledDomain : HashDomain) (payload : HashInput) :
    AtHashAddress parameter targetDomain
      (tweakableHashInput parameter calledDomain payload) ↔
      calledDomain = targetDomain ∧ payload.length ≠ 82 := by
  have hprefix : (tweakableHashInput parameter calledDomain payload).take 43 =
      keccakTag ++ bytesLE 20 parameter ++ tweakBytes calledDomain := by
    have hlength : (keccakTag ++ bytesLE 20 parameter ++ tweakBytes calledDomain).length = 43 := by
      simp [tweakBytes]
    rw [tweakableHashInput_append, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  have hlength : (tweakableHashInput parameter calledDomain payload).length ≠ 125 ↔
      payload.length ≠ 82 := by
    rw [length_tweakableHashInput]
    omega
  constructor
  · intro htarget
    exact ⟨atHashAddress_unique parameter _ _ _ ⟨hprefix, htarget.2⟩ htarget,
      hlength.1 htarget.2⟩
  · rintro ⟨rfl, hpayload⟩
    exact ⟨hprefix, hlength.2 hpayload⟩

/-- One tweakable-hash call makes exactly one query in its own address class. -/
theorem Concrete.tweakableHash_queryBound_atAddress
    (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    (Concrete.tweakableHash parameter domain payload : OracleComp HashSpec Digest).IsQueryBoundP
      (AtHashAddress parameter domain) 1 := by
  simp [Concrete.tweakableHash, Concrete.oracleHash]

/-- One tweakable-hash call makes no query in a distinct address class. -/
theorem Concrete.tweakableHash_queryBound_atOtherAddress
    (parameter : PublicParameter) (targetDomain calledDomain : HashDomain)
    (payload : HashInput) (hne : calledDomain ≠ targetDomain) :
    (Concrete.tweakableHash parameter calledDomain payload :
      OracleComp HashSpec Digest).IsQueryBoundP
        (AtHashAddress parameter targetDomain) 0 := by
  simp [Concrete.tweakableHash, Concrete.oracleHash, hne]

end leanXMSS.Security
end

end
