module

public import Proof.Causal.Costs
import all PolyFun.PFunctor.Handler.Instrumentation

section

@[expose] public section

/-!
# Key generation caches only addressed inputs

`KeygenAddressedHashInput parameter` holds the inputs at some hash address of the public parameter.
Honest key generation queries no other input (`Concrete.honestKeygen_queryBound_zero_unaddressed`),
so key generation's cache holds none of them (`Concrete.keygen_cache_none_unaddressed`);
`Proof/Causal/Stream.lean` uses it.
-/

open OracleComp OracleSpec

namespace leanXMSS.Security.CappedChain

def KeygenAddressedHashInput
    (parameter : PublicParameter) (input : HashInput) : Prop :=
  ∃ domain, AtHashAddress parameter domain input

noncomputable instance (parameter : PublicParameter) :
    DecidablePred (KeygenAddressedHashInput parameter) :=
  Classical.decPred _

theorem Concrete.honestKeygen_queryBound_zero_unaddressed
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest) :
    (Concrete.honestKeygen parameter secret :
      OracleComp HashSpec _).IsQueryBoundP
        (fun input => ¬ KeygenAddressedHashInput parameter input) 0 :=
  have haddressed (domain : HashDomain) (payload : HashInput) (hpayload : payload.length ≠ 82) :
      ¬ ¬ KeygenAddressedHashInput parameter (tweakableHashInput parameter domain payload) :=
    fun h => h ⟨domain, (atHashAddress_tweakableHashInput_iff parameter _ _ _).2 ⟨rfl, hpayload⟩⟩
  Concrete.honestKeygen_queryBound_zero parameter _
    (fun domain payload hpayload => haddressed domain payload hpayload) secret

theorem Concrete.keygen_cache_none_unaddressed
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (input : HashInput)
    (hinput : ¬ KeygenAddressedHashInput keyResult.1.2.parameter input) :
    keyResult.2 input = none := by
  obtain ⟨parameter, secret, root, hkey, hroot⟩ :=
    Concrete.keygen_support_rootTree keyResult hmem
  rw [hkey] at hinput
  apply Concrete.CacheReplay.cache_none_of_zero_query_bound
    (Concrete.honestKeygen parameter secret :
      OracleComp HashSpec _) input ∅ keyResult.2 root
  · apply (Concrete.honestKeygen_queryBound_zero_unaddressed parameter secret).of_imp
    intro candidate heq
    subst candidate
    exact hinput
  · simp
  · exact hroot

end leanXMSS.Security.CappedChain
end

end
