module

public import Proof.SecondLane.Leaf
import all PolyFun.PFunctor.Handler.Instrumentation

section

@[expose] public section

/-!
# The forged chain's walk past its digit

In an accepted forgery of the detailed game, verification caches every step of the walk from the
forged chain value past the forged digit (`detailed_execution_verified_chain_query_cached_as`). A
walk from the honest signature value at a digit is the walk from the chain's start
(`Wots.walk_signChain_eq_honest`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security.CappedSuffix

theorem detailed_execution_verified_chain_query_cached_as
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hmem : execution ∈ support (detailedGameWithCache Concrete.scheme adversary))
    (encoding : Encoding) (hverified : execution.1.verified = true)
    (hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter execution.1.secretKey.root
        execution.1.forgery.leafIndex
        (execution.1.forgery.message, execution.1.forgery.signature.randomness)) =
        some encoding)
    (chain : ChainIndex) (offset : Nat)
    (hoffset : offset < chainLength - 1 - (encoding chain).val) :
    ∃ output, execution.2
      (Concrete.CacheView.chainInput execution.1.secretKey.parameter
        execution.1.forgery.leafIndex chain
        ⟨(encoding chain).val + offset, by omega⟩
        (Wots.walk
          (Concrete.CacheView.chainStep execution.2 execution.1.secretKey.parameter
            execution.1.forgery.leafIndex chain)
          (encoding chain).val offset (execution.1.forgery.signature.chainValue chain))) =
        some output := by
  have hparameter :=
    (capped_detailed_execution_key_components_consistent adversary execution hmem).1
  obtain ⟨adversaryCache, hverify⟩ := capped_detailed_execution_verify_mem adversary execution hmem
  rw [hverified] at hverify
  rw [← hparameter] at hdecode ⊢
  rw [(capped_detailed_execution_keygen_eval adversary execution hmem).2.2] at hdecode
  exact Concrete.CacheReplay.verify_true_chain_query_cached_as_in_largerCache execution.1.publicKey
    execution.1.forgery.leafIndex execution.1.forgery.message execution.1.forgery.signature encoding
    chain offset hoffset adversaryCache execution.2 execution.2 hverify hdecode le_rfl

theorem Wots.walk_signChain_eq_honest (step : Nat → Digest → Digest)
    (digit : Digit) (offset : Nat) (secret : Digest) :
    Wots.walk step digit.val offset (Wots.signChain step digit secret) =
      Wots.walk step 0 (digit.val + offset) secret := by
  simpa only [Wots.signChain, zero_add] using
    (Wots.walk_add step 0 digit.val offset secret).symm

end leanXMSS.Security.CappedSuffix
end

end
