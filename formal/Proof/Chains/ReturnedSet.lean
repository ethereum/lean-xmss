module

public import Proof.Keygen.Addressed
import all PolyFun.PFunctor.Handler.Instrumentation

section

@[expose] public section

/-!
# The set of returned chain coordinates

`ReturnedChainValueCovered` is the set of members of `returnedChainValueIndexList`, the same as
`returnedChainValueIndices` (`returnedChainValueCovered_iff_mem_indices`). It is closed forward
along each chain key (`ChainValueIndicesForwardClosed`, `returnedChainValueCovered_forwardClosed`)
and holds the coordinates every returned signature sends
(`returnedChainValueCovered_contains_returned`).
-/

open OracleComp OracleSpec

namespace leanXMSS.Security.CappedChain

def ChainValueIndicesForwardClosed
    (covered : Set ChainValueIndex) : Prop :=
  ∀ key earlier later,
    (key, earlier) ∈ covered → earlier ≤ later →
      (key, later) ∈ covered

noncomputable def ReturnedChainValueCovered
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) (chain : ChainIndex) :
    Set ChainValueIndex :=
  {index | index ∈ returnedChainValueIndexList cache secretKey log chain}

theorem returnedChainValueCovered_iff
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) (chain : ChainIndex)
    (index : ChainValueIndex) :
    index ∈ ReturnedChainValueCovered cache secretKey log chain ↔
      ReturnedChainValueIndex cache secretKey log chain index :=
  mem_returnedChainValueIndexList_iff cache secretKey log chain index

theorem returnedChainValueCovered_forwardClosed
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) (chain : ChainIndex) :
    ChainValueIndicesForwardClosed
      (ReturnedChainValueCovered cache secretKey log chain) := by
  intro key earlier later hmem hle
  rw [returnedChainValueCovered_iff] at hmem ⊢
  obtain ⟨request, signature, encoding, hreturned, hdecode, hkey, hdigit⟩ := hmem
  exact ⟨request, signature, encoding, hreturned, hdecode, hkey, hdigit.trans hle⟩

theorem returnedChainValueCovered_contains_returned
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) (chain : ChainIndex)
    (request : SignRequest) (signature : Signature) (encoding : Encoding)
    (hreturned : SigningTranscript.Returned log request signature)
    (hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash cache secretKey.parameter secretKey.root request.leafIndex
        (request.message, signature.randomness)) = some encoding) :
    (request.leafIndex, encoding chain) ∈
      ReturnedChainValueCovered cache secretKey log chain := by
  rw [returnedChainValueCovered_iff]
  exact ⟨request, signature, encoding, hreturned, hdecode, rfl, le_rfl⟩

theorem returnedChainValueCovered_iff_mem_indices
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) (chain : ChainIndex)
    (index : ChainValueIndex) :
    index ∈ ReturnedChainValueCovered cache secretKey log chain ↔
      index ∈ returnedChainValueIndices cache secretKey log chain := by
  rw [returnedChainValueCovered_iff, mem_returnedChainValueIndices_iff]

end leanXMSS.Security.CappedChain
end

end
