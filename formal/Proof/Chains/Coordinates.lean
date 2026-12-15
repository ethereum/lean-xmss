module

public import Proof.Classification.Winning

section

@[expose] public section

/-!
# Chain coordinates, hidden and returned

A chain coordinate (`ChainValueIndex`) is a chain key and a digit;
`keygenChainValueTable` reads the honest chain values from key generation's cache, and
`ReturnedChainValueIndex` describes the coordinates the returned signatures send at a chain, with
every later coordinate on it.
-/

open OracleSpec

namespace leanXMSS.Security

abbrev ChainValueIndex := ChainKey × Digit

def chainStepDigit (step : ChainStep) : Digit :=
  ⟨step.val, step.isLt.trans (by decide)⟩

noncomputable def keygenChainValueTable
    (keygenCache : QueryCache HashSpec) (secretKey : SecretKey)
    (chain : ChainIndex) : ChainValueIndex → Digest := fun index =>
  Wots.walk
    (Concrete.CacheView.keyChainStep keygenCache secretKey.parameter index.1 chain)
    0 index.2.val (secretKey.keyChainStart index.1 chain)

/-- The coordinates a returned signature sends at a chain: at its leaf index, its codeword's digit
and every later one. -/
def ReturnedChainValueIndex
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) (chain : ChainIndex) (index : ChainValueIndex) : Prop :=
  ∃ request signature encoding,
    SigningTranscript.Returned log request signature ∧
      TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash cache secretKey.parameter secretKey.root request.leafIndex
          (request.message, signature.randomness)) = some encoding ∧
      index.1 = request.leafIndex ∧ encoding chain ≤ index.2

end leanXMSS.Security
end

end
