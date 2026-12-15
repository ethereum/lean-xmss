module

public import Proof.Chains.ReturnedSet
public import Proof.Classification.Loss

section

@[expose] public section

/-!
# The selected events

A forgery needs every chain to reach the honest endpoint, so one chain is enough to charge. The
first chain whose forged value is not the honest one at its digit (`IsFirstDishonestChain`) is
selected: a collision on it (`SelectedChainCollision`), with the leaf and Merkle events, is the
second lane's structural event (`SelectedStructuralCollision`). When every forged value is the
honest one, one of them lies at a coordinate no returned signature covers
(`SelectedChainValueGuessed`), the first lane's chain event.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security.Selected

/-- The encoding the forgery's digest decodes to in `cache`. -/
noncomputable def forgedEncoding? (cache : QueryCache HashSpec) (outcome : GameOutcome) :
    Option Encoding :=
  TargetSum.decodeDigest
    (Concrete.CacheView.encodingHash cache outcome.secretKey.parameter outcome.secretKey.root
      outcome.forgery.leafIndex (outcome.forgery.message, outcome.forgery.signature.randomness))

/-- The honest value at the forgery's leaf index, at `chain` and `digit`: the chain's start walked
through `cache`. -/
noncomputable def honestChainValue (cache : QueryCache HashSpec) (outcome : GameOutcome)
    (chain : ChainIndex) (digit : Digit) : Digest :=
  Wots.signChain
    (Concrete.CacheView.chainStep cache outcome.secretKey.parameter outcome.forgery.leafIndex chain)
    digit (outcome.secretKey.chainStart outcome.forgery.leafIndex chain)

/-- `chain` is the first chain whose forged value is not the honest one at its digit of
`encoding`. -/
def IsFirstDishonestChain (cache : QueryCache HashSpec) (outcome : GameOutcome)
    (encoding : Encoding) (chain : ChainIndex) : Prop :=
  outcome.forgery.signature.chainValue chain ≠ honestChainValue cache outcome chain (encoding chain) ∧
    ∀ earlier < chain,
      outcome.forgery.signature.chainValue earlier =
        honestChainValue cache outcome earlier (encoding earlier)

/-- The forged and the honest walks of the first dishonest chain meet at one step. -/
def SelectedChainCollision (cache : QueryCache HashSpec) (outcome : GameOutcome) : Prop :=
  ∃ encoding, forgedEncoding? cache outcome = some encoding ∧
    ∃ chain, IsFirstDishonestChain cache outcome encoding chain ∧
      Wots.HasStepCollision
        (Concrete.CacheView.chainStep cache outcome.secretKey.parameter outcome.forgery.leafIndex chain)
        (encoding chain).val (chainLength - 1 - (encoding chain).val)
        (outcome.forgery.signature.chainValue chain)
        (honestChainValue cache outcome chain (encoding chain))

/-- The second lane's structural event: a collision on the first dishonest chain, a leaf collision
or a Merkle collision, in a winning game. -/
def SelectedStructuralCollision (cache : QueryCache HashSpec) (outcome : GameOutcome) : Prop :=
  (outcome.won = true ∧ SelectedChainCollision cache outcome) ∨
    WinningGlobalBadEventOccurs cache outcome .leaf ∨
      WinningGlobalBadEventOccurs cache outcome .merkle

/-- The first lane's chain event: in a winning game, every forged value is the honest one at its
digit, and one of them lies at a coordinate no returned signature covers. -/
def SelectedChainValueGuessed (cache : QueryCache HashSpec) (outcome : GameOutcome) : Prop :=
  outcome.won = true ∧ ∃ encoding, forgedEncoding? cache outcome = some encoding ∧
    (∀ chain, outcome.forgery.signature.chainValue chain =
      honestChainValue cache outcome chain (encoding chain)) ∧
    ∃ chain, (outcome.forgery.leafIndex, encoding chain) ∉
      CappedChain.ReturnedChainValueCovered cache outcome.secretKey outcome.signingLog chain

/-- The first lane: an encoding event that is not a cached selection, or a guessed chain value. -/
def SelectedFirstLaneEvent (execution : CappedEncodingTraceExecution) : Prop :=
  (WinningOutcomeBadEventOccurs execution.2.1.1 execution.1 .encoding ∧
      ¬WinningCachedSelectionOccurs execution) ∨
    SelectedChainValueGuessed execution.2.1.1 execution.1

/-- The second lane: a cached selection or a selected structural collision. -/
def SelectedSecondLaneEvent (execution : CappedEncodingTraceExecution) : Prop :=
  WinningCachedSelectionOccurs execution ∨
    SelectedStructuralCollision execution.2.1.1 execution.1

end leanXMSS.Security.Selected
end

end
