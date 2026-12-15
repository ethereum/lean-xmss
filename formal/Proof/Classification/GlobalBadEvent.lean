module

public import Proof.Game.Consistent

section

@[expose] public section

/-!
# Bad events without their coordinate

`GlobalBadEvent` forgets the chain, slot or level of a `BadEvent`: `GlobalOutcomeBadEventOccurs`
holds when the outcome has a bad event of that kind at some coordinate, and
`WinningGlobalBadEventOccurs` when the outcome also wins.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security

/-- The five cryptographic failure mechanisms, without coordinate indices. -/
inductive GlobalBadEvent where
  | encoding
  | chain
  | suffixCollision
  | leaf
  | merkle

def GlobalOutcomeBadEventOccurs
    (cache : QueryCache HashSpec) (outcome : GameOutcome) :
    GlobalBadEvent → Prop
  | .encoding => OutcomeBadEventOccurs cache outcome .encoding
  | .chain => ∃ chain, OutcomeBadEventOccurs cache outcome (.chain chain)
  | .suffixCollision =>
      ∃ slot, OutcomeBadEventOccurs cache outcome (.suffixCollision slot)
  | .leaf => OutcomeBadEventOccurs cache outcome .leaf
  | .merkle => ∃ level, OutcomeBadEventOccurs cache outcome (.merkle level)

def WinningGlobalBadEventOccurs
    (cache : QueryCache HashSpec) (outcome : GameOutcome)
    (event : GlobalBadEvent) : Prop :=
  outcome.won = true ∧ GlobalOutcomeBadEventOccurs cache outcome event

end leanXMSS.Security
end

end
