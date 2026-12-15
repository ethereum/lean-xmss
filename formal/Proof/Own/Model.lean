module

public import Proof.Selected.Bound
public import Proof.Selected.Classification
public import Proof.Selected.SecondLane

section

@[expose] public section

/-!
# The model at the adversary's own count

Both lanes charge the adversary's own hash calls once each. Of the verification's calls, lane 1
charges the digest and one probe of the forgery's chain values, lane 2 the digest, the steps of one
selected chain, the leaf and the Merkle path (`Proof/Selected/`): the model's forgery probability is
at most two units per own call plus a constant, over `2^160`. No bound on the whole game's calls is
needed: the signer's calls are never charged. Lane 2 also pays for another kind of the adversary's
own queries at `2^-256` each, the seed guesses of the real game.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security

/-- The model's constant: lane 1's charge on the verification, the digest and one probe of the
forgery's chain values (`Selected.selectedFirstLane_probability_le`), and lane 2's, the digest, one
chain's steps, the leaf and the Merkle path (`Selected.selectedVerifyHashCalls`). -/
def ownModelSlack : Nat :=
  2 + Selected.selectedVerifyHashCalls

theorem ownModelSlack_eq : ownModelSlack = 39 := by
  rw [ownModelSlack, Selected.selectedVerifyHashCalls_eq]

/-- **The model at the adversary's own count**, below `2^159` own calls: `(2q + 39) / 2^160`, with
the adversary's expected `extra` queries after key generation paid at `2^-256` each inside lane 2. -/
theorem concreteScheme_security (q : Nat) (adversary : Adversary) (hown : OwnHashBound adversary q)
    (hq : q < 2 ^ 159) (extra : OracleWorld.Domain → Prop) [DecidablePred extra]
    (hextra : OffTweakable extra) :
    forgeAdvantage Concrete.scheme adversary +
        (∑' keyResult, Pr{let x ← (simulateQ romImpl Concrete.scheme.keygen).run ∅}[x = keyResult] *
          extraTerm extra adversary keyResult) / ((2 ^ 256 : Nat) : ℝ≥0∞) ≤
      ((2 * q + ownModelSlack : Nat) : ℝ≥0∞) / ((2 ^ 160 : Nat) : ℝ≥0∞) := by
  refine (add_le_add
    (Selected.capped_forgeAdvantage_le_selectedFirstLane_add_selectedSecondLane adversary)
    le_rfl).trans ?_
  rw [add_assoc]
  refine (add_le_add (Selected.selectedFirstLane_probability_le q adversary hown)
    (Selected.selectedSecondLane_add_extra_le q adversary hown hq hextra)).trans ?_
  rw [← ENNReal.add_div, show digestBits = 160 from rfl]
  refine ENNReal.div_le_div ?_ le_rfl
  exact_mod_cast (show q + 2 + (q + Selected.selectedVerifyHashCalls) ≤ 2 * q + ownModelSlack by
    simp only [ownModelSlack]; omega)

end leanXMSS.Security
end

end
