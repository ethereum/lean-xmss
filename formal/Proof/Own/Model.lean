module

public import Proof.Own.FirstLane

section

@[expose] public section

/-!
# The model at the adversary's own count

Both lanes charge the adversary's own hash calls once each, the verification's and lane 1's probes:
the model's forgery probability is at most two units per own call plus a constant, over `2^160`. No
bound on the whole game's calls is needed: the signer's calls are never charged. Lane 2 also pays for
another kind of the adversary's own queries at `2^-256` each, the seed guesses of the real game.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security

/-- The model's constant: lane 1's charge on the verification (`CappedChain.verifierHazardCalls`)
and its forgery probes, and lane 2's charge on the verification (`verifyHashCalls`). -/
def ownModelSlack : Nat :=
  CappedChain.verifierHazardCalls + CappedChain.forgeryProbeCount + verifyHashCalls

theorem ownModelSlack_eq : ownModelSlack = 249 := by
  rw [ownModelSlack, verifyHashCalls_eq, CappedChain.verifierHazardCalls_eq]
  simp [CappedChain.forgeryProbeCount, targetSum, chainLength, winternitzBits]

/-- **The model at the adversary's own count**, below `2^159` own calls: `(2q + 249) / 2^160`, with
the adversary's expected `extra` queries after key generation paid at `2^-256` each inside lane 2. -/
theorem concreteScheme_security (q : Nat) (adversary : Adversary) (hown : OwnHashBound adversary q)
    (hq : q < 2 ^ 159) (extra : OracleWorld.Domain → Prop) [DecidablePred extra]
    (hextra : OffTweakable extra) :
    forgeAdvantage Concrete.scheme adversary +
        (∑' keyResult, Pr{let x ← (simulateQ romImpl Concrete.scheme.keygen).run ∅}[x = keyResult] *
          extraTerm extra adversary keyResult) / ((2 ^ 256 : Nat) : ℝ≥0∞) ≤
      ((2 * q + ownModelSlack : Nat) : ℝ≥0∞) / ((2 ^ 160 : Nat) : ℝ≥0∞) := by
  refine (add_le_add (capped_forgeAdvantage_le_exactFirstLane_add_secondLane adversary) le_rfl).trans ?_
  rw [add_assoc]
  refine (add_le_add (CappedChain.exactFirstLane_probability_le q adversary hown)
    (secondLane_add_extra_le q adversary hown hq hextra)).trans ?_
  rw [← ENNReal.add_div, show digestBits = 160 from rfl]
  refine ENNReal.div_le_div ?_ le_rfl
  exact_mod_cast (show q + CappedChain.verifierHazardCalls + CappedChain.forgeryProbeCount +
      (q + verifyHashCalls) ≤
    2 * q + ownModelSlack by simp only [ownModelSlack]; omega)

end leanXMSS.Security
end

end
