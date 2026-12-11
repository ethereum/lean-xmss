module

public import Proof.Own.FirstLane

section

@[expose] public section

/-!
# The model at the adversary's own count

Both lanes charge the adversary's own hash calls once each, the verification's and lane 1's probes:
the model's forgery probability is at most two units per own call plus a constant, over `2^144`. No
bound on the whole game's calls is needed: the signer's calls are never charged. Lane 2 also pays for
another kind of the adversary's own queries at `2^-256` each, the seed guesses of the real game.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security

/-- The model's constant: lane 1's charge on the verification (`CappedChain.verifierHazardCalls`)
and its forgery probes, and lane 2's charge on the verification (`verifyHashCalls`). -/
def ownModelSlack : Nat :=
  CappedChain.verifierHazardCalls + CappedChain.forgeryProbeCount + verifyHashCalls

theorem ownModelSlack_eq : ownModelSlack = 223 := by
  rw [ownModelSlack, verifyHashCalls_eq, CappedChain.verifierHazardCalls_eq]
  simp [CappedChain.forgeryProbeCount, targetSum, chainLength, winternitzBits]

end leanXMSS.Security
end

end
