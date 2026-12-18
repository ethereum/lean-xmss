module

public import Proof.Correctness.Numbers
public import Proof.Transfer.BudgetsInEvent

@[expose] public section

/-!
# Correctness

An adversary calls `π` and `π⁻¹` and then chooses a 32-byte seed, a leaf index and a 40-byte
message. The signer of `Scheme/Spec.lean`, under the keys of that seed, returns a signature of that
message at that leaf index that the verifier accepts, except with probability `(q + 2^41)² / 2^508`
over the random permutation, `q` the adversary's calls. A signature that the signer returns always
verifies, under every permutation (`Gen.verify_signTries`); the signer returns none when its search
reaches its limit of `2^32` attempts, and the bound is on that event (`Correctness.correct_of_delta`),
with the budget moved into the event (`Transfer.correct_of_onPaths`).
-/

open ENNReal

namespace leanXMSS.Spec

open Model

/-- **Correctness**: for a key pruned to the leaf indices below `2^b`, and a seed, a leaf index below
`2^b` and a message that an adversary chooses after `q` calls of `π` and `π⁻¹`, the signer returns a
signature that verifies, except with probability `(q + 2^41)² / 2^508`. -/
theorem correct (b : Fin (H + 1)) :
    Correct (scheme b) fun q ↦ ((q : ℝ≥0∞) + 2 ^ 41) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508 :=
  Transfer.correct_of_onPaths _ fun q A hA ↦
    (Correctness.correct_of_delta _ Correctness.rho_pow_le q A hA).trans (Correctness.bound_le q)

end leanXMSS.Spec
