module

public import Proof.Correctness.Numbers

@[expose] public section

/-!
# Correctness

An adversary calls `π` and `π⁻¹` and then chooses a 32-byte seed, a leaf index and a 36-byte
message. The signer of `Scheme/Spec.lean`, under the keys of that seed, returns a signature of that
message at that leaf index that the verifier accepts, except with probability `(q + 2^41)² / 2^508`
over the random permutation, `q` the adversary's calls. A signature that the signer returns always
verifies, under every permutation (`Gen.verify_signTries`); the signer returns none when its search
reaches its limit of `2^32` attempts, and the bound is on that event (`Correctness.correct_of_delta`).
-/

open ENNReal

namespace leanXMSS.Spec

open Model

/-- **Correctness**: for a seed, a leaf range, an active leaf index in that range and a message
that an adversary chooses after `q` calls of `π` and `π⁻¹`, the signer returns a signature that
verifies, except with probability `(q + 2^41)² / 2^508`. -/
theorem correct :
    Correct scheme fun q ↦ ((q : ℝ≥0∞) + 2 ^ 41) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508 :=
  fun q A hA hvalid ↦ (Correctness.correct_of_delta _ Correctness.rho_pow_le q A hA hvalid).trans
    (Correctness.bound_le q)

end leanXMSS.Spec
