module

public import Proof.Correctness.Main

@[expose] public section

/-!
# leanXMSS: correctness

An adversary calls `π` and `π⁻¹` and then chooses a 32-byte seed, an active leaf range `range :
Spec.LeafRange`, an active leaf index in `range` (`Spec.scheme.inRange`), and a 36-byte message.
The signer of `Scheme/Spec.lean`, under the keys of that seed and range, returns a signature of
that message at that leaf index that the verifier accepts, except with probability
`(q + 2^41)² / 2^508` over the random permutation, `q` the adversary's calls. A signature that the
signer returns always verifies; the signer returns none when its search reaches its limit of `2^32`
attempts, and the bound is on that event.
-/

namespace leanXMSS

open Model
open scoped ENNReal

/-- Correctness: for a seed, an active leaf range, an active leaf index in that range and a message
that an adversary chooses after `q` calls of `π` and `π⁻¹`, the signer returns a signature that
verifies, except with probability `(q + 2^41)² / 2^508`. -/
theorem correctness :
    Correct Spec.scheme fun q ↦ ((q : ℝ≥0∞) + 2 ^ 41) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508 :=
  Spec.correct

end leanXMSS
