module

public import Proof.Scheme.Mirrors
import all Init.Data.Sum.Basic

section

@[expose] public section

/-!
# Truncated outputs and adaptive fresh-target collisions

A uniform hash output truncates to any fixed digest with probability `(2 ^ digestBits)⁻¹`
(`uniform_truncate_probability`). `AdaptiveFreshDigestCollisionWith` is the event that an input
absent from an initial cache gets the digest of its target input, which that cache already holds;
`Proof/SecondLane/ExpectedTarget.lean` bounds it.
-/

open OracleComp ENNReal

namespace leanXMSS.Security.Rom

/-- A uniform 256-bit oracle output has any fixed 160-bit truncation with probability exactly `2^-160`. -/
theorem uniform_truncate_probability (target : Digest) :
    Pr{let output ← $ᵗ HashOutput}[truncateHash output = target] =
      ((2 ^ digestBits : Nat) : ℝ≥0∞)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample]
  change ((matchingOutputs target).card : ℝ≥0∞) /
      (Fintype.card HashOutput : ℝ≥0∞) = _
  rw [card_matchingOutputs, card_hashOutput, hashOutputBits_eq, Nat.pow_add,
    Nat.cast_mul, div_eq_mul_inv]
  have hzero : ((2 ^ residualBits : Nat) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  have htop : ((2 ^ residualBits : Nat) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_inv (Or.inl hzero) (Or.inl htop), ← mul_assoc,
    ENNReal.mul_inv_cancel hzero htop, one_mul]

open OracleSpec

/-- Each fresh query may select its own target digest without adding an index-set loss. The outputs
are `HashOutput`s, not `HashSpec.Range input`: a witness read off another input's cache entry then
checks without the kernel comparing the two inputs. -/
def AdaptiveFreshDigestCollisionWith (initialCache finalCache : QueryCache HashSpec)
    (targetInput : HashInput → HashInput) : Prop :=
  ∃ (input : HashInput) (output targetOutput : HashOutput),
    finalCache input = some output ∧ initialCache input = none ∧
      initialCache (targetInput input) = some targetOutput ∧
      Concrete.CacheView.digestAt finalCache input =
        Concrete.CacheView.digestAt finalCache (targetInput input)

end leanXMSS.Security.Rom
end

end
