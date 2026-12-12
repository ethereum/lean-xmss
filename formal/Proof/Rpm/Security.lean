module

public import Proof.Rpm.Headline
public import Proof.Spec.Main

@[expose] public section

/-!
# The security statement from the proofs' bound

`Proof/Rpm/Headline.lean` with the byte encoding of `Proof/Spec/Main.lean` (`Spec.encoding`):
the proofs' bound on the game of `sufCmaScheme` alone gives the security of `Spec.scheme`.
-/

open ENNReal

namespace leanXMSS.Rpm

open Model Transfer Generic

/-- **Security of `Spec.scheme`** from the proofs' bound on `sufCmaScheme` for at most `N ≥ 2^32`
signing requests, at most `(q + slack) · 2^-bits` below `2^bits` calls, with `slack ≤ 112`. -/
theorem stronglyUnforgeable_of_advantageAtMost {N slack bits : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : SufCma.AdvantageAtMost RandomPermutationModel.sufCmaScheme N bound)
    (hN : lifetime ≤ N)
    (hbound : ∀ q, q < 2 ^ bits → bound q ≤ ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits)
    (hslack : slack ≤ 112) :
    StronglyUnforgeable Spec.scheme 1 {.direct, .verifier} bits :=
  stronglyUnforgeable_spec h hN hbound Spec.encoding hslack

/-- **Security of `Spec.scheme`** in the one-key game from a scaled bound `(a·q + c) · 2^-(bits + k)`. -/
theorem stronglyUnforgeable_oneKey_of_scaled {N a c k bits : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : SufCma.AdvantageAtMost RandomPermutationModel.sufCmaScheme N bound)
    (hN : lifetime ≤ N)
    (hbound : ∀ q, q < 2 ^ bits →
      bound q ≤ ((a * q + c : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (bits + k))
    (ha : a ≤ 2 ^ k) (hc : c ≤ 112 * 2 ^ k) :
    SingleUser.StronglyUnforgeable Spec.scheme {.direct, .verifier} bits :=
  stronglyUnforgeable_spec_oneKey_of_scaled h hN hbound ha hc Spec.encoding

/-- **Security of `Spec.scheme`** for one user from a bound `(a·q + c) · 2^-(bits + k)` below
`2^bits` calls, with `a ≤ 2^k` and `c ≤ 112 · 2^k`: for `(2q + c) · 2^-144`, 143 bits when
`c ≤ 224`. -/
theorem stronglyUnforgeable_of_scaled {N a c k bits : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : SufCma.AdvantageAtMost RandomPermutationModel.sufCmaScheme N bound)
    (hN : lifetime ≤ N)
    (hbound : ∀ q, q < 2 ^ bits →
      bound q ≤ ((a * q + c : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (bits + k))
    (ha : a ≤ 2 ^ k) (hc : c ≤ 112 * 2 ^ k) :
    StronglyUnforgeable Spec.scheme 1 {.direct, .verifier} bits :=
  stronglyUnforgeable_spec_of_scaled h hN hbound ha hc Spec.encoding

end leanXMSS.Rpm

end
