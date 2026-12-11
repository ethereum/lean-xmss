module

public import Proof.Rpm.Headline
public import Proof.Spec.Main

@[expose] public section

/-!
# The security statement from the proofs' bound

`Proof/Rpm/Headline.lean` with the byte encoding of `Proof/Spec/Main.lean` (`Spec.encoding`):
for any leaf range `r : Spec.LeafRange`, the proofs' bound on the game of `Pruned.sufCmaScheme r`
alone gives the security of `Spec.scheme r`.
-/

open ENNReal

namespace leanXMSS.Rpm

open Model Transfer Generic

/-- **Security of `Spec.scheme r`** from the proofs' bound on `Pruned.sufCmaScheme r` for at most
`N ≥ 2^32` signing requests, at most `(q + slack) · 2^-bits` below `2^bits` calls, with
`slack ≤ 112`. -/
theorem stronglyUnforgeable_of_advantageAtMost (r : Spec.LeafRange) {N slack bits : ℕ}
    {bound : ℕ → ℝ≥0∞}
    (h : SufCma.AdvantageAtMost (Pruned.sufCmaScheme r) N bound)
    (hN : lifetime ≤ N)
    (hbound : ∀ q, q < 2 ^ bits → bound q ≤ ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits)
    (hslack : slack ≤ 112) :
    StronglyUnforgeable (Spec.scheme r) {.direct, .verifier} bits :=
  stronglyUnforgeable_spec r h hN hbound (Spec.encoding r) hslack

/-- **Security of `Spec.scheme r`** from a bound `(a·q + c) · 2^-(bits + k)` below `2^bits` calls,
with `a ≤ 2^k` and `c ≤ 112 · 2^k`: for `(2q + c) · 2^-144`, 143 bits when `c ≤ 224`. -/
theorem stronglyUnforgeable_of_scaled (r : Spec.LeafRange) {N a c k bits : ℕ}
    {bound : ℕ → ℝ≥0∞}
    (h : SufCma.AdvantageAtMost (Pruned.sufCmaScheme r) N bound)
    (hN : lifetime ≤ N)
    (hbound : ∀ q, q < 2 ^ bits →
      bound q ≤ ((a * q + c : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (bits + k))
    (ha : a ≤ 2 ^ k) (hc : c ≤ 112 * 2 ^ k) :
    StronglyUnforgeable (Spec.scheme r) {.direct, .verifier} bits :=
  stronglyUnforgeable_spec_of_scaled r h hN hbound ha hc (Spec.encoding r)

end leanXMSS.Rpm

end
