module

public import Proof.Rpm.Headline
public import Proof.Spec.Main

@[expose] public section

/-!
# The security statement from the proofs' bound

`Proof/Rpm/Headline.lean` with the byte encoding of `Proof/Spec/Main.lean` (`Spec.encoding`):
a two-phase bound on `Pruned.xmssScheme` alone gives the adaptive-range security of `Spec.scheme`.
-/

open OracleComp ENNReal

namespace leanXMSS.Rpm

open Model Transfer HashSig Generic

/-- **Security of `Spec.scheme`** from a two-phase bound on `Pruned.xmssScheme` for at most
`N ≥ 2^32` signing requests, at most `(q + slack) · 2^-bits` below `2^bits` calls, with
`slack ≤ 112`. -/
theorem stronglyUnforgeable_of_boundedSigning {N slack bits : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : ∀ q (adversary : ForgeryAdversary Spec.LeafRange PublicKey LeafIndex Message Generic.Signature),
      TwoPhaseQueryCostAtMost adversary q →
      (∀ p ∈ support (m := OracleComp RandomPermutationOracles) adversary,
        ∀ pk, QueryCostAtMost (p.2 pk) SufCma.signingRequestCost N) →
      Pr{let b ← runWithRandomPermutation (plainTwoPhaseGame Pruned.xmssScheme adversary)}[
          b = true] ≤ bound q)
    (hN : lifetime ≤ N)
    (hbound : ∀ q, q < 2 ^ bits → bound q ≤ ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits)
    (hslack : slack ≤ 112) :
    StronglyUnforgeable Spec.scheme {.direct, .verifier} bits :=
  stronglyUnforgeable_spec h hN hbound Spec.encoding hslack

/-- **Security of `Spec.scheme`** from a bound `(a·q + c) · 2^-(bits + k)` below `2^bits` calls,
with `a ≤ 2^k` and `c ≤ 112 · 2^k`: for `(2q + c) · 2^-144`, 143 bits when `c ≤ 224`. -/
theorem stronglyUnforgeable_of_scaled {N a c k bits : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : ∀ q (adversary : ForgeryAdversary Spec.LeafRange PublicKey LeafIndex Message Generic.Signature),
      TwoPhaseQueryCostAtMost adversary q →
      (∀ p ∈ support (m := OracleComp RandomPermutationOracles) adversary,
        ∀ pk, QueryCostAtMost (p.2 pk) SufCma.signingRequestCost N) →
      Pr{let b ← runWithRandomPermutation (plainTwoPhaseGame Pruned.xmssScheme adversary)}[
          b = true] ≤ bound q)
    (hN : lifetime ≤ N)
    (hbound : ∀ q, q < 2 ^ bits →
      bound q ≤ ((a * q + c : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (bits + k))
    (ha : a ≤ 2 ^ k) (hc : c ≤ 112 * 2 ^ k) :
    StronglyUnforgeable Spec.scheme {.direct, .verifier} bits :=
  stronglyUnforgeable_spec_of_scaled h hN hbound ha hc Spec.encoding

end leanXMSS.Rpm

end
