module

public import Proof.Transfer.VerifierMode
public import Proof.Pruned.Generic
public import Proof.Spec.Costs

@[expose] public section

/-!
# The security statement, assembled

A two-phase bound on `plainTwoPhaseGame Pruned.xmssScheme` (adversaries with at most `q` total calls
of `π` and `π⁻¹` across both phases and at most `N ≥ 2^32` signing requests in phase 2), at most
`(q + slack) · 2^-bits` below `2^bits` calls, gives security on every path for `Pruned.xmssScheme`
(`Proof/Transfer/StatementGame.lean`), carried to `Spec.scheme` by an encoding
(`Proof/Spec/Transport.lean`), and an accepting verification of `Spec.scheme` makes 112 calls of
`π` (`Spec.verify_accept_calls`), so a slack of at most 112 gives security in the mode
`{direct, verifier}` (`Proof/Transfer/VerifierMode.lean`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Rpm

open Model Transfer HashSig Generic

/-- An accepting verification of `Spec.scheme` makes at least 112 calls of `π`. -/
theorem spec_acceptCost : AcceptCost Spec.scheme 112 :=
  fun σ pk index message signature ↦
    Spec.verify_accept_calls (permutationImpl σ) pk index message signature

/-- **Security of `Spec.scheme`**, from a two-phase bound on `Pruned.xmssScheme` for at most
`N ≥ 2^32` signing requests, at most `(q + slack) · 2^-bits` below `2^bits` calls with
`slack ≤ 112`, and an encoding of `Pruned.xmssScheme` as `Spec.scheme`. -/
theorem stronglyUnforgeable_spec {N slack bits : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : ∀ q (adversary : ForgeryAdversary Spec.LeafRange PublicKey LeafIndex Message Generic.Signature),
      TwoPhaseQueryCostAtMost adversary q →
      (∀ p ∈ support (m := OracleComp RandomPermutationOracles) adversary,
        ∀ pk, QueryCostAtMost (p.2 pk) SufCma.signingRequestCost N) →
      Pr{let b ← runWithRandomPermutation (plainTwoPhaseGame Pruned.xmssScheme adversary)}[
          b = true] ≤ bound q)
    (hN : lifetime ≤ N)
    (hbound : ∀ q, q < 2 ^ bits → bound q ≤ ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits)
    (e : Encoding Pruned.xmssScheme Spec.scheme) (hslack : slack ≤ 112) :
    StronglyUnforgeable Spec.scheme {.direct, .verifier} bits :=
  stronglyUnforgeable_directVerifier
    (e.stronglyUnforgeableOnPaths
      (stronglyUnforgeableOnPaths_of_boundedSigning Pruned.xmssScheme h
        (by rw [Fintype.card_fin]; exact hN) hbound))
    spec_acceptCost hslack

/-- **Security of `Spec.scheme`** from a bound `(a·q + c) · 2^-(bits + k)` below `2^bits` calls,
with `a ≤ 2^k` and `c ≤ 112 · 2^k`: for the bound `(2q + c) · 2^-144`, 142 bits when `c ≤ 448`
(`a = 2`, `k = 2`), 143 bits when `c ≤ 224` (`k = 1`). -/
theorem stronglyUnforgeable_spec_of_scaled {N a c k bits : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : ∀ q (adversary : ForgeryAdversary Spec.LeafRange PublicKey LeafIndex Message Generic.Signature),
      TwoPhaseQueryCostAtMost adversary q →
      (∀ p ∈ support (m := OracleComp RandomPermutationOracles) adversary,
        ∀ pk, QueryCostAtMost (p.2 pk) SufCma.signingRequestCost N) →
      Pr{let b ← runWithRandomPermutation (plainTwoPhaseGame Pruned.xmssScheme adversary)}[
          b = true] ≤ bound q)
    (hN : lifetime ≤ N)
    (hbound : ∀ q, q < 2 ^ bits →
      bound q ≤ ((a * q + c : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (bits + k))
    (ha : a ≤ 2 ^ k) (hc : c ≤ 112 * 2 ^ k)
    (e : Encoding Pruned.xmssScheme Spec.scheme) :
    StronglyUnforgeable Spec.scheme {.direct, .verifier} bits :=
  stronglyUnforgeable_spec h hN (fun q hq ↦ (hbound q hq).trans (scaled_bound_le ha hc q)) e le_rfl

end leanXMSS.Rpm

end
