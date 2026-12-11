module

public import Proof.Transfer.VerifierMode
public import Proof.Pruned.Generic
public import Proof.Spec.Costs

@[expose] public section

/-!
# The security statement, assembled

For any leaf range `r : Spec.LeafRange`, the proofs' bound on the game of `Pruned.sufCmaScheme r`
(adversaries with at most `q` calls of their own on every path and at most `N ≥ 2^32` signing
requests), at most `(q + slack) · 2^-bits` below `2^bits` calls, gives security on every path for
`Pruned.xmssScheme r` (`Proof/Transfer/StatementGame.lean`), carried to `Spec.scheme r` by an
encoding (`Proof/Spec/Transport.lean`), and an accepting verification of `Spec.scheme r` makes 112
calls of `π` (`Spec.verify_accept_calls`), so a slack of at most 112 gives security in the mode
`{direct, verifier}` (`Proof/Transfer/VerifierMode.lean`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Rpm

open Model Transfer Generic

/-- An accepting verification of `Spec.scheme r` makes at least 112 calls of `π`. -/
theorem spec_acceptCost (r : Spec.LeafRange) : AcceptCost (Spec.scheme r) 112 :=
  fun σ pk message signature ↦ Spec.verify_accept_calls r (permutationImpl σ) pk message signature

/-- **Security of `Spec.scheme r`**, from the proofs' bound on `Pruned.sufCmaScheme r` for at most
`N ≥ 2^32` signing requests, at most `(q + slack) · 2^-bits` below `2^bits` calls with
`slack ≤ 112`, and an encoding of `Pruned.xmssScheme r` as `Spec.scheme r`. -/
theorem stronglyUnforgeable_spec (r : Spec.LeafRange) {N slack bits : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : SufCma.AdvantageAtMost (Pruned.sufCmaScheme r) N bound)
    (hN : lifetime ≤ N)
    (hbound : ∀ q, q < 2 ^ bits → bound q ≤ ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits)
    (e : Encoding (Pruned.xmssScheme r) (Spec.scheme r)) (hslack : slack ≤ 112) :
    StronglyUnforgeable (Spec.scheme r) {.direct, .verifier} bits :=
  stronglyUnforgeable_directVerifier
    (e.stronglyUnforgeableOnPaths
      (stronglyUnforgeableOnPaths_of_advantageAtMost (Pruned.xmssScheme r)
        (Pruned.advantageAtMost_xmssScheme r h)
        ((Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin]; exact hN)) hbound))
    (spec_acceptCost r) hslack

/-- **Security of `Spec.scheme r`** from a bound `(a·q + c) · 2^-(bits + k)` below `2^bits` calls,
with `a ≤ 2^k` and `c ≤ 112 · 2^k`: for the bound `(2q + c) · 2^-144`, 142 bits when `c ≤ 448`
(`a = 2`, `k = 2`), 143 bits when `c ≤ 224` (`k = 1`). -/
theorem stronglyUnforgeable_spec_of_scaled (r : Spec.LeafRange) {N a c k bits : ℕ}
    {bound : ℕ → ℝ≥0∞}
    (h : SufCma.AdvantageAtMost (Pruned.sufCmaScheme r) N bound)
    (hN : lifetime ≤ N)
    (hbound : ∀ q, q < 2 ^ bits →
      bound q ≤ ((a * q + c : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (bits + k))
    (ha : a ≤ 2 ^ k) (hc : c ≤ 112 * 2 ^ k)
    (e : Encoding (Pruned.xmssScheme r) (Spec.scheme r)) :
    StronglyUnforgeable (Spec.scheme r) {.direct, .verifier} bits :=
  stronglyUnforgeable_spec r h hN (fun q hq ↦ (hbound q hq).trans (scaled_bound_le ha hc q)) e le_rfl

end leanXMSS.Rpm

end
