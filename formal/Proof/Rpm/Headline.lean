module

public import Proof.Transfer.VerifierMode
public import Proof.Generic.RpmScheme
public import Proof.Spec.Costs
public import Proof.Spec.Codec

@[expose] public section

/-!
# The security statement, assembled

The proofs' bound on the game of `sufCmaScheme` (adversaries with at most `q` calls of their own on
every path and at most `N ≥ 2^32` signing requests), at most `(q + slack) · 2^-bits` below `2^bits`
calls, gives security on every path for `xmssScheme` (`Proof/Transfer/StatementGame.lean`), carried to
`Spec.scheme` by an encoding (`Proof/Spec/Transport.lean`), and an accepting verification of
`Spec.scheme` makes 126 calls of `π` (`Spec.verify_accept_calls`), so a slack of at most 126 gives
security in the mode `{direct, verifier}` (`Proof/Transfer/VerifierMode.lean`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Rpm

open Model Transfer Generic

variable (b : Fin (Spec.H + 1))

/-- An accepting verification of `Spec.scheme b` makes at least 126 calls of `π`. -/
theorem spec_acceptCost : AcceptCost (Spec.scheme b) 126 :=
  fun σ pk message signature ↦ Spec.verify_accept_calls b (permutationImpl σ) pk message signature

/-- **One-key security of `Spec.scheme b`**, from the proofs' bound on `sufCmaScheme` of the pruning
`b` for at most `N ≥ 2^32` signing requests, at most `(q + slack) · 2^-bits` below `2^bits` calls
with `slack ≤ 126`, and an encoding of `xmssScheme` as `Spec.scheme b`. -/
theorem stronglyUnforgeable_spec {N slack bits : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : SufCma.AdvantageAtMost (@RandomPermutationModel.sufCmaScheme (Spec.pruning b)) N bound)
    (hN : lifetime ≤ N)
    (hbound : ∀ q, q < 2 ^ bits → bound q ≤ ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits)
    (e : Encoding (@xmssScheme (Spec.pruning b)) (Spec.scheme b)) (hslack : slack ≤ 126) :
    SingleUser.StronglyUnforgeable (Spec.scheme b) {.direct, .verifier} bits :=
  letI := Spec.pruning b
  stronglyUnforgeable_directVerifier
    (e.stronglyUnforgeableOnPaths
      (stronglyUnforgeableOnPaths_of_advantageAtMost xmssScheme (advantageAtMost_xmssScheme h)
        (by rw [Fintype.card_fin]; exact hN) hbound))
    (spec_acceptCost b) hslack

/-- **One-key security of `Spec.scheme b`** from a bound `(a·q + c) · 2^-(bits + k)` below `2^bits`
calls, with `a ≤ 2^k` and `c ≤ 126 · 2^k`: for the bound `(2q + c) · 2^-160`, 158 bits when
`c ≤ 504` (`a = 2`, `k = 2`), 159 bits when `c ≤ 252` (`k = 1`). -/
theorem stronglyUnforgeable_spec_of_scaled {N a c k bits : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : SufCma.AdvantageAtMost (@RandomPermutationModel.sufCmaScheme (Spec.pruning b)) N bound)
    (hN : lifetime ≤ N)
    (hbound : ∀ q, q < 2 ^ bits →
      bound q ≤ ((a * q + c : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (bits + k))
    (ha : a ≤ 2 ^ k) (hc : c ≤ 126 * 2 ^ k)
    (e : Encoding (@xmssScheme (Spec.pruning b)) (Spec.scheme b)) :
    SingleUser.StronglyUnforgeable (Spec.scheme b) {.direct, .verifier} bits :=
  stronglyUnforgeable_spec b h hN (fun q hq ↦ (hbound q hq).trans (scaled_bound_le ha hc q)) e
    le_rfl

end leanXMSS.Rpm

end
