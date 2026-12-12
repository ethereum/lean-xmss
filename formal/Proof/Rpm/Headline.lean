module

public import Proof.Transfer.VerifierMode
public import Proof.Transfer.Users
public import Proof.Generic.RpmScheme
public import Proof.Spec.Costs

@[expose] public section

/-!
# The security statement, assembled

The proofs' bound on the game of `sufCmaScheme` (adversaries with at most `q` calls of their own on
every path and at most `N ≥ 2^32` signing requests), at most `(q + slack) · 2^-bits` below `2^bits`
calls, gives security on every path for `xmssScheme` (`Proof/Transfer/StatementGame.lean`), carried to
`Spec.scheme` by an encoding (`Proof/Spec/Transport.lean`), and an accepting verification of
`Spec.scheme` makes 112 calls of `π` (`Spec.verify_accept_calls`), so a slack of at most 112 gives
security in the mode `{direct, verifier}` (`Proof/Transfer/VerifierMode.lean`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Rpm

open Model Transfer Generic

/-- An accepting verification of `Spec.scheme` makes at least 112 calls of `π`. -/
theorem spec_acceptCost : AcceptCost Spec.scheme 112 :=
  fun σ pk index message signature ↦
    Spec.verify_accept_calls (permutationImpl σ) pk index message signature

/-- **Security of `Spec.scheme`**, from the proofs' bound on `sufCmaScheme` for at most `N ≥ 2^32`
signing requests, at most `(q + slack) · 2^-bits` below `2^bits` calls with `slack ≤ 112`, and an
encoding of `xmssScheme` as `Spec.scheme`. -/
theorem stronglyUnforgeable_spec_oneKey {N slack bits : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : SufCma.AdvantageAtMost RandomPermutationModel.sufCmaScheme N bound)
    (hN : lifetime ≤ N)
    (hbound : ∀ q, q < 2 ^ bits → bound q ≤ ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits)
    (e : Encoding xmssScheme Spec.scheme) (hslack : slack ≤ 112) :
    SingleUser.StronglyUnforgeable Spec.scheme {.direct, .verifier} bits :=
  stronglyUnforgeable_directVerifier
    (e.stronglyUnforgeableOnPaths
      (stronglyUnforgeableOnPaths_of_advantageAtMost xmssScheme (advantageAtMost_xmssScheme h)
        (by rw [Fintype.card_fin]; exact hN) hbound))
    spec_acceptCost hslack

/-- **Security of `Spec.scheme`** for one user, from the proofs' bound on `sufCmaScheme`. -/
theorem stronglyUnforgeable_spec {N slack bits : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : SufCma.AdvantageAtMost RandomPermutationModel.sufCmaScheme N bound)
    (hN : lifetime ≤ N)
    (hbound : ∀ q, q < 2 ^ bits → bound q ≤ ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits)
    (e : Encoding xmssScheme Spec.scheme) (hslack : slack ≤ 112) :
    StronglyUnforgeable Spec.scheme 1 {.direct, .verifier} bits :=
  stronglyUnforgeable_one Spec.scheme (stronglyUnforgeable_spec_oneKey h hN hbound e hslack)

/-- **Security of `Spec.scheme`** in the one-key game from a scaled bound `(a·q + c) · 2^-(bits + k)`. -/
theorem stronglyUnforgeable_spec_oneKey_of_scaled {N a c k bits : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : SufCma.AdvantageAtMost RandomPermutationModel.sufCmaScheme N bound)
    (hN : lifetime ≤ N)
    (hbound : ∀ q, q < 2 ^ bits →
      bound q ≤ ((a * q + c : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (bits + k))
    (ha : a ≤ 2 ^ k) (hc : c ≤ 112 * 2 ^ k)
    (e : Encoding xmssScheme Spec.scheme) :
    SingleUser.StronglyUnforgeable Spec.scheme {.direct, .verifier} bits :=
  stronglyUnforgeable_spec_oneKey h hN (fun q hq ↦ (hbound q hq).trans (scaled_bound_le ha hc q)) e le_rfl

/-- **Security of `Spec.scheme`** for one user from a bound `(a·q + c) · 2^-(bits + k)` below
`2^bits` calls, with `a ≤ 2^k` and `c ≤ 112 · 2^k`: for the bound `(2q + c) · 2^-144`, 142 bits
when `c ≤ 448` (`a = 2`, `k = 2`), 143 bits when `c ≤ 224` (`k = 1`). -/
theorem stronglyUnforgeable_spec_of_scaled {N a c k bits : ℕ} {bound : ℕ → ℝ≥0∞}
    (h : SufCma.AdvantageAtMost RandomPermutationModel.sufCmaScheme N bound)
    (hN : lifetime ≤ N)
    (hbound : ∀ q, q < 2 ^ bits →
      bound q ≤ ((a * q + c : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (bits + k))
    (ha : a ≤ 2 ^ k) (hc : c ≤ 112 * 2 ^ k)
    (e : Encoding xmssScheme Spec.scheme) :
    StronglyUnforgeable Spec.scheme 1 {.direct, .verifier} bits :=
  stronglyUnforgeable_one Spec.scheme
    (stronglyUnforgeable_spec_oneKey_of_scaled h hN hbound ha hc e)

end leanXMSS.Rpm

end
