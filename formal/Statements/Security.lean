module

public import Proof.Rpm.Keys

@[expose] public section

/-!
# leanXMSS: the security theorem

The scheme (`Scheme/Spec.lean`): 20-byte hash values, one tree of height 32 over `2^32` WOTS+C keys
of 80 chains of length 4 and target sum 160, Keccak-256 and SHAKE256.

The model (`Model/RandomPermutationModel.lean`): Keccak-f[1600] is a uniformly random permutation `π`
that every party queries, the adversary in both directions. Keccak-256 is the sponge over `π`, and
the scheme runs over `π`.

The statement (`Model/SufCma.lean`): the adversary chooses the leaf index of every signing request,
and a run that requests one leaf index twice is a loss. The game counts the work of a run by kind,
and a counting mode says which kinds are charged to the adversary. The theorem is in the mode
`{direct, verifier}`: the adversary's own calls of `π` and `π⁻¹` and the calls of `π` of the final
verification are charged; key generation and the signer are not. An adversary whose charged work is
at most `q ≥ 1`, with probability one, forges with probability at most `q · 2^-159`. Advantage is
zero for budgets below the 126 calls needed by an accepting verification (`securityBelow126`).
The bound therefore includes `q = 0` (`securityAllBudgets`) and holds in any mode that charges
more kinds (`StronglyUnforgeable.mono_mode`).

Obligation: the scheme is stateful, so the application must never sign at one leaf index twice.

Not covered: several keys, pruned keys (a range of leaf indices, the subtrees outside it replaced by
surrogates); quantum adversaries; messages of other than 40 bytes; a signer other than the
deterministic one of `Scheme/Spec.lean`; a seed that is not uniformly random; the link between this
model and an implementation.
-/

namespace leanXMSS

open Model

/-- leanXMSS has 159 bits of security in the mode `{direct, verifier}`: an adversary that chooses the
leaf index of each signing request, never twice the same, and whose calls of `π` and `π⁻¹`, with the
calls of `π` of the final verification, are at most `q`, forges with probability at most
`q · 2^-159`. Key generation and the signer are not charged to `q`. -/
theorem security : StronglyUnforgeable Spec.scheme {.direct, .verifier} 159 :=
  Rpm.spec_stronglyUnforgeable_159

/-- In `{direct, verifier}`, a budget below 126 charged calls gives zero advantage. -/
theorem securityBelow126 (q : ℕ) (hq : q < 126)
    (adversary : Spec.Bytes → OracleComp
      (RandomPermutationOracles + SigningOracle (Fin (2 ^ Spec.H)) (Vector UInt8 Spec.MSG_LEN) Spec.Bytes)
      (Fin (2 ^ Spec.H) × Vector UInt8 Spec.MSG_LEN × Spec.Bytes))
    (h : HasQueryBound Spec.scheme {.direct, .verifier} adversary q) :
    advantage Spec.scheme adversary = 0 :=
  advantage_eq_zero_of_lt_acceptCost Rpm.spec_acceptCost q hq adversary h

open scoped ENNReal in
/-- The `{direct, verifier}` bound `q · 2^-159` holds for every natural budget `q`. -/
theorem securityAllBudgets (q : ℕ)
    (adversary : Spec.Bytes → OracleComp
      (RandomPermutationOracles + SigningOracle (Fin (2 ^ Spec.H)) (Vector UInt8 Spec.MSG_LEN) Spec.Bytes)
      (Fin (2 ^ Spec.H) × Vector UInt8 Spec.MSG_LEN × Spec.Bytes))
    (h : HasQueryBound Spec.scheme {.direct, .verifier} adversary q) :
    advantage Spec.scheme adversary ≤ (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 159 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [securityBelow126 0 (by decide) adversary h]
    exact bot_le
  · exact security q hq adversary h

end leanXMSS
