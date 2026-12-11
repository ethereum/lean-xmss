module

public import Proof.Rpm.Keys

@[expose] public section

/-!
# leanXMSS: the security theorem

The scheme (`Scheme/Spec.lean`): 18-byte hash values, one tree of height 32 over `2^32` WOTS+C keys
of 72 chains of length 4 and target sum 147, Keccak-256 and SHAKE256, parametrized by an arbitrary
contiguous range `r : Spec.LeafRange` of active leaf indices (`0 ≤ r.first ≤ r.last < 2^32`, with
subtrees outside `r` replaced by domain-separated surrogate nodes; `Spec.LeafRange.full` is the
unpruned `2^32`-leaf tree).

The model (`Model/RandomPermutationModel.lean`): Keccak-f[1600] is a uniformly random permutation `π`
that every party queries, the adversary in both directions. Keccak-256 is the sponge over `π`, and
the scheme runs over `π`.

The statement (`Model/SufCma.lean`): the adversary chooses the leaf index of every signing
request, and a run that requests one leaf index twice is a loss. The game counts the work of a run
by kind, and a counting mode says which kinds are charged to the adversary. The theorem is in the
mode `{direct, verifier}`: the adversary's own calls of `π` and `π⁻¹` and the calls of `π` of the
final verification are charged; key generation and the signer are not. An adversary whose charged
work is at most `q ≥ 1`, with probability one, forges with probability at most `q · 2^-143`. The
same bound holds in every mode that charges more kinds (`StronglyUnforgeable.mono_mode`).

Obligation: the scheme is stateful, so the application must never sign at one leaf index twice.

Not covered: several keys; quantum adversaries; messages of other than 36 bytes; a signer other than
the deterministic one of `Scheme/Spec.lean`; a seed that is not uniformly random; the link between
this model and an implementation.
-/

namespace leanXMSS

open Model

/-- leanXMSS has 143 bits of security in the mode `{direct, verifier}` for every leaf range
`r : Spec.LeafRange`: an adversary that chooses the leaf index of each signing request (never twice
the same) and outputs a claimed forgery at any leaf index below `2^32` (active or pruned), and
whose calls of `π` and `π⁻¹`, with the calls of `π` of the final verification, are at most `q`,
forges with probability at most `q · 2^-143`. Key generation and the signer are not charged to `q`. -/
theorem security (r : Spec.LeafRange) :
    StronglyUnforgeable (Spec.scheme r) {.direct, .verifier} 143 :=
  Rpm.spec_stronglyUnforgeable_143 r

end leanXMSS
