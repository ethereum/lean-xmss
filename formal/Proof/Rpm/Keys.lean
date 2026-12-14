module

public import Proof.Rpm.Security
public import Proof.Rpm.Bridge

@[expose] public section

/-!
# The proofs' bound in units of `2^-144`

The security proof bounds the adaptive-range pruned game by `Pruned.rpmBoundAdapt q`
(`leanXMSS.Pruned.adaptive_rpm_security`): the model's `(2q + ownModelSlack) · 2^-144`, the
verification's seed guesses `verifyHashCalls / 2^256`, the pruned Merkle hits
`(q + verifyHashCalls) / 2^288`, and the sponge term `Q² / 2^509` of the game's permutation calls
`Q ≤ q + 2^100`. Below `2^143` calls the last three terms are below `2^-144`
(`Pruned.rpmBoundAdapt_le_two`), and the bound is `(2q + ownModelSlack + 1) · 2^-144`: security of
`Spec.scheme` at `bits` bits whenever `ownModelSlack + 1 ≤ 112 · 2^(144 - bits)`, `112` the calls
of an accepting verification (`spec_stronglyUnforgeable_of_slack`), so at 143 bits
(`spec_stronglyUnforgeable_143`, `ownModelSlack + 1 = 224 = 112 · 2`).
-/

open ENNReal

namespace leanXMSS.Rpm

open Model Transfer Generic Security

/-- **Security of `Spec.scheme`** at `bits = 144 - k` bits, when `ownModelSlack + 1 ≤ 112 · 2^k`:
the adaptive-range pruned proofs' bound (`Pruned.adaptive_rpm_security`) through
`Pruned.rpmBoundAdapt_le_two`, the byte encoding (`Spec.encoding`) and the 112 calls of an
accepting verification. -/
theorem spec_stronglyUnforgeable_of_slack (bits k : ℕ) (hk : bits + k = 144)
    (h2 : 2 ≤ 2 ^ k) (hc : ownModelSlack + 1 ≤ 112 * 2 ^ k) :
    StronglyUnforgeable Spec.scheme {.direct, .verifier} bits := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    norm_num at h2
  refine stronglyUnforgeable_of_scaled Pruned.adaptive_rpm_security le_rfl (fun q hq ↦ ?_) h2 hc
  rw [hk]
  exact Pruned.rpmBoundAdapt_le_two q (hq.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- **Security of `Spec.scheme` at 143 bits** (adaptive range choice):
`ownModelSlack + 1 = 224 ≤ 112 · 2`. -/
theorem spec_stronglyUnforgeable_143 :
    StronglyUnforgeable Spec.scheme {.direct, .verifier} 143 :=
  spec_stronglyUnforgeable_of_slack 143 1 rfl (by norm_num) (by rw [ownModelSlack_eq]; norm_num)

end leanXMSS.Rpm

end
