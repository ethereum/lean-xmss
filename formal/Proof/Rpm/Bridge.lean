module

public import Proof.Rom.Security
public import Proof.Rpm.Cost

section

@[expose] public section

/-!
# leanXMSS in the random-permutation model

The ROM theorem at the adversary's own count (`Bridge.leanXMSS_security`: at most `q` calls of
either hash by the adversary itself and `lifetime` signing requests, success at most
`Bridge.romAdversaryBound q`) is `leanXMSS.Transfer.RomBoundAdv` for the hash-query scheme
(`romBoundAdv`), and moves to the random-permutation model by
`leanXMSS.Transfer.advantageAtMost_of_romBoundAdv`, which adds the sponges' indifferentiability term
`Q² / 2^509` for the game's worst-case permutation calls `Q` (key generation, the signer and the
verifier's from `leanXMSS.Generic.Cost`).
-/
open OracleComp OracleSpec ENNReal leanXMSS.Model leanXMSS.Transfer leanXMSS.Transfer.SufCma

attribute [local instance] leanXMSS.Generic.fullTree

namespace leanXMSS.Security

/- A weight bound of a concrete game must not be unfolded: it recurses through the whole game. -/
attribute [local irreducible] leanXMSS.Transfer.QueryCostAtMost

/-- A bound on a `0/1` weight is a bound on the number of queries it counts. -/
theorem isQueryBoundP_of_costAtMost {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (p : ι → Prop) [DecidablePred p] (w : ι → ℕ) (hw : ∀ t, w t = if p t then 1 else 0) :
    ∀ {oa : OracleComp spec α} {n : ℕ}, leanXMSS.Transfer.QueryCostAtMost oa w n → IsQueryBoundP oa p n := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure x => intro n _; trivial
  | query_bind t k ih =>
    intro n h
    rw [isWeightBound_query_bind_iff] at h
    rw [isQueryBoundP_query_bind_iff]
    have hk := fun u ↦ ih u (h.2 u)
    rw [hw t] at h hk
    by_cases hp : p t
    · simp only [hp, ite_true] at h hk ⊢
      exact ⟨Or.inr (by omega), hk⟩
    · simp only [hp, ite_false, Nat.sub_zero, not_false_eq_true, true_or, true_and] at h hk ⊢
      exact hk

/-- **The ROM theorem at the adversary's own count, in the form of
`leanXMSS.Transfer.RomBoundAdv`.** -/
theorem romBoundAdv :
    RomBoundAdv leanXMSS.Generic.xofReadingOf.cut
      leanXMSS.Generic.RandomPermutationModel.schemeWithHash Bridge.romAdversaryBound
      leanXMSS.Generic.lifetime := by
  intro q main hq _
  exact Bridge.leanXMSS_security q ⟨main⟩
    (fun pk ↦ isQueryBoundP_of_costAtMost _ advHashCalls (by rintro ((_ | _) | _) <;> rfl) (hq pk))

open leanXMSS.Generic.Cost.KeyGenerationAndSigning leanXMSS.Generic.Cost.Verification in
/-- **The bound in the random-permutation model** at the adversary's own `q` calls of `π` and `π⁻¹`
and at most `lifetime = 2^32` signing requests: the ROM bound at own count `q`
(`Bridge.romAdversaryBound`: `(2q + ownModelSlack) / 2^160` and `verifyHashCalls / 2^256`), plus the
sponge's `Q² / 2^509` for the game's worst-case permutation calls `Q`. -/
noncomputable def rpmBound (q : Nat) : ℝ≥0∞ :=
  Bridge.romAdversaryBound q +
    ((keygenCost + (q + signCost * leanXMSS.Generic.lifetime) + verifyCost : Nat) : ℝ≥0∞) ^ 2 / 2 ^ 509

/-- **leanXMSS in the random-permutation model**: an adversary that itself makes at most `q` calls of
`π` and `π⁻¹` and at most `lifetime` signing requests forges with probability at most `rpmBound q`.
The scheme is the proofs' leanXMSS over `π` (`leanXMSS.Generic.RandomPermutationModel.sufCmaScheme`),
the hash-query scheme over `π` (`leanXMSS.Generic.RandomPermutationModel.scheme_eq`), whose key
generation, signer and verifier make at most `leanXMSS.Generic.Cost.keygenCost`, `signCost` and
`verifyCost` permutation calls. -/
theorem leanXMSS_rpm_security :
    AdvantageAtMost leanXMSS.Generic.RandomPermutationModel.sufCmaScheme leanXMSS.Generic.lifetime
      rpmBound := by
  apply leanXMSS.Generic.RandomPermutationModel.advantageAtMost_of_overPermutation
  exact advantageAtMost_of_romBoundAdv leanXMSS.Generic.keccakReading
    leanXMSS.Generic.xofReadingOf
    leanXMSS.Generic.RandomPermutationModel.schemeWithHash romBoundAdv
    (fun seed ↦ leanXMSS.Generic.RandomPermutationModel.scheme_eq ▸
      leanXMSS.Generic.Cost.sufCmaScheme_generateKeys_cost seed)
    (fun sk r ↦ leanXMSS.Generic.RandomPermutationModel.scheme_eq ▸
      leanXMSS.Generic.Cost.sufCmaScheme_sign_cost sk r)
    (fun pk f ↦ leanXMSS.Generic.RandomPermutationModel.scheme_eq ▸
      leanXMSS.Generic.Cost.sufCmaScheme_verify_cost pk f)

end leanXMSS.Security
end

end
