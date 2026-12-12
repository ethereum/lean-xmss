module

public import Model.Costs
public import Proof.Spec.CountSign
public import Proof.Spec.CountVerify

@[expose] public section

/-!
# The costs of the honest parties

The worst-case calls of `π` of the scheme of `Scheme/Spec.lean` (`costsAtMost`): key generation
`237 · 2^32`, a verification 112. An accepting verification makes exactly 112 calls, whatever `π`
answers (`verify_accept_calls_eq`), so at least 112 under any answers of the oracles
(`verify_accept_calls`). Signing takes at most `signFixed = 242,845` calls plus one per search
attempt, with equality on success (`runs_signTries`).

Every bound holds on every run, whatever `π` answers: on the support of the computation counted by
`withQueryCost`, which contains the support of any of its simulations.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Spec

open Model Calls

namespace Calls

/-- An event that no output of `oa` has, whatever `π` answers, has probability zero in the model. -/
theorem prEvent_run_eq_zero {α : Type} (oa : Perm α) (p : α → Prop)
    (h : ∀ a ∈ support oa, ¬ p a) : Pr{let a ← runWithRandomPermutation oa}[p a] = 0 :=
  prEvent_eq_zero_of_forall_mem_support _ _ fun a ha ↦
    h a (support_simulateQ_run'_subset lazyRandomPermutationOracles oa [] ha)

theorem runWithRandomPermutation_map {α β : Type} (f : α → β) (oa : Perm α) :
    runWithRandomPermutation (f <$> oa) = f <$> runWithRandomPermutation oa := by
  simp [runWithRandomPermutation, simulateQ_map]

/-- Key generation returns a well-formed secret key, whatever `π` answers. -/
theorem wellFormed_of_mem_support {seed : Vector UInt8 32} {keys : Bytes × SecretKey}
    (h : keys ∈ support (scheme.generateKeys seed)) : keys.2.WellFormed := by
  obtain ⟨n, hn⟩ := exists_mem_support_withQueryCost permutationCallCost h
  exact (runs_keygen seed.toList (by simp) _ hn).1

end Calls

/-- The honest parties' worst case: key generation makes at most `237 · 2^32` calls of `π` and a
verification at most 112. -/
theorem costsAtMost : CostsAtMost scheme 1_017_907_249_152 112 := by
  refine ⟨fun seed ↦ ?_, fun pk e m sig ↦ ?_⟩
  · refine prEvent_run_eq_zero _ _ fun out hout ↦ ?_
    rw [(runs_keygen seed.toList (by simp) out hout).2, keygenCalls_eq]
    exact lt_irrefl _
  · refine prEvent_run_eq_zero _ _ fun out hout ↦ ?_
    have := (runs_verify pk e m.toList sig out hout).1
    rw [verifyCalls_eq] at this
    exact Nat.not_lt.mpr this

/-! ### Accepting verifications -/

/-- An accepting verification makes exactly 112 calls of `π`, whatever `π` answers: the digits, the
69 steps to the chain ends from digits of sum `T`, the 10 calls of the leaf and the 32 nodes. -/
theorem verify_accept_calls_eq (pk : Bytes) (index : Fin (2 ^ H)) (message : Vector UInt8 MSG_LEN)
    (signature : Bytes) :
    ∀ out ∈ support (withQueryCost permutationCallCost (scheme.verify pk index message signature)),
      out.1 = true → out.2 = 112 :=
  fun out hout hacc ↦ ((runs_verify _ _ _ _ out hout).2 hacc).trans verifyCalls_eq

/-- Under any answers of the oracles (a fixed permutation, say), an accepting verification makes at
least 112 calls of `π`. -/
theorem verify_accept_calls (impl : QueryImpl RandomPermutationOracles ProbComp) (pk : Bytes)
    (index : Fin (2 ^ H)) (message : Vector UInt8 MSG_LEN) (signature : Bytes) :
    ∀ out ∈ support (simulateQ impl
        (withQueryCost permutationCallCost (scheme.verify pk index message signature))),
      out.1 = true → 112 ≤ out.2 :=
  fun out hout hacc ↦
    (verify_accept_calls_eq pk index message signature out
      (support_simulateQ_subset impl _ hout) hacc).ge

/-! ### Signing within a number of calls -/

/-- Under a well-formed secret key, whatever `π` answers, a failed signature or one of more than
`signFixed + X` calls is a failed signature or one whose search made more than `X` attempts. -/
theorem slow_of_tries {sk : SecretKey} (hsk : sk.WellFormed) (e : ℕ) (m : Bytes) (X : ℕ) :
    ∀ out ∈ support (withQueryCost permutationCallCost (signTries sk e m)),
      (out.1.1 = none ∨ signFixed + X < out.2) → out.1.1 = none ∨ X < out.1.2 := by
  intro out hout h
  have hcalls := (runs_signTries sk hsk e m out hout).2.1
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

end leanXMSS.Spec
