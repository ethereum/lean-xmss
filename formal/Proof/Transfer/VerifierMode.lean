module

public import Proof.Transfer.CountingModes

@[expose] public section

/-!
# The mode that counts the adversary's calls and the verification

In the counting mode `{direct, verifier}` the verification of the adversary's output is charged to
its bound `q`. An accepting verification makes at least `V` calls of `π` (`AcceptCost`), so on a run
that the adversary wins its own calls are at most `q - V`: the adversary cut to `q - V` calls wins as
often, and security with bounds on every path and a slack of at most `V` gives security in this mode
(`stronglyUnforgeable_directVerifier`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Model

open Transfer

variable {Seed PK SK Index M Sig : Type}

/-- An accepting verification makes at least `V` calls of `π`, under every fixed permutation. -/
def AcceptCost (scheme : SignatureScheme Seed PK SK Index M Sig) (V : ℕ) : Prop :=
  ∀ (σ : Equiv.Perm KeccakState) (pk : PK) (index : Index) (message : M) (signature : Sig),
    ∀ out ∈ support (simulateQ (permutationImpl σ)
        (withQueryCost permutationCallCost (scheme.verify pk index message signature))),
      out.1 = true → V ≤ out.2

variable [DecidableEq Index] [DecidableEq M] [DecidableEq Sig]

/-- Under a fixed permutation, a run of the counted game that the adversary wins counts at least `V`
calls of the verifier. -/
theorem le_verifier_of_win {scheme : SignatureScheme Seed PK SK Index M Sig} {V : ℕ}
    (hV : AcceptCost scheme V) (σ : Equiv.Perm KeccakState) (adversary : PK →
      OracleComp (RandomPermutationOracles + SigningOracle Index M Sig) (Index × M × Sig))
    (r : Bool × QueryCounts)
    (hr : r ∈ support (simulateQ (permutationImpl σ) (forgeryGame scheme adversary)))
    (hw : r.1 = true) : V ≤ r.2 .verifier := by
  rw [countedGame_eq] at hr
  simp only [countedTail, simulateQ_bind, simulateQ_pure, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at hr
  obtain ⟨seed, -, keys, -, z, -, v, hv, rfl⟩ := hr
  have hacc : v.1 = true := by
    simp only [Bool.and_eq_true] at hw
    exact hw.1.1
  have := hV σ _ _ _ _ v hv hacc
  simp only [QueryCounts.single, Pi.add_apply, Pi.single_eq_same]
  omega

/-- Security with bounds on every path and a slack of at most the cost of an accepting verification
gives security in the mode that counts the adversary's own calls and the verification: on a run that
the adversary wins within `q`, the verification takes `V` of the `q`, so the adversary cut to
`q - V` calls wins as often. -/
theorem stronglyUnforgeable_directVerifier {scheme : SignatureScheme Seed PK SK Index M Sig}
    {slack securityBits V : ℕ}
    (h : StronglyUnforgeableOnPaths scheme slack securityBits)
    (hV : AcceptCost scheme V) (hslack : slack ≤ V) :
    StronglyUnforgeable scheme {.direct, .verifier} securityBits := by
  intro q _ adversary hq
  have hq' := (OracleComp.prEvent_eq_one_iff _ _).mp hq
  have hsum : ∀ r : Bool × QueryCounts,
      ∑ kind ∈ ({.direct, .verifier} : Finset QueryKind), r.2 kind =
        r.2 .direct + r.2 .verifier := fun r ↦ Finset.sum_pair (by decide)
  have hadv : advantage scheme adversary =
      Pr{let r ← runWithRandomPermutation (forgeryGame scheme adversary)}[
        r.1 = true ∧ r.2 .direct + r.2 .verifier ≤ q] :=
    prEvent_congr_of_support _ _ _ fun r hr ↦ ⟨fun hw ↦ ⟨hw, hsum r ▸ hq' r hr⟩, And.left⟩
  rw [hadv]
  by_cases hVq : V ≤ q
  · calc
      _ ≤ Pr{let b ← runWithRandomPermutation (Transfer.SufCma.forgeryGame scheme.toSufCma
            fun pk ↦ truncate Transfer.SufCma.adversaryPermutationCost (adversary pk) (q - V))}[
              b = true] :=
        prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦
          (prEvent_mono_of_support _ _ _ fun r hr hw ↦ by
            have := le_verifier_of_win hV σ adversary r hr hw.1
            exact ⟨hw.1, by omega⟩).trans
            (prEvent_countedGame_le_truncate σ scheme adversary (q - V))
      _ ≤ (((q - V : ℕ) : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ securityBits :=
        h (q - V) _ fun pk ↦ truncate_cost _ _ _
      _ ≤ (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ securityBits := by
        gcongr ?_ * _
        exact_mod_cast (by omega : q - V + slack ≤ q)
  · refine le_trans (prEvent_runWithRandomPermutation_le _ (forgeryGame scheme adversary) _
      (fun _ ↦ False) fun σ ↦ prEvent_mono_of_support _ _ _ fun r hr hw ↦ ?_) (le_trans ?_ bot_le)
    · have := le_verifier_of_win hV σ adversary r hr hw.1
      omega
    · exact (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ ↦ id).le

end leanXMSS.Model

end
