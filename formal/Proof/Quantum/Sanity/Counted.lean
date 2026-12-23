module

public import Proof.Transfer.Users

/-! # The counted run of a classical adversary

A run from a transcript `L` and counts `C` is the run from `([], 0)` with `L` prepended and `C`
added. The counters that change during this phase are described by `Transfer.usersRun_counts`. -/

@[expose] public section

open OracleComp OracleSpec

namespace leanXMSS.QuantumSanity

open Model Transfer

variable {Seed PK SK Index M Sig : Type} (scheme : SignatureScheme Seed PK SK Index M Sig)

/-- A run from `(L, C)` is the run from `([], 0)` with `L` prepended to the transcript and `C`
added to the counts. -/
theorem run_countedOracles_shift {numUsers : ℕ} {α : Type} (secretKeys : Fin numUsers → SK)
    (oa : OracleComp (RandomPermutationOracles + SigningOracle numUsers Index M Sig) α)
    (L : QueryLog (SigningOracle numUsers Index M Sig)) (C : QueryCounts) :
    (simulateQ (countedOracles scheme secretKeys) oa).run (L, C) =
      (fun z ↦ (z.1, L ++ z.2.1, C + z.2.2)) <$>
        (simulateQ (countedOracles scheme secretKeys) oa).run ([], 0) := by
  induction oa using OracleComp.inductionOn generalizing L C with
  | pure a => simp
  | query_bind t k ih =>
    rcases t with t | ⟨user, index, message⟩
    · rw [usersRun_query_bind_inl, usersRun_query_bind_inl, map_bind]
      refine bind_congr fun u ↦ ?_
      rw [ih u L]
      conv_rhs => rw [ih u []]
      rw [Functor.map_map]
      congr 1
      funext z
      simp [add_assoc]
    · rw [usersRun_query_bind_inr, usersRun_query_bind_inr, map_bind]
      refine bind_congr fun r ↦ ?_
      rw [ih r.1 (L ++ _)]
      conv_rhs => rw [ih r.1 ([] ++ _)]
      rw [Functor.map_map]
      congr 1
      funext z
      simp [add_assoc]

end leanXMSS.QuantumSanity
