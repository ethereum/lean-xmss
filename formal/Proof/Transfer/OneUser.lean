module

public import Proof.Transfer.SingleUser
public import Proof.Transfer.Users

@[expose] public section

/-!
# One user: the statement's game and the one-key game

The statement's game (`Model/SufCma.lean`) with `numUsers = 1` is the one-key game of the proofs
(`Proof/Transfer/SingleUser.lean`) with the adversary that drops the user from its signing requests
and from its forgery (`oneKeyAdversary`): the two games return the same winning bit and the same
counts (`forgeryGame_one`). The one-key game puts no bound on the signing requests (a winning run
requests at most one signature per index), so one-key security is security for one user under every
bound `maxSignings` on `targetSigningRequests` (`stronglyUnforgeable_one`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Transfer

open Model

variable {Seed PK SK Index M Sig : Type}

/-! ## The adversary of the one-key game -/

/-- The queries of an adversary against one user, as queries of the one-key game: a coin or a call
of `π` or `π⁻¹` as it is, a signing request without its user. -/
def toOneKey :
    QueryImpl (RandomPermutationOracles + SigningOracle 1 Index M Sig)
      (OracleComp (RandomPermutationOracles + SingleUser.SigningOracle Index M Sig))
  | .inl t =>
      liftM ((RandomPermutationOracles + SingleUser.SigningOracle Index M Sig).query (.inl t))
  | .inr (_, index, message) =>
      liftM ((RandomPermutationOracles + SingleUser.SigningOracle Index M Sig).query
        (.inr (index, message)))

/-- The adversary of the one-key game made from an adversary against one user: the user dropped
from its signing requests and from its forgery. -/
def oneKeyAdversary (adversary : Adversary 1 PK Index M Sig) :
    PK → OracleComp (RandomPermutationOracles + SingleUser.SigningOracle Index M Sig) (M × Sig) :=
  fun pk ↦ (fun r ↦ (r.2.1, r.2.2)) <$> simulateQ toOneKey (adversary fun _ ↦ pk)

/-- An entry of the transcript without its user. -/
def oneKeyEntry (entry : (_ : Fin 1 × Index × M) × Option Sig) : (_ : Index × M) × Option Sig :=
  ⟨entry.1.2, entry.2⟩

/-! ## The adversary's phase -/

variable (scheme : SignatureScheme Seed PK SK Index M Sig)

/-- The run of an adversary against one user, with the user dropped from the transcript, is the run
of its queries in the one-key game. -/
theorem run_countedOracles_one {α : Type} (secretKeys : Fin 1 → SK)
    (oa : OracleComp (RandomPermutationOracles + SigningOracle 1 Index M Sig) α)
    (L : QueryLog (SigningOracle 1 Index M Sig)) (C : QueryCounts) :
    (fun z ↦ (z.1, z.2.1.map oneKeyEntry, z.2.2)) <$>
        (simulateQ (countedOracles scheme secretKeys) oa).run (L, C) =
      (simulateQ (SingleUser.countedOracles scheme (secretKeys 0)) (simulateQ toOneKey oa)).run
        (L.map oneKeyEntry, C) := by
  induction oa using OracleComp.inductionOn generalizing L C with
  | pure a => simp
  | query_bind t k ih =>
    rcases t with t | ⟨user, index, message⟩
    · rw [usersRun_query_bind_inl, map_bind]
      simp [SingleUser.countedOracles, toOneKey, ih]
    · obtain rfl : user = 0 := Subsingleton.elim _ _
      rw [usersRun_query_bind_inr, map_bind]
      simp only [simulateQ_bind, simulateQ_spec_query, toOneKey]
      simp [SingleUser.countedOracles, ih, oneKeyEntry]

/-! ## The two games -/

variable [DecidableEq Index] [DecidableEq M] [DecidableEq Sig]

/-- With one user, the statement's game returns the winning bit and the counts of the one-key game
with `oneKeyAdversary`. -/
theorem forgeryGame_one (adversary : Adversary 1 PK Index M Sig) :
    (fun result ↦ (result.won, result.counts)) <$> forgeryGame scheme adversary =
      SingleUser.forgeryGame scheme (oneKeyAdversary adversary) := by
  simp only [forgeryGame, SingleUser.forgeryGame, oneKeyAdversary, Fin.mOfFn_succ, Fin.mOfFn_zero,
    bind_assoc, pure_bind, map_bind]
  refine bind_congr fun seed ↦ bind_congr fun keys ↦ ?_
  have hkeys : ∀ user : Fin 1,
      (Fin.cons keys (Fin.elim0 : Fin 0 → (PK × SK) × ℕ) : Fin 1 → (PK × SK) × ℕ) user = keys :=
    fun user ↦ by rw [Fin.fin_one_eq_zero user]; rfl
  simp only [hkeys, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hrun := run_countedOracles_one scheme (fun _ ↦ keys.1.2) (adversary fun _ ↦ keys.1.1) [] 0
  rw [List.map_nil] at hrun
  rw [simulateQ_map, StateT.run_map, ← hrun]
  simp only [bind_map_left, map_pure]
  refine bind_congr fun z ↦ bind_congr fun v ↦ ?_
  have hall : ∀ e ∈ z.2.1, e.1.1 = z.1.1 := fun e _ ↦ Subsingleton.elim _ _
  have hnodup : NoIndexReused z.1.1 z.2.1 ↔ SingleUser.NoIndexReused (z.2.1.map oneKeyEntry) := by
    rw [NoIndexReused, SingleUser.NoIndexReused,
      List.filter_eq_self.mpr fun e he ↦ by simp [hall e he], List.map_map]
    rfl
  have hfresh : (∃ entry ∈ z.2.1, entry.1.1 = z.1.1 ∧ entry.1.2.2 = z.1.2.1 ∧
        entry.2 = some z.1.2.2) ↔
      ∃ entry ∈ z.2.1.map oneKeyEntry, entry.1.2 = z.1.2.1 ∧ entry.2 = some z.1.2.2 := by
    refine ⟨fun ⟨e, he, _, h1, h2⟩ ↦ ⟨oneKeyEntry e, List.mem_map_of_mem he, h1, h2⟩,
      fun ⟨e', he', h1, h2⟩ ↦ ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    exact ⟨e, he, hall e he, h1, h2⟩
  have hcount : z.2.1.countP (fun entry ↦ entry.1.1 = z.1.1) = (z.2.1.map oneKeyEntry).length := by
    rw [List.length_map, List.countP_eq_length.mpr fun e he ↦ by simp [hall e he]]
  simp only [hcount, hnodup, hfresh]

/-- A computation of the model run after a map. -/
theorem runWithRandomPermutation_map {α β : Type} (f : α → β)
    (game : OracleComp RandomPermutationOracles α) :
    runWithRandomPermutation (f <$> game) = f <$> runWithRandomPermutation game := by
  simp [runWithRandomPermutation]

/-- Security in the one-key game is security for one user, under every bound `maxSignings` on the
signing requests for the user of the forgery. -/
theorem stronglyUnforgeable_one {maxSignings : ℕ} {mode : Finset QueryKind} {securityBits : ℕ}
    (h : SingleUser.StronglyUnforgeable scheme mode securityBits) :
    StronglyUnforgeable scheme 1 maxSignings mode securityBits := by
  intro numUsers hlow hhigh q hq adversary
  obtain rfl : numUsers = 1 := le_antisymm hhigh hlow
  refine le_trans ?_ (h q hq (oneKeyAdversary adversary))
  rw [SingleUser.advantage, ← forgeryGame_one, runWithRandomPermutation_map, prEvent_map, advantage]
  exact prEvent_mono_of_support _ _ _ fun r _ hwin ↦ ⟨hwin.1, hwin.2.1⟩

end leanXMSS.Transfer

end
