module

public import Model.SufCma

@[expose] public section

/-!
# The game of the statement for many users, unfolded

The game of the statement (`Model/SufCma.lean`) in three steps: the keys of the users, each with the
count of its calls of `π` (`userKeys`), the adversary's phase, and the rest of the game
(`usersTail`). `usersGame` is these steps in turn, with the user of the forgery next to the result
(`forgeryGame_eq_users`). The adversary's phase is unfolded a query at a time
(`usersRun_query_bind_inl`, `usersRun_query_bind_inr`).
-/

open OracleComp OracleSpec

namespace leanXMSS.Transfer

open Model

variable {Seed PK SK Index M Sig : Type}

/-- `Fin.mOfFn` commutes with a simulation. -/
theorem simulateQ_mOfFn {ι : Type} {spec : OracleSpec.{0, 0} ι} {m : Type → Type} [Monad m]
    [LawfulMonad m] (impl : QueryImpl spec m) {α : Type} :
    ∀ (n : ℕ) (g : Fin n → OracleComp spec α),
      simulateQ impl (Fin.mOfFn n g) = Fin.mOfFn n fun j ↦ simulateQ impl (g j)
  | 0, _ => by simp [Fin.mOfFn_zero]
  | n + 1, g => by
    simp only [Fin.mOfFn_succ, simulateQ_bind, simulateQ_pure, simulateQ_mOfFn impl n]

variable (scheme : SignatureScheme Seed PK SK Index M Sig)

/-! ## The counted run of the adversary -/

/-- A call of `π` or `π⁻¹`, or a coin, in the counted run: passed on and counted as `direct`. -/
theorem usersRun_query_bind_inl {numUsers : ℕ} {α : Type} (secretKeys : Fin numUsers → SK)
    (t : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range t →
      OracleComp (RandomPermutationOracles + SigningOracle numUsers Index M Sig) α)
    (L : QueryLog (SigningOracle numUsers Index M Sig)) (C : QueryCounts) :
    (simulateQ (countedOracles scheme secretKeys)
      (liftM ((RandomPermutationOracles + SigningOracle numUsers Index M Sig).query (.inl t)) >>=
        k)).run (L, C) =
      liftM (RandomPermutationOracles.query t) >>= fun u ↦
        (simulateQ (countedOracles scheme secretKeys) (k u)).run
          (L, C + QueryCounts.single .direct (permutationCallCost t)) := by
  simp [countedOracles]

/-- A signing request in the counted run: signed under the user's key at the index, logged and
counted. -/
theorem usersRun_query_bind_inr {numUsers : ℕ} {α : Type} (secretKeys : Fin numUsers → SK)
    (user : Fin numUsers) (index : Index) (message : M)
    (k : Option Sig → OracleComp (RandomPermutationOracles + SigningOracle numUsers Index M Sig) α)
    (L : QueryLog (SigningOracle numUsers Index M Sig)) (C : QueryCounts) :
    (simulateQ (countedOracles scheme secretKeys)
      (liftM ((RandomPermutationOracles + SigningOracle numUsers Index M Sig).query
        (.inr (user, index, message))) >>= k)).run (L, C) =
      withQueryCost permutationCallCost (scheme.sign (secretKeys user) index message) >>= fun r ↦
        (simulateQ (countedOracles scheme secretKeys) (k r.1)).run
          (L ++ [⟨(user, index, message), r.1⟩],
            C + QueryCounts.single .signingRequests 1 + QueryCounts.single .signer r.2) := by
  simp [countedOracles]

/-! ## The game, unfolded -/

/-- Each new log entry adds one to `signingRequests`. The game accounts for the target,
key generation and verification outside the adversary's phase. -/
theorem usersRun_counts {n : ℕ}
    (secretKeys : Fin n → SK) {α : Type}
    (oa : OracleComp (RandomPermutationOracles + SigningOracle n Index M Sig) α)
    (L : QueryLog (SigningOracle n Index M Sig)) (C : QueryCounts)
    (z : α × (QueryLog (SigningOracle n Index M Sig) × QueryCounts))
    (hz : z ∈ support ((simulateQ (countedOracles scheme secretKeys) oa).run (L, C))) :
    z.2.2 .signingRequests + L.length = C .signingRequests + z.2.1.length ∧
      z.2.2 .targetSigningRequests = C .targetSigningRequests ∧
      z.2.2 .keygen = C .keygen ∧ z.2.2 .verifier = C .verifier := by
  induction oa using OracleComp.inductionOn generalizing L C with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, rfl, rfl, rfl⟩
  | query_bind t k ih =>
    rcases t with t | ⟨u, idx, m⟩
    · rw [usersRun_query_bind_inl, mem_support_bind_iff] at hz
      obtain ⟨a, -, hz⟩ := hz
      simpa [QueryCounts.single] using ih a _ _ hz
    · rw [usersRun_query_bind_inr, mem_support_bind_iff] at hz
      obtain ⟨a, -, hz⟩ := hz
      have h := ih a.1 _ _ hz
      simp [QueryCounts.single] at h
      exact ⟨by omega, h.2⟩

/-- The keys of one user in the game: a seed, and key generation with its calls of `π` counted. -/
noncomputable def userKeys : OracleComp RandomPermutationOracles ((PK × SK) × ℕ) := do
  let seed ← liftM scheme.sampleSeed
  withQueryCost permutationCallCost (scheme.generateKeys seed)

/-- The game of the statement after the adversary's phase, unfolded, with the user of the forgery
next to the result. -/
noncomputable def usersTail [DecidableEq Index] [DecidableEq M] [DecidableEq Sig] {n : ℕ}
    (keys : Fin n → (PK × SK) × ℕ)
    (z : (Fin n × M × Sig) × (QueryLog (SigningOracle n Index M Sig) × QueryCounts)) :
    OracleComp RandomPermutationOracles (GameResult × Fin n) :=
  withQueryCost permutationCallCost (scheme.verify (keys z.1.1).1.1 z.1.2.1 z.1.2.2) >>= fun v ↦
    pure ({ won := v.1 && decide (NoIndexReused z.1.1 z.2.1) &&
              decide (¬∃ entry ∈ z.2.1, entry.1.1 = z.1.1 ∧ entry.1.2.2 = z.1.2.1 ∧
                entry.2 = some z.1.2.2)
            counts := z.2.2 + QueryCounts.single .keygen (∑ user, (keys user).2) +
              QueryCounts.single .targetSigningRequests (z.2.1.countP fun entry ↦ entry.1.1 = z.1.1) +
              QueryCounts.single .verifier v.2 }, z.1.1)

/-- The game of the statement, unfolded, with the user of the forgery next to the result. -/
noncomputable def usersGame [DecidableEq Index] [DecidableEq M] [DecidableEq Sig] {n : ℕ}
    (adversary : Adversary n PK Index M Sig) :
    OracleComp RandomPermutationOracles (GameResult × Fin n) :=
  Fin.mOfFn n (fun _ ↦ userKeys scheme) >>= fun keys ↦
    (simulateQ (countedOracles scheme fun user ↦ (keys user).1.2)
      (adversary fun user ↦ (keys user).1.1)).run ([], 0) >>= usersTail scheme keys

theorem forgeryGame_eq_users [DecidableEq Index] [DecidableEq M] [DecidableEq Sig] {n : ℕ}
    (adversary : Adversary n PK Index M Sig) :
    forgeryGame scheme adversary = Prod.fst <$> usersGame scheme adversary := by
  simp only [usersGame, usersTail, map_bind, map_pure]
  rfl

end leanXMSS.Transfer

end
