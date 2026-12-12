module

public import Proof.Transfer.OneUser
public import Proof.Transfer.CountingModes

@[expose] public section

/-!
# Many users from one key, by guessing the user of the forgery

A reduction against the one-key game (`Proof/Transfer/SingleUser.lean`) guesses a user `i`, plays
the challenge key as the key of `i`, and generates the keys of the other users itself; it forwards
the signing requests for `i` and answers the others with the secret keys it holds (`guessAdversary`).
When the adversary forges for `i` within its bounds, the reduction forges within the same bounds,
provided the counting mode charges key generation and the signer whenever it charges the
adversary's own calls of `π`: the calls that the reduction makes for the other users are its own
calls, and they replace the key generation and the signer of those users. So security for one key
gives security for `numUsers` users with a loss of `numUsers` (`stronglyUnforgeable_users`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Transfer

open Model

variable {Seed PK SK Index M Sig : Type}

/-! ## Drawing keys in another order -/

/-- `Fin.mOfFn` commutes with a simulation. -/
theorem simulateQ_mOfFn {ι : Type} {spec : OracleSpec.{0, 0} ι} {m : Type → Type} [Monad m]
    [LawfulMonad m] (impl : QueryImpl spec m) {α : Type} :
    ∀ (n : ℕ) (g : Fin n → OracleComp spec α),
      simulateQ impl (Fin.mOfFn n g) = Fin.mOfFn n fun j ↦ simulateQ impl (g j)
  | 0, _ => by simp [Fin.mOfFn_zero]
  | n + 1, g => by
    simp only [Fin.mOfFn_succ, simulateQ_bind, simulateQ_pure, simulateQ_mOfFn impl n]

/-- Drawing one entry first: draw `x`, then every entry but the `i`-th, which is `h x`, is the
same in distribution as drawing every entry and taking the `i`-th as `x`. -/
theorem mOfFn_reorder {α γ : Type} (K : ProbComp α) (h : α → α) :
    ∀ (n : ℕ) (i : Fin n) (f : α → (Fin n → α) → ProbComp γ),
      (do let x ← K; let ks ← Fin.mOfFn n (fun j ↦ if j = i then pure (h x) else K); f x ks) =ᵈ
        (do let ks ← Fin.mOfFn n (fun _ ↦ K); f (ks i) (Function.update ks i (h (ks i))))
  | 0, i, _ => i.elim0
  | n + 1, i, f => by
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.mOfFn_succ, pure_bind, bind_assoc, Fin.cons_zero, Fin.update_cons_zero]
      refine EvalDistEq.bind_right _ fun x ↦ ?_
      have hrest : (fun j : Fin n ↦ if j.succ = 0 then pure (h x) else K) = fun _ ↦ K :=
        funext fun j ↦ by simp [Fin.succ_ne_zero]
      rw [hrest]
      exact EvalDistEq.refl _
    | succ i =>
      simp only [Fin.mOfFn_succ, bind_assoc, pure_bind, (Fin.succ_ne_zero i).symm, ↓reduceIte,
        Fin.succ_inj, Fin.cons_succ]
      refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun a ↦ ?_)
      refine (mOfFn_reorder K h n i fun x ks ↦ f x (Fin.cons a ks)).trans ?_
      simp only [Fin.cons_update]
      exact EvalDistEq.refl _

/-! ## Counting the calls of a computation that reports its own -/

/-- A computation that returns its own count of calls of `π`: counting its calls again gives the
same count. -/
def SelfCounted {α : Type} (X : OracleComp RandomPermutationOracles (α × ℕ)) : Prop :=
  withQueryCost permutationCallCost X = (fun r ↦ (r, r.2)) <$> X

theorem selfCounted_withQueryCost {α : Type} (X : OracleComp RandomPermutationOracles α) :
    SelfCounted (withQueryCost permutationCallCost X) := by
  unfold SelfCounted
  induction X using OracleComp.inductionOn with
  | pure a => simp [Spec.Calls.withQueryCost_pure]
  | query_bind t k ih =>
    rw [Spec.Calls.withQueryCost_query_bind, Spec.Calls.withQueryCost_query_bind]
    simp only [map_bind]
    refine bind_congr fun u ↦ ?_
    rw [Spec.Calls.withQueryCost_bind, ih u]
    simp [Spec.Calls.withQueryCost_pure]

/-- Coins cost no call of `π`. -/
theorem withQueryCost_liftM_probComp {α : Type} (p : ProbComp α) :
    withQueryCost permutationCallCost (liftM p : OracleComp RandomPermutationOracles α) =
      (fun a ↦ (a, 0)) <$> (liftM p : OracleComp RandomPermutationOracles α) := by
  change withQueryCost permutationCallCost (OracleComp.liftComp p RandomPermutationOracles) =
    (fun a ↦ (a, 0)) <$> OracleComp.liftComp p RandomPermutationOracles
  induction p using OracleComp.inductionOn with
  | pure a => simp [Spec.Calls.withQueryCost_pure]
  | query_bind n k ih =>
    rw [OracleComp.liftComp_bind, OracleComp.liftComp_query]
    simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
    change withQueryCost permutationCallCost
        (liftM (RandomPermutationOracles.query (.inl n)) >>= fun u ↦
          OracleComp.liftComp (k u) RandomPermutationOracles) =
      (fun a ↦ (a, 0)) <$> (liftM (RandomPermutationOracles.query (.inl n)) >>= fun u ↦
          OracleComp.liftComp (k u) RandomPermutationOracles)
    rw [Spec.Calls.withQueryCost_query_bind]
    simp only [ih, map_bind]
    refine bind_congr fun u ↦ ?_
    simp [permutationCallCost]

theorem selfCounted_bind {α β : Type} (p : ProbComp α)
    (Y : α → OracleComp RandomPermutationOracles (β × ℕ)) (hY : ∀ a, SelfCounted (Y a)) :
    SelfCounted ((liftM p : OracleComp RandomPermutationOracles α) >>= Y) := by
  unfold SelfCounted at hY ⊢
  rw [Spec.Calls.withQueryCost_bind, withQueryCost_liftM_probComp]
  simp [hY, map_bind]

theorem selfCounted_pure {α : Type} (a : α) :
    SelfCounted (pure (a, 0) : OracleComp RandomPermutationOracles (α × ℕ)) := by
  simp [SelfCounted, Spec.Calls.withQueryCost_pure]

/-- Counting the calls of keys that report their own counts sums the counts. -/
theorem withQueryCost_mOfFn {α : Type} :
    ∀ (n : ℕ) (g : Fin n → OracleComp RandomPermutationOracles (α × ℕ)),
      (∀ j, SelfCounted (g j)) →
      withQueryCost permutationCallCost (Fin.mOfFn n g) =
        (fun ks ↦ (ks, ∑ j, (ks j).2)) <$> Fin.mOfFn n g
  | 0, g, _ => by simp [Fin.mOfFn_zero, Spec.Calls.withQueryCost_pure]
  | n + 1, g, hg => by
    rw [Fin.mOfFn_succ, Spec.Calls.withQueryCost_bind, hg 0]
    simp only [map_bind, bind_map_left]
    refine bind_congr fun a ↦ ?_
    rw [Spec.Calls.withQueryCost_bind, withQueryCost_mOfFn n _ fun j ↦ hg j.succ]
    simp [Spec.Calls.withQueryCost_pure, Fin.sum_univ_succ]

/-! ## The reduction -/

variable (scheme : SignatureScheme Seed PK SK Index M Sig)

/-- The keys of one user in the game: a seed, and key generation with its calls of `π` counted. -/
noncomputable def userKeys : OracleComp RandomPermutationOracles ((PK × SK) × ℕ) := do
  let seed ← liftM scheme.sampleSeed
  withQueryCost permutationCallCost (scheme.generateKeys seed)

theorem selfCounted_userKeys : SelfCounted (userKeys scheme) :=
  selfCounted_bind _ _ fun _ ↦ selfCounted_withQueryCost _

/-- The oracles of the one-key game. -/
abbrev OneKeyOracles (Index M Sig : Type) := RandomPermutationOracles + SigningOracle Index M Sig

/-- A computation of the model as one of the one-key game: its coins and calls of `π` and `π⁻¹`
passed on. -/
def liftInl : QueryImpl RandomPermutationOracles (OracleComp (OneKeyOracles Index M Sig)) :=
  fun t ↦ liftM ((OneKeyOracles Index M Sig).query (.inl t))

/-- The reduction's answers to the adversary's queries: a coin or a call of `π` or `π⁻¹` passed on,
a signing request for the guessed user `i` passed on to the one-key game, a signing request for
another user answered by the signer with that user's secret key. -/
noncomputable def guessOracles {n : ℕ} (i : Fin n) (secretKeys : Fin n → Option SK) :
    QueryImpl (RandomPermutationOracles + MultiUserSigningOracle n Index M Sig)
      (OracleComp (OneKeyOracles Index M Sig))
  | .inl t => liftM ((OneKeyOracles Index M Sig).query (.inl t))
  | .inr (user, index, message) =>
      if user = i then liftM ((OneKeyOracles Index M Sig).query (.inr (index, message)))
      else match secretKeys user with
        | some sk => simulateQ liftInl (scheme.sign sk index message)
        | none => pure none

/-- The guessed user's secret key is not used. -/
theorem guessOracles_congr {n : ℕ} (i : Fin n) {secretKeys secretKeys' : Fin n → Option SK}
    (h : ∀ j, j ≠ i → secretKeys j = secretKeys' j) :
    guessOracles (Index := Index) (M := M) (Sig := Sig) scheme i secretKeys =
      guessOracles scheme i secretKeys' := by
  funext t
  rcases t with t | ⟨user, index, message⟩
  · rfl
  · by_cases hu : user = i
    · simp [guessOracles, hu]
    · simp [guessOracles, hu, h user hu]

/-- The keys of the reduction: the challenge public key `pk` for the guessed user `i`, with no
secret key and no calls, and generated keys for the other users. -/
noncomputable def guessKeys {n : ℕ} (i : Fin n) (pk : PK) :
    OracleComp RandomPermutationOracles (Fin n → (PK × Option SK) × ℕ) :=
  Fin.mOfFn n fun j ↦ if j = i then pure ((pk, none), 0)
    else (fun r ↦ ((r.1.1, some r.1.2), r.2)) <$> userKeys scheme

/-- The reduction that guesses the user `i`: it generates the keys of the other users, runs the
adversary with the challenge public key as the key of `i` and with `guessOracles`, and returns the
index, message and signature of the adversary's forgery. -/
noncomputable def guessAdversary {n : ℕ} (adversary : Adversary n PK Index M Sig)
    (i : Fin n) (pk : PK) : OracleComp (OneKeyOracles Index M Sig) (Index × M × Sig) := do
  let keys ← simulateQ liftInl (guessKeys scheme i pk)
  let r ← simulateQ (guessOracles scheme i fun j ↦ (keys j).1.2) (adversary fun j ↦ (keys j).1.1)
  return r.2

/-! ## The runs of the two games -/

/-- A computation of the model inside the one-key game: its calls are counted as `direct`. -/
theorem countedRun_liftInl {α β : Type} (sk : SK) (X : OracleComp RandomPermutationOracles α)
    (f : α → OracleComp (OneKeyOracles Index M Sig) β)
    (L : QueryLog (SigningOracle Index M Sig)) (C : QueryCounts) :
    (simulateQ (SingleUser.countedOracles scheme sk) (simulateQ liftInl X >>= f)).run (L, C) =
      withQueryCost permutationCallCost X >>= fun r ↦
        (simulateQ (SingleUser.countedOracles scheme sk) (f r.1)).run
          (L, C + QueryCounts.single .direct r.2) := by
  induction X using OracleComp.inductionOn generalizing C with
  | pure a => simp [Spec.Calls.withQueryCost_pure, QueryCounts.single]
  | query_bind t k ih =>
    have h1 : simulateQ (liftInl (Index := Index) (M := M) (Sig := Sig))
        (liftM (RandomPermutationOracles.query t) >>= k) =
          liftM ((OneKeyOracles Index M Sig).query (.inl t)) >>= fun u ↦
            simulateQ liftInl (k u) := by
      rw [simulateQ_bind, simulateQ_spec_query]; rfl
    rw [h1, bind_assoc, Spec.Calls.withQueryCost_query_bind, countedRun_query_bind_inl]
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun u ↦ ?_
    rw [ih]
    refine bind_congr fun r ↦ ?_
    simp only [QueryCounts.single, add_assoc, ← Pi.single_add]

/-- The game of the statement after the adversary's phase, unfolded, with the user of the forgery
next to the result. -/
noncomputable def usersTail [DecidableEq Index] [DecidableEq M] [DecidableEq Sig] {n : ℕ}
    (keys : Fin n → (PK × SK) × ℕ)
    (z : (Fin n × Index × M × Sig) ×
      (QueryLog (MultiUserSigningOracle n Index M Sig) × QueryCounts)) :
    OracleComp RandomPermutationOracles (GameResult × Fin n) :=
  withQueryCost permutationCallCost (scheme.verify (keys z.1.1).1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2) >>=
    fun v ↦ pure ({
      won := v.1 && decide (NoTargetIndexReused z.1.1 z.2.1) &&
        decide (¬∃ entry ∈ z.2.1, entry.1 = (z.1.1, z.1.2.1, z.1.2.2.1) ∧ entry.2 = some z.1.2.2.2)
      counts := z.2.2 + QueryCounts.single .keygen (∑ user, (keys user).2) +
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

/-! ## The adversary's phase, under a fixed permutation -/

theorem guessRun_inl {n : ℕ} (i : Fin n) (secretKeys : Fin n → Option SK) {α : Type}
    (t : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range t →
      OracleComp (RandomPermutationOracles + MultiUserSigningOracle n Index M Sig) α) :
    simulateQ (guessOracles scheme i secretKeys)
        (liftM ((RandomPermutationOracles + MultiUserSigningOracle n Index M Sig).query
          (.inl t)) >>= k) =
      liftM ((OneKeyOracles Index M Sig).query (.inl t)) >>= fun u ↦
        simulateQ (guessOracles scheme i secretKeys) (k u) := by
  rw [simulateQ_bind, simulateQ_spec_query]; rfl

theorem guessRun_guessed {n : ℕ} (i : Fin n) (secretKeys : Fin n → Option SK) {α : Type}
    (index : Index) (m : M)
    (k : Option Sig →
      OracleComp (RandomPermutationOracles + MultiUserSigningOracle n Index M Sig) α) :
    simulateQ (guessOracles scheme i secretKeys)
        (liftM ((RandomPermutationOracles + MultiUserSigningOracle n Index M Sig).query
          (.inr (i, index, m))) >>= k) =
      liftM ((OneKeyOracles Index M Sig).query (.inr (index, m))) >>= fun a ↦
        simulateQ (guessOracles scheme i secretKeys) (k a) := by
  rw [simulateQ_bind, simulateQ_spec_query]
  simp [guessOracles]

theorem guessRun_other {n : ℕ} (i : Fin n) (secretKeys : Fin n → SK) {α : Type} (j : Fin n)
    (hj : j ≠ i) (index : Index) (m : M)
    (k : Option Sig →
      OracleComp (RandomPermutationOracles + MultiUserSigningOracle n Index M Sig) α) :
    simulateQ (guessOracles scheme i (fun u ↦ some (secretKeys u)))
        (liftM ((RandomPermutationOracles + MultiUserSigningOracle n Index M Sig).query
          (.inr (j, index, m))) >>= k) =
      simulateQ liftInl (scheme.sign (secretKeys j) index m) >>= fun a ↦
        simulateQ (guessOracles scheme i (fun u ↦ some (secretKeys u))) (k a) := by
  rw [simulateQ_bind, simulateQ_spec_query]
  simp [guessOracles, hj]

section Phase

variable (σ : Equiv.Perm KeccakState)

/-- The run of the adversary in the statement's game, against the run of the reduction's queries in
the one-key game: each step is the same draw on both sides, and a relation `R` between the states
that each step keeps carries a comparison of the continuations to the whole runs. -/
theorem prEvent_guessRun_le {n : ℕ} (i : Fin n) (secretKeys : Fin n → SK) {α γ β : Type}
    (R : QueryLog (MultiUserSigningOracle n Index M Sig) × QueryCounts →
      QueryLog (SigningOracle Index M Sig) × QueryCounts → Prop)
    (hdirect : ∀ s s₁ c, R s s₁ → R (s.1, s.2 + QueryCounts.single .direct c)
      (s₁.1, s₁.2 + QueryCounts.single .direct c))
    (hguessed : ∀ s s₁ (index : Index) (m : M) (a : Option Sig) c, R s s₁ →
      R (s.1 ++ [⟨(i, index, m), a⟩], s.2 + QueryCounts.single .sign 1 + QueryCounts.single .signer c)
        (s₁.1 ++ [⟨(index, m), a⟩], s₁.2 + QueryCounts.single .sign 1 + QueryCounts.single .signer c))
    (hother : ∀ s s₁ (j : Fin n) (index : Index) (m : M) (a : Option Sig) c, j ≠ i → R s s₁ →
      R (s.1 ++ [⟨(j, index, m), a⟩], s.2 + QueryCounts.single .sign 1 + QueryCounts.single .signer c)
        (s₁.1, s₁.2 + QueryCounts.single .direct c))
    (F : α × (QueryLog (MultiUserSigningOracle n Index M Sig) × QueryCounts) →
      OracleComp RandomPermutationOracles γ)
    (G : α × (QueryLog (SigningOracle Index M Sig) × QueryCounts) →
      OracleComp RandomPermutationOracles β)
    (P : γ → Prop) (Q : β → Prop)
    (hFG : ∀ x s s₁, R s s₁ → Pr{let y ← simulateQ (permutationImpl σ) (F (x, s))}[P y] ≤
      Pr{let y ← simulateQ (permutationImpl σ) (G (x, s₁))}[Q y])
    (oa : OracleComp (RandomPermutationOracles + MultiUserSigningOracle n Index M Sig) α)
    (s : QueryLog (MultiUserSigningOracle n Index M Sig) × QueryCounts)
    (s₁ : QueryLog (SigningOracle Index M Sig) × QueryCounts)
    (hs : R s s₁) :
    Pr{let y ← simulateQ (permutationImpl σ)
        ((simulateQ (countedOracles scheme secretKeys) oa).run s >>= F)}[P y] ≤
      Pr{let y ← simulateQ (permutationImpl σ)
          ((simulateQ (SingleUser.countedOracles scheme (secretKeys i))
            (simulateQ (guessOracles scheme i (fun u ↦ some (secretKeys u))) oa)).run s₁ >>= G)}[Q y] := by
  induction oa using OracleComp.inductionOn generalizing s s₁ with
  | pure a =>
    simpa using hFG a s s₁ hs
  | query_bind t k ih =>
    rcases s with ⟨L, C⟩
    rcases s₁ with ⟨L₁, C₁⟩
    rcases t with t | ⟨user, index, message⟩
    · rw [usersRun_query_bind_inl, guessRun_inl, countedRun_query_bind_inl, bind_assoc, bind_assoc,
        simulateQ_bind, simulateQ_bind]
      exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun u ↦
        ih u _ _ (hdirect (L, C) (L₁, C₁) _ hs)
    · rw [usersRun_query_bind_inr]
      by_cases hu : user = i
      · subst hu
        rw [guessRun_guessed, countedRun_query_bind_inr, bind_assoc, bind_assoc, simulateQ_bind,
          simulateQ_bind]
        exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun r ↦
          ih r.1 _ _ (hguessed (L, C) (L₁, C₁) index message r.1 r.2 hs)
      · rw [guessRun_other scheme i secretKeys user hu, countedRun_liftInl, bind_assoc, bind_assoc,
          simulateQ_bind, simulateQ_bind]
        exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun r ↦
          ih r.1 _ _ (hother (L, C) (L₁, C₁) user index message r.1 r.2 hu hs)

end Phase

/-! ## The states of the two runs -/

/-- An entry of the statement's transcript as an entry of the one-key transcript, if it is for the
guessed user `i`. -/
def guessedEntry {n : ℕ} (i : Fin n) (entry : (_ : Fin n × Index × M) × Option Sig) :
    Option ((_ : Index × M) × Option Sig) :=
  if entry.1.1 = i then some ⟨entry.1.2, entry.2⟩ else none

/-- The states of the two runs: the one-key transcript is the guessed user's part of the
statement's; the reduction's own calls of `π` are the adversary's, the signer's for the other users
and `d` more. -/
def GuessRel {n : ℕ} (i : Fin n) (d : ℕ)
    (s : QueryLog (MultiUserSigningOracle n Index M Sig) × QueryCounts)
    (s₁ : QueryLog (SigningOracle Index M Sig) × QueryCounts) : Prop :=
  s₁.1 = s.1.filterMap (guessedEntry i) ∧
    s₁.2 .sign ≤ s.2 .sign ∧ s₁.2 .signer ≤ s.2 .signer ∧
    s₁.2 .keygen = s.2 .keygen ∧ s₁.2 .verifier = s.2 .verifier ∧
    s₁.2 .direct + s₁.2 .signer = s.2 .direct + s.2 .signer + d

theorem guessRel_init {n : ℕ} (i : Fin n) (d : ℕ) :
    GuessRel (Index := Index) (M := M) (Sig := Sig) i d ([], 0)
      ([], 0 + QueryCounts.single .direct d) := by
  simp [GuessRel, QueryCounts.single]

theorem guessRel_direct {n : ℕ} (i : Fin n) (d : ℕ)
    (s : QueryLog (MultiUserSigningOracle n Index M Sig) × QueryCounts)
    (s₁ : QueryLog (SigningOracle Index M Sig) × QueryCounts) (c : ℕ) (h : GuessRel i d s s₁) :
    GuessRel i d (s.1, s.2 + QueryCounts.single .direct c)
      (s₁.1, s₁.2 + QueryCounts.single .direct c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [QueryCounts.single] <;> omega

theorem guessRel_guessed {n : ℕ} (i : Fin n) (d : ℕ)
    (s : QueryLog (MultiUserSigningOracle n Index M Sig) × QueryCounts)
    (s₁ : QueryLog (SigningOracle Index M Sig) × QueryCounts) (index : Index) (m : M)
    (a : Option Sig) (c : ℕ) (h : GuessRel i d s s₁) :
    GuessRel i d (s.1 ++ [⟨(i, index, m), a⟩], s.2 + QueryCounts.single .sign 1 + QueryCounts.single .signer c)
      (s₁.1 ++ [⟨(index, m), a⟩], s₁.2 + QueryCounts.single .sign 1 + QueryCounts.single .signer c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨by simp [h1, guessedEntry], ?_, ?_, ?_, ?_, ?_⟩ <;> simp [QueryCounts.single] <;> omega

theorem guessRel_other {n : ℕ} (i : Fin n) (d : ℕ)
    (s : QueryLog (MultiUserSigningOracle n Index M Sig) × QueryCounts)
    (s₁ : QueryLog (SigningOracle Index M Sig) × QueryCounts) (j : Fin n) (index : Index) (m : M)
    (a : Option Sig) (c : ℕ) (hj : j ≠ i) (h : GuessRel i d s s₁) :
    GuessRel i d (s.1 ++ [⟨(j, index, m), a⟩], s.2 + QueryCounts.single .sign 1 + QueryCounts.single .signer c)
      (s₁.1, s₁.2 + QueryCounts.single .direct c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨by simp [h1, guessedEntry, hj], ?_, ?_, ?_, ?_, ?_⟩ <;> simp [QueryCounts.single] <;> omega

/-- A forgery for `i` is new in the statement's transcript exactly when it is new in the one-key
transcript. -/
theorem exists_guessedEntry_iff {n : ℕ} (i : Fin n)
    (L : QueryLog (MultiUserSigningOracle n Index M Sig))
    (index : Index) (m : M) (signature : Sig) :
    (∃ entry ∈ L.filterMap (guessedEntry i), entry.1 = (index, m) ∧ entry.2 = some signature) ↔
      ∃ entry ∈ L, entry.1 = (i, index, m) ∧ entry.2 = some signature := by
  constructor
  · rintro ⟨e, he, h1, h2⟩
    obtain ⟨e', he', hee'⟩ := List.mem_filterMap.mp he
    unfold guessedEntry at hee'
    split_ifs at hee' with hi
    cases hee'
    exact ⟨e', he', Prod.ext hi h1, h2⟩
  · rintro ⟨e, he, h1, h2⟩
    refine ⟨⟨e.1.2, e.2⟩, List.mem_filterMap.mpr ⟨e, he, ?_⟩, congrArg Prod.snd h1, h2⟩
    simp [guessedEntry, congrArg Prod.fst h1]

/-- The indices requested for `i` in the statement's transcript are the indices of the one-key
transcript. -/
theorem map_index_guessedEntry {n : ℕ} (i : Fin n)
    (L : QueryLog (MultiUserSigningOracle n Index M Sig)) :
    (L.filterMap (guessedEntry i)).map (fun entry ↦ entry.1.1) =
      (L.filter fun entry ↦ entry.1.1 = i).map fun entry ↦ entry.1.2.1 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases hx : x.1.1 = i
    · simp [guessedEntry, hx, ih]
    · simp [guessedEntry, hx, ih]

/-- The work in a mode that charges key generation and the signer whenever it charges the
adversary's own calls: moving calls from key generation and the signer to `direct` does not raise
it. -/
theorem sum_mode_le {mode : Finset QueryKind}
    (hmode : QueryKind.direct ∈ mode → QueryKind.keygen ∈ mode ∧ QueryKind.signer ∈ mode)
    (A B : QueryCounts) (hsign : A .sign ≤ B .sign) (hsigner : A .signer ≤ B .signer)
    (hkeygen : A .keygen ≤ B .keygen) (hverifier : A .verifier ≤ B .verifier)
    (hsum : A .direct + A .signer + A .keygen = B .direct + B .signer + B .keygen) :
    ∑ kind ∈ mode, A kind ≤ ∑ kind ∈ mode, B kind := by
  by_cases hd : QueryKind.direct ∈ mode
  · obtain ⟨hk, hs⟩ := hmode hd
    have hk' : QueryKind.keygen ∈ mode.erase .direct := Finset.mem_erase.mpr ⟨by decide, hk⟩
    have hs' : QueryKind.signer ∈ (mode.erase .direct).erase .keygen :=
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, hs⟩⟩
    have hsplit : ∀ C : QueryCounts, ∑ kind ∈ mode, C kind = C .direct + C .keygen + C .signer +
        ∑ kind ∈ ((mode.erase .direct).erase .keygen).erase .signer, C kind := fun C ↦ by
      rw [← Finset.add_sum_erase _ _ hd, ← Finset.add_sum_erase _ _ hk',
        ← Finset.add_sum_erase _ _ hs']
      ring
    rw [hsplit A, hsplit B]
    have hrest : ∑ kind ∈ ((mode.erase .direct).erase .keygen).erase .signer, A kind ≤
        ∑ kind ∈ ((mode.erase .direct).erase .keygen).erase .signer, B kind := by
      refine Finset.sum_le_sum fun kind hkind ↦ ?_
      simp only [Finset.mem_erase] at hkind
      cases kind
      · exact hsign
      · exact absurd rfl hkind.2.2.1
      · exact absurd rfl hkind.2.1
      · exact absurd rfl hkind.1
      · exact hverifier
    omega
  · refine Finset.sum_le_sum fun kind hkind ↦ ?_
    cases kind
    · exact hsign
    · exact absurd hkind hd
    · exact hkeygen
    · exact hsigner
    · exact hverifier

/-! ## The two games -/

section Games

variable [DecidableEq Index] [DecidableEq M] [DecidableEq Sig] (σ : Equiv.Perm KeccakState)

/-- After the adversary's phase: a win of the adversary for `i` within the bounds is a win of the
reduction within the same bounds. -/
theorem prEvent_tail_le {n : ℕ} (keys : Fin n → (PK × SK) × ℕ) (i : Fin n) (d : ℕ)
    (hd : d + (keys i).2 = ∑ j, (keys j).2) {mode : Finset QueryKind}
    (hmode : QueryKind.direct ∈ mode → QueryKind.keygen ∈ mode ∧ QueryKind.signer ∈ mode)
    (q : ℕ) (x : Fin n × Index × M × Sig)
    (s : QueryLog (MultiUserSigningOracle n Index M Sig) × QueryCounts)
    (s₁ : QueryLog (SigningOracle Index M Sig) × QueryCounts) (hs : GuessRel i d s s₁) :
    Pr{let r ← simulateQ (permutationImpl σ) (usersTail scheme keys (x, s))}[
        r.1.won = true ∧ r.1.counts.work mode ≤ q ∧ r.2 = i] ≤
      Pr{let r ← simulateQ (permutationImpl σ)
          (countedTail scheme (keys i).1.1 (keys i).2 (x.2, s₁))}[
        r.1 = true ∧ (∑ kind ∈ mode, r.2 kind) ≤ q] := by
  obtain ⟨u, index, m, signature⟩ := x
  by_cases hu : u = i
  · subst hu
    simp only [usersTail, countedTail, simulateQ_bind, simulateQ_pure]
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun v ↦ ?_
    simp only [map_pure]
    have hpure : ∀ {α β : Type} {a : α} {b : β} {P : α → Prop} {Q : β → Prop},
        (P a → Q b) →
        Pr{let y ← (pure a : ProbComp α)}[P y] ≤ Pr{let y ← (pure b : ProbComp β)}[Q y] := by
      intro α β a b P Q h
      classical
      by_cases hP : P a
      · simp [hP, h hP]
      · simp [hP]
    refine hpure ?_
    rintro ⟨hw, hq, -⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
    refine ⟨?_, le_trans (sum_mode_le hmode _ _ ?_ ?_ ?_ ?_ ?_) hq⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hw ⊢
      rw [h1, exists_guessedEntry_iff]
      refine ⟨⟨hw.1.1, ?_⟩, hw.2⟩
      simpa [NoIndexReused, map_index_guessedEntry] using hw.1.2
    all_goals simp [QueryCounts.single]
    all_goals omega
  · refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun r hr ↦ ?_)) bot_le
    simp only [usersTail, simulateQ_bind, simulateQ_pure, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hr
    obtain ⟨v, -, rfl⟩ := hr
    exact fun h ↦ hu h.2.2

omit [DecidableEq Index] [DecidableEq M] [DecidableEq Sig] in
theorem selfCounted_map_userKeys :
    SelfCounted ((fun r ↦ ((r.1.1, some r.1.2), r.2)) <$> userKeys scheme) := by
  unfold SelfCounted
  rw [Spec.Calls.withQueryCost_map, selfCounted_userKeys]
  simp [Functor.map_map]

omit [DecidableEq Index] [DecidableEq M] [DecidableEq Sig] in
theorem withQueryCost_guessKeys {n : ℕ} (i : Fin n) (pk : PK) :
    withQueryCost permutationCallCost (guessKeys scheme i pk) =
      (fun ks ↦ (ks, ∑ j, (ks j).2)) <$> guessKeys scheme i pk :=
  withQueryCost_mOfFn n _ fun j ↦ by
    by_cases hj : j = i
    · simp only [hj, ↓reduceIte]; exact selfCounted_pure _
    · simp only [hj, ↓reduceIte]; exact selfCounted_map_userKeys scheme

/-- The one-key game with the reduction: the challenge key, the reduction's keys, the adversary's
phase and the tail. -/
theorem forgeryGame_guess {n : ℕ} (adversary : Adversary n PK Index M Sig) (i : Fin n) :
    SingleUser.forgeryGame scheme (guessAdversary scheme adversary i) =
      userKeys scheme >>= fun x ↦ guessKeys scheme i x.1.1 >>= fun ks ↦
        (simulateQ (SingleUser.countedOracles scheme x.1.2)
          (simulateQ (guessOracles scheme i fun j ↦ (ks j).1.2)
            (adversary fun j ↦ (ks j).1.1))).run
          ([], 0 + QueryCounts.single .direct (∑ j, (ks j).2)) >>= fun z ↦
        countedTail scheme x.1.1 x.2 (z.1.2, z.2) := by
  rw [countedGame_eq]
  simp only [userKeys, bind_assoc]
  refine bind_congr fun seed ↦ bind_congr fun x ↦ ?_
  rw [guessAdversary, countedRun_liftInl, withQueryCost_guessKeys, bind_map_left, bind_assoc]
  refine bind_congr fun ks ↦ ?_
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc,
    pure_bind]

/-- Under a fixed permutation: the adversary wins for `i` within its bounds at most as often as the
reduction that guesses `i` wins within the same bounds. -/
theorem prEvent_users_le_guess {n : ℕ} (adversary : Adversary n PK Index M Sig)
    (i : Fin n) {mode : Finset QueryKind}
    (hmode : QueryKind.direct ∈ mode → QueryKind.keygen ∈ mode ∧ QueryKind.signer ∈ mode)
    (q : ℕ) :
    Pr{let r ← simulateQ (permutationImpl σ) (usersGame scheme adversary)}[
        r.1.won = true ∧ r.1.counts.work mode ≤ q ∧ r.2 = i] ≤
      Pr{let r ← simulateQ (permutationImpl σ)
          (SingleUser.forgeryGame scheme (guessAdversary scheme adversary i))}[
        r.1 = true ∧ (∑ kind ∈ mode, r.2 kind) ≤ q] := by
  rw [forgeryGame_guess, usersGame]
  simp only [simulateQ_bind, guessKeys, simulateQ_mOfFn, apply_ite (simulateQ _), simulateQ_pure,
    simulateQ_map]
  set K := simulateQ (permutationImpl σ) (userKeys scheme)
  let mkOpt (i : Fin n) (ks : Fin n → (PK × SK) × ℕ) (j : Fin n) : (PK × Option SK) × ℕ :=
    if j = i then (((ks j).1.1, none), 0) else (((ks j).1.1, some (ks j).1.2), (ks j).2)
  have hconv : ∀ (x : (PK × SK) × ℕ),
      (Fin.mOfFn n fun j : Fin n ↦
        if j = i then pure ((x.1.1, none), 0)
        else (fun r ↦ ((r.1.1, some r.1.2), r.2)) <$> K) =
      mkOpt i <$> Fin.mOfFn n fun j : Fin n ↦ if j = i then pure (x.1, 0) else K := by
    intro x
    have step : ∀ (m : ℕ) (g : Fin m → ProbComp ((PK × SK) × ℕ))
        (f : ∀ j : Fin m, (PK × SK) × ℕ → (PK × Option SK) × ℕ),
        Fin.mOfFn m (fun j ↦ f j <$> g j) = (fun ks j ↦ f j (ks j)) <$> Fin.mOfFn m g := by
      intro m
      induction m with
      | zero =>
        intro g f
        simp only [Fin.mOfFn_zero, map_pure]
        congr 1; funext j; exact j.elim0
      | succ m ih =>
        intro g f
        rw [Fin.mOfFn_succ, Fin.mOfFn_succ, ih]
        simp only [map_bind, bind_map_left, map_pure]
        refine bind_congr fun a ↦ bind_congr fun rest ↦ congrArg pure (funext fun j ↦ ?_)
        induction j using Fin.cases <;> rfl
    have heq : (fun j : Fin n ↦
        if j = i then pure ((x.1.1, none), 0)
        else (fun r ↦ ((r.1.1, some r.1.2), r.2)) <$> K) =
        fun j : Fin n ↦ (fun r ↦ if j = i then ((r.1.1, none), 0) else ((r.1.1, some r.1.2), r.2)) <$>
          (if j = i then pure (x.1, 0) else K) := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [heq, step]
  simp_rw [hconv, bind_map_left]
  rw [(mOfFn_reorder K (fun x ↦ (x.1, 0)) n i _).prEvent_eq]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun keys ↦ ?_
  have hpk : (fun j ↦ (mkOpt i (Function.update keys i ((keys i).1, 0)) j).1.1) =
      fun j ↦ (keys j).1.1 := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [mkOpt]
    · simp [mkOpt, hj]
  have hsk : guessOracles (Index := Index) (M := M) (Sig := Sig) scheme i
      (fun j ↦ (mkOpt i (Function.update keys i ((keys i).1, 0)) j).1.2) =
        guessOracles scheme i fun j ↦ some (keys j).1.2 :=
    guessOracles_congr scheme i fun j hj ↦ by simp [mkOpt, hj]
  have hd : (∑ j, (mkOpt i (Function.update keys i ((keys i).1, 0)) j).2) + (keys i).2 =
      ∑ j, (keys j).2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ (keys j).2) (Finset.mem_univ i)]
    have hsum : ∑ j ∈ Finset.univ.erase i, (mkOpt i (Function.update keys i ((keys i).1, 0)) j).2 =
        ∑ j ∈ Finset.univ.erase i, (keys j).2 :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hne := Finset.ne_of_mem_erase hj
        simp [mkOpt, hne]
    rw [hsum]
    simp [mkOpt, add_comm]
  rw [hpk, hsk, ← simulateQ_bind, ← simulateQ_bind]
  exact prEvent_guessRun_le scheme σ i (fun j ↦ (keys j).1.2) (GuessRel i _)
    (guessRel_direct i _) (guessRel_guessed i _)
    (fun s s₁ j idx m a c hj h ↦ guessRel_other i _ s s₁ j idx m a c hj h) (usersTail scheme keys)
    (fun z ↦ countedTail scheme (keys i).1.1 (keys i).2 (z.1.2, z.2)) _ _
    (fun x s s₁ hs ↦ prEvent_tail_le scheme σ keys i _ hd hmode q x s s₁ hs) _ _ _
    (guessRel_init i _)

end Games

/-! ## Security for many users -/

section Security

variable [DecidableEq Index] [DecidableEq M] [DecidableEq Sig]

/-- Security in a counting mode gives security in every larger mode: the work only grows. -/
theorem SingleUser.stronglyUnforgeable_mono_mode {securityBits : ℕ} {mode mode' : Finset QueryKind}
    (hsub : mode ⊆ mode') (h : SingleUser.StronglyUnforgeable scheme mode securityBits) :
    SingleUser.StronglyUnforgeable scheme mode' securityBits := fun q hq adversary ↦
  (prEvent_mono_of_support _ _ _ fun _ _ hr ↦
    ⟨hr.1, (Finset.sum_le_sum_of_subset hsub).trans hr.2⟩).trans (h q hq adversary)

/-- Security for one key gives security for up to `maxUsers ≤ 2^k` users with `k` bits less, in a
counting mode that charges key generation and the signer whenever it charges the adversary's own
calls of `π`. -/
theorem stronglyUnforgeable_users {securityBits : ℕ} {mode : Finset QueryKind}
    (hmode : QueryKind.direct ∈ mode → QueryKind.keygen ∈ mode ∧ QueryKind.signer ∈ mode)
    (h : SingleUser.StronglyUnforgeable scheme mode securityBits) (k maxUsers : ℕ)
    (hk : maxUsers ≤ 2 ^ k) :
    StronglyUnforgeable scheme maxUsers mode (securityBits - k) := by
  intro n _ hn q hq adversary
  by_cases hb : securityBits ≤ k
  · rw [Nat.sub_eq_zero_of_le hb, pow_zero, mul_one]
    exact (prEvent_le_one _).trans (by exact_mod_cast hq)
  have hguess : ∀ i : Fin n,
      Pr{let r ← runWithRandomPermutation (usersGame scheme adversary)}[
        r.1.won = true ∧ r.1.counts.work mode ≤ q ∧ r.2 = i] ≤
        (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ securityBits := fun i ↦
    (prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦
      prEvent_users_le_guess scheme σ adversary i hmode q).trans
      (h q hq (guessAdversary scheme adversary i))
  have h2 : (2 : ℝ≥0∞) ^ k * (2 : ℝ≥0∞)⁻¹ ^ k = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
  have hn' : (n : ℝ≥0∞) ≤ 2 ^ k := by exact_mod_cast hn.trans hk
  have hadv : advantage scheme mode q adversary =
      Pr{let r ← runWithRandomPermutation (usersGame scheme adversary)}[
        r.1.won = true ∧ r.1.counts.work mode ≤ q] := by
    rw [advantage, forgeryGame_eq_users, runWithRandomPermutation_map, prEvent_map]
  calc advantage scheme mode q adversary
      ≤ Pr{let r ← runWithRandomPermutation (usersGame scheme adversary)}[
          ∃ i : Fin n, r.1.won = true ∧ r.1.counts.work mode ≤ q ∧ r.2 = i] := by
        rw [hadv]
        exact prEvent_mono_of_support _ _ _ fun r _ hr ↦ ⟨r.2, hr.1, hr.2, rfl⟩
    _ ≤ Fintype.card (Fin n) * ((q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ securityBits) :=
        prEvent_exists_le_card_mul _ _ hguess
    _ = (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (securityBits - k) * ((n : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k) := by
        rw [Fintype.card_fin]
        conv_lhs => rw [← Nat.sub_add_cancel (le_of_not_ge hb), pow_add]
        ring
    _ ≤ (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (securityBits - k) * ((2 : ℝ≥0∞) ^ k * (2 : ℝ≥0∞)⁻¹ ^ k) := by
        gcongr
    _ = (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (securityBits - k) := by rw [h2, mul_one]

end Security

end leanXMSS.Transfer

end
