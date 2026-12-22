module

public import Proof.Transfer.CountingModes
public import Proof.Transfer.VerifierMode
public import Proof.Transfer.Users
public import Proof.Spec.Transport
public import Proof.MultiUser.Product

@[expose] public section

/-!
# The game of `n` users without counts

The statement's game (`Model/SufCma.lean`) counts the work of a run; the transfer to the
random-oracle model bounds the adversary's queries on every path instead. `plainUsersGame` is the
statement's game for `n` users without counts: it returns whether the forgery verifies under its
user's key, no index was requested twice for that user, and the signer never returned the forgery
for that user (`usersWinning`). `usersSufCma` is `n` users of a scheme as a `SufCma.Scheme`, with
the seeds of all users drawn before key generation.

Under a fixed permutation:
* a win of the statement's game counts at least the calls of an accepting verification
  (`le_verifier_of_users_win`);
* a win of the statement's game with at most `q₁` own calls of `π` and `π⁻¹` and at most `q₂`
  signing requests is a win of the game without counts of the adversary cut to `q₁` calls and `q₂`
  requests (`prEvent_forgeryGame_le_plain`);
* for two encodings of one scheme (`Model.Encoding`), a win of the game without counts of the new
  scheme is a win of the game of `usersSufCma` of the old scheme with the translated adversary
  (`Encoding.prEvent_users_le`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser

open Model Transfer

/-! ## Families drawn in turn -/

/-- Drawing a family of maps is the map of drawing the family. -/
theorem mOfFn_map {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (f : α → β) :
    ∀ (n : ℕ) (g : Fin n → m α),
      Fin.mOfFn n (fun j ↦ f <$> g j) = (fun xs j ↦ f (xs j)) <$> Fin.mOfFn n g
  | 0, _ => by simp only [Fin.mOfFn_zero, map_pure]; congr 1; funext j; exact j.elim0
  | n + 1, g => by
    rw [Fin.mOfFn_succ, Fin.mOfFn_succ, mOfFn_map f n]
    simp only [map_bind, bind_map_left, map_pure]
    refine bind_congr fun a ↦ bind_congr fun rest ↦ congrArg pure (funext fun j ↦ ?_)
    induction j using Fin.cases <;> rfl

/-- Families of draws equal in distribution, entry by entry, are equal in distribution. -/
theorem mOfFn_evalDistEq {α : Type} :
    ∀ (n : ℕ) {g g' : Fin n → ProbComp α}, (∀ j, g j =ᵈ g' j) → Fin.mOfFn n g =ᵈ Fin.mOfFn n g'
  | 0, _, _, _ => EvalDistEq.rfl
  | n + 1, _, _, h => by
    rw [Fin.mOfFn_succ, Fin.mOfFn_succ]
    exact (h 0).bind fun _ ↦ (mOfFn_evalDistEq n fun j ↦ h j.succ).bind fun _ ↦ EvalDistEq.rfl

/-- `n` computations of cost at most `K` each, in turn, cost at most `n · K`. -/
theorem queryCostAtMost_mOfFn {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} (w : ι → ℕ)
    (K : ℕ) : ∀ (n : ℕ) (g : Fin n → OracleComp spec α), (∀ j, QueryCostAtMost (g j) w K) →
      QueryCostAtMost (Fin.mOfFn n g) w (n * K)
  | 0, _, _ => isWeightBound_pure _ _ _
  | n + 1, g, h => by
    rw [Fin.mOfFn_succ]
    exact ((h 0).bind fun _ ↦ (queryCostAtMost_mOfFn w K n _ fun j ↦ h j.succ).bind fun _ ↦
      isWeightBound_pure _ _ 0).mono (by rw [Nat.succ_mul]; omega)

/-! ## Cutting an adversary to two budgets (`direct` and `signingRequests`) -/

section TruncateTwo

variable {Req Resp : Type} [Inhabited Resp]

/-- An adversary cut to a budget `q₁` of own permutation calls and a budget `q₂` of signing
requests: a query that would exceed either budget is replaced by `idleAnswer`. -/
def truncateTwo {α : Type}
    (oa : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) :
    ℕ → ℕ → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α :=
  OracleComp.construct (fun a _ _ ↦ pure a)
    (fun t _ next q₁ q₂ ↦
      if SufCma.adversaryPermutationCost t ≤ q₁ ∧ SufCma.signingRequestCost t ≤ q₂ then
        liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query t) >>= fun u ↦
          next u (q₁ - SufCma.adversaryPermutationCost t) (q₂ - SufCma.signingRequestCost t)
      else next (idleAnswer t) q₁ q₂) oa

theorem truncateTwo_pure {α : Type} (a : α) (q₁ q₂ : ℕ) :
    truncateTwo (pure a : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) q₁ q₂ =
      pure a := rfl

theorem truncateTwo_query_bind {α : Type} (t : (RandomPermutationOracles + (Req →ₒ Resp)).Domain)
    (k : (RandomPermutationOracles + (Req →ₒ Resp)).Range t →
      OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) (q₁ q₂ : ℕ) :
    truncateTwo (liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query t) >>= k) q₁ q₂ =
      if SufCma.adversaryPermutationCost t ≤ q₁ ∧ SufCma.signingRequestCost t ≤ q₂ then
        liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query t) >>= fun u ↦
          truncateTwo (k u) (q₁ - SufCma.adversaryPermutationCost t)
            (q₂ - SufCma.signingRequestCost t)
      else truncateTwo (k (idleAnswer t)) q₁ q₂ := by
  rw [truncateTwo, OracleComp.construct_query_bind]
  rfl

theorem truncateTwo_permutationCost {α : Type}
    (oa : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) (q₁ q₂ : ℕ) :
    QueryCostAtMost (truncateTwo oa q₁ q₂) SufCma.adversaryPermutationCost q₁ := by
  induction oa using OracleComp.inductionOn generalizing q₁ q₂ with
  | pure a => trivial
  | query_bind t k ih =>
    rw [truncateTwo_query_bind]
    split
    · rename_i h
      rw [isWeightBound_query_bind_iff]
      exact ⟨h.1, fun u ↦ ih u _ _⟩
    · exact ih _ _ _

theorem truncateTwo_signingCost {α : Type}
    (oa : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) (q₁ q₂ : ℕ) :
    QueryCostAtMost (truncateTwo oa q₁ q₂) SufCma.signingRequestCost q₂ := by
  induction oa using OracleComp.inductionOn generalizing q₁ q₂ with
  | pure a => trivial
  | query_bind t k ih =>
    rw [truncateTwo_query_bind]
    split
    · rename_i h
      rw [isWeightBound_query_bind_iff]
      exact ⟨h.2, fun u ↦ ih u _ _⟩
    · exact ih _ _ _

end TruncateTwo

/-! ## The part of a transcript about one user -/

variable {Seed PK SK Index M Sig Seed' PK' SK' Index' M' Sig' : Type}

/-- A forgery is in the part of the transcript about its user exactly when the transcript has it
for that user. -/
theorem exists_userLog_iff {n : ℕ} (L : QueryLog (SigningOracle n Index M Sig))
    (u : Fin n) (m : M) (signature : Sig) :
    (∃ entry ∈ userLog L u, entry.1.2 = m ∧ entry.2 = some signature) ↔
      ∃ entry ∈ L, entry.1.1 = u ∧ entry.1.2.2 = m ∧ entry.2 = some signature := by
  simp only [userLog, List.mem_filterMap]
  constructor
  · rintro ⟨_, ⟨e, he, hsome⟩, hm, hs⟩
    by_cases hu : e.1.1 = u
    · rw [ite_eq_left hu, Option.some.injEq] at hsome
      subst hsome
      exact ⟨e, he, hu, hm, hs⟩
    · rw [ite_eq_right hu] at hsome
      exact absurd hsome (by simp)
  · rintro ⟨e, he, hu, hm, hs⟩
    exact ⟨⟨e.1.2, e.2⟩, ⟨e, he, by rw [ite_eq_left hu]⟩, hm, hs⟩

/-- The indices of the part of a transcript about user `u` are the indices of the requests for
`u`. -/
theorem map_index_userLog {n : ℕ} (L : QueryLog (SigningOracle n Index M Sig)) (u : Fin n) :
    (userLog L u).map (fun entry ↦ entry.1.1) =
      (L.filter fun entry ↦ entry.1.1 = u).map fun entry ↦ entry.1.2.1 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases hx : x.1.1 = u
    · simp [userLog, hx] at ih ⊢
      exact ih
    · simp [userLog, hx] at ih ⊢
      exact ih

/-- `SingleUser.NoIndexReused` on `userLog L u` is `NoIndexReused u L`. -/
theorem noIndexReused_userLog_iff [DecidableEq Index] {n : ℕ}
    (L : QueryLog (SigningOracle n Index M Sig)) (u : Fin n) :
    SingleUser.NoIndexReused (userLog L u) ↔ NoIndexReused u L := by
  rw [SingleUser.NoIndexReused, NoIndexReused, map_index_userLog]

/-- The entries of a list of pairs that are about user `u`, without the user. -/
def userEntries {n : ℕ} {Req Resp : Type} (L : List ((Fin n × Req) × Resp)) (u : Fin n) :
    List (Req × Resp) :=
  L.filterMap fun x ↦ if x.1.1 = u then some (x.1.2, x.2) else none

/-- The part about user `u` of a transcript whose answers are mapped. -/
theorem userLog_map_response {n : ℕ} {Req Resp Resp' : Type} (g : Resp → Resp')
    (L : List ((Fin n × Req) × Resp)) (u : Fin n) :
    userLog (L.map fun x ↦ (⟨x.1, g x.2⟩ : (_ : Fin n × Req) × Resp')) u =
      (userEntries L u).map fun x ↦ (⟨x.1, g x.2⟩ : (_ : Req) × Resp') := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases hx : x.1.1 = u <;> simp_all [userLog, userEntries]

/-- The part about user `u` of a transcript whose requests are mapped, their users kept. -/
theorem userLog_map_request {n : ℕ} {Req Req' Resp : Type} (h : Req' → Req)
    (L : List ((Fin n × Req') × Resp)) (u : Fin n) :
    userLog (L.map fun x ↦ (⟨(x.1.1, h x.1.2), x.2⟩ : (_ : Fin n × Req) × Resp)) u =
      (userEntries L u).map fun x ↦ (⟨h x.1, x.2⟩ : (_ : Req) × Resp) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases hx : x.1.1 = u <;> simp_all [userLog, userEntries]

/-! ## Cutting a multi-user counted run to `q₁` own calls and `q₂` signing requests -/

section CountedRunTwo

variable (σ : Equiv.Perm KeccakState)
  (scheme : SignatureScheme Seed PK SK Index M Sig)

theorem counts_direct_signingRequests (C : QueryCounts) (c : ℕ) :
    (C + QueryCounts.single .direct c) .signingRequests = C .signingRequests := by
  simp [QueryCounts.single]

theorem counts_sign_signingRequests (C : QueryCounts) (n : ℕ) :
    (C + QueryCounts.single .signingRequests 1 + QueryCounts.single .signer n) .signingRequests =
      C .signingRequests + 1 := by
  simp [QueryCounts.single]

theorem counts_end_signingRequests (C : QueryCounts) (a t b : ℕ) :
    (C + QueryCounts.single .keygen a + QueryCounts.single .targetSigningRequests t +
      QueryCounts.single .verifier b) .signingRequests = C .signingRequests := by
  simp [QueryCounts.single]

theorem prEvent_usersRun_eq_zero {n : ℕ} (secretKeys : Fin n → SK) {α γ : Type} (q₁ q₂ : ℕ)
    (F : α × (QueryLog (SigningOracle n Index M Sig) × QueryCounts) →
      OracleComp RandomPermutationOracles γ)
    (P : γ → Prop)
    (hF : ∀ x L (C : QueryCounts), ¬(C .direct ≤ q₁ ∧ C .signingRequests ≤ q₂) →
      Pr{let y ← simulateQ (permutationImpl σ) (F (x, (L, C)))}[P y] = 0)
    (oa : OracleComp (RandomPermutationOracles + SigningOracle n Index M Sig) α)
    (L : QueryLog (SigningOracle n Index M Sig)) (C : QueryCounts)
    (hC : ¬(C .direct ≤ q₁ ∧ C .signingRequests ≤ q₂)) :
    Pr{let y ← simulateQ (permutationImpl σ)
        ((simulateQ (countedOracles scheme secretKeys) oa).run (L, C) >>= F)}[P y] = 0 := by
  induction oa using OracleComp.inductionOn generalizing L C with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact hF a L C hC
  | query_bind t k ih =>
    rcases t with t | ⟨u, idx, m⟩
    · rw [usersRun_query_bind_inl, bind_assoc, simulateQ_bind]
      refine le_antisymm (prEvent_bind_le_of_forall_le_of_support _ _ _ fun a _ ↦
        (ih a _ _ ?_).le) bot_le
      rw [counts_direct_direct, counts_direct_signingRequests]
      omega
    · rw [usersRun_query_bind_inr, bind_assoc, simulateQ_bind]
      refine le_antisymm (prEvent_bind_le_of_forall_le_of_support _ _ _ fun a _ ↦
        (ih a.1 _ _ ?_).le) bot_le
      rw [counts_sign_direct, counts_sign_signingRequests]
      omega

theorem prEvent_usersRun_le_truncateTwo {n : ℕ} (secretKeys : Fin n → SK) {α γ β : Type}
    (q₁ q₂ : ℕ)
    (F : α × (QueryLog (SigningOracle n Index M Sig) × QueryCounts) →
      OracleComp RandomPermutationOracles γ)
    (G : α × QueryLog (SigningOracle n Index M Sig) →
      OracleComp RandomPermutationOracles β)
    (P : γ → Prop) (Q : β → Prop)
    (hF : ∀ x L (C : QueryCounts), ¬(C .direct ≤ q₁ ∧ C .signingRequests ≤ q₂) →
      Pr{let y ← simulateQ (permutationImpl σ) (F (x, (L, C)))}[P y] = 0)
    (hFG : ∀ x L (C : QueryCounts), C .direct ≤ q₁ → C .signingRequests ≤ q₂ →
      Pr{let y ← simulateQ (permutationImpl σ) (F (x, (L, C)))}[P y] ≤
        Pr{let y ← simulateQ (permutationImpl σ) (G (x, L))}[Q y])
    (oa : OracleComp (RandomPermutationOracles + SigningOracle n Index M Sig) α)
    (L : QueryLog (SigningOracle n Index M Sig)) (C : QueryCounts) :
    Pr{let y ← simulateQ (permutationImpl σ)
        ((simulateQ (countedOracles scheme secretKeys) oa).run (L, C) >>= F)}[P y] ≤
      Pr{let y ← simulateQ (permutationImpl σ)
          (phase (fun req : Fin n × Index × M ↦ scheme.sign (secretKeys req.1) req.2.1 req.2.2)
            (truncateTwo oa (q₁ - C .direct) (q₂ - C .signingRequests)) >>=
            fun z ↦ G (z.1, L ++ z.2))}[Q y] := by
  induction oa using OracleComp.inductionOn generalizing L C with
  | pure a =>
    by_cases hC : C .direct ≤ q₁ ∧ C .signingRequests ≤ q₂
    · simp only [simulateQ_pure, StateT.run_pure, pure_bind, truncateTwo_pure, phase_pure,
        List.append_nil]
      exact hFG a L C hC.1 hC.2
    · rw [prEvent_usersRun_eq_zero σ scheme secretKeys q₁ q₂ F P hF _ L C hC]
      exact bot_le
  | query_bind t k ih =>
    by_cases hC : C .direct ≤ q₁ ∧ C .signingRequests ≤ q₂
    swap
    · rw [prEvent_usersRun_eq_zero σ scheme secretKeys q₁ q₂ F P hF _ L C hC]
      exact bot_le
    rcases t with t | ⟨u, idx, m⟩
    · by_cases hc : SufCma.adversaryPermutationCost
          (Sum.inl t : (RandomPermutationOracles + SigningOracle n Index M Sig).Domain) ≤
            q₁ - C .direct
      · have hcond : SufCma.adversaryPermutationCost
            (Sum.inl t : (RandomPermutationOracles + SigningOracle n Index M Sig).Domain) ≤
              q₁ - C .direct ∧
            SufCma.signingRequestCost
              (Sum.inl t : (RandomPermutationOracles + SigningOracle n Index M Sig).Domain) ≤
              q₂ - C .signingRequests := ⟨hc, Nat.zero_le _⟩
        rw [usersRun_query_bind_inl, bind_assoc, simulateQ_bind, truncateTwo_query_bind,
          ite_eq_left hcond, phase_query_bind_inl, bind_assoc, simulateQ_bind]
        refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun a ↦ ?_
        have := ih a L (C + QueryCounts.single .direct (permutationCallCost t))
        rw [counts_direct_direct, counts_direct_signingRequests] at this
        have h1 : q₁ - C .direct - SufCma.adversaryPermutationCost
            (Sum.inl t : (RandomPermutationOracles + SigningOracle n Index M Sig).Domain) =
            q₁ - (C .direct + permutationCallCost t) := (Nat.sub_add_eq _ _ _).symm
        have h2 : q₂ - C .signingRequests - SufCma.signingRequestCost
            (Sum.inl t : (RandomPermutationOracles + SigningOracle n Index M Sig).Domain) =
            q₂ - C .signingRequests := Nat.sub_zero _
        rw [h1, h2]
        exact this
      · rw [usersRun_query_bind_inl, bind_assoc, simulateQ_bind]
        refine le_trans (prEvent_bind_le_of_forall_le_of_support _ _ _ fun a _ ↦
          (prEvent_usersRun_eq_zero σ scheme secretKeys q₁ q₂ F P hF _ _ _ ?_).le) bot_le
        rw [counts_direct_direct, counts_direct_signingRequests]
        simp only [SufCma.adversaryPermutationCost] at hc
        omega
    · by_cases hs : SufCma.signingRequestCost
          (Sum.inr (u, idx, m) :
            (RandomPermutationOracles + SigningOracle n Index M Sig).Domain) ≤
            q₂ - C .signingRequests
      · have hcond : SufCma.adversaryPermutationCost
            (Sum.inr (u, idx, m) :
              (RandomPermutationOracles + SigningOracle n Index M Sig).Domain) ≤
              q₁ - C .direct ∧
            SufCma.signingRequestCost
              (Sum.inr (u, idx, m) :
                (RandomPermutationOracles + SigningOracle n Index M Sig).Domain) ≤
              q₂ - C .signingRequests := ⟨Nat.zero_le _, hs⟩
        rw [usersRun_query_bind_inr, bind_assoc, truncateTwo_query_bind, ite_eq_left hcond,
          phase_query_bind_inr, bind_assoc]
        refine prEvent_withQueryCost_bind_le σ _ _ _ _ _ fun a c ↦ ?_
        have := ih a (L ++ [⟨(u, idx, m), a⟩])
          (C + QueryCounts.single .signingRequests 1 + QueryCounts.single .signer c)
        rw [counts_sign_direct, counts_sign_signingRequests] at this
        rw [bind_map_left]
        simp only [List.append_assoc, List.cons_append, List.nil_append] at this
        have h1 : q₁ - C .direct - SufCma.adversaryPermutationCost
            (Sum.inr (u, idx, m) :
              (RandomPermutationOracles + SigningOracle n Index M Sig).Domain) =
            q₁ - C .direct := Nat.sub_zero _
        have h2 : q₂ - C .signingRequests - SufCma.signingRequestCost
            (Sum.inr (u, idx, m) :
              (RandomPermutationOracles + SigningOracle n Index M Sig).Domain) =
            q₂ - (C .signingRequests + 1) := (Nat.sub_add_eq _ _ _).symm
        rw [h1, h2]
        exact this
      · rw [usersRun_query_bind_inr, bind_assoc, simulateQ_bind]
        refine le_trans (prEvent_bind_le_of_forall_le_of_support _ _ _ fun a _ ↦
          (prEvent_usersRun_eq_zero σ scheme secretKeys q₁ q₂ F P hF _ _ _ ?_).le) bot_le
        rw [counts_sign_direct, counts_sign_signingRequests]
        simp only [SufCma.signingRequestCost] at hs
        omega

end CountedRunTwo

/-! ## The games -/

section Games

variable [DecidableEq Index] [DecidableEq M] [DecidableEq Sig]

/-- The winning condition of `n` users: no index was requested twice for the forgery's user, and
the signer never returned the forgery's signature for its message and that user. -/
def usersWinning {n : ℕ} (log : QueryLog (SigningOracle n Index M Sig))
    (forgery : Fin n × M × Sig) : Bool :=
  decide (SingleUser.NoIndexReused (userLog log forgery.1) ∧
    ¬Transfer.SufCma.SignerReturnedForgery Prod.snd (userLog log forgery.1) forgery.2.1
      forgery.2.2)

/-- `n` users of a scheme as a `SufCma.Scheme`: independent seeds drawn first, a key pair per user,
requests and forgeries that name a user, and the winning condition `usersWinning`. -/
def usersSufCma (scheme : SignatureScheme Seed PK SK Index M Sig) (n : ℕ) :
    SufCma.Scheme (Fin n → Seed) (Fin n → PK) (Fin n → SK) (Fin n × Index × M) (Option Sig)
      (Fin n × M × Sig) where
  sampleSeed := Fin.mOfFn n fun _ ↦ scheme.sampleSeed
  generateKeys seeds := splitKeys <$> Fin.mOfFn n fun u ↦ scheme.generateKeys (seeds u)
  sign secretKeys request := scheme.sign (secretKeys request.1) request.2.1 request.2.2
  verify publicKeys forgery := scheme.verify (publicKeys forgery.1) forgery.2.1 forgery.2.2
  winningCondition := usersWinning

/-- The game without counts after the adversary's phase: the verification of the forgery under its
user's public key, and the winning condition. -/
def plainUsersTail (scheme : SignatureScheme Seed PK SK Index M Sig) {n : ℕ}
    (keys : Fin n → PK × SK)
    (z : (Fin n × M × Sig) × QueryLog (SigningOracle n Index M Sig)) :
    OracleComp RandomPermutationOracles Bool :=
  scheme.verify (keys z.1.1).1 z.1.2.1 z.1.2.2 >>= fun verified ↦
    pure (usersWinning z.2 z.1 && verified)

/-- The game without counts for `n` users: for each user in turn a seed and key generation, then
the adversary, which queries coins, `π`, `π⁻¹` and the signing oracle (each request and answer
logged), then `plainUsersTail`. -/
noncomputable def plainUsersGame (scheme : SignatureScheme Seed PK SK Index M Sig) (n : ℕ)
    (adversary : Adversary n PK Index M Sig) : OracleComp RandomPermutationOracles Bool :=
  Fin.mOfFn n (fun _ ↦ liftM scheme.sampleSeed >>= scheme.generateKeys) >>= fun keys ↦
    phase (fun request ↦ scheme.sign (keys request.1).2 request.2.1 request.2.2)
      (adversary fun u ↦ (keys u).1) >>= plainUsersTail scheme keys

/-- The game without counts, with the keys of the statement's game (`userKeys`), their counts
dropped. -/
theorem plainUsersGame_eq (scheme : SignatureScheme Seed PK SK Index M Sig) (n : ℕ)
    (adversary : Adversary n PK Index M Sig) :
    plainUsersGame scheme n adversary =
      Fin.mOfFn n (fun _ ↦ userKeys scheme) >>= fun keys ↦
        phase (fun request ↦ scheme.sign (keys request.1).1.2 request.2.1 request.2.2)
          (adversary fun u ↦ (keys u).1.1) >>= plainUsersTail scheme fun u ↦ (keys u).1 := by
  have h : (fun _ : Fin n ↦ liftM scheme.sampleSeed >>= scheme.generateKeys) =
      fun _ ↦ Prod.fst <$> userKeys scheme := by
    funext _
    simp only [userKeys, map_bind, Spec.Calls.fst_map_withQueryCost]
  rw [plainUsersGame, h, mOfFn_map, bind_map_left]

/-- An event of a pure computation that implies an event of another has at most its probability. -/
theorem prEvent_pure_le {α β : Type} {a : α} {b : β} {P : α → Prop} {Q : β → Prop}
    (h : P a → Q b) :
    Pr{let y ← (pure a : ProbComp α)}[P y] ≤ Pr{let y ← (pure b : ProbComp β)}[Q y] := by
  classical
  by_cases hP : P a
  · simp [hP, h hP]
  · simp [hP]

/-- Under a fixed permutation: a win of the statement's game with at most `q₁` own calls of `π`
and `π⁻¹` and at most `q₂` signing requests, against a win of the game without counts of the
adversary cut to `q₁` calls and `q₂` requests. -/
theorem prEvent_forgeryGame_le_plain (scheme : SignatureScheme Seed PK SK Index M Sig) {n : ℕ}
    (adversary : Adversary n PK Index M Sig) (q₁ q₂ : ℕ) (σ : Equiv.Perm KeccakState) :
    Pr{let r ← simulateQ (permutationImpl σ) (forgeryGame scheme adversary)}[
        r.won = true ∧ r.counts .direct ≤ q₁ ∧ r.counts .signingRequests ≤ q₂] ≤
      Pr{let b ← simulateQ (permutationImpl σ)
          (plainUsersGame scheme n fun pks ↦ truncateTwo (adversary pks) q₁ q₂)}[b = true] := by
  rw [forgeryGame_eq_users, simulateQ_map, prEvent_map, usersGame, plainUsersGame_eq, simulateQ_bind,
    simulateQ_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun keys ↦ ?_
  have key := prEvent_usersRun_le_truncateTwo σ scheme (fun u ↦ (keys u).1.2) q₁ q₂
    (usersTail scheme keys) (plainUsersTail scheme fun u ↦ (keys u).1)
    (fun r ↦ r.1.won = true ∧ r.1.counts .direct ≤ q₁ ∧ r.1.counts .signingRequests ≤ q₂) (fun b ↦ b = true)
    ?_ ?_ (adversary fun u ↦ (keys u).1.1) [] 0
  · simp only [Pi.zero_apply, Nat.sub_zero, List.nil_append] at key
    exact key
  · intro x L C hC
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun r hr ↦ ?_
    simp only [usersTail, simulateQ_bind, simulateQ_pure, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hr
    obtain ⟨v, -, rfl⟩ := hr
    intro h
    exact hC (by simpa only [counts_end_direct, counts_end_signingRequests] using ⟨h.2.1, h.2.2⟩)
  · intro x L C _ _
    refine prEvent_withQueryCost_bind_le σ _ _ _ _ _ fun v k ↦ ?_
    simp only [simulateQ_pure]
    refine prEvent_pure_le fun h ↦ ?_
    obtain ⟨hw, -, -⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw ⊢
    refine ⟨?_, hw.1.1⟩
    simp only [usersWinning, decide_eq_true_eq]
    exact ⟨(noIndexReused_userLog_iff L x.1).mpr hw.1.2, by
      rw [Transfer.SufCma.SignerReturnedForgery, exists_userLog_iff]; exact hw.2⟩

/-- Under a fixed permutation, when an accepting verification makes at least `V` calls of `π`
(`AcceptCost`), a run of the statement's game that the adversary wins counts at least `V` calls of
the verifier. -/
theorem le_verifier_of_users_win {scheme : SignatureScheme Seed PK SK Index M Sig} {V : ℕ}
    (hV : AcceptCost scheme V) (σ : Equiv.Perm KeccakState) {n : ℕ}
    (adversary : Adversary n PK Index M Sig) (r : GameResult)
    (hr : r ∈ support (simulateQ (permutationImpl σ) (forgeryGame scheme adversary)))
    (hw : r.won = true) : V ≤ r.counts .verifier := by
  rw [forgeryGame_eq_users, simulateQ_map, support_map] at hr
  obtain ⟨r, hr, rfl⟩ := hr
  simp only [usersGame, usersTail, simulateQ_bind, simulateQ_pure, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at hr
  obtain ⟨keys, -, z, -, v, hv, rfl⟩ := hr
  have hacc : v.1 = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hw).1).1
  have := hV σ _ _ _ v hv hacc
  simp only [QueryCounts.single, Pi.add_apply, Pi.single_eq_same]
  omega

end Games

/-! ## Two encodings of one scheme, for `n` users -/

section Encoding

variable {old : SignatureScheme Seed PK SK Index M Sig}
  {new : SignatureScheme Seed' PK' SK' Index' M' Sig'}

/-- The adversary against `n` users of `old` that runs an adversary against `n` users of `new`:
public keys encoded, signing requests decoded and their answers encoded, the forgery decoded. -/
def _root_.leanXMSS.Model.Encoding.usersAdversary (e : Model.Encoding old new) {n : ℕ}
    (adversary : Adversary n PK' Index' M' Sig')
    (publicKeys : Fin n → PK) :
    OracleComp (RandomPermutationOracles + SigningOracle n Index M Sig) (Fin n × M × Sig) :=
  (fun f ↦ (f.1, e.forgery f.2)) <$>
    simulateQ (translate (fun request ↦ (request.1, e.request request.2)) e.response)
      (adversary fun u ↦ e.publicKey (publicKeys u))

variable [DecidableEq Index] [DecidableEq M] [DecidableEq Sig]
  [DecidableEq Index'] [DecidableEq M'] [DecidableEq Sig']

/-- Under a fixed permutation: a win of the game without counts of `new` is a win of the game of
`usersSufCma old` with the translated adversary. -/
theorem _root_.leanXMSS.Model.Encoding.prEvent_users_le (e : Model.Encoding old new)
    (σ : Equiv.Perm KeccakState) {n : ℕ} (adversary : Adversary n PK' Index' M' Sig') :
    Pr{let b ← simulateQ (permutationImpl σ) (plainUsersGame new n adversary)}[b = true] ≤
      Pr{let b ← simulateQ (permutationImpl σ)
          (SufCma.forgeryGame (usersSufCma old n) (e.usersAdversary adversary))}[
        b = true] := by
  let N : (Fin n → Seed') → ProbComp Bool := fun ss ↦
    (fun z : (Fin n × M' × Sig') × QueryLog (SigningOracle n Index' M' Sig') ↦
      usersWinning z.2 z.1 && e.verifyNew σ (e.keysNew σ (ss z.1.1)).1 z.1.2.1 z.1.2.2) <$>
      simulateQ (permutationImpl σ)
        (phase (fun request ↦ new.sign (e.keysNew σ (ss request.1)).2 request.2.1 request.2.2)
          (adversary fun u ↦ (e.keysNew σ (ss u)).1))
  let O : (Fin n → Seed) → ProbComp Bool := fun ss ↦
    (fun z : (Fin n × M × Sig) × QueryLog (SigningOracle n Index M Sig) ↦
      usersWinning z.2 z.1 && e.verifyOld σ (e.keysOld σ (ss z.1.1)).1 z.1.2.1 z.1.2.2) <$>
      simulateQ (permutationImpl σ)
        (phase (fun request ↦ old.sign (e.keysOld σ (ss request.1)).2 request.2.1 request.2.2)
          (e.usersAdversary adversary fun u ↦ (e.keysOld σ (ss u)).1))
  have hN : simulateQ (permutationImpl σ) (plainUsersGame new n adversary) =
      Fin.mOfFn n (fun _ ↦ new.sampleSeed) >>= N := by
    have hk : (Fin.mOfFn n fun _ ↦ simulateQ (permutationImpl σ)
        (liftM new.sampleSeed >>= new.generateKeys)) =
        (fun ss u ↦ e.keysNew σ (ss u)) <$> Fin.mOfFn n fun _ ↦ new.sampleSeed := by
      rw [← mOfFn_map]
      congr 1
      funext _
      rw [simulateQ_bind, simulateQ_permutationImpl_liftM]
      simp only [e.keysNew_eq, bind_pure_comp]
    rw [plainUsersGame, simulateQ_bind, simulateQ_mOfFn, hk, bind_map_left]
    refine bind_congr fun ss ↦ ?_
    simp only [N, plainUsersTail, simulateQ_bind, simulateQ_map, e.verifyNew_eq, map_pure,
      bind_pure_comp]
  have hO : simulateQ (permutationImpl σ)
      (SufCma.forgeryGame (usersSufCma old n) (e.usersAdversary adversary)) =
      Fin.mOfFn n (fun _ ↦ old.sampleSeed) >>= O := by
    rw [Model.forgeryGame_eq]
    simp only [usersSufCma, simulateQ_bind, simulateQ_map,
      simulateQ_permutationImpl_liftM, simulateQ_mOfFn, e.keysOld_eq, Fin.mOfFn_pure, map_pure,
      pure_bind, e.verifyOld_eq, splitKeys, bind_pure_comp, O]
  rw [hN, hO]
  have hstep : ∀ ss, Pr{let b ← N ss}[b = true] ≤
      Pr{let b ← O fun u ↦ e.seed (ss u)}[b = true] := by
    intro ss
    simp only [N, O]
    rw [Model.Encoding.usersAdversary, phase_map, simulateQ_map, prEvent_map, prEvent_map,
      prEvent_map]
    simp only [e.publicKey_eq]
    have key := prEvent_phase_translate_le σ
      (fun request : Fin n × Index' × M' ↦ (request.1, e.request request.2)) e.response
      (fun request : Fin n × Index × M ↦
        old.sign (e.keysOld σ (e.seed (ss request.1))).2 request.2.1 request.2.2)
      (fun request : Fin n × Index' × M' ↦
        new.sign (e.keysNew σ (ss request.1)).2 request.2.1 request.2.2)
      (fun request : Fin n × Index × M ↦
        e.signOld σ (e.keysOld σ (e.seed (ss request.1))).2 request.2.1 request.2.2)
      (fun request ↦ e.signOld_eq σ _ _ _) (fun request ↦ ?_)
      (adversary fun u ↦ e.publicKey (e.keysOld σ (e.seed (ss u))).1)
      (fun a w ↦ (usersWinning w a &&
        e.verifyNew σ (e.publicKey (e.keysOld σ (e.seed (ss a.1))).1) a.2.1 a.2.2) = true)
      (fun a w ↦ (usersWinning w (a.1, e.forgery a.2) &&
        e.verifyOld σ (e.keysOld σ (e.seed (ss a.1))).1 (e.forgery a.2).1
          (e.forgery a.2).2) = true) ?_
    · exact key
    · rw [e.signNew_eq, e.sign_eq]; rfl
    · intro a L hP
      have hP' : (new.toSufCma.winningCondition
            ((userEntries L a.1).map fun x ↦ ⟨x.1, e.response x.2⟩) a.2 &&
          e.verifyNew σ (e.publicKey (e.keysOld σ (e.seed (ss a.1))).1) a.2.1 a.2.2) = true := by
        simpa [usersWinning, SignatureScheme.toSufCma, userLog_map_response] using hP
      have hW := e.wins σ _ a.2 (userEntries L a.1) hP'
      simpa [usersWinning, SignatureScheme.toSufCma, userLog_map_request] using hW
  calc Pr{let b ← Fin.mOfFn n (fun _ ↦ new.sampleSeed) >>= N}[b = true]
      ≤ Pr{let b ← Fin.mOfFn n (fun _ ↦ new.sampleSeed) >>= fun ss ↦
          O fun u ↦ e.seed (ss u)}[b = true] :=
        prEvent_bind_mono_of_forall_le _ _ _ _ _ hstep
    _ = Pr{let b ← Fin.mOfFn n (fun _ ↦ old.sampleSeed) >>= O}[b = true] := by
        have hd : ((fun ss u ↦ e.seed (ss u)) <$> Fin.mOfFn n fun _ ↦ new.sampleSeed) =ᵈ
            Fin.mOfFn n fun _ ↦ old.sampleSeed := by
          rw [← mOfFn_map]
          exact mOfFn_evalDistEq n fun _ ↦ e.seed_uniform
        rw [← (hd.bind_left O).prEvent_eq, bind_map_left]

end Encoding

end leanXMSS.MultiUser

end
