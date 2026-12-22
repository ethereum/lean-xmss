module

public import Proof.Transfer.Truncate
public import Proof.Spec.Counted
public import Proof.Transfer.SingleUser

@[expose] public section

/-!
# From bounds on every path to counting modes

The one-key game (`Proof/Transfer/SingleUser.lean`) counts the work of a run inside its game and
bounds the probability of winning with work within the budget (`SingleUser.advantage`). The proofs
establish security for adversaries whose own calls of `π` and `π⁻¹` are within the bound on every
path, in the proofs' game (`StronglyUnforgeableOnPaths`, `Proof/Transfer/OnPaths.lean`).
`Proof/Transfer/VerifierMode.lean` derives the first from the second, in the mode that counts the
adversary's own calls and the final verification.

The adversary is cut to the bound (`truncate`): a call beyond it is not asked. The cut adversary is
within the bound on every path. Under every fixed permutation, a run of the counted game that the
adversary wins with its own calls within the bound is a run of the proofs' game that the cut
adversary wins (`prEvent_countedGame_le_truncate`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Transfer

open Model Transfer

variable {Seed PK SK Index M Sig : Type}

/-! ## The counted run of an adversary -/

section CountedRun

variable (scheme : SignatureScheme Seed PK SK Index M Sig) (sk : SK)

theorem countedRun_pure {α : Type} (a : α)
    (s : QueryLog (SingleUser.SigningOracle Index M Sig) × QueryCounts) :
    (simulateQ (SingleUser.countedOracles scheme sk) (pure a)).run s = pure (a, s) := by
  simp

theorem countedRun_query_bind_inl {α : Type} (t : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range t →
      OracleComp (RandomPermutationOracles + SingleUser.SigningOracle Index M Sig) α)
    (L : QueryLog (SingleUser.SigningOracle Index M Sig)) (C : QueryCounts) :
    (simulateQ (SingleUser.countedOracles scheme sk)
      (liftM ((RandomPermutationOracles + SingleUser.SigningOracle Index M Sig).query (.inl t)) >>= k)).run
        (L, C) =
      liftM (RandomPermutationOracles.query t) >>= fun u ↦
        (simulateQ (SingleUser.countedOracles scheme sk) (k u)).run
          (L, C + QueryCounts.single .direct (permutationCallCost t)) := by
  simp [SingleUser.countedOracles]

theorem countedRun_query_bind_inr {α : Type} (r : Index × M)
    (k : Option Sig → OracleComp (RandomPermutationOracles + SingleUser.SigningOracle Index M Sig) α)
    (L : QueryLog (SingleUser.SigningOracle Index M Sig)) (C : QueryCounts) :
    (simulateQ (SingleUser.countedOracles scheme sk)
      (liftM ((RandomPermutationOracles + SingleUser.SigningOracle Index M Sig).query (.inr r)) >>= k)).run
        (L, C) =
      withQueryCost permutationCallCost (scheme.sign sk r.1 r.2) >>= fun a ↦
        (simulateQ (SingleUser.countedOracles scheme sk) (k a.1)).run
          (L ++ [⟨r, a.1⟩], C + QueryCounts.single .signingRequests 1 + QueryCounts.single .signer a.2) := by
  simp [SingleUser.countedOracles]

end CountedRun

/-! ## The counts -/

theorem counts_direct_direct (C : QueryCounts) (c : ℕ) :
    (C + QueryCounts.single .direct c) .direct = C .direct + c := by
  simp [QueryCounts.single]

theorem counts_sign_direct (C : QueryCounts) (n : ℕ) :
    (C + QueryCounts.single .signingRequests 1 + QueryCounts.single .signer n) .direct = C .direct := by
  simp [QueryCounts.single]

theorem counts_end_direct (C : QueryCounts) (a t b : ℕ) :
    (C + QueryCounts.single .keygen a + QueryCounts.single .targetSigningRequests t +
      QueryCounts.single .verifier b) .direct = C .direct := by
  simp [QueryCounts.single]

/-! ## Under a fixed permutation -/

variable (σ : Equiv.Perm KeccakState)

/-- A computation after a counted one, against the same after the plain one. -/
theorem prEvent_withQueryCost_bind_le {α β γ : Type} (X : OracleComp RandomPermutationOracles α)
    (F : α × ℕ → OracleComp RandomPermutationOracles β)
    (G : α → OracleComp RandomPermutationOracles γ) (P : β → Prop) (Q : γ → Prop)
    (h : ∀ x n, Pr{let y ← simulateQ (permutationImpl σ) (F (x, n))}[P y] ≤
      Pr{let y ← simulateQ (permutationImpl σ) (G x)}[Q y]) :
    Pr{let y ← simulateQ (permutationImpl σ) (withQueryCost permutationCallCost X >>= F)}[P y] ≤
      Pr{let y ← simulateQ (permutationImpl σ) (X >>= G)}[Q y] := by
  have hX : X >>= G = withQueryCost permutationCallCost X >>= fun r ↦ G r.1 := by
    conv_lhs => rw [← Spec.Calls.fst_map_withQueryCost permutationCallCost X, bind_map_left]
  rw [hX, simulateQ_bind, simulateQ_bind]
  exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun r ↦ h r.1 r.2

variable (scheme : SignatureScheme Seed PK SK Index M Sig) (sk : SK)

/-- Once the adversary's own calls are beyond the bound `B`, they stay so: an event that is null
beyond the bound is null. -/
theorem prEvent_countedRun_eq_zero {α γ : Type} (B : ℕ)
    (F : α × (QueryLog (SingleUser.SigningOracle Index M Sig) × QueryCounts) →
      OracleComp RandomPermutationOracles γ)
    (P : γ → Prop)
    (hF : ∀ x L (C : QueryCounts), B < C .direct →
      Pr{let y ← simulateQ (permutationImpl σ) (F (x, (L, C)))}[P y] = 0)
    (oa : OracleComp (RandomPermutationOracles + SingleUser.SigningOracle Index M Sig) α)
    (L : QueryLog (SingleUser.SigningOracle Index M Sig)) (C : QueryCounts) (hC : B < C .direct) :
    Pr{let y ← simulateQ (permutationImpl σ)
        ((simulateQ (SingleUser.countedOracles scheme sk) oa).run (L, C) >>= F)}[P y] = 0 := by
  induction oa using OracleComp.inductionOn generalizing L C with
  | pure a =>
    rw [countedRun_pure, pure_bind]
    exact hF a L C hC
  | query_bind t k ih =>
    rcases t with t | r
    · rw [countedRun_query_bind_inl, bind_assoc, simulateQ_bind]
      refine le_antisymm (prEvent_bind_le_of_forall_le_of_support _ _ _ fun u _ ↦
        (ih u _ _ ?_).le) bot_le
      rw [counts_direct_direct]
      omega
    · rw [countedRun_query_bind_inr, bind_assoc, simulateQ_bind]
      refine le_antisymm (prEvent_bind_le_of_forall_le_of_support _ _ _ fun a _ ↦
        (ih a.1 _ _ ?_).le) bot_le
      rw [counts_sign_direct]
      exact hC

/-- The counted run of an adversary with its own calls within `B`, against the plain run of the
adversary cut to what the bound leaves. -/
theorem prEvent_countedRun_le_truncate [DecidableEq Index] [DecidableEq M] [DecidableEq Sig]
    {α γ β : Type} (B : ℕ)
    (F : α × (QueryLog (SingleUser.SigningOracle Index M Sig) × QueryCounts) →
      OracleComp RandomPermutationOracles γ)
    (G : α × QueryLog (SingleUser.SigningOracle Index M Sig) → OracleComp RandomPermutationOracles β)
    (P : γ → Prop) (Q : β → Prop)
    (hF : ∀ x L (C : QueryCounts), B < C .direct →
      Pr{let y ← simulateQ (permutationImpl σ) (F (x, (L, C)))}[P y] = 0)
    (hFG : ∀ x L (C : QueryCounts), C .direct ≤ B →
      Pr{let y ← simulateQ (permutationImpl σ) (F (x, (L, C)))}[P y] ≤
        Pr{let y ← simulateQ (permutationImpl σ) (G (x, L))}[Q y])
    (oa : OracleComp (RandomPermutationOracles + SingleUser.SigningOracle Index M Sig) α)
    (L : QueryLog (SingleUser.SigningOracle Index M Sig)) (C : QueryCounts) :
    Pr{let y ← simulateQ (permutationImpl σ)
        ((simulateQ (SingleUser.countedOracles scheme sk) oa).run (L, C) >>= F)}[P y] ≤
      Pr{let y ← simulateQ (permutationImpl σ)
          (phase (scheme.toSufCma.sign sk)
            (truncate SufCma.adversaryPermutationCost oa (B - C .direct)) >>= fun z ↦
              G (z.1, L ++ z.2))}[Q y] := by
  induction oa using OracleComp.inductionOn generalizing L C with
  | pure a =>
    by_cases hC : C .direct ≤ B
    · rw [countedRun_pure, pure_bind, truncate_pure, phase_pure, pure_bind, List.append_nil]
      exact hFG a L C hC
    · rw [prEvent_countedRun_eq_zero σ scheme sk B F P hF _ L C (by omega)]
      exact bot_le
  | query_bind t k ih =>
    by_cases hC : C .direct ≤ B
    swap
    · rw [prEvent_countedRun_eq_zero σ scheme sk B F P hF _ L C (by omega)]
      exact bot_le
    rcases t with t | r
    · by_cases hc : SufCma.adversaryPermutationCost
          (Sum.inl t : (RandomPermutationOracles + SingleUser.SigningOracle Index M Sig).Domain) ≤
            B - C .direct
      · rw [countedRun_query_bind_inl, bind_assoc, simulateQ_bind, truncate_query_bind,
          ite_eq_left hc, phase_query_bind_inl, bind_assoc, simulateQ_bind]
        refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun u ↦ ?_
        have := ih u L (C + QueryCounts.single .direct (permutationCallCost t))
        rw [counts_direct_direct] at this
        rw [show B - C .direct - SufCma.adversaryPermutationCost
              (Sum.inl t : (RandomPermutationOracles + SingleUser.SigningOracle Index M Sig).Domain) =
            B - (C .direct + permutationCallCost t) from (Nat.sub_add_eq _ _ _).symm]
        exact this
      · rw [countedRun_query_bind_inl, bind_assoc, simulateQ_bind]
        refine le_trans (prEvent_bind_le_of_forall_le_of_support _ _ _ fun u _ ↦
          (prEvent_countedRun_eq_zero σ scheme sk B F P hF _ _ _ ?_).le) bot_le
        rw [counts_direct_direct]
        simp only [SufCma.adversaryPermutationCost] at hc
        omega
    · rw [countedRun_query_bind_inr, bind_assoc, truncate_query_bind,
        ite_eq_left (show SufCma.adversaryPermutationCost
          (Sum.inr r : (RandomPermutationOracles + SingleUser.SigningOracle Index M Sig).Domain) ≤ _
            from Nat.zero_le _),
        phase_query_bind_inr, bind_assoc]
      refine prEvent_withQueryCost_bind_le σ _ _ _ _ _ fun u n ↦ ?_
      have := ih u (L ++ [⟨r, u⟩])
        (C + QueryCounts.single .signingRequests 1 + QueryCounts.single .signer n)
      rw [counts_sign_direct] at this
      rw [bind_map_left]
      simp only [List.append_assoc, List.cons_append, List.nil_append] at this
      rw [show B - C .direct - SufCma.adversaryPermutationCost
            (Sum.inr r : (RandomPermutationOracles + SingleUser.SigningOracle Index M Sig).Domain) =
          B - C .direct from Nat.sub_zero _]
      exact this

/-! ## The two games -/

section Games

variable [DecidableEq Index] [DecidableEq M] [DecidableEq Sig]

/-- The counted game after the adversary's phase: the verification, the winning condition and the
counts. -/
noncomputable def countedTail (pk : PK) (keygenCalls : ℕ)
    (z : (M × Sig) × (QueryLog (SingleUser.SigningOracle Index M Sig) × QueryCounts)) :
    OracleComp RandomPermutationOracles (Bool × QueryCounts) :=
  withQueryCost permutationCallCost (scheme.verify pk z.1.1 z.1.2) >>= fun v ↦
    pure (v.1 && decide (SingleUser.NoIndexReused z.2.1) &&
        decide (¬∃ entry ∈ z.2.1, entry.1.2 = z.1.1 ∧ entry.2 = some z.1.2),
      z.2.2 + QueryCounts.single .keygen keygenCalls + QueryCounts.single .targetSigningRequests z.2.1.length +
        QueryCounts.single .verifier v.2)

/-- The proofs' game after the adversary's phase. -/
def plainTail (pk : PK) (z : (M × Sig) × QueryLog (SingleUser.SigningOracle Index M Sig)) :
    OracleComp RandomPermutationOracles Bool :=
  scheme.toSufCma.verify pk z.1 >>= fun verified ↦
    pure (scheme.toSufCma.winningCondition z.2 z.1 && verified)

theorem countedGame_eq (adversary : PK →
    OracleComp (RandomPermutationOracles + SingleUser.SigningOracle Index M Sig) (M × Sig)) :
    SingleUser.forgeryGame scheme adversary =
      liftM scheme.sampleSeed >>= fun seed ↦
        withQueryCost permutationCallCost (scheme.generateKeys seed) >>= fun r ↦
          (simulateQ (SingleUser.countedOracles scheme r.1.2) (adversary r.1.1)).run ([], 0) >>=
            countedTail scheme r.1.1 r.2 := rfl

theorem plainGame_eq (adversary : PK →
    OracleComp (RandomPermutationOracles + SingleUser.SigningOracle Index M Sig) (M × Sig)) :
    SufCma.forgeryGame scheme.toSufCma adversary =
      liftM scheme.sampleSeed >>= fun seed ↦
        scheme.generateKeys seed >>= fun keys ↦
          phase (scheme.toSufCma.sign keys.2) (adversary keys.1) >>= plainTail scheme keys.1 := rfl

/-- Under a fixed permutation: the counted game won with at most `q` calls of the adversary,
against the proofs' game won by the adversary cut to `q` calls. -/
theorem prEvent_countedGame_le_truncate (adversary : PK →
    OracleComp (RandomPermutationOracles + SingleUser.SigningOracle Index M Sig) (M × Sig)) (q : ℕ) :
    Pr{let r ← simulateQ (permutationImpl σ) (SingleUser.forgeryGame scheme adversary)}[
        r.1 = true ∧ r.2 .direct ≤ q] ≤
      Pr{let b ← simulateQ (permutationImpl σ) (SufCma.forgeryGame scheme.toSufCma fun pk ↦
          truncate SufCma.adversaryPermutationCost (adversary pk) q)}[b = true] := by
  rw [countedGame_eq, plainGame_eq, simulateQ_bind, simulateQ_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun seed ↦ ?_
  refine prEvent_withQueryCost_bind_le σ _ _ _ _ _ fun keys kc ↦ ?_
  have key := prEvent_countedRun_le_truncate σ scheme keys.2 q
    (countedTail scheme keys.1 kc) (plainTail scheme keys.1)
    (fun r ↦ r.1 = true ∧ r.2 .direct ≤ q) (fun b ↦ b = true) ?_ ?_
    (adversary keys.1) [] 0
  · simpa using key
  · intro x L C hC
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun r hr ↦ ?_
    simp only [countedTail, simulateQ_bind, simulateQ_pure, support_bind, support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hr
    obtain ⟨v, -, rfl⟩ := hr
    intro h
    have := h.2
    dsimp only at this
    rw [counts_end_direct] at this
    omega
  · intro x L C _
    refine prEvent_withQueryCost_bind_le σ _ _ _ _ _ fun v n ↦ ?_
    simp only [simulateQ_pure]
    by_cases hb : (scheme.toSufCma.winningCondition L x && v) = true
    · refine (prEvent_le_one _).trans (le_of_eq
        (prEvent_eq_one_of_forall_mem_support _ _ fun b hb' ↦ ?_).symm)
      simp only [support_pure, Set.mem_singleton_iff] at hb'
      subst hb'
      exact hb
    · refine le_trans (le_of_eq ?_) bot_le
      refine prEvent_eq_zero_of_forall_mem_support _ _ fun r hr ↦ ?_
      simp only [support_pure, Set.mem_singleton_iff] at hr
      subst hr
      intro h
      refine hb ?_
      have h1 := h.1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      simp only [SignatureScheme.toSufCma, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨h1.1.2, h1.2⟩, h1.1.1⟩

end Games

end leanXMSS.Transfer

namespace leanXMSS.Model

variable {Seed PK SK Index M Sig : Type} [DecidableEq Index] [DecidableEq M] [DecidableEq Sig]

/-- A mode that counts more kinds charges more work to the adversary's bound: security in a mode
gives security in every larger mode. -/
theorem StronglyUnforgeable.mono_mode {scheme : SignatureScheme Seed PK SK Index M Sig}
    {maxUsers maxSignings securityBits : ℕ} {mode mode' : Finset QueryKind}
    (h : StronglyUnforgeable scheme maxUsers maxSignings mode securityBits) (hsub : mode ⊆ mode') :
    StronglyUnforgeable scheme maxUsers maxSignings mode' securityBits := by
  intro n hn1 hn2 q hq1 adversary
  refine (prEvent_mono_of_support _ _ _ fun r _ hr ↦ ?_).trans (h n hn1 hn2 q hq1 adversary)
  exact ⟨hr.1, (Finset.sum_le_sum_of_subset hsub).trans hr.2.1, hr.2.2⟩

/-- Security for up to `maxUsers` users gives security for fewer users. -/
theorem StronglyUnforgeable.mono_users {scheme : SignatureScheme Seed PK SK Index M Sig}
    {maxUsers maxUsers' maxSignings securityBits : ℕ} {mode : Finset QueryKind}
    (h : StronglyUnforgeable scheme maxUsers maxSignings mode securityBits)
    (hle : maxUsers' ≤ maxUsers) :
    StronglyUnforgeable scheme maxUsers' maxSignings mode securityBits :=
  fun n hn1 hn2 ↦ h n hn1 (hn2.trans hle)

end leanXMSS.Model

end
