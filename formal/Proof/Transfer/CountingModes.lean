module

public import Proof.Transfer.Truncate
public import Proof.Spec.Counted

@[expose] public section

/-!
# From bounds on every path to counting modes

The statement (`Model/SufCma.lean`) counts the work of a run inside its two-phase game and asks of
an adversary that its counts are within the bound with probability one. The proofs establish
security for two-phase adversaries whose own calls of `π` and `π⁻¹` are within the bound on every
path, in the plain two-phase game (`StronglyUnforgeableOnPaths`, `Proof/Transfer/OnPaths.lean`).
`Proof/Transfer/VerifierMode.lean` derives the first from the second, in the mode that counts the
adversary's own calls and the final verification.

The adversary is cut to the bound across both phases (`truncateTwoPhase`): a call beyond what is
left is not asked. Under every fixed permutation, a run of the counted game that the adversary wins
with its own calls within the bound is a run of `plainTwoPhaseGame` that the cut adversary wins
(`prEvent_countedGame_le_truncate`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Transfer

open Model Transfer

variable {Seed Range PK SK Index M Sig : Type}

/-! ## The counted run of phase 2 -/

section CountedRun

variable (scheme : SignatureScheme Seed Range PK SK Index M Sig) (sk : SK)

theorem countedRun_pure {α : Type} (a : α)
    (s : QueryLog (SigningOracle Index M Sig) × QueryCounts) :
    (simulateQ (countedOracles scheme sk) (pure a)).run s = pure (a, s) := by
  simp

theorem countedRun_query_bind_inl {α : Type} (t : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range t →
      OracleComp (RandomPermutationOracles + SigningOracle Index M Sig) α)
    (L : QueryLog (SigningOracle Index M Sig)) (C : QueryCounts) :
    (simulateQ (countedOracles scheme sk)
      (liftM ((RandomPermutationOracles + SigningOracle Index M Sig).query (.inl t)) >>= k)).run
        (L, C) =
      liftM (RandomPermutationOracles.query t) >>= fun u ↦
        (simulateQ (countedOracles scheme sk) (k u)).run
          (L, C + QueryCounts.single .direct (permutationCallCost t)) := by
  simp [countedOracles]

theorem countedRun_query_bind_inr {α : Type} (r : Index × M)
    (k : Option Sig → OracleComp (RandomPermutationOracles + SigningOracle Index M Sig) α)
    (L : QueryLog (SigningOracle Index M Sig)) (C : QueryCounts) :
    (simulateQ (countedOracles scheme sk)
      (liftM ((RandomPermutationOracles + SigningOracle Index M Sig).query (.inr r)) >>= k)).run
        (L, C) =
      withQueryCost permutationCallCost (scheme.sign sk r.1 r.2) >>= fun a ↦
        (simulateQ (countedOracles scheme sk) (k a.1)).run
          (L ++ [⟨r, a.1⟩], C + QueryCounts.single .sign 1 + QueryCounts.single .signer a.2) := by
  simp [countedOracles]

end CountedRun

/-! ## The counts -/

theorem counts_direct_direct (C : QueryCounts) (c : ℕ) :
    (C + QueryCounts.single .direct c) .direct = C .direct + c := by
  simp [QueryCounts.single]

theorem counts_sign_direct (C : QueryCounts) (n : ℕ) :
    (C + QueryCounts.single .sign 1 + QueryCounts.single .signer n) .direct = C .direct := by
  simp [QueryCounts.single]

theorem counts_end_direct (C : QueryCounts) (a b : ℕ) :
    (C + QueryCounts.single .keygen a + QueryCounts.single .verifier b) .direct = C .direct := by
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

variable (scheme : SignatureScheme Seed Range PK SK Index M Sig) (sk : SK)

/-- Once the adversary's own calls are beyond the bound `B`, they stay so: an event that is null
beyond the bound is null. -/
theorem prEvent_countedRun_eq_zero {α γ : Type} (B : ℕ)
    (F : α × (QueryLog (SigningOracle Index M Sig) × QueryCounts) →
      OracleComp RandomPermutationOracles γ)
    (P : γ → Prop)
    (hF : ∀ x L (C : QueryCounts), B < C .direct →
      Pr{let y ← simulateQ (permutationImpl σ) (F (x, (L, C)))}[P y] = 0)
    (oa : OracleComp (RandomPermutationOracles + SigningOracle Index M Sig) α)
    (L : QueryLog (SigningOracle Index M Sig)) (C : QueryCounts) (hC : B < C .direct) :
    Pr{let y ← simulateQ (permutationImpl σ)
        ((simulateQ (countedOracles scheme sk) oa).run (L, C) >>= F)}[P y] = 0 := by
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

/-- The counted run of phase 2 with its own calls within `B`, against the plain run of phase 2 cut
to what the bound leaves. -/
theorem prEvent_countedRun_le_truncate [DecidableEq Index] [DecidableEq M] [DecidableEq Sig]
    {α γ β : Type} (B : ℕ)
    (F : α × (QueryLog (SigningOracle Index M Sig) × QueryCounts) →
      OracleComp RandomPermutationOracles γ)
    (G : α × QueryLog (SigningOracle Index M Sig) → OracleComp RandomPermutationOracles β)
    (P : γ → Prop) (Q : β → Prop)
    (hF : ∀ x L (C : QueryCounts), B < C .direct →
      Pr{let y ← simulateQ (permutationImpl σ) (F (x, (L, C)))}[P y] = 0)
    (hFG : ∀ x L (C : QueryCounts), C .direct ≤ B →
      Pr{let y ← simulateQ (permutationImpl σ) (F (x, (L, C)))}[P y] ≤
        Pr{let y ← simulateQ (permutationImpl σ) (G (x, L))}[Q y])
    (oa : OracleComp (RandomPermutationOracles + SigningOracle Index M Sig) α)
    (L : QueryLog (SigningOracle Index M Sig)) (C : QueryCounts) :
    Pr{let y ← simulateQ (permutationImpl σ)
        ((simulateQ (countedOracles scheme sk) oa).run (L, C) >>= F)}[P y] ≤
      Pr{let y ← simulateQ (permutationImpl σ)
          (phase (fun req ↦ scheme.sign sk req.1 req.2)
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
          (Sum.inl t : (RandomPermutationOracles + SigningOracle Index M Sig).Domain) ≤
            B - C .direct
      · rw [countedRun_query_bind_inl, bind_assoc, simulateQ_bind, truncate_query_bind,
          ite_eq_left hc, phase_query_bind_inl, bind_assoc, simulateQ_bind]
        refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun u ↦ ?_
        have := ih u L (C + QueryCounts.single .direct (permutationCallCost t))
        rw [counts_direct_direct] at this
        rw [show B - C .direct - SufCma.adversaryPermutationCost
              (Sum.inl t : (RandomPermutationOracles + SigningOracle Index M Sig).Domain) =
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
          (Sum.inr r : (RandomPermutationOracles + SigningOracle Index M Sig).Domain) ≤ _
            from Nat.zero_le _),
        phase_query_bind_inr, bind_assoc]
      refine prEvent_withQueryCost_bind_le σ _ _ _ _ _ fun u n ↦ ?_
      have := ih u (L ++ [⟨r, u⟩])
        (C + QueryCounts.single .sign 1 + QueryCounts.single .signer n)
      rw [counts_sign_direct] at this
      rw [bind_map_left]
      simp only [List.append_assoc, List.cons_append, List.nil_append] at this
      rw [show B - C .direct - SufCma.adversaryPermutationCost
            (Sum.inr r : (RandomPermutationOracles + SigningOracle Index M Sig).Domain) =
          B - C .direct from Nat.sub_zero _]
      exact this

/-! ## The two games -/

section Games

variable [DecidableEq Index] [DecidableEq M] [DecidableEq Sig]

/-- The counted game after phase 2: verification, winning condition, and counts. -/
noncomputable def countedTail (pk : PK) (keygenCalls : ℕ)
    (z : (Index × M × Sig) × (QueryLog (SigningOracle Index M Sig) × QueryCounts)) :
    OracleComp RandomPermutationOracles (Bool × QueryCounts) :=
  withQueryCost permutationCallCost (scheme.verify pk z.1.1 z.1.2.1 z.1.2.2) >>= fun v ↦
    pure (v.1 && decide (NoIndexReused z.2.1) &&
        decide (¬∃ entry ∈ z.2.1, entry.1 = (z.1.1, z.1.2.1) ∧ entry.2 = some z.1.2.2),
      z.2.2 + QueryCounts.single .keygen keygenCalls + QueryCounts.single .verifier v.2)

/-- The plain two-phase game after phase 2. -/
def plainTail (r : Range) (pk : PK)
    (z : (Index × M × Sig) × QueryLog (SigningOracle Index M Sig)) :
    OracleComp RandomPermutationOracles Bool :=
  scheme.verify pk z.1.1 z.1.2.1 z.1.2.2 >>= fun verified ↦
    pure ((scheme.toSufCma r).winningCondition z.2 z.1 && verified)

/-- The counted game after phase 1 finishes with `(range, cont)` and `preCalls`. -/
noncomputable def countedAfterPre
    (pair : Range × (PK → OracleComp (RandomPermutationOracles + SigningOracle Index M Sig)
      (Index × M × Sig))) (preCalls : ℕ) :
    OracleComp RandomPermutationOracles (Bool × QueryCounts) :=
  liftM scheme.sampleSeed >>= fun seed ↦
    withQueryCost permutationCallCost (scheme.generateKeys seed pair.1) >>= fun r ↦
      (simulateQ (countedOracles scheme r.1.2) (pair.2 r.1.1)).run
        ([], QueryCounts.single .direct preCalls) >>=
          countedTail scheme r.1.1 r.2

/-- The plain two-phase game after phase 1 finishes with `(range, cont)`. -/
noncomputable def plainAfterPre
    (pair : Range × (PK → OracleComp (RandomPermutationOracles + SigningOracle Index M Sig)
      (Index × M × Sig))) :
    OracleComp RandomPermutationOracles Bool :=
  liftM scheme.sampleSeed >>= fun seed ↦
    scheme.generateKeys seed pair.1 >>= fun keys ↦
      phase (fun req ↦ scheme.sign keys.2 req.1 req.2) (pair.2 keys.1) >>=
        plainTail scheme pair.1 keys.1

theorem countedGame_eq (adversary : ForgeryAdversary Range PK Index M Sig) :
    forgeryGame scheme adversary =
      withQueryCost permutationCallCost adversary >>= fun a ↦
        countedAfterPre scheme a.1 a.2 := rfl

theorem plainTwoPhaseGame_eq (adversary : ForgeryAdversary Range PK Index M Sig) :
    plainTwoPhaseGame scheme adversary =
      (do let pair ← adversary; plainAfterPre scheme pair) := rfl

theorem prEvent_countedAfterPre_eq_zero (q : ℕ)
    (pair : Range × (PK → OracleComp (RandomPermutationOracles + SigningOracle Index M Sig)
      (Index × M × Sig)))
    (preCalls : ℕ) (hpre : q < preCalls) :
    Pr{let r ← simulateQ (permutationImpl σ) (countedAfterPre scheme pair preCalls)}[
        r.1 = true ∧ r.2 .direct ≤ q] = 0 := by
  unfold countedAfterPre
  rw [simulateQ_bind]
  refine le_antisymm (prEvent_bind_le_of_forall_le_of_support _ _ _ fun seed _ ↦ ?_) bot_le
  rw [simulateQ_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun keys _ ↦ ?_
  refine (prEvent_countedRun_eq_zero σ scheme keys.1.2 q (countedTail scheme keys.1.1 keys.2)
    (fun r ↦ r.1 = true ∧ r.2 .direct ≤ q) ?_ (pair.2 keys.1.1) []
    (QueryCounts.single .direct preCalls) (by simp [QueryCounts.single, hpre])).le
  intro x L C hC
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun r hr ↦ ?_
  simp only [countedTail, simulateQ_bind, simulateQ_pure, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at hr
  obtain ⟨v, -, rfl⟩ := hr
  intro h
  have := h.2
  dsimp only at this
  rw [counts_end_direct] at this
  omega

theorem prEvent_countedAfterPre_le_truncate (q : ℕ)
    (pair : Range × (PK → OracleComp (RandomPermutationOracles + SigningOracle Index M Sig)
      (Index × M × Sig)))
    (preCalls : ℕ) :
    Pr{let r ← simulateQ (permutationImpl σ) (countedAfterPre scheme pair preCalls)}[
        r.1 = true ∧ r.2 .direct ≤ q] ≤
      Pr{let b ← simulateQ (permutationImpl σ) (plainAfterPre scheme
          (pair.1, fun pk ↦ truncate SufCma.adversaryPermutationCost (pair.2 pk) (q - preCalls)))}[
        b = true] := by
  unfold countedAfterPre plainAfterPre
  rw [simulateQ_bind, simulateQ_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun seed ↦ ?_
  refine prEvent_withQueryCost_bind_le σ _ _ _ _ _ fun keys kc ↦ ?_
  have key := prEvent_countedRun_le_truncate σ scheme keys.2 q
    (countedTail scheme keys.1 kc) (plainTail scheme pair.1 keys.1)
    (fun r ↦ r.1 = true ∧ r.2 .direct ≤ q) (fun b ↦ b = true) ?_ ?_
    (pair.2 keys.1) [] (QueryCounts.single .direct preCalls)
  · simpa [QueryCounts.single] using key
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
    by_cases hb : ((scheme.toSufCma pair.1).winningCondition L x && v) = true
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

/-- Phase 1 counted with accumulated `pre`, against `truncateTwoPhase` with remaining `q - pre`. -/
theorem prEvent_countedPre_le_truncate (q : ℕ)
    (adversary : ForgeryAdversary Range PK Index M Sig) (pre : ℕ) :
    Pr{let r ← simulateQ (permutationImpl σ)
        (withQueryCost permutationCallCost adversary >>= fun a ↦
          countedAfterPre scheme a.1 (pre + a.2))}[r.1 = true ∧ r.2 .direct ≤ q] ≤
      Pr{let b ← simulateQ (permutationImpl σ)
          (truncateTwoPhase adversary (q - pre) >>= fun pair ↦ plainAfterPre scheme pair)}[
        b = true] := by
  induction adversary using OracleComp.inductionOn generalizing pre with
  | pure pair =>
    rw [Spec.Calls.withQueryCost_pure, pure_bind, Nat.add_zero, truncateTwoPhase_pure, pure_bind]
    exact prEvent_countedAfterPre_le_truncate σ scheme q pair pre
  | query_bind t k ih =>
    by_cases hpre : pre ≤ q
    swap
    · rw [Spec.Calls.withQueryCost_query_bind, bind_assoc, simulateQ_bind]
      refine le_trans (prEvent_bind_le_of_forall_le_of_support _ _ _ fun u _ ↦ ?_) bot_le
      have h0 : ∀ a : (Range × (PK → OracleComp (RandomPermutationOracles + SigningOracle Index M Sig)
          (Index × M × Sig))) × ℕ,
          Pr{let r ← simulateQ (permutationImpl σ)
              (countedAfterPre scheme a.1 (pre + (permutationCallCost t + a.2)))}[
            r.1 = true ∧ r.2 .direct ≤ q] = 0 :=
        fun a ↦ prEvent_countedAfterPre_eq_zero σ scheme q a.1 _ (by omega)
      simp only [bind_assoc, pure_bind, simulateQ_bind]
      exact prEvent_bind_le_of_forall_le_of_support _ _ _ fun a _ ↦ (h0 a).le
    by_cases hc : permutationCallCost t ≤ q - pre
    · rw [Spec.Calls.withQueryCost_query_bind, truncateTwoPhase_query_bind, ite_eq_left hc]
      simp only [bind_assoc, pure_bind, simulateQ_bind]
      refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun u ↦ ?_
      have := ih u (pre + permutationCallCost t)
      rw [show q - pre - permutationCallCost t = q - (pre + permutationCallCost t) from
        (Nat.sub_add_eq _ _ _).symm]
      simpa [Nat.add_assoc] using this
    · rw [Spec.Calls.withQueryCost_query_bind, bind_assoc, simulateQ_bind]
      refine le_trans (prEvent_bind_le_of_forall_le_of_support _ _ _ fun u _ ↦ ?_) bot_le
      simp only [bind_assoc, pure_bind, simulateQ_bind]
      refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun a _ ↦ ?_
      exact (prEvent_countedAfterPre_eq_zero σ scheme q a.1 _ (by omega)).le

/-- Under a fixed permutation: the counted game won with at most `q` calls of the adversary across
both phases, against `plainTwoPhaseGame` won by the adversary cut to `q` calls. -/
theorem prEvent_countedGame_le_truncate (adversary : ForgeryAdversary Range PK Index M Sig)
    (q : ℕ) :
    Pr{let r ← simulateQ (permutationImpl σ) (forgeryGame scheme adversary)}[
        r.1 = true ∧ r.2 .direct ≤ q] ≤
      Pr{let b ← simulateQ (permutationImpl σ)
          (plainTwoPhaseGame scheme (truncateTwoPhase adversary q))}[b = true] := by
  rw [countedGame_eq, plainTwoPhaseGame_eq]
  simpa using prEvent_countedPre_le_truncate σ scheme q adversary 0

end Games

end leanXMSS.Transfer

namespace leanXMSS.Model

variable {Seed Range PK SK Index M Sig : Type} [DecidableEq Index] [DecidableEq M] [DecidableEq Sig]

/-- A mode that counts more kinds charges more work to the adversary's bound: security in a mode
gives security in every larger mode. -/
theorem StronglyUnforgeable.mono_mode {scheme : SignatureScheme Seed Range PK SK Index M Sig}
    {securityBits : ℕ} {mode mode' : Finset QueryKind}
    (h : StronglyUnforgeable scheme mode securityBits) (hsub : mode ⊆ mode') :
    StronglyUnforgeable scheme mode' securityBits := by
  intro q hq1 adversary hq
  refine h q hq1 adversary ?_
  have hq' := (OracleComp.prEvent_eq_one_iff _ _).mp hq
  exact (OracleComp.prEvent_eq_one_iff _ _).mpr fun r hr ↦
    (Finset.sum_le_sum_of_subset hsub).trans (hq' r hr)

end leanXMSS.Model

end
