module

public import Proof.Transfer.BudgetsOnPaths
public import Proof.Transfer.Truncate
public import Proof.Spec.Counted

@[expose] public section

/-!
# From bounds on every path to budgets in the event: correctness and the signing bound

`Model.Correct` and `Model.SignsWithin` bound the probability of a failure with the adversary's
calls of `π` and `π⁻¹` within the budget; `CorrectOnPaths` and `SignsWithinOnPaths`
(`Proof/Transfer/BudgetsOnPaths.lean`) bound adversaries within the budget on every path. The
adversary is cut to the budget: a call beyond it is not asked (`truncateCalls`, and `truncate` of
`Proof/Transfer/Truncate.lean`). Under every fixed permutation, a run of the counted game that fails
within the budget is a run of the game without counts that fails for the cut adversary.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Transfer

open Model Spec.Calls

/-! ## Cutting an adversary without a signing oracle to a budget -/

/-- The answer of a call that is not asked. -/
def idleCall : (t : RandomPermutationOracles.Domain) → RandomPermutationOracles.Range t
  | .inl _ => (0 : Fin _)
  | .inr _ => (Vector.replicate 25 0 : KeccakState)

/-- A computation cut to `b` calls of `π` and `π⁻¹`: a call beyond the budget is not asked, and the
computation goes on with `idleCall`. -/
def truncateCalls {α : Type} (oa : OracleComp RandomPermutationOracles α) :
    ℕ → OracleComp RandomPermutationOracles α :=
  OracleComp.construct (fun a _ ↦ pure a)
    (fun t _ next b ↦
      if permutationCallCost t ≤ b then
        liftM (RandomPermutationOracles.query t) >>= fun u ↦ next u (b - permutationCallCost t)
      else next (idleCall t) b) oa

theorem truncateCalls_pure {α : Type} (a : α) (b : ℕ) :
    truncateCalls (pure a : OracleComp RandomPermutationOracles α) b = pure a := rfl

theorem truncateCalls_query_bind {α : Type} (t : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range t → OracleComp RandomPermutationOracles α) (b : ℕ) :
    truncateCalls (liftM (RandomPermutationOracles.query t) >>= k) b =
      if permutationCallCost t ≤ b then
        liftM (RandomPermutationOracles.query t) >>= fun u ↦
          truncateCalls (k u) (b - permutationCallCost t)
      else truncateCalls (k (idleCall t)) b := by
  rw [truncateCalls, OracleComp.construct_query_bind]
  rfl

/-- The cut computation makes at most `b` calls of `π` and `π⁻¹` on every path. -/
theorem truncateCalls_cost {α : Type} (oa : OracleComp RandomPermutationOracles α) (b : ℕ) :
    QueryCostAtMost (truncateCalls oa b) permutationCallCost b := by
  induction oa using OracleComp.inductionOn generalizing b with
  | pure a => trivial
  | query_bind t k ih =>
    rw [truncateCalls_query_bind]
    split
    · rename_i h
      rw [isWeightBound_query_bind_iff]
      exact ⟨h, fun u ↦ ih u _⟩
    · exact ih _ _

variable (σ : Equiv.Perm KeccakState)

/-- A failure after nothing but failures beyond the budget is beyond the budget. -/
theorem prEvent_bind_eq_zero {α β : Type} (X : OracleComp RandomPermutationOracles α)
    (F : α → OracleComp RandomPermutationOracles β) (P : β → Prop)
    (h : ∀ x, Pr{let y ← simulateQ (permutationImpl σ) (F x)}[P y] = 0) :
    Pr{let y ← simulateQ (permutationImpl σ) (X >>= F)}[P y] = 0 := by
  rw [simulateQ_bind]
  refine le_antisymm ?_ bot_le
  exact prEvent_bind_le_of_forall_le_of_support (simulateQ (permutationImpl σ) X) _ _
    fun x _ ↦ (h x).le

/-- An event after a continuation that is null whenever `Q` fails is at most the event `Q`. -/
theorem prEvent_bind_le_of_null {α β : Type} (X : ProbComp α) (F : α → ProbComp β) (P : β → Prop)
    (Q : α → Prop) (h : ∀ a, ¬Q a → Pr{let y ← F a}[P y] = 0) :
    Pr{let y ← X >>= F}[P y] ≤ Pr{let a ← X}[Q a] := by
  calc Pr{let y ← X >>= F}[P y] ≤ Pr{let a ← X >>= fun a ↦ (pure a : ProbComp α)}[Q a] :=
        prEvent_bind_mono_of_forall_le X F _ P Q fun a ↦ by
          by_cases ha : Q a
          · exact (prEvent_le_one _).trans (le_of_eq (prEvent_eq_one_of_forall_mem_support _ _
              fun b hb ↦ by simp only [support_pure, Set.mem_singleton_iff] at hb; exact hb ▸ ha).symm)
          · rw [h a ha]
            exact bot_le
    _ = Pr{let a ← X}[Q a] := by rw [bind_pure]

/-- The counted run of a computation within the budget `b`, against the plain run of the
computation cut to `b`. -/
theorem prEvent_withQueryCost_le_truncateCalls {α β γ : Type}
    (oa : OracleComp RandomPermutationOracles α) (b : ℕ)
    (F : α × ℕ → OracleComp RandomPermutationOracles β)
    (G : α → OracleComp RandomPermutationOracles γ) (P : β → Prop) (Q : γ → Prop)
    (hF : ∀ x n, b < n → Pr{let y ← simulateQ (permutationImpl σ) (F (x, n))}[P y] = 0)
    (hFG : ∀ x n, n ≤ b → Pr{let y ← simulateQ (permutationImpl σ) (F (x, n))}[P y] ≤
      Pr{let y ← simulateQ (permutationImpl σ) (G x)}[Q y]) :
    Pr{let y ← simulateQ (permutationImpl σ) (withQueryCost permutationCallCost oa >>= F)}[P y] ≤
      Pr{let y ← simulateQ (permutationImpl σ) (truncateCalls oa b >>= G)}[Q y] := by
  induction oa using OracleComp.inductionOn generalizing b F with
  | pure a =>
    rw [withQueryCost_pure, pure_bind, truncateCalls_pure, pure_bind]
    exact hFG a 0 (Nat.zero_le _)
  | query_bind t k ih =>
    rw [withQueryCost_query_bind, truncateCalls_query_bind]
    simp only [bind_assoc, pure_bind]
    split
    · rename_i hc
      rw [bind_assoc, simulateQ_bind, simulateQ_bind]
      refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun u ↦ ?_
      exact ih u (b - permutationCallCost t) (fun r ↦ F (r.1, permutationCallCost t + r.2))
        (fun x n hn ↦ hF x _ (by omega)) (fun x n hn ↦ hFG x _ (by omega))
    · rename_i hc
      refine le_trans (le_of_eq (prEvent_bind_eq_zero σ _ _ _ fun u ↦
        prEvent_bind_eq_zero σ _ _ _ fun r ↦ hF r.1 _ (by omega))) bot_le

/-! ## Correctness -/

variable {Seed PublicKey SecretKey Index Message Signature : Type}
  (scheme : SignatureScheme Seed PublicKey SecretKey Index Message Signature)

/-- The correctness game after the adversary. -/
def correctnessTail (x : Seed × Index × Message) : OracleComp RandomPermutationOracles Bool := do
  let (publicKey, secretKey) ← scheme.generateKeys x.1
  let response ← scheme.sign secretKey x.2.1 x.2.2
  match response with
  | some signature => scheme.verify publicKey x.2.2 signature
  | none => pure false

theorem plainCorrectnessGame_eq
    (adversary : OracleComp RandomPermutationOracles (Seed × Index × Message)) :
    plainCorrectnessGame scheme adversary = adversary >>= correctnessTail scheme := rfl

theorem correctnessGame_eq
    (adversary : OracleComp RandomPermutationOracles (Seed × Index × Message)) :
    correctnessGame scheme adversary =
      withQueryCost permutationCallCost adversary >>= fun r ↦
        correctnessTail scheme r.1 >>= fun accepted ↦ pure (accepted, r.2) := by
  unfold correctnessGame correctnessTail
  refine bind_congr fun r ↦ ?_
  simp only [bind_assoc]
  refine bind_congr fun keys ↦ bind_congr fun response ↦ ?_
  cases response <;> simp

/-- Correctness for adversaries within the budget on every path is correctness. -/
theorem correct_of_onPaths {failure : ℕ → ℝ≥0∞} (h : CorrectOnPaths scheme failure) :
    Correct scheme failure := by
  intro q adversary
  refine le_trans ?_ (h q (truncateCalls adversary q) (truncateCalls_cost adversary q))
  refine prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦ ?_
  rw [correctnessGame_eq, plainCorrectnessGame_eq]
  refine prEvent_withQueryCost_le_truncateCalls σ adversary q _ _ _ _ (fun x n hn ↦ ?_)
    (fun x n hn ↦ ?_)
  · refine prEvent_eq_zero_of_forall_mem_support _ _ fun r hr ↦ ?_
    simp only [simulateQ_bind, simulateQ_pure, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hr
    obtain ⟨a, -, rfl⟩ := hr
    exact fun h ↦ by simp only at h; omega
  · rw [simulateQ_bind]
    refine prEvent_bind_le_of_null _ _ _ _ fun a ha ↦ ?_
    rw [simulateQ_pure]
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun r hr ↦ ?_
    simp only [support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact fun h ↦ ha h.1

/-! ## The signing bound -/

/-- An event on a value that implies another on a value. -/
theorem prEvent_pure_le_pure {α β : Type} (a : α) (b : β) (P : α → Prop) (Q : β → Prop)
    (h : P a → Q b) :
    Pr{let x ← (pure a : ProbComp α)}[P x] ≤ Pr{let y ← (pure b : ProbComp β)}[Q y] := by
  by_cases ha : P a
  · refine (prEvent_le_one _).trans (le_of_eq (prEvent_eq_one_of_forall_mem_support _ _
      fun y hy ↦ ?_).symm)
    simp only [support_pure, Set.mem_singleton_iff] at hy
    exact hy ▸ h ha
  · refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun x hx ↦ ?_)) bot_le
    simp only [support_pure, Set.mem_singleton_iff] at hx
    exact hx ▸ ha

variable [DecidableEq Index]

/-- The signing oracles through a query. -/
theorem signingRun_query_bind {α : Type} (secretKey : SecretKey)
    (t : (RandomPermutationOracles + (Index × Message →ₒ Option Signature)).Domain)
    (k : (RandomPermutationOracles + (Index × Message →ₒ Option Signature)).Range t →
      OracleComp (RandomPermutationOracles + (Index × Message →ₒ Option Signature)) α)
    (L : QueryLog (Index × Message →ₒ Option Signature)) :
    (simulateQ (signingOracles scheme secretKey)
        (liftM ((RandomPermutationOracles + (Index × Message →ₒ Option Signature)).query t) >>=
          k)).run L =
      (signingOracles scheme secretKey t).run L >>= fun p ↦
        (simulateQ (signingOracles scheme secretKey) (k p.1)).run p.2 := by
  rw [simulateQ_query_bind, StateT.run_bind]
  rfl

/-- The signing oracles through a query, with the adversary's own calls counted. -/
theorem countedSigningRun_query_bind {α : Type} (secretKey : SecretKey)
    (t : (RandomPermutationOracles + (Index × Message →ₒ Option Signature)).Domain)
    (k : (RandomPermutationOracles + (Index × Message →ₒ Option Signature)).Range t →
      OracleComp (RandomPermutationOracles + (Index × Message →ₒ Option Signature)) α)
    (L : QueryLog (Index × Message →ₒ Option Signature)) :
    (simulateQ (signingOracles scheme secretKey) (withQueryCost ownCalls
        (liftM ((RandomPermutationOracles + (Index × Message →ₒ Option Signature)).query t) >>=
          k))).run L =
      (signingOracles scheme secretKey t).run L >>= fun p ↦
        (fun z ↦ ((z.1.1, ownCalls t + z.1.2), z.2)) <$>
          (simulateQ (signingOracles scheme secretKey) (withQueryCost ownCalls (k p.1))).run p.2 := by
  rw [withQueryCost_query_bind, signingRun_query_bind]
  refine bind_congr fun p ↦ ?_
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, map_eq_bind_pure_comp]
  rfl

variable (σ : Equiv.Perm KeccakState) in
/-- The counted run of an adversary with the signing oracles within the budget `b`, against the
plain run of the adversary cut to `b`. -/
theorem prEvent_countedSigningRun_le_truncate {α β γ : Type} (secretKey : SecretKey)
    (oa : OracleComp (RandomPermutationOracles + (Index × Message →ₒ Option Signature)) α)
    (b : ℕ) (L : QueryLog (Index × Message →ₒ Option Signature))
    (F : (α × ℕ) × QueryLog (Index × Message →ₒ Option Signature) →
      OracleComp RandomPermutationOracles β)
    (G : α × QueryLog (Index × Message →ₒ Option Signature) → OracleComp RandomPermutationOracles γ)
    (P : β → Prop) (Q : γ → Prop)
    (hF : ∀ x n L', b < n → Pr{let y ← simulateQ (permutationImpl σ) (F ((x, n), L'))}[P y] = 0)
    (hFG : ∀ x n L', n ≤ b → Pr{let y ← simulateQ (permutationImpl σ) (F ((x, n), L'))}[P y] ≤
      Pr{let y ← simulateQ (permutationImpl σ) (G (x, L'))}[Q y]) :
    Pr{let y ← simulateQ (permutationImpl σ)
        ((simulateQ (signingOracles scheme secretKey) (withQueryCost ownCalls oa)).run L >>= F)}[
          P y] ≤
      Pr{let y ← simulateQ (permutationImpl σ)
          ((simulateQ (signingOracles scheme secretKey) (truncate ownCalls oa b)).run L >>= G)}[
            Q y] := by
  induction oa using OracleComp.inductionOn generalizing b L F with
  | pure a =>
    simp only [withQueryCost_pure, truncate_pure, simulateQ_pure, StateT.run_pure, pure_bind]
    exact hFG a 0 L (Nat.zero_le _)
  | query_bind t k ih =>
    rw [countedSigningRun_query_bind, bind_assoc, truncate_query_bind]
    split
    · rename_i hc
      rw [signingRun_query_bind, bind_assoc, simulateQ_bind, simulateQ_bind]
      refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun p ↦ ?_
      rw [bind_map_left]
      exact ih p.1 (b - ownCalls t) p.2 (fun z ↦ F ((z.1.1, ownCalls t + z.1.2), z.2))
        (fun x n L' hn ↦ hF x (ownCalls t + n) L' (by omega))
        (fun x n L' hn ↦ hFG x (ownCalls t + n) L' (by omega))
    · rename_i hc
      refine le_trans (le_of_eq (prEvent_bind_eq_zero σ _ _ _ fun p ↦ ?_)) bot_le
      rw [bind_map_left]
      exact prEvent_bind_eq_zero σ _ _ _ fun z ↦ hF _ _ _ (by omega)

theorem signingCostGame_eq'
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Index × Message →ₒ Option Signature))
        (Index × Message)) :
    signingCostGame scheme adversary =
      liftM scheme.sampleSeed >>= fun seed ↦ scheme.generateKeys seed >>= fun keys ↦
        (simulateQ (signingOracles scheme keys.2) (withQueryCost ownCalls (adversary keys.1))).run
          [] >>= fun z ↦
          withQueryCost permutationCallCost (scheme.sign keys.2 z.1.1.1 z.1.1.2) >>= fun r ↦
            pure (decide (((z.2 ++ [⟨z.1.1, r.1⟩] : QueryLog (Index × Message →ₒ Option Signature)).map
              fun entry ↦ entry.1.1).Nodup), r.1, r.2,
              z.1.2) :=
  rfl

theorem plainSigningCostGame_eq'
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Index × Message →ₒ Option Signature))
        (Index × Message)) :
    plainSigningCostGame scheme adversary =
      liftM scheme.sampleSeed >>= fun seed ↦ scheme.generateKeys seed >>= fun keys ↦
        (simulateQ (signingOracles scheme keys.2) (adversary keys.1)).run [] >>= fun z ↦
          withQueryCost permutationCallCost (scheme.sign keys.2 z.1.1 z.1.2) >>= fun r ↦
            pure (decide (((z.2 ++ [⟨z.1, r.1⟩] : QueryLog (Index × Message →ₒ Option Signature)).map
              fun entry ↦ entry.1.1).Nodup), r.1, r.2) :=
  rfl

/-- The signing bound for adversaries within the budget on every path is the signing bound. -/
theorem signsWithin_of_onPaths {calls : ℕ} {failure : ℕ → ℝ≥0∞}
    (h : SignsWithinOnPaths scheme calls failure) : SignsWithin scheme calls failure := by
  intro q adversary
  refine le_trans ?_ (h q (fun pk ↦ truncate ownCalls (adversary pk) q)
    (fun pk ↦ truncate_cost _ _ _))
  refine prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦ ?_
  rw [signingCostGame_eq', plainSigningCostGame_eq', simulateQ_bind, simulateQ_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun seed ↦ ?_
  rw [simulateQ_bind, simulateQ_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun keys ↦ ?_
  refine prEvent_countedSigningRun_le_truncate scheme σ keys.2 (adversary keys.1) q [] _ _ _ _
    (fun x n L' hn ↦ ?_) (fun x n L' hn ↦ ?_)
  · refine prEvent_bind_eq_zero σ _ _ _ fun r ↦ ?_
    rw [simulateQ_pure]
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun y hy ↦ ?_
    simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact fun h' ↦ by simp only at h'; omega
  · rw [simulateQ_bind, simulateQ_bind]
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun r ↦ ?_
    rw [simulateQ_pure, simulateQ_pure]
    exact prEvent_pure_le_pure _ _ _ _ fun h' ↦ ⟨h'.1, h'.2.1⟩

end leanXMSS.Transfer

end
