module

public import Proof.Transfer.OnPaths
public import Proof.Spec.Eager

/-!
# Cutting an adversary to a budget

An adversary cut to a budget of some cost (`truncate`): a query whose cost exceeds what is left is
not asked, and the adversary goes on with a fixed answer (`idleAnswer`). The cut adversary is within
the budget on every path (`truncate_cost`), keeps every bound of the adversary in another cost
(`QueryCostAtMost.truncate`), and is the adversary when the adversary is within the budget
(`truncate_eq_self`).

Cut to `N` signing requests, an adversary wins the proofs' game as often when no winning transcript
has more than `N` requests (`prEvent_phase_le_truncate_signing`).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Transfer

open Model Transfer

variable {Req Resp : Type} [Inhabited Resp]

/-- The answer of a query that is not asked. -/
def idleAnswer : (t : (RandomPermutationOracles + (Req →ₒ Resp)).Domain) →
    (RandomPermutationOracles + (Req →ₒ Resp)).Range t
  | .inl (.inl _) => (0 : Fin _)
  | .inl (.inr _) => (Vector.replicate 25 0 : KeccakState)
  | .inr _ => (default : Resp)

/-- An adversary cut to a budget `b` of the cost `cost`: a query whose cost exceeds what is left is
not asked, and the adversary goes on with `idleAnswer`. -/
def truncate (cost : (RandomPermutationOracles + (Req →ₒ Resp)).Domain → ℕ) {α : Type}
    (oa : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) :
    ℕ → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α :=
  OracleComp.construct (fun a _ ↦ pure a)
    (fun t _ next b ↦
      if cost t ≤ b then
        liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query t) >>= fun u ↦ next u (b - cost t)
      else next (idleAnswer t) b) oa

variable (cost : (RandomPermutationOracles + (Req →ₒ Resp)).Domain → ℕ)

theorem truncate_pure {α : Type} (a : α) (b : ℕ) :
    truncate cost (pure a : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) b =
      pure a := rfl

theorem truncate_query_bind {α : Type} (t : (RandomPermutationOracles + (Req →ₒ Resp)).Domain)
    (k : (RandomPermutationOracles + (Req →ₒ Resp)).Range t →
      OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) (b : ℕ) :
    truncate cost (liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query t) >>= k) b =
      if cost t ≤ b then
        liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query t) >>= fun u ↦
          truncate cost (k u) (b - cost t)
      else truncate cost (k (idleAnswer t)) b := by
  rw [truncate, OracleComp.construct_query_bind]
  rfl

/-- The cut adversary is within the budget on every path. -/
theorem truncate_cost {α : Type} (oa : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α)
    (b : ℕ) : QueryCostAtMost (truncate cost oa b) cost b := by
  induction oa using OracleComp.inductionOn generalizing b with
  | pure a => trivial
  | query_bind t k ih =>
    rw [truncate_query_bind]
    split
    · rename_i h
      rw [isWeightBound_query_bind_iff]
      exact ⟨h, fun u ↦ ih u _⟩
    · exact ih _ _

/-- The cut adversary keeps the adversary's bounds in every cost. -/
theorem _root_.leanXMSS.Transfer.QueryCostAtMost.truncate {α : Type}
    {oa : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α}
    {w : (RandomPermutationOracles + (Req →ₒ Resp)).Domain → ℕ} {Q : ℕ}
    (h : QueryCostAtMost oa w Q) (b : ℕ) : QueryCostAtMost (Transfer.truncate cost oa b) w Q := by
  induction oa using OracleComp.inductionOn generalizing b Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    rw [truncate_query_bind]
    split
    · rw [isWeightBound_query_bind_iff]
      exact ⟨h.1, fun u ↦ ih u (h.2 u) _⟩
    · exact (ih _ (h.2 _) _).mono (Nat.sub_le _ _)

/-- An adversary within the budget is not cut. -/
theorem truncate_eq_self {α : Type}
    {oa : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α} {b : ℕ}
    (h : QueryCostAtMost oa cost b) : truncate cost oa b = oa := by
  induction oa using OracleComp.inductionOn generalizing b with
  | pure a => rfl
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    rw [truncate_query_bind, ite_eq_left h.1]
    exact bind_congr fun u ↦ ih u (h.2 u)

/-! ## Cutting the signing requests -/

variable (σ : Equiv.Perm KeccakState) (sign : Req → OracleComp RandomPermutationOracles Resp)

omit [Inhabited Resp] in
/-- The signing phase from a transcript longer than `B`: an event null on such transcripts is
null. -/
theorem prEvent_phase_eq_zero {α γ : Type} (B : ℕ)
    (F : α × QueryLog (Req →ₒ Resp) → OracleComp RandomPermutationOracles γ) (P : γ → Prop)
    (hF : ∀ x (L : QueryLog (Req →ₒ Resp)), B < L.length →
      Pr{let y ← simulateQ (permutationImpl σ) (F (x, L))}[P y] = 0)
    (oa : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α)
    (L : QueryLog (Req →ₒ Resp)) (hL : B < L.length) :
    Pr{let y ← simulateQ (permutationImpl σ)
        (phase sign oa >>= fun z ↦ F (z.1, L ++ z.2))}[P y] = 0 := by
  induction oa using OracleComp.inductionOn generalizing L with
  | pure a =>
    rw [phase_pure, pure_bind, List.append_nil]
    exact hF a L hL
  | query_bind t k ih =>
    rcases t with t | r
    · rw [phase_query_bind_inl, bind_assoc, simulateQ_bind]
      exact le_antisymm (prEvent_bind_le_of_forall_le_of_support _ _ _ fun u _ ↦
        (ih u L hL).le) bot_le
    · rw [phase_query_bind_inr, bind_assoc, simulateQ_bind]
      refine le_antisymm (prEvent_bind_le_of_forall_le_of_support _ _ _ fun u _ ↦ ?_) bot_le
      rw [bind_map_left]
      have := ih u (L ++ [⟨r, u⟩]) (by rw [List.length_append]; omega)
      simp only [List.append_assoc, List.cons_append, List.nil_append] at this
      exact this.le

/-- Under a fixed permutation: an event of the signing phase that is null on transcripts longer than
`B` is as likely for the adversary cut to `B` signing requests. -/
theorem prEvent_phase_le_truncate_signing {α γ : Type} (B : ℕ)
    (F : α × QueryLog (Req →ₒ Resp) → OracleComp RandomPermutationOracles γ) (P : γ → Prop)
    (hF : ∀ x (L : QueryLog (Req →ₒ Resp)), B < L.length →
      Pr{let y ← simulateQ (permutationImpl σ) (F (x, L))}[P y] = 0)
    (oa : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α)
    (L : QueryLog (Req →ₒ Resp)) :
    Pr{let y ← simulateQ (permutationImpl σ)
        (phase sign oa >>= fun z ↦ F (z.1, L ++ z.2))}[P y] ≤
      Pr{let y ← simulateQ (permutationImpl σ)
          (phase sign (truncate SufCma.signingRequestCost oa (B - L.length)) >>= fun z ↦
            F (z.1, L ++ z.2))}[P y] := by
  induction oa using OracleComp.inductionOn generalizing L with
  | pure a =>
    rw [truncate_pure]
  | query_bind t k ih =>
    rcases t with t | r
    · rw [truncate_query_bind, ite_eq_left (show SufCma.signingRequestCost
          (Sum.inl t : (RandomPermutationOracles + (Req →ₒ Resp)).Domain) ≤ _ from Nat.zero_le _),
        phase_query_bind_inl,
        phase_query_bind_inl, bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind]
      refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun u ↦ ?_
      have := ih u L
      rwa [show B - L.length - SufCma.signingRequestCost
          (Sum.inl t : (RandomPermutationOracles + (Req →ₒ Resp)).Domain) =
        B - L.length from Nat.sub_zero _]
    · by_cases hs : SufCma.signingRequestCost
          (Sum.inr r : (RandomPermutationOracles + (Req →ₒ Resp)).Domain) ≤ B - L.length
      · rw [truncate_query_bind, ite_eq_left hs, phase_query_bind_inr, phase_query_bind_inr,
          bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind]
        refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun u ↦ ?_
        rw [bind_map_left, bind_map_left]
        have := ih u (L ++ [⟨r, u⟩])
        simp only [List.append_assoc, List.cons_append, List.nil_append,
          List.length_append, List.length_singleton] at this
        rwa [show B - L.length - SufCma.signingRequestCost
            (Sum.inr r : (RandomPermutationOracles + (Req →ₒ Resp)).Domain) =
          B - (L.length + 1) from (Nat.sub_add_eq _ _ _).symm]
      · have hlt : B < L.length + 1 := by
          simp only [SufCma.signingRequestCost] at hs
          omega
        rw [phase_query_bind_inr, bind_assoc, simulateQ_bind]
        refine le_trans (le_of_eq ?_) bot_le
        refine le_antisymm (prEvent_bind_le_of_forall_le_of_support _ _ _ fun u _ ↦ ?_) bot_le
        rw [bind_map_left]
        have := prEvent_phase_eq_zero σ sign B F P hF (k u) (L ++ [⟨r, u⟩])
          (by rw [List.length_append, List.length_singleton]; exact hlt)
        simp only [List.append_assoc, List.cons_append, List.nil_append] at this
        exact this.le

end leanXMSS.Transfer

end
