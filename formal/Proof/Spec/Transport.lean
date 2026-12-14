module

public import Proof.Transfer.Truncate
public import Proof.Spec.Eager

@[expose] public section

/-!
# Two encodings of one scheme

Two schemes that compute the same values in two encodings, under every fixed permutation, have the
same security (`Encoding.stronglyUnforgeableOnPaths`). The adversary against the scheme `new` is run
against `old`: its signing requests are decoded (an index by `index`, a message by `message`), the
answers encoded (`response`), and its signature decoded (`signature`). Distinct indices and messages
decode distinctly (`index_injective`, `message_injective`), and a signature that `new` accepts
decodes to one that `old` accepts and encodes back to it (`verify_wins`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Model

open Transfer

variable {Seed Range PK SK Index M Sig Seed' Range' PK' SK' Index' M' Sig' : Type}

/-! ## Under a fixed permutation -/

/-- Coins drawn in the model, under a fixed permutation, are coins. -/
theorem simulateQ_permutationImpl_liftM {α : Type} (σ : Equiv.Perm KeccakState) (p : ProbComp α) :
    simulateQ (permutationImpl σ) (liftM p : OracleComp RandomPermutationOracles α) = p := by
  change simulateQ (permutationImpl σ) (OracleComp.liftComp p RandomPermutationOracles) = p
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n k ih =>
    rw [OracleComp.liftComp_bind, OracleComp.liftComp_query]
    simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
    change simulateQ (permutationImpl σ) (liftM (RandomPermutationOracles.query (.inl n)) >>= fun u ↦
      OracleComp.liftComp (k u) RandomPermutationOracles) = _
    rw [simulateQ_bind, simulateQ_spec_query]
    simp only [ih]
    rfl

/-! ## The reduction's translation of queries -/

variable {Req Resp Req' Resp' : Type}

/-- An adversary's queries in one encoding as queries in the other: coins and the permutation as they
are, a signing request decoded and its answer encoded. -/
def translate (request : Req' → Req) (response : Resp → Resp') :
    QueryImpl (RandomPermutationOracles + (Req' →ₒ Resp'))
      (OracleComp (RandomPermutationOracles + (Req →ₒ Resp)))
  | .inl t => liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inl t))
  | .inr m => response <$> liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inr (request m)))

theorem translate_adversaryPermutationCost (request : Req' → Req) (response : Resp → Resp')
    (t : (RandomPermutationOracles + (Req' →ₒ Resp')).Domain) :
    QueryCostAtMost (translate request response t) SufCma.adversaryPermutationCost
      (SufCma.adversaryPermutationCost t) := by
  rcases t with t | m
  · exact isWeightBound_query _ _
  · exact isWeightBound_map _ ((isWeightBound_query _ _).mono
      (by simp [SufCma.adversaryPermutationCost]))

/-- Under a fixed permutation, with signers that return the same values in the two encodings, an
event of the signing phase in one encoding implies the corresponding event of the translated
adversary's phase in the other. -/
theorem prEvent_phase_translate_le (σ : Equiv.Perm KeccakState) (request : Req' → Req)
    (response : Resp → Resp') (signOld : Req → OracleComp RandomPermutationOracles Resp)
    (signNew : Req' → OracleComp RandomPermutationOracles Resp') (value : Req → Resp)
    (hOld : ∀ m, simulateQ (permutationImpl σ) (signOld m) = pure (value m))
    (hNew : ∀ m, simulateQ (permutationImpl σ) (signNew m) = pure (response (value (request m))))
    {α : Type} (oa : OracleComp (RandomPermutationOracles + (Req' →ₒ Resp')) α) :
    ∀ (P : α → QueryLog (Req' →ₒ Resp') → Prop) (Q : α → QueryLog (Req →ₒ Resp) → Prop),
      (∀ a (L : List (Req' × Resp)), P a (L.map fun e ↦ ⟨e.1, response e.2⟩) →
        Q a (L.map fun e ↦ ⟨request e.1, e.2⟩)) →
      Pr{let z ← simulateQ (permutationImpl σ) (phase signNew oa)}[P z.1 z.2] ≤
        Pr{let z ← simulateQ (permutationImpl σ)
                (phase signOld (simulateQ (translate request response) oa))}[Q z.1 z.2] := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro P Q h
    simp only [simulateQ_pure, phase_pure]
    by_cases hP : P a []
    · have hQ : Q a [] := h a [] hP
      simp [hP, hQ]
    · simp [hP]
  | query_bind t k ih =>
    intro P Q h
    rcases t with t | m
    · have hR : simulateQ (translate request response)
          (liftM ((RandomPermutationOracles + (Req' →ₒ Resp')).query (.inl t)) >>= k) =
          liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inl t)) >>= fun u ↦
            simulateQ (translate request response) (k u) := by
        rw [simulateQ_bind, simulateQ_spec_query]
        rfl
      rw [hR, phase_query_bind_inl, phase_query_bind_inl, simulateQ_bind, simulateQ_bind]
      exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun u ↦ ih u P Q h
    · have hR : simulateQ (translate request response)
          (liftM ((RandomPermutationOracles + (Req' →ₒ Resp')).query (.inr m)) >>= k) =
          liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inr (request m))) >>= fun u ↦
            simulateQ (translate request response) (k (response u)) := by
        rw [simulateQ_bind, simulateQ_spec_query]
        simp [translate]
      rw [hR, phase_query_bind_inr, phase_query_bind_inr, simulateQ_bind, simulateQ_bind, hOld, hNew,
        pure_bind, pure_bind, simulateQ_map, simulateQ_map, prEvent_map, prEvent_map]
      exact ih (response (value (request m)))
        (fun a w ↦ P a ((⟨m, response (value (request m))⟩ : (_ : Req') × Resp') :: w))
        (fun a w ↦ Q a ((⟨request m, value (request m)⟩ : (_ : Req) × Resp) :: w))
        fun a L hP ↦ h a ((m, value (request m)) :: L) hP

/-! ## Two encodings of one scheme -/

/-- `new` is `old` in another encoding: under every fixed permutation the algorithms of both return
values, and those of `new` are the encodings of those of `old`. A request of `new` decodes to one of
`old` (its index by the injective `index`, its message by the injective `message`), an answer of
`old` encodes to one of `new` (`response`), and a signature of `new` decodes to one of `old`
(`signature`): one that `new` accepts decodes to one that `old` accepts and encodes back to it. -/
structure Encoding (old : SignatureScheme Seed Range PK SK Index M Sig)
    (new : SignatureScheme Seed' Range' PK' SK' Index' M' Sig') where
  seed : Seed' → Seed
  range : Range' → Range
  publicKey : PK → PK'
  index : Index' → Index
  message : M' → M
  response : Option Sig → Option Sig'
  signature : Sig' → Sig
  index_injective : Function.Injective index
  message_injective : Function.Injective message
  seed_uniform : seed <$> new.sampleSeed =ᵈ old.sampleSeed
  keysOld : Equiv.Perm KeccakState → Seed → Range → PK × SK
  signOld : Equiv.Perm KeccakState → SK → Index → M → Option Sig
  verifyOld : Equiv.Perm KeccakState → PK → Index → M → Sig → Bool
  keysNew : Equiv.Perm KeccakState → Seed' → Range' → PK' × SK'
  signNew : Equiv.Perm KeccakState → SK' → Index' → M' → Option Sig'
  verifyNew : Equiv.Perm KeccakState → PK' → Index' → M' → Sig' → Bool
  keysOld_eq : ∀ σ s r, simulateQ (permutationImpl σ) (old.generateKeys s r) = pure (keysOld σ s r)
  signOld_eq : ∀ σ sk i m,
    simulateQ (permutationImpl σ) (old.sign sk i m) = pure (signOld σ sk i m)
  verifyOld_eq : ∀ σ pk i m s,
    simulateQ (permutationImpl σ) (old.verify pk i m s) = pure (verifyOld σ pk i m s)
  keysNew_eq : ∀ σ s r, simulateQ (permutationImpl σ) (new.generateKeys s r) = pure (keysNew σ s r)
  signNew_eq : ∀ σ sk i m,
    simulateQ (permutationImpl σ) (new.sign sk i m) = pure (signNew σ sk i m)
  verifyNew_eq : ∀ σ pk i m s,
    simulateQ (permutationImpl σ) (new.verify pk i m s) = pure (verifyNew σ pk i m s)
  publicKey_eq : ∀ σ s r, (keysNew σ s r).1 = publicKey (keysOld σ (seed s) (range r)).1
  sign_eq : ∀ σ s r i m,
    signNew σ (keysNew σ s r).2 i m =
      response (signOld σ (keysOld σ (seed s) (range r)).2 (index i) (message m))
  verify_wins : ∀ σ pk i m s, verifyNew σ (publicKey pk) i m s = true →
    verifyOld σ pk (index i) (message m) (signature s) = true ∧
      response (some (signature s)) = some s

variable {old : SignatureScheme Seed Range PK SK Index M Sig}
  {new : SignatureScheme Seed' Range' PK' SK' Index' M' Sig'}

/-- A request of `new` decoded. -/
def Encoding.request (e : Encoding old new) (r : Index' × M') : Index × M :=
  (e.index r.1, e.message r.2)

/-- A forgery of `new` decoded. -/
def Encoding.forgery (e : Encoding old new) (f : Index' × M' × Sig') : Index × M × Sig :=
  (e.index f.1, e.message f.2.1, e.signature f.2.2)

/-- The phase-2 adversary against `old` that runs a phase-2 adversary against `new`. -/
def Encoding.phase2 (e : Encoding old new)
    (cont : PK' → OracleComp (RandomPermutationOracles + SigningOracle Index' M' Sig')
      (Index' × M' × Sig'))
    (pk : PK) : OracleComp (RandomPermutationOracles + SigningOracle Index M Sig) (Index × M × Sig) :=
  e.forgery <$> simulateQ (translate e.request e.response) (cont (e.publicKey pk))

/-- The two-phase adversary against `old` that runs a two-phase adversary against `new`. -/
def Encoding.adversary (e : Encoding old new)
    (adversary : ForgeryAdversary Range' PK' Index' M' Sig') :
    ForgeryAdversary Range PK Index M Sig :=
  Functor.map (f := OracleComp RandomPermutationOracles)
    (fun p ↦ (e.range p.1, e.phase2 p.2)) adversary

theorem Encoding.adversary_cost (e : Encoding old new)
    {adversary : ForgeryAdversary Range' PK' Index' M' Sig'} {q : ℕ}
    (hq : TwoPhaseQueryCostAtMost adversary q) :
    TwoPhaseQueryCostAtMost (e.adversary adversary) q := by
  induction adversary using OracleComp.inductionOn generalizing q with
  | pure p =>
    rw [Encoding.adversary, map_pure, twoPhaseQueryCostAtMost_pure]
    rw [twoPhaseQueryCostAtMost_pure] at hq
    intro pk
    rw [ownCalls_eq_adversaryPermutationCost]
    exact isWeightBound_map _ (queryCostAtMost_simulateQ _ _ _
      (translate_adversaryPermutationCost e.request e.response)
      (by rw [← ownCalls_eq_adversaryPermutationCost]; exact hq _))
  | query_bind t k ih =>
    rw [Encoding.adversary, map_bind, twoPhaseQueryCostAtMost_query_bind]
    rw [twoPhaseQueryCostAtMost_query_bind] at hq
    exact ⟨hq.1, fun u ↦ ih u (hq.2 u)⟩

variable [DecidableEq Index] [DecidableEq M] [DecidableEq Sig] [DecidableEq Index']
  [DecidableEq M'] [DecidableEq Sig']

/-- A forgery that wins against `new` decodes to one that wins against `old`, on the decoded
transcript. -/
theorem Encoding.wins (e : Encoding old new) (σ : Equiv.Perm KeccakState) (r : Range') (pk : PK)
    (f : Index' × M' × Sig') (L : List ((Index' × M') × Option Sig))
    (h : ((new.toSufCma r).winningCondition (L.map fun x ↦ ⟨x.1, e.response x.2⟩) f &&
      e.verifyNew σ (e.publicKey pk) f.1 f.2.1 f.2.2) = true) :
    ((old.toSufCma (e.range r)).winningCondition (L.map fun x ↦ ⟨e.request x.1, x.2⟩)
      (e.forgery f) &&
      e.verifyOld σ pk (e.forgery f).1 (e.forgery f).2.1 (e.forgery f).2.2) = true := by
  simp only [SignatureScheme.toSufCma, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨hnodup, hfresh⟩, hver⟩ := h
  obtain ⟨hverOld, hsig⟩ := e.verify_wins σ pk f.1 f.2.1 f.2.2 hver
  refine ⟨⟨?_, ?_⟩, hverOld⟩
  · simp only [NoIndexReused, List.map_map] at hnodup ⊢
    have := List.Nodup.map e.index_injective hnodup
    simp only [List.map_map] at this
    convert this using 2
    rfl
  · rintro ⟨entry, hentry, hreq, hs⟩
    simp only [List.mem_map] at hentry
    obtain ⟨x, hx, rfl⟩ := hentry
    simp only [Encoding.request, Encoding.forgery, Prod.mk.injEq] at hreq
    obtain ⟨hi, hm⟩ := hreq
    exact hfresh ⟨_, List.mem_map_of_mem hx, Prod.ext (e.index_injective hi) (e.message_injective hm),
      by simp only [Encoding.forgery] at hs ⊢; rw [hs, hsig]⟩

/-- Security carries over from `old` to `new`. -/
theorem Encoding.stronglyUnforgeableOnPaths (e : Encoding old new)
    {slack securityBits : ℕ} (h : StronglyUnforgeableOnPaths old slack securityBits) :
    StronglyUnforgeableOnPaths new slack securityBits := by
  intro q adversary hq
  refine le_trans ?_ (h q (e.adversary adversary) (e.adversary_cost hq))
  refine prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦ ?_
  have hphase2 : ∀ (r : Range')
      (cont : PK' → OracleComp (RandomPermutationOracles + SigningOracle Index' M' Sig')
        (Index' × M' × Sig')),
      Pr{let b ← simulateQ (permutationImpl σ) (SufCma.forgeryGame (new.toSufCma r) cont)}[
          b = true] ≤
        Pr{let b ← simulateQ (permutationImpl σ)
            (SufCma.forgeryGame (old.toSufCma (e.range r)) (e.phase2 cont))}[b = true] := by
    intro r cont
    let N : Seed' → ProbComp Bool := fun s ↦
      (fun z : (Index' × M' × Sig') × QueryLog (SigningOracle Index' M' Sig') ↦
        (new.toSufCma r).winningCondition z.2 z.1 &&
          e.verifyNew σ (e.keysNew σ s r).1 z.1.1 z.1.2.1 z.1.2.2) <$>
        simulateQ (permutationImpl σ)
          (phase ((new.toSufCma r).sign (e.keysNew σ s r).2) (cont (e.keysNew σ s r).1))
    let O : Seed → ProbComp Bool := fun s ↦
      (fun z : (Index × M × Sig) × QueryLog (SigningOracle Index M Sig) ↦
        (old.toSufCma (e.range r)).winningCondition z.2 z.1 &&
          e.verifyOld σ (e.keysOld σ s (e.range r)).1 z.1.1 z.1.2.1 z.1.2.2) <$>
        simulateQ (permutationImpl σ)
          (phase ((old.toSufCma (e.range r)).sign (e.keysOld σ s (e.range r)).2)
            (e.phase2 cont (e.keysOld σ s (e.range r)).1))
    have hN : simulateQ (permutationImpl σ) (SufCma.forgeryGame (new.toSufCma r) cont) =
        new.sampleSeed >>= N := by
      rw [Model.forgeryGame_eq]
      simp only [simulateQ_bind, simulateQ_pure, simulateQ_permutationImpl_liftM, N]
      refine bind_congr fun s ↦ ?_
      simp only [SignatureScheme.toSufCma, e.keysNew_eq, e.verifyNew_eq, pure_bind, bind_pure_comp,
        map_pure]
    have hO : simulateQ (permutationImpl σ)
        (SufCma.forgeryGame (old.toSufCma (e.range r)) (e.phase2 cont)) =
        old.sampleSeed >>= O := by
      rw [Model.forgeryGame_eq]
      simp only [simulateQ_bind, simulateQ_pure, simulateQ_permutationImpl_liftM, O]
      refine bind_congr fun s ↦ ?_
      simp only [SignatureScheme.toSufCma, e.keysOld_eq, e.verifyOld_eq, pure_bind, bind_pure_comp,
        map_pure]
    rw [hN, hO]
    have hstep : ∀ s, Pr{let b ← N s}[b = true] ≤ Pr{let b ← O (e.seed s)}[b = true] := by
      intro s
      simp only [N, O]
      rw [Encoding.phase2, phase_map, simulateQ_map, prEvent_map, prEvent_map, prEvent_map,
        e.publicKey_eq]
      exact prEvent_phase_translate_le σ e.request e.response
        ((old.toSufCma (e.range r)).sign (e.keysOld σ (e.seed s) (e.range r)).2)
        ((new.toSufCma r).sign (e.keysNew σ s r).2)
        (fun req ↦ e.signOld σ (e.keysOld σ (e.seed s) (e.range r)).2 req.1 req.2)
        (fun req ↦ e.signOld_eq σ _ req.1 req.2) (fun req ↦ by
          change simulateQ (permutationImpl σ) (new.sign _ req.1 req.2) = _
          rw [e.signNew_eq, e.sign_eq]
          rfl) _
        (fun a w ↦ ((new.toSufCma r).winningCondition w a &&
          e.verifyNew σ (e.publicKey (e.keysOld σ (e.seed s) (e.range r)).1) a.1 a.2.1 a.2.2) = true)
        (fun a w ↦ ((old.toSufCma (e.range r)).winningCondition w (e.forgery a) &&
          e.verifyOld σ (e.keysOld σ (e.seed s) (e.range r)).1 (e.forgery a).1 (e.forgery a).2.1
            (e.forgery a).2.2) = true)
        fun a L hP ↦ e.wins σ r _ a L hP
    calc Pr{let b ← new.sampleSeed >>= N}[b = true]
        ≤ Pr{let b ← new.sampleSeed >>= fun s ↦ O (e.seed s)}[b = true] :=
          prEvent_bind_mono_of_forall_le _ _ _ _ _ hstep
      _ = Pr{let b ← old.sampleSeed >>= O}[b = true] := by
          rw [← (e.seed_uniform.bind_left _).prEvent_eq, bind_map_left]
  have hNgame : plainTwoPhaseGame new adversary =
      (do let pair ← adversary; SufCma.forgeryGame (new.toSufCma pair.1) pair.2) := rfl
  have hOgame : plainTwoPhaseGame old (e.adversary adversary) =
      (do let pair ← adversary
          SufCma.forgeryGame (old.toSufCma (e.range pair.1)) (e.phase2 pair.2)) := by
    rw [Encoding.adversary]
    change (Functor.map (f := OracleComp RandomPermutationOracles) _ adversary >>= _) = _
    rw [bind_map_left]
    rfl
  rw [hNgame, hOgame, simulateQ_bind, simulateQ_bind]
  exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun pair ↦ hphase2 pair.1 pair.2

end leanXMSS.Model

end
