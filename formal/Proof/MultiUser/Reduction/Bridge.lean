module

public import Proof.MultiUser.Reduction.Game
public import Proof.MultiUser.Unified.Bridge
public import Proof.MultiUser.Infrastructure.Coupled
public import Proof.MultiUser.Infrastructure.Average
public import Proof.MultiUser.Plain
public import Proof.Transfer.AdvBudget
public import Proof.Rpm.Cost

@[expose] public section

/-!
# From the random-oracle experiment of `N` users to `seededGame`

For an adversary `main` of `romExperiment xofPrefix (schemeWithHash.users N) main` that makes at
most `q` hash calls on every path (`advHashCalls`), its winning probability is at most the average
over `seeds : Fin N → MasterSeed` of the probability that `seededGame (q + 114) (uMain main) seeds`
satisfies `Won` (`romWin_le_average_seededGame`).
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.MultiUser.Core

open leanXMSS.HashSig leanXMSS.Generic leanXMSS.Generic.Verification
  leanXMSS.Generic.KeyGenerationAndSigning leanXMSS.Generic.RandomPermutationModel
  leanXMSS.HashSig.OverPermutation leanXMSS.MultiUser leanXMSS.MultiUser.Cover
  RandomOracleModel Transfer Model

variable [leanXMSS.Generic.Pruning]

attribute [local irreducible] Codeword.decode sequenceFin walkChain foldPath buildTree
  chainCount logLifetime lifetime

variable {N : ℕ}

/-! ## Coupling under a path-wise query budget -/

section Coupling

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {m₁ m₂ : Type → Type} [Monad m₁] [LawfulMonad m₁]
  [Monad m₂] [LawfulMonad m₂] {σ₁ σ₂ α : Type}

theorem expectedValue_run_le_of_budget (D₁ : Runner m₁ σ₁) (D₂ : Runner m₂ σ₂)
    (h₁ : QueryImpl spec m₁) (h₂ : QueryImpl spec m₂) (cost : ι → ℕ) (R : ℕ → σ₁ → σ₂ → Prop)
    (hstep : ∀ t b s₁ s₂, R b s₁ s₂ → cost t ≤ b →
      ∃ J : ProbComp (spec.Range t × σ₁ × σ₂),
        (∀ f : spec.Range t × σ₁ → ℝ≥0∞,
          expectedValue (D₁.run (h₁ t) s₁) f = expectedValue J fun j => f (j.1, j.2.1)) ∧
        (∀ f : spec.Range t × σ₂ → ℝ≥0∞,
          expectedValue (D₂.run (h₂ t) s₂) f = expectedValue J fun j => f (j.1, j.2.2)) ∧
        ∀ j ∈ support J, R (b - cost t) j.2.1 j.2.2)
    (g₁ : α × σ₁ → ℝ≥0∞) (g₂ : α × σ₂ → ℝ≥0∞)
    (hg : ∀ a b s₁ s₂, R b s₁ s₂ → g₁ (a, s₁) ≤ g₂ (a, s₂))
    (oa : OracleComp spec α) (b : ℕ) (hb : QueryCostAtMost oa cost b) (s₁ : σ₁) (s₂ : σ₂)
    (hR : R b s₁ s₂) :
    expectedValue (D₁.run (simulateQ h₁ oa) s₁) g₁ ≤
      expectedValue (D₂.run (simulateQ h₂ oa) s₂) g₂ := by
  induction oa using OracleComp.inductionOn generalizing b s₁ s₂ with
  | pure x =>
    rw [simulateQ_pure, simulateQ_pure, D₁.run_pure, D₂.run_pure, expectedValue_pure,
      expectedValue_pure]
    exact hg x b s₁ s₂ hR
  | query_bind t oa ih =>
    rw [isWeightBound_query_bind_iff] at hb
    rw [D₁.run_simulateQ_query_bind, D₂.run_simulateQ_query_bind, expectedValue_bind,
      expectedValue_bind]
    obtain ⟨J, hJ₁, hJ₂, hJR⟩ := hstep t b s₁ s₂ hR hb.1
    rw [hJ₁, hJ₂]
    exact expectedValue_mono_of_support fun j hj =>
      ih j.1 (b - cost t) (hb.2 j.1) j.2.1 j.2.2 (hJR j hj)

end Coupling

/-! ## Adversary translation and runners -/

abbrev ASpec (N : ℕ) := SWorld + SignSpec N

def splitAdv : QueryImpl (ASpec N) (OracleComp (UWorld + SignSpec N))
  | .inl (.inl n) => liftM ((UWorld + SignSpec N).query (.inl (.inl n)))
  | .inl (.inr (.inl x)) =>
    Prod.fst <$> (liftM ((UWorld + SignSpec N).query (.inl (.inr (.inl x)))) :
      OracleComp (UWorld + SignSpec N) Rng)
  | .inl (.inr (.inr x)) =>
    Prod.snd <$> (liftM ((UWorld + SignSpec N).query (.inl (.inr (.inr x)))) :
      OracleComp (UWorld + SignSpec N) Rng)
  | .inr request => liftM ((UWorld + SignSpec N).query (.inr request))

def uMain (main : (Fin N → PublicKey) → OracleComp (ASpec N) (Fin N × Forgery)) : Main N :=
  fun pk => simulateQ splitAdv (main pk)

abbrev ModelLog (N : ℕ) := QueryLog (SignSpec N)
abbrev ModelState (N : ℕ) := ModelLog N × Eager.Cache D Rng
abbrev GState (N : ℕ) := GameState N × Eager.Cache D Rng

noncomputable def modelRunner :
    Runner (WriterT (ModelLog N) (OracleComp SWorld)) (ModelState N) where
  run x s := (fun w => (w.1.1, (s.1 ++ w.1.2, w.2))) <$>
    (simulateQ (impl D Rng) (simulateQ splitImpl x.run)).run s.2
  run_pure a s := by simp
  run_bind x f s := by
    simp only [WriterT.run_bind', simulateQ_bind, StateT.run_bind, map_bind, bind_map_left,
      simulateQ_map, StateT.run_map, Functor.map_map]
    refine bind_congr fun w => ?_
    simp [List.append_assoc]

noncomputable def verifyRunner : Runner (OracleComp UWorld) (ModelState N) where
  run x s := (fun w => (w.1, (s.1, w.2))) <$> (simulateQ (impl D Rng) x).run s.2
  run_pure a s := by simp
  run_bind x f s := by
    simp only [simulateQ_bind, StateT.run_bind, map_bind, bind_map_left]

noncomputable def gameRunner (sk : Fin N → SecretKey) :
    Runner (StateT (GameState N) (OracleComp (GameSpec N))) (GState N) where
  run x s := (fun w => (w.1.1, (w.1.2, w.2))) <$>
    (simulateQ (impl D Rng) (simulateQ (realImpl sk) (x.run s.1))).run s.2
  run_pure a s := by simp
  run_bind x f s := by
    simp only [StateT.run_bind, simulateQ_bind, map_bind, bind_map_left]

noncomputable def modelOracles (sk : Fin N → SecretKey) :
    QueryImpl (ASpec N) (WriterT (ModelLog N) (OracleComp SWorld)) :=
  QueryImpl.ofLift SWorld (WriterT (ModelLog N) (OracleComp SWorld)) +
    signingOracle xofPrefix (schemeWithHash.users N) sk

def gameOracles (qH : ℕ) (pk : Fin N → PublicKey) :
    QueryImpl (ASpec N) (StateT (GameState N) (OracleComp (GameSpec N))) :=
  fun t => simulateQ (worldHandler (N := N) qH + signHandler pk) (splitAdv t)

theorem simulateQ_gameOracles {α : Type} (qH : ℕ) (pk : Fin N → PublicKey)
    (oa : OracleComp (ASpec N) α) :
    simulateQ (worldHandler (N := N) qH + signHandler pk) (simulateQ splitAdv oa) =
      simulateQ (gameOracles qH pk) oa := by
  rw [simulateQ_comp]; rfl

theorem modelRunner_run_world (sk : Fin N → SecretKey) (t : SWorld.Domain) (s : ModelState N) :
    modelRunner.run (modelOracles sk (.inl t)) s =
      (fun w => (w.1, (s.1, w.2))) <$> (simulateQ (impl D Rng) (splitImpl t)).run s.2 := by
  simp only [modelRunner, modelOracles, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply,
    liftM, monadLift, MonadLift.monadLift, WriterT.run_mk, simulateQ_map, StateT.run_map,
    Functor.map_map]
  change (fun a => (a.1, s.1 ++ [], a.2)) <$>
    (simulateQ (impl D Rng) (simulateQ splitImpl (liftM (SWorld.query t)))).run s.2 = _
  rw [simulateQ_spec_query]
  simp only [List.append_nil]

theorem modelRunner_run_sign (sk : Fin N → SecretKey) (request : Fin N × SigningRequest)
    (s : ModelState N) :
    modelRunner.run (modelOracles sk (.inr request)) s =
      (fun w => (w.1, (s.1 ++ [⟨request, w.1⟩], w.2))) <$>
        (simulateQ (impl D Rng) (simulateQ uHash
          (signWithHash (m := OracleComp SchemeHashSpec) (sk request.1) request.2.leafIndex
            request.2.message))).run s.2 := by
  change modelRunner.run (signingOracle xofPrefix (schemeWithHash.users N) sk request) s = _
  simp only [modelRunner, signingOracle, QueryImpl.withLogging_apply, WriterT.run_bind',
    WriterT.run_monadLift', simulateQ_bind, StateT.run_bind, map_bind, bind_map_left,
    WriterT.run_tell, WriterT.run_pure', simulateQ_pure, StateT.run_pure, pure_bind, map_pure,
    simulateQ_splitImpl_hashW]
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun a => ?_
  have h : ∀ l : ModelLog N, (∅ : ModelLog N) ++ l = l := fun l => List.nil_append l
  simp only [Prod.map, id, h, Function.comp]
  rfl

theorem gameRunner_run_sample (sk : Fin N → SecretKey) (qH : ℕ) (pk : Fin N → PublicKey)
    (n : ℕ) (s : GState N) :
    (gameRunner sk).run (gameOracles qH pk (.inl (.inl n))) s =
      (fun w => (w.1, (s.1, w.2))) <$> (simulateQ (impl D Rng) (splitImpl (.inl n))).run s.2 := by
  simp only [gameRunner, gameOracles, splitAdv, splitImpl, simulateQ_spec_query,
    QueryImpl.add_apply_inl, worldHandler, StateT.run_lift]
  rfl

theorem gameRunner_run_hash (sk : Fin N → SecretKey) (qH : ℕ) (pk : Fin N → PublicKey)
    (x : HashSig.HashInput ⊕ HashSig.HashInput) (s : GState N) (hlt : s.1.hashes < qH) :
    (gameRunner sk).run (gameOracles qH pk (.inl (.inr x))) s =
      (fun w => (w.1, ({ s.1 with hashes := s.1.hashes + 1 }, w.2))) <$>
        (simulateQ (impl D Rng) (splitImpl (.inr x))).run s.2 := by
  rcases x with x | x <;>
    (simp only [gameRunner, gameOracles, splitAdv, splitImpl, simulateQ_map, simulateQ_spec_query,
       QueryImpl.add_apply_inl, worldHandler, StateT.run_map, StateT.run_mk, hlt, ↓reduceIte,
       Functor.map_map, realImpl]; rfl)

theorem gameRunner_run_sign (sk : Fin N → SecretKey) (qH : ℕ) (pk : Fin N → PublicKey)
    (request : Fin N × SigningRequest) (s : GState N) :
    (gameRunner sk).run (gameOracles qH pk (.inr request)) s =
      let reused' := if s.1.leafUsed request.1 request.2.leafIndex then
        request.1 :: s.1.reused else s.1.reused
      match s.1.answer request with
      | some answer => pure (answer, ({ s.1 with reused := reused' }, s.2))
      | none =>
        (fun w => (w.1.map Prod.fst, ({ s.1 with
            signed := s.1.signed ++ [(request, w.1.map Prod.fst)],
            reused := reused',
            opened := s.1.opened ++ (w.1.map fun x => (request.1, request.2.leafIndex, x.2)).toList },
            w.2))) <$>
          (simulateQ (impl D Rng) (simulateQ (realImpl sk)
            (signVia (pk request.1) request.1 request.2.leafIndex request.2.message))).run s.2 := by
  simp only [gameRunner, gameOracles, splitAdv, simulateQ_spec_query, QueryImpl.add_apply_inr,
    signHandler, StateT.run_mk]
  cases s.1.answer request <;> simp [simulateQ_map, StateT.run_map, Functor.map_map]

theorem gameRunner_run_verify_world (sk : Fin N → SecretKey) (qH : ℕ) (t : UWorld.Domain)
    (s : GState N) (hlt : t.isRight = true → s.1.hashes < qH) :
    (gameRunner sk).run (worldHandler (N := N) qH t) s =
      (fun w => (w.1, ({ s.1 with hashes := s.1.hashes + hashCost D Rng t }, w.2))) <$>
        ((impl D Rng t).run s.2) := by
  rcases t with n | x
  · simp only [gameRunner, worldHandler, StateT.run_lift, hashCost, Nat.add_zero]
    rfl
  · have h : s.1.hashes < qH := hlt rfl
    simp only [gameRunner, worldHandler, StateT.run_mk, h, ↓reduceIte, simulateQ_map,
      simulateQ_spec_query, realImpl, StateT.run_map, Functor.map_map, hashCost]

/-- `pkOfSecret sk` extracts `(sk.root, sk.parameter)`. -/
def pkOfSecret (sk : SecretKey) : PublicKey := ⟨sk.root, sk.parameter⟩

theorem simulateQ_realImpl_signVia (sk : Fin N → SecretKey) (u : Fin N) (e : LeafIndex)
    (m : Message) :
    (fun found => found.map Prod.fst) <$>
        simulateQ (realImpl sk) (signVia (pkOfSecret (sk u)) u e m) =
      simulateQ uHash (signWithHash (m := OracleComp SchemeHashSpec) (sk u) e m) := by
  rw [signWithHash_eq_tail]
  unfold signVia
  split
  · simp
  simp only [simulateQ_bind, map_bind, askBase, askTail,
    simulateQ_spec_query, realImpl, simulateQ_realImpl_liftWorld, pkOfSecret]
  refine bind_congr fun base => ?_
  refine bind_congr fun found => ?_
  rcases found with _ | ⟨r, w⟩
  · simp
  · simp [realImpl]

/-! ## Step-by-step relation between model and reduction game -/

def toEntry (e : (Fin N × SigningRequest) × Option Signature) :
    (t : (SignSpec N).Domain) × (SignSpec N).Range t :=
  ⟨e.1, e.2⟩

structure Related (qH : ℕ) (sk : Fin N → SecretKey) (b : ℕ) (s₁ : ModelState N)
    (s₂ : GState N) : Prop where
  cache : s₁.2 = s₂.2
  over : s₂.1.over = false
  hashes : s₂.1.hashes + b ≤ qH
  signed : (s₂.1.signed.map toEntry).Sublist s₁.1
  not_reused : ∀ u, ((userLog s₁.1 u).map fun e => e.1.leafIndex).Nodup → u ∉ s₂.1.reused
  replay : ∀ e ∈ s₁.1, ∀ c', s₁.2 ≤ c' →
    (simulateQ (impl D Rng) (simulateQ uHash
      (signWithHash (m := OracleComp SchemeHashSpec) (sk e.1.1) e.1.2.leafIndex e.1.2.message))).run c' =
        pure ((e.2 : Option Signature), c')

theorem related_init (qH : ℕ) (sk : Fin N → SecretKey) (c : Eager.Cache D Rng) :
    Related qH sk qH ([], c) ({}, c) where
  cache := rfl
  over := rfl
  hashes := by simp
  signed := List.Sublist.slnil
  not_reused := fun _ _ => by simp
  replay := fun _ he => by simp at he

theorem Related.mono {qH b b' : ℕ} {sk : Fin N → SecretKey} {s₁ : ModelState N}
    {s₂ : GState N} (h : Related qH sk b s₁ s₂) (hb : b' ≤ b) : Related qH sk b' s₁ s₂ :=
  { h with hashes := (Nat.add_le_add_left hb _).trans h.hashes }

theorem userLog_append {log₁ log₂ : ModelLog N} (u : Fin N) :
    userLog (log₁ ++ log₂) u = userLog log₁ u ++ userLog log₂ u := by
  simp [userLog, List.filterMap_append]

theorem userLog_singleton_eq (u : Fin N) (req : SigningRequest) (ans : Option Signature) :
    userLog [⟨(u, req), ans⟩] u = [⟨req, ans⟩] := by
  simp [userLog]

theorem userLog_singleton_ne {u v : Fin N} (h : u ≠ v) (req : SigningRequest)
    (ans : Option Signature) :
    userLog [⟨(u, req), ans⟩] v = [] := by
  simp [userLog, h]

theorem mem_userLog_of_mem {log : ModelLog N} {u : Fin N} {req : SigningRequest}
    {ans : Option Signature} (h : (⟨(u, req), ans⟩ : (_ : (SignSpec N).Domain) × _) ∈ log) :
    (⟨req, ans⟩ : (_ : (SigningRequest →ₒ Option Signature).Domain) × _) ∈ userLog log u := by
  unfold userLog
  exact List.mem_filterMap.mpr ⟨⟨(u, req), ans⟩, h, by simp⟩

theorem mem_signed_of_answer {g : GameState N} {request : Fin N × SigningRequest}
    {answer : Option Signature} (h : g.answer request = some answer) :
    (request, answer) ∈ g.signed := by
  unfold GameState.answer at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have h1 := List.find?_some he
  have h2 : e.1 = request := of_decide_eq_true h1
  rw [← h2]
  exact List.mem_of_find?_eq_some he

theorem not_reused_step {log : ModelLog N} {g : GameState N}
    (hsigned : (g.signed.map toEntry).Sublist log)
    (hnr : ∀ u, ((userLog log u).map fun e => e.1.leafIndex).Nodup → u ∉ g.reused)
    (request : Fin N × SigningRequest) (ans : Option Signature) (v : Fin N)
    (hnodup : ((userLog (log ++ [⟨request, ans⟩]) v).map fun e => e.1.leafIndex).Nodup) :
    v ∉ (if g.leafUsed request.1 request.2.leafIndex then request.1 :: g.reused else g.reused) := by
  rw [userLog_append, List.map_append] at hnodup
  have hpref : ((userLog log v).map fun e => e.1.leafIndex).Nodup :=
    List.Nodup.of_append_left hnodup
  have hv_old : v ∉ g.reused := hnr v hpref
  by_cases hused : g.leafUsed request.1 request.2.leafIndex
  · rw [ite_eq_left hused]
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | hv_reused
    · -- `v = request.1`, yet `request.2.leafIndex` already occurred in `g.signed`, contradicting `hnodup`
      unfold GameState.leafUsed at hused
      rw [List.any_eq_true] at hused
      obtain ⟨entry, hentry, hcond⟩ := hused
      have hcond' : entry.1.1 = request.1 ∧ entry.1.2.leafIndex = request.2.leafIndex :=
        of_decide_eq_true hcond
      have hmemLog : toEntry entry ∈ log := hsigned.subset (List.mem_map_of_mem hentry)
      have hmemUL : (⟨entry.1.2, entry.2⟩ : (t : (SigningRequest →ₒ Option Signature).Domain) × _) ∈
          userLog log request.1 := by
        unfold toEntry at hmemLog
        have heq : (entry.1.1, entry.1.2) = entry.1 := rfl
        rw [← hcond'.1]
        exact mem_userLog_of_mem hmemLog
      have hmemIdx : request.2.leafIndex ∈ (userLog log request.1).map fun e => e.1.leafIndex :=
        List.mem_map.mpr ⟨⟨entry.1.2, entry.2⟩, hmemUL, hcond'.2⟩
      rw [userLog_singleton_eq, List.map_singleton] at hnodup
      exact (List.nodup_append.mp hnodup).2.2 _ hmemIdx _ (List.mem_singleton.mpr rfl) rfl
    · exact hv_old hv_reused
  · rw [ite_eq_right hused]
    exact hv_old

theorem world_step_aux (qH : ℕ) (sk : Fin N → SecretKey) (b k : ℕ) {β : Type}
    {s₁ : ModelState N} {s₂ : GState N} (hR : Related qH sk b s₁ s₂) (hk : k ≤ b)
    (g' : GameState N) (hsigned : g'.signed = s₂.1.signed) (hreused : g'.reused = s₂.1.reused)
    (hover : g'.over = s₂.1.over) (hhashes : g'.hashes = s₂.1.hashes + k)
    (X : ProbComp (β × Eager.Cache D Rng)) (hX : ∀ w ∈ support X, s₁.2 ≤ w.2) :
    ∃ J : ProbComp (β × ModelState N × GState N),
      (∀ f : β × ModelState N → ℝ≥0∞,
        expectedValue ((fun w => (w.1, (s₁.1, w.2))) <$> X) f =
          expectedValue J fun j => f (j.1, j.2.1)) ∧
      (∀ f : β × GState N → ℝ≥0∞,
        expectedValue ((fun w => (w.1, (g', w.2))) <$> X) f =
          expectedValue J fun j => f (j.1, j.2.2)) ∧
      ∀ j ∈ support J, Related qH sk (b - k) j.2.1 j.2.2 := by
  refine ⟨(fun w => (w.1, (s₁.1, w.2), (g', w.2))) <$> X,
    fun _ => by simp only [expectedValue_map],
    fun _ => by simp only [expectedValue_map], ?_⟩
  intro j hj
  rw [support_map] at hj
  obtain ⟨w, hw, rfl⟩ := hj
  exact {
    cache := rfl
    over := hover.trans hR.over
    hashes := by have := hR.hashes; dsimp only; omega
    signed := hsigned ▸ hR.signed
    not_reused := hreused ▸ hR.not_reused
    replay := fun e he c' hc' => hR.replay e he c' ((hX w hw).trans hc') }

theorem sign_step (qH : ℕ) (pk : Fin N → PublicKey) (sk : Fin N → SecretKey)
    (hkeys : ∀ u, pk u = pkOfSecret (sk u)) (b : ℕ) (request : Fin N × SigningRequest)
    {s₁ : ModelState N} {s₂ : GState N} (hR : Related qH sk b s₁ s₂) :
    ∃ J : ProbComp (Option Signature × ModelState N × GState N),
      (∀ f : Option Signature × ModelState N → ℝ≥0∞,
        expectedValue (modelRunner.run (modelOracles sk (.inr request)) s₁) f =
          expectedValue J fun j => f (j.1, j.2.1)) ∧
      (∀ f : Option Signature × GState N → ℝ≥0∞,
        expectedValue ((gameRunner sk).run (gameOracles qH pk (.inr request)) s₂) f =
          expectedValue J fun j => f (j.1, j.2.2)) ∧
      ∀ j ∈ support J, Related qH sk b j.2.1 j.2.2 := by
  obtain ⟨log, c⟩ := s₁
  obtain ⟨g, c₂⟩ := s₂
  obtain rfl : c = c₂ := hR.cache
  obtain ⟨X, hX⟩ : ∃ X, X = (simulateQ (impl D Rng) (simulateQ uHash
      (signWithHash (m := OracleComp SchemeHashSpec) (sk request.1) request.2.leafIndex
        request.2.message))).run c := ⟨_, rfl⟩
  have hM : modelRunner.run (modelOracles sk (.inr request)) (log, c) =
      (fun w => (w.1, (log ++ [⟨request, w.1⟩], w.2))) <$> X := by
    rw [hX]; exact modelRunner_run_sign sk request (log, c)
  rw [hM, gameRunner_run_sign]
  rcases ha : g.answer request with _ | answer
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = (simulateQ (impl D Rng) (simulateQ (realImpl sk)
        (signVia (pk request.1) request.1 request.2.leafIndex request.2.message))).run c := ⟨_, rfl⟩
    have hXY : X = (fun w => (w.1.map Prod.fst, w.2)) <$> Y := by
      rw [hX, hY, hkeys, ← simulateQ_realImpl_signVia sk request.1 request.2.leafIndex
        request.2.message, simulateQ_map, StateT.run_map]
    refine ⟨(fun w => (w.1.map Prod.fst,
        (log ++ [⟨request, w.1.map Prod.fst⟩], w.2),
        ({ g with
            signed := g.signed ++ [(request, w.1.map Prod.fst)],
            reused := if g.leafUsed request.1 request.2.leafIndex then request.1 :: g.reused
              else g.reused,
            opened := g.opened ++ (w.1.map fun x => (request.1, request.2.leafIndex, x.2)).toList },
          w.2))) <$> Y,
      fun f => by rw [hXY]; simp only [Functor.map_map, expectedValue_map],
      fun f => by dsimp only; rw [← hY]; simp only [expectedValue_map], ?_⟩
    intro j hj
    rw [support_map] at hj
    obtain ⟨w, hw, rfl⟩ := hj
    have hmem : (w.1.map Prod.fst, w.2) ∈ support X := by
      rw [hXY, support_map]; exact ⟨w, hw, rfl⟩
    rw [hX] at hmem
    obtain ⟨hle, hrep⟩ := run_uHash_replay _ c _ hmem
    exact {
      cache := rfl
      over := hR.over
      hashes := hR.hashes
      signed := by rw [List.map_append]; exact hR.signed.append (List.Sublist.refl _)
      not_reused := not_reused_step hR.signed hR.not_reused request _
      replay := by
        intro e he c' hc'
        rcases List.mem_append.mp he with he | he
        · exact hR.replay e he c' (hle.trans hc')
        · rw [List.mem_singleton] at he; subst he; exact hrep c' hc' }
  · have hmemL : (⟨request, answer⟩ : (t : (SignSpec N).Domain) × (SignSpec N).Range t) ∈ log :=
      hR.signed.subset (List.mem_map_of_mem (f := toEntry) (mem_signed_of_answer ha))
    have hpure := hR.replay _ hmemL
    have hXc : X = pure (answer, c) := by rw [hX]; exact hpure c le_rfl
    refine ⟨pure (answer, (log ++ [⟨request, answer⟩], c),
        ({ g with reused := if g.leafUsed request.1 request.2.leafIndex then request.1 :: g.reused
            else g.reused }, c)),
      fun f => by rw [hXc]; simp,
      fun f => by simp, ?_⟩
    intro j hj
    rw [support_pure, Set.mem_singleton_iff] at hj; subst hj
    exact {
      cache := rfl
      over := hR.over
      hashes := hR.hashes
      signed := hR.signed.trans (List.sublist_append_left _ _)
      not_reused := not_reused_step hR.signed hR.not_reused request _
      replay := by
        intro e he c' hc'
        rcases List.mem_append.mp he with he | he
        · exact hR.replay e he c' hc'
        · rw [List.mem_singleton] at he; subst he; exact hpure c' hc' }

theorem adversary_step (qH V : ℕ) (pk : Fin N → PublicKey) (sk : Fin N → SecretKey)
    (hkeys : ∀ u, pk u = pkOfSecret (sk u)) (t : (ASpec N).Domain) (b : ℕ)
    {s₁ : ModelState N} {s₂ : GState N} (hR : Related qH sk (b + V) s₁ s₂)
    (hb : advHashCalls t ≤ b) :
    ∃ J : ProbComp ((ASpec N).Range t × ModelState N × GState N),
      (∀ f : (ASpec N).Range t × ModelState N → ℝ≥0∞,
        expectedValue (modelRunner.run (modelOracles sk t) s₁) f =
          expectedValue J fun j => f (j.1, j.2.1)) ∧
      (∀ f : (ASpec N).Range t × GState N → ℝ≥0∞,
        expectedValue ((gameRunner sk).run (gameOracles qH pk t) s₂) f =
          expectedValue J fun j => f (j.1, j.2.2)) ∧
      ∀ j ∈ support J, Related qH sk (b - advHashCalls t + V) j.2.1 j.2.2 := by
  rcases t with t | request
  · have hX : ∀ w ∈ support ((simulateQ (impl D Rng) (splitImpl t)).run s₁.2), s₁.2 ≤ w.2 :=
      fun w hw => le_of_mem_support_run (hs := D →ₒ Rng) _ _ hw
    rcases t with n | x
    · obtain ⟨J, hJ₁, hJ₂, hJR⟩ := world_step_aux qH sk (b + V) 0 hR (Nat.zero_le _) s₂.1 rfl rfl
        rfl rfl _ hX
      refine ⟨J, fun f => ?_, fun f => ?_, fun j hj => (hJR j hj).mono (by simp [advHashCalls])⟩
      · rw [modelRunner_run_world]; exact hJ₁ f
      · rw [gameRunner_run_sample, ← hR.cache]; exact hJ₂ f
    · have hcost : advHashCalls (Sum.inl (Sum.inr x) : (ASpec N).Domain) = 1 := rfl
      rw [hcost] at hb ⊢
      have hlt : s₂.1.hashes < qH := by have := hR.hashes; omega
      obtain ⟨J, hJ₁, hJ₂, hJR⟩ := world_step_aux qH sk (b + V) 1 hR (by omega)
        { s₂.1 with hashes := s₂.1.hashes + 1 } rfl rfl rfl rfl _ hX
      refine ⟨J, fun f => ?_, fun f => ?_, fun j hj => (hJR j hj).mono (by omega)⟩
      · rw [modelRunner_run_world]; exact hJ₁ f
      · rw [gameRunner_run_hash sk qH pk x s₂ hlt, ← hR.cache]; exact hJ₂ f
  · obtain ⟨J, hJ₁, hJ₂, hJR⟩ := sign_step qH pk sk hkeys (b + V) request hR
    refine ⟨J, hJ₁, hJ₂, fun j hj => (hJR j hj).mono (by simp [advHashCalls])⟩

theorem verify_step (qH : ℕ) (sk : Fin N → SecretKey) (t : UWorld.Domain) (b : ℕ)
    {s₁ : ModelState N} {s₂ : GState N} (hR : Related qH sk b s₁ s₂) (hb : hashCost D Rng t ≤ b) :
    ∃ J : ProbComp (UWorld.Range t × ModelState N × GState N),
      (∀ f : UWorld.Range t × ModelState N → ℝ≥0∞,
        expectedValue (verifyRunner.run (QueryImpl.id' UWorld t) s₁) f =
          expectedValue J fun j => f (j.1, j.2.1)) ∧
      (∀ f : UWorld.Range t × GState N → ℝ≥0∞,
        expectedValue ((gameRunner sk).run (worldHandler (N := N) qH t) s₂) f =
          expectedValue J fun j => f (j.1, j.2.2)) ∧
      ∀ j ∈ support J, Related qH sk (b - hashCost D Rng t) j.2.1 j.2.2 := by
  have hX : ∀ w ∈ support ((impl D Rng t).run s₁.2), s₁.2 ≤ w.2 := by
    intro w hw
    refine le_of_mem_support_run (hs := D →ₒ Rng) (liftM (UWorld.query t)) s₁.2 ?_
    rw [simulateQ_spec_query]; exact hw
  have hlt : t.isRight = true → s₂.1.hashes < qH := by
    intro ht
    rcases t with n | x
    · simp at ht
    · have : hashCost D Rng (.inr x) = 1 := rfl
      have := hR.hashes; omega
  obtain ⟨J, hJ₁, hJ₂, hJR⟩ := world_step_aux qH sk b (hashCost D Rng t) hR hb
    { s₂.1 with hashes := s₂.1.hashes + hashCost D Rng t } rfl rfl rfl rfl _ hX
  refine ⟨J, fun f => ?_, fun f => ?_, hJR⟩
  · simp only [verifyRunner, QueryImpl.id'_apply, simulateQ_spec_query]; exact hJ₁ f
  · rw [gameRunner_run_verify_world sk qH t s₂ hlt, ← hR.cache]; exact hJ₂ f

/-! ## Verification makes at most 114 hash calls on every path -/

private theorem sequenceFin_cost_sum {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → ℕ}
    {α : Type} :
    ∀ {n : ℕ} (c : Fin n → OracleComp spec α) (b : Fin n → ℕ),
      (∀ i, QueryCostAtMost (c i) w (b i)) →
      QueryCostAtMost (sequenceFin c) w (∑ i : Fin n, b i)
  | 0, _, _, _ => by
    simp only [sequenceFin, Finset.univ_eq_empty, Finset.sum_empty]
    exact isWeightBound_pure _ _ _
  | n + 1, c, b, hc => by
    rw [sequenceFin.eq_2, Fin.sum_univ_succ]
    refine ((hc 0).bind fun _ => (sequenceFin_cost_sum (fun i : Fin n => c i.succ)
      (fun i : Fin n => b i.succ) (fun i => hc i.succ)).bind fun _ =>
        isWeightBound_pure _ w 0).mono (by omega)

theorem uHash_oracleHash_cost (input : HashSig.HashInput) :
    QueryCostAtMost (simulateQ uHash
      (oracleHashWithHash (m := OracleComp SchemeHashSpec) input)) (hashCost D Rng) 1 := by
  change QueryCostAtMost (simulateQ uHash (liftM (SchemeHashSpec.query (.inl input)))) (hashCost D Rng) 1
  rw [simulateQ_spec_query]
  exact isWeightBound_map _ (isWeightBound_query (hashCost D Rng) (.inr (callInput (.inl input))))

theorem uHash_tweakable_cost (P : PublicParameter) (dom : HashDomain) (payload : HashSig.HashInput) :
    QueryCostAtMost (simulateQ uHash
      (tweakableHashWithHash (m := OracleComp SchemeHashSpec) P dom payload)) (hashCost D Rng) 1 := by
  unfold tweakableHashWithHash thWithHash
  rw [simulateQ_bind]
  exact ((uHash_oracleHash_cost _).bind fun _ => by
    rw [simulateQ_pure]; exact isWeightBound_pure _ _ _).mono (Q := 1 + 0) le_rfl

theorem uHash_messageDigest_cost (P : PublicParameter) (root : Digest) (e : LeafIndex)
    (m : Message) (r : Randomizer) :
    QueryCostAtMost (simulateQ uHash
      (messageDigestWithHash (m := OracleComp SchemeHashSpec) P root e m r)) (hashCost D Rng) 1 := by
  unfold messageDigestWithHash
  rw [simulateQ_bind]
  exact ((uHash_oracleHash_cost _).bind fun _ => by
    rw [simulateQ_pure]; exact isWeightBound_pure _ _ _).mono (Q := 1 + 0) le_rfl

theorem uHash_walkChain_cost {S : ℕ}
    (step : Fin S → Digest → OracleComp SchemeHashSpec Digest)
    (hstep : ∀ t v, QueryCostAtMost (simulateQ uHash (step t v)) (hashCost D Rng) 1) (start : ℕ) :
    ∀ steps v, QueryCostAtMost (simulateQ uHash (walkChain step start steps v))
      (hashCost D Rng) steps
  | 0, _ => by
    rw [walkChain.eq_1, simulateQ_pure]; exact isWeightBound_pure _ _ _
  | k + 1, v => by
    rw [walkChain.eq_2, simulateQ_bind]
    refine ((uHash_walkChain_cost step hstep start k v).bind fun prev => ?_).mono (Q := k + 1) le_rfl
    split
    · exact hstep _ _
    · rw [simulateQ_pure]; exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)

theorem uHash_foldPath_cost (node : ℕ → ℕ → HashSig.HashInput → OracleComp SchemeHashSpec Digest)
    (hnode : ∀ l j x, QueryCostAtMost (simulateQ uHash (node l j x)) (hashCost D Rng) 1)
    (idx : ℕ) (sib : ℕ → Digest) :
    ∀ levels v, QueryCostAtMost (simulateQ uHash (foldPath node idx sib levels v))
      (hashCost D Rng) levels
  | 0, _ => by
    rw [foldPath.eq_1, simulateQ_pure]; exact isWeightBound_pure _ _ _
  | l + 1, v => by
    rw [foldPath.eq_2, simulateQ_bind]
    exact ((uHash_foldPath_cost node hnode idx sib l v).bind fun _ => hnode _ _ _).mono
      (Q := l + 1) le_rfl

/-- **Verification makes at most `114` hash calls in `UWorld` on every path.** -/
theorem verifyProg_cost (pk : PublicKey) (f : Forgery) :
    QueryCostAtMost (simulateQ uHash (verifyProg pk f)) (hashCost D Rng) 114 := by
  unfold verifyProg verifyWithHash otsLeafWithHash
  simp only [simulateQ_bind, bind_assoc]
  have h1 : QueryCostAtMost (simulateQ uHash
      (messageDigestWithHash (m := OracleComp SchemeHashSpec) pk.parameter pk.root f.signature.leafIndex
        f.message f.signature.randomizer)) (hashCost D Rng) 1 :=
    uHash_messageDigest_cost _ _ _ _ _
  have h2 : ∀ digest : Digest, QueryCostAtMost (simulateQ uHash
      (match Codeword.decode digest with
        | some encoding => do
          let endpoints ← sequenceFin fun chainIdx =>
            recoverChainWithHash (m := OracleComp SchemeHashSpec) pk.parameter f.signature.leafIndex chainIdx
              (encoding chainIdx) (f.signature.chainValues chainIdx)
          let value ← leafHashWithHash (m := OracleComp SchemeHashSpec) pk.parameter f.signature.leafIndex
            endpoints
          pure (some value)
        | _ => pure none) >>= fun o =>
        simulateQ uHash (match o with
          | some leaf => do
            let root ← treeFoldWithHash (m := OracleComp SchemeHashSpec) pk.parameter f.signature.leafIndex
              f.signature.authenticationPath logLifetime leaf
            pure (decide (root = pk.root))
          | _ => pure false)) (hashCost D Rng) 113 := by
    intro digest
    cases hdec : Codeword.decode digest with
    | none =>
      simp only [simulateQ_pure, pure_bind]
      exact (isWeightBound_pure _ _ _).mono (Nat.zero_le _)
    | some w =>
      have hwValid : ∑ i : ChainIndex, (w i).val = targetSum := by
        unfold Codeword.decode at hdec
        split at hdec
        · rename_i hv; cases hdec; simpa [Codeword.Valid, digitSum] using hv
        · cases hdec
      have hchains : QueryCostAtMost (simulateQ uHash (sequenceFin fun i : ChainIndex =>
          recoverChainWithHash (m := OracleComp SchemeHashSpec) pk.parameter f.signature.leafIndex i (w i)
            (f.signature.chainValues i))) (hashCost D Rng) 80 := by
        rw [simulateQ_sequenceFin]
        refine (sequenceFin_cost_sum _ (fun i : ChainIndex => chainLength - 1 - (w i).val)
          (fun i => uHash_walkChain_cost _ (fun _ _ => uHash_tweakable_cost _ _ _) _ _ _)).mono ?_
        have hadd : (∑ i : ChainIndex, (chainLength - 1 - (w i).val)) +
            ∑ i : ChainIndex, (w i).val = ∑ _i : ChainIndex, (chainLength - 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have := (w i).isLt; omega
        rw [hwValid, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hadd
        have hnum : chainCount * (chainLength - 1) = 240 := by unfold chainCount; rfl
        have hts : targetSum = 160 := rfl
        rw [hnum, hts] at hadd
        have hsum : ∑ i : ChainIndex, (chainLength - 1 - (w i).val) = 80 := by omega
        exact hsum.le
      simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
      refine (hchains.bind fun endpoints => ?_).mono (Q := 80 + 33) (by omega)
      refine ((uHash_tweakable_cost pk.parameter (.leaf f.signature.leafIndex) (digestsPayload endpoints)).bind
        fun leaf => ?_).mono (Q := 1 + 32) le_rfl
      have htree : QueryCostAtMost (simulateQ uHash (treeFoldWithHash (m := OracleComp SchemeHashSpec)
          pk.parameter f.signature.leafIndex f.signature.authenticationPath logLifetime leaf))
          (hashCost D Rng) 32 := by
        have hll : logLifetime = 32 := by unfold logLifetime; rfl
        rw [← hll]
        exact uHash_foldPath_cost _ (fun _ _ _ => uHash_tweakable_cost _ _ _) _ _ _ _
      exact (htree.bind fun _ => isWeightBound_pure _ _ _).mono (Q := 32 + 0) le_rfl
  exact (h1.bind h2).mono (Q := 1 + 113) le_rfl

/-! ## From `romExperiment` to `seededGame` -/

theorem won_of_related (qH b : ℕ) (sk : Fin N → SecretKey) (forgery : Fin N × Forgery)
    (verified : Bool) (s₁ : ModelState N) (s₂ : GState N) (hR : Related qH sk b s₁ s₂)
    (hwin : ((schemeWithHash.users N).win s₁.1 forgery && verified) = true) :
    Won ((forgery, verified), s₂.1) := by
  obtain ⟨u, f⟩ := forgery
  rw [Bool.and_eq_true] at hwin
  obtain ⟨hwin, hver⟩ := hwin
  change decide (SigningTranscript.NoLeafIndexReused (userLog s₁.1 u) ∧
    ¬SufCma.SignerReturnedForgery SigningRequest.message (userLog s₁.1 u) f.message f.signature) =
      true
      at hwin
  rw [decide_eq_true_iff] at hwin
  obtain ⟨hnodup, hfresh⟩ := hwin
  refine ⟨hver, hR.over, hR.not_reused u hnodup, ?_⟩
  rintro ⟨e, he, h1, h2⟩
  have hmemLog : toEntry e ∈ s₁.1 := hR.signed.subset (List.mem_map_of_mem he)
  unfold toEntry at hmemLog
  rw [h1, h2] at hmemLog
  exact hfresh ⟨⟨⟨f.signature.leafIndex, f.message⟩, some f.signature⟩, mem_userLog_of_mem hmemLog, rfl, rfl⟩

noncomputable def modelValue
    (main : (Fin N → PublicKey) → OracleComp (ASpec N) (Fin N × Forgery))
    (pk : Fin N → PublicKey) (sk : Fin N → SecretKey) (c : Eager.Cache D Rng) : ℝ≥0∞ :=
  expectedValue (modelRunner.run (simulateQ (modelOracles sk) (main pk)) ([], c)) fun fb =>
    expectedValue (verifyRunner.run (simulateQ uHash (verifyProg (pk fb.1.1) fb.1.2)) fb.2)
      fun vc => if ((schemeWithHash.users N).win vc.2.1 fb.1 && vc.1) = true then 1 else 0

theorem modelValue_le (q : ℕ)
    (main : (Fin N → PublicKey) → OracleComp (ASpec N) (Fin N × Forgery))
    (pk : Fin N → PublicKey) (sk : Fin N → SecretKey)
    (hkeys : ∀ u, pk u = pkOfSecret (sk u)) (hq : QueryCostAtMost (main pk) advHashCalls q)
    (c : Eager.Cache D Rng) :
    modelValue main pk sk c ≤
      Pr{let z ← (simulateQ (impl D Rng) (simulateQ (realImpl sk)
        (play (q + 114) (uMain main) pk))).run c}[Won z.1] := by
  classical
  set qH := q + 114
  rw [← expectedValue_ite_one]
  have hplay : expectedValue ((simulateQ (impl D Rng) (simulateQ (realImpl sk)
      (play qH (uMain main) pk))).run c) (fun z => if Won z.1 then (1 : ℝ≥0∞) else 0) =
      expectedValue ((gameRunner sk).run (simulateQ (gameOracles qH pk) (main pk)) ({}, c))
        fun fb => expectedValue ((gameRunner sk).run (simulateQ (worldHandler (N := N) qH)
          (simulateQ uHash (verifyProg (pk fb.1.1) fb.1.2))) fb.2) fun vc =>
            if Won ((fb.1, vc.1), vc.2.1) then (1 : ℝ≥0∞) else 0 := by
    have h : ∀ (X : StateT (GameState N) (OracleComp (GameSpec N)) ((Fin N × Forgery) × Bool)),
        expectedValue ((simulateQ (impl D Rng) (simulateQ (realImpl sk) (X.run {}))).run c)
          (fun z => if Won z.1 then (1 : ℝ≥0∞) else 0) =
        expectedValue ((gameRunner sk).run X ({}, c))
          (fun w => if Won (w.1, w.2.1) then (1 : ℝ≥0∞) else 0) := by
      intro X; simp only [gameRunner, expectedValue_map]
    unfold play
    rw [h]
    simp only [(gameRunner sk).run_bind, (gameRunner sk).run_pure, expectedValue_bind,
      expectedValue_pure, uMain, simulateQ_gameOracles]
  rw [hplay]
  unfold modelValue
  refine expectedValue_run_le_of_budget modelRunner (gameRunner sk) _ _ advHashCalls
    (fun b s₁ s₂ => Related qH sk (b + 114) s₁ s₂)
    (fun t b _ _ hR hb => adversary_step qH 114 pk sk hkeys t b hR hb) _ _ ?_ (main pk) q hq
    ([], c) ({}, c) (related_init qH sk c)
  intro forgery b s₁ s₂ hR
  have h := expectedValue_run_le_of_budget verifyRunner (gameRunner sk) (QueryImpl.id' UWorld)
    (worldHandler (N := N) qH) (hashCost D Rng) (Related qH sk)
    (fun t b _ _ hR hb => verify_step qH sk t b hR hb)
    (fun vc => if ((schemeWithHash.users N).win vc.2.1 forgery && vc.1) = true then 1 else 0)
    (fun vc => if Won ((forgery, vc.1), vc.2.1) then 1 else 0)
    (fun verified b' t₁ t₂ hT => by
      by_cases hwin : ((schemeWithHash.users N).win t₁.1 forgery && verified) = true
      · rw [ite_eq_left hwin, ite_eq_left (won_of_related qH b' sk forgery verified t₁ t₂ hT hwin)]
      · rw [ite_eq_right hwin]; exact bot_le)
    (simulateQ uHash (verifyProg (pk forgery.1) forgery.2)) 114 (verifyProg_cost _ _) s₁ s₂
    (hR.mono (Nat.le_add_left _ _))
  rwa [simulateQ_id'] at h

theorem sequenceFin_eq_mOfFn {m : Type → Type} [Monad m] {α : Type} :
    ∀ (n : ℕ) (f : Fin n → m α), sequenceFin f = Fin.mOfFn n f
  | 0, _ => by rw [sequenceFin.eq_1, Fin.mOfFn_zero]
  | n + 1, f => by
    rw [sequenceFin.eq_2, Fin.mOfFn_succ, ← sequenceFin_eq_mOfFn n]
    refine congrArg (f 0 >>= ·) (funext fun head =>
      congrArg (sequenceFin (fun i : Fin n => f i.succ) >>= ·) (funext fun tail =>
        congrArg pure (funext fun i => ?_)))
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp

theorem average_fin_succ {α : Type} [Fintype α] {n : ℕ} (G : (Fin (n + 1) → α) → ℝ≥0∞) :
    average G = average fun a : α => average fun g : Fin n → α => G (Fin.cons a g) := by
  rw [← average_equiv (Fin.consEquiv fun _ => α) G, average_prod]
  rfl

theorem expectedValue_mOfFn_sample :
    ∀ (n : ℕ) (G : (Fin n → MasterSeed) → ℝ≥0∞),
      expectedValue (Fin.mOfFn n fun _ => sampleMasterSeed) G = average G
  | 0, G => by
    have h : G = fun _ => G Fin.elim0 := funext fun g => congrArg G (funext fun i => i.elim0)
    rw [Fin.mOfFn_zero, expectedValue_pure, h, average_const]
  | n + 1, G => by
    rw [Fin.mOfFn_succ, expectedValue_bind, average_fin_succ]
    unfold sampleMasterSeed
    let _ := SampleableType.ofFintype MasterSeed
    rw [expectedValue_uniformSample]
    refine congrArg average (funext fun a => ?_)
    rw [expectedValue_bind, ← expectedValue_mOfFn_sample n]
    exact congrArg (expectedValue _) (funext fun rest => expectedValue_pure _ _)

theorem keygenFromSeedWithHash_eq_map {m : Type → Type} [Monad m] [LawfulMonad m]
    [HasQuery HashSpec m] [HasQuery XofCallSpec m] (seed : MasterSeed) :
    keygenFromSeedWithHash (m := m) seed =
      (fun k : PublicKey × SecretKey => (pkOfSecret k.2, k.2)) <$>
        keygenFromSeedWithHash seed := by
  simp [keygenFromSeedWithHash, pkOfSecret]

theorem publicKey_of_mem_support_keys (seeds : Fin N → MasterSeed) (c : Eager.Cache D Rng)
    (w : (Fin N → PublicKey × SecretKey) × Eager.Cache D Rng)
    (hw : w ∈ support ((simulateQ (impl D Rng) (Fin.mOfFn N fun u =>
      simulateQ uHash (keygenFromSeedWithHash (m := OracleComp SchemeHashSpec) (seeds u)))).run c))
    (u : Fin N) : (w.1 u).1 = pkOfSecret (w.1 u).2 := by
  have h : (Fin.mOfFn N fun u =>
      simulateQ uHash (keygenFromSeedWithHash (m := OracleComp SchemeHashSpec) (seeds u))) =
      (fun ks u => (pkOfSecret (ks u).2, (ks u).2)) <$> Fin.mOfFn N fun u =>
        simulateQ uHash (keygenFromSeedWithHash (m := OracleComp SchemeHashSpec) (seeds u)) := by
    conv_lhs => rw [show (fun u => simulateQ uHash
        (keygenFromSeedWithHash (m := OracleComp SchemeHashSpec) (seeds u))) = fun u =>
        (fun k : PublicKey × SecretKey => (pkOfSecret k.2, k.2)) <$> simulateQ uHash
          (keygenFromSeedWithHash (m := OracleComp SchemeHashSpec) (seeds u)) from
        funext fun u => by rw [← simulateQ_map, ← keygenFromSeedWithHash_eq_map]]
    exact mOfFn_map _ N _
  rw [h, simulateQ_map, StateT.run_map, support_map] at hw
  obtain ⟨z, -, rfl⟩ := hw
  rfl

/-- **From the random-oracle experiment to `seededGame`.** -/
theorem romWin_le_average_seededGame (q : ℕ)
    (main : (Fin N → PublicKey) → OracleComp (ASpec N) (Fin N × Forgery))
    (hq : ∀ pk, QueryCostAtMost (main pk) advHashCalls q) :
    Pr{let r ← romExperiment xofPrefix (schemeWithHash.users N) main}[r.1 = true] ≤
      average fun seeds : Fin N → MasterSeed =>
        Pr{let z ← (simulateQ (impl D Rng)
          (seededGame (q + 114) (uMain main) seeds)).run ∅}[Won z.1] := by
  classical
  rw [prob_romExperiment_eq_unified]
  unfold RandomOracleModel.run
  rw [StateT.run'_eq, prEvent_map, ← expectedValue_ite_one]
  unfold romGame
  simp only [simulateQ_bind, StateT.run_bind, expectedValue_bind, simulateQ_splitImpl_liftM,
    simulateQ_splitImpl_hashW, simulateQ_pure, StateT.run_pure, expectedValue_pure]
  have hsample : (simulateQ (impl D Rng)
      (liftM (schemeWithHash.users N).sample : OracleComp UWorld _)).run ∅ =
        (fun x => (x, ∅)) <$> (Fin.mOfFn N fun _ => sampleMasterSeed) := by
    unfold impl
    exact roSim.run_liftM _ _ _
  rw [hsample, expectedValue_map, expectedValue_mOfFn_sample]
  refine average_mono fun seeds => ?_
  have hkeys : (schemeWithHash.users N).keygen seeds = splitKeys <$> Fin.mOfFn N fun u =>
      (keygenFromSeedWithHash (m := OracleComp SchemeHashSpec) (seeds u)) := rfl
  rw [hkeys, simulateQ_map, simulateQ_mOfFn, simulateQ_map, StateT.run_map, expectedValue_map]
  unfold seededGame
  rw [simulateQ_bind, StateT.run_bind, ← expectedValue_ite_one, expectedValue_bind]
  refine expectedValue_mono_of_support fun w hw => ?_
  have key := modelValue_le q main (fun u => (w.1 u).1) (fun u => (w.1 u).2)
    (publicKey_of_mem_support_keys seeds ∅ w hw) (hq _) w.2
  rw [expectedValue_ite_one]
  refine le_trans (le_of_eq ?_) key
  simp only [modelValue, modelRunner, verifyRunner, expectedValue_map, splitKeys, List.nil_append]
  rfl

end leanXMSS.MultiUser.Core

end
