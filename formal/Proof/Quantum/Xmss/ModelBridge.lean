module

public import Model.Quantum.SufCma
public import Proof.Quantum.Xmss.Parallel
public import Proof.Spec.Counted
public import Proof.Spec.LiftSpec
public import QuantumFoundations.SubInstrument.Relabel

@[expose] public section

/-!
# Bridging the public QRPM SUF-CMA game to the parallel game

Translate the adversary's coherent permutation queries slot by slot and lift its pruned leaf
indices to the whole tree. At a fixed permutation the honest algorithms return their usual
answers together with their call counts. The event used by the theorems depends only on the win,
depth, slots and signing requests. After averaging over seeds and permutations, `advantage_eq` identifies
its probability with `rpmChoiceWinWithin` for the same depth, slot and signing budgets.
-/

open _root_.Quantum IPFunctor OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanXMSS.QuantumGame.ModelBridge

open Model Spec QuantumBridge Parallel
open scoped Model.Quantum

/-! ## Classical honest calls under a fixed permutation -/

section HonestCalls

private def fixedProbImpl (σ : Equiv.Perm KeccakState) :
    QueryImpl RandomPermutationOracles ProbComp
  | .inl n => liftM (OracleSpec.query (spec := unifSpec) n)
  | .inr (.forward x) => pure (σ x)
  | .inr (.inverse y) => pure (σ.symm y)

private theorem answers_fixedProbImpl (σ : Equiv.Perm KeccakState) :
    Spec.Answers σ (fixedProbImpl σ) := fun _ ↦ rfl

private def answerPerm (σ : Equiv.Perm KeccakState) :
    PermutationQuery KeccakState → KeccakState
  | .forward x => σ x
  | .inverse y => σ.symm y

private theorem run_callClassical (σ : Equiv.Perm KeccakState)
    (q : PermutationQuery KeccakState) {B : QReg} :
    (Model.Quantum.permutationRuntime σ).run₂ .instruments
        (Model.Quantum.callClassical (B := B) q) =
      SubInstrument.pure (answerPerm σ q) := by
  have step : (Model.Quantum.permutationRuntime σ).step (.inr q) =
      (SubInstrument.pure (answerPerm σ q) : SubInstrument Unit Unit KeccakState).frame Unit := by
    cases q <;> rfl
  have call : (Model.Quantum.permutationRuntime σ).queryStep (A := B) (.inr q) B
      (Equiv.punitProd B).symm =
      ((SubInstrument.relabel (Equiv.punitProd B).symm).frame Unit).bind fun _ ↦
        SubInstrument.pure (answerPerm σ q) := by
    erw [QuantumRuntime.queryStep, step]
    change (SubInstrument.relabel (QuantumRuntime.queryEquivIn (Equiv.punitProd B).symm Unit)).bind
      (fun _ ↦ (((SubInstrument.pure (answerPerm σ q) :
        SubInstrument Unit Unit KeccakState).frame Unit).frame B).bind fun a ↦
          (SubInstrument.relabel (QuantumRuntime.queryEquivOut Unit Unit B)).bind fun _ ↦
            SubInstrument.pure a) = _
    rw [SubInstrument.frame_pure, SubInstrument.frame_pure, SubInstrument.pure_bind,
      ← SubInstrument.bind_assoc, SubInstrument.relabel_bind_relabel, SubInstrument.frame_relabel]
    rfl
  have cancel : (((SubInstrument.relabel (Equiv.punitProd B).symm).frame Unit).bind fun _ ↦
      (SubInstrument.relabel (Equiv.punitProd B)).frame Unit) = SubInstrument.pure () := by
    rw [SubInstrument.frame_relabel, SubInstrument.frame_relabel, SubInstrument.relabel_bind_relabel]
    exact SubInstrument.relabel_refl
  erw [Model.Quantum.callClassical, QuantumRuntime.run₂_query_bind, call, SubInstrument.bind_assoc,
    SubInstrument.pure_bind (answerPerm σ q), QuantumRuntime.run₂_act_bind,
    ← SubInstrument.bind_assoc, cancel, SubInstrument.pure_bind, QuantumRuntime.run₂_pure]

private theorem run_fixed (σ : Equiv.Perm KeccakState) {α : Type}
    (x : OracleComp RandomPermutationOracles α) {y : α}
    (h : simulateQ (fixedProbImpl σ) x = pure y) {B : QReg} :
    (Model.Quantum.permutationRuntime σ).run₂ .instruments
        (Model.Quantum.runClassical (B := B) x) =
      SubInstrument.pure y := by
  induction x using OracleComp.inductionOn with
  | pure a =>
      rw [simulateQ_pure, pure_inj] at h
      subst h
      exact QuantumRuntime.run₂_pure _ _ a
  | query_bind t k ih =>
      rw [simulateQ_bind, simulateQ_spec_query] at h
      cases t with
      | inl n =>
          have hq : (fixedProbImpl σ (.inl n) >>= fun x ↦ simulateQ (fixedProbImpl σ) (k x)) =
              PFunctor.FreeM.liftBind (P := unifSpec.toPFunctor) n
                (fun x ↦ simulateQ (fixedProbImpl σ) (k x)) := rfl
          rw [hq] at h
          cases h
      | inr q =>
          have ha : fixedProbImpl σ (.inr q) = pure (answerPerm σ q) := by cases q <;> rfl
          rw [ha, pure_bind] at h
          rw [Model.Quantum.runClassical, simulateQ_bind, simulateQ_spec_query]
          change (Model.Quantum.permutationRuntime σ).run₂ .instruments
            ((Model.Quantum.callClassical (B := B) q).bind fun a ↦
              Model.Quantum.runClassical (B := B) (k a)) = _
          rw [QuantumRuntime.run₂_bind, run_callClassical, SubInstrument.pure_bind]
          exact ih (answerPerm σ q) h

/-- A deterministic honest call returns the same answer when counted. Mapping away the count
preserves the answer and cannot remove a coin query from the underlying free computation. -/
private theorem run_counted (σ : Equiv.Perm KeccakState) {α : Type}
    (x : OracleComp RandomPermutationOracles α) {y : α}
    (h : simulateQ (fixedProbImpl σ) x = pure y) :
    ∃ c : ℕ, ∀ {B : QReg}, (Model.Quantum.permutationRuntime σ).run₂ .instruments
        (Model.Quantum.runClassical (B := B) (withQueryCost permutationCallCost x)) =
      SubInstrument.pure (y, c) := by
  have hf : Prod.fst <$> simulateQ (fixedProbImpl σ) (withQueryCost permutationCallCost x) =
      pure y := by
    rw [← simulateQ_map, Spec.Calls.fst_map_withQueryCost, h]
  generalize he : simulateQ (fixedProbImpl σ) (withQueryCost permutationCallCost x) = z at hf
  cases z using OracleComp.inductionOn with
  | pure a =>
      rw [map_pure, pure_inj] at hf
      subst y
      exact ⟨a.2, fun {_} ↦ run_fixed σ _ he⟩
  | query_bind t k => cases hf

end HonestCalls

/-! ## Independent uniform seed vector -/

section SeedVector

private theorem seed_bind (b : Fin (H + 1)) {β : Type} (σ : Equiv.Perm KeccakState)
    (k : Seed → Model.Quantum.QuantumOracleComp Model.Quantum.QuantumRandomPermutationOracles β)
    [MeasurableSpace β] (E : Set β) (hE : MeasurableSet E) :
    (Model.Quantum.permutationRuntime σ).evalDist₂ .instruments
        ((Model.Quantum.runProb (Spec.scheme b).sampleSeed).bind k) (SubState.basis ()) E =
      avg (fun z ↦ (Model.Quantum.permutationRuntime σ).evalDist₂ .instruments
        (k z) (SubState.basis ()) E) := by
  have coin (z : Seed) :
      ((Model.Quantum.permutationRuntime σ).run₂ .instruments
        (Model.Quantum.runProb (B := Model.Quantum.UnitRegister)
          (Spec.scheme b).sampleSeed)).branch z =
        (((Fintype.card Seed : ℝ≥0∞)⁻¹).toReal : ℂ) • LinearMap.id := by
    have h := branch_run₂_toQuantumAt_coinImpl (Model.Quantum.permutationRuntime σ)
      (B := Model.Quantum.UnitRegister) ($ᵗ Seed) z
    rw [SampleableType.prEvent_uniformSample_eq_singleton] at h
    exact h
  unfold QuantumRuntime.evalDist₂ avg
  rw [QuantumRuntime.run₂_bind, DSubInstrument.outcomeMeasure_bind, Measure.sum_apply _ hE,
    tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [DSubInstrument.outcomeMeasure_apply _ _ hE, DSubInstrument.outcomeMeasure_apply _ _ hE,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun b ↦ ?_
  rw [DSubInstrument.matrix_post, coin, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),
    mul_assoc]

theorem seed_vector (b : Fin (H + 1)) {n : ℕ} {α β : Type} (σ : Equiv.Perm KeccakState)
    (g : Seed → Model.Quantum.QuantumOracleComp Model.Quantum.QuantumRandomPermutationOracles α)
    (f : Seed → α)
    (hg : ∀ z, (Model.Quantum.permutationRuntime σ).run₂ .instruments (g z) =
      SubInstrument.pure (f z))
    (k : (Fin n → α) →
      Model.Quantum.QuantumOracleComp Model.Quantum.QuantumRandomPermutationOracles β)
    (E : Set β) :
    letI : MeasurableSpace β := ⊤
    (Model.Quantum.permutationRuntime σ).evalDist₂ .instruments
        ((QComp.pi fun _ : Fin n ↦ do
          let z ← Model.Quantum.runProb (Spec.scheme b).sampleSeed
          g z).bind k) (SubState.basis ()) E =
      avg (fun seeds : Fin n → Seed ↦ (Model.Quantum.permutationRuntime σ).evalDist₂ .instruments
        (k (fun i ↦ f (seeds i))) (SubState.basis ()) E) := by
  let : MeasurableSpace β := ⊤
  induction n with
  | zero =>
      rw [QComp.pi_zero, QuantumComp₂.pure_bind]
      refine (avg_const (T := Fin 0 → Seed) _).symm.trans ?_
      refine avg_congr fun seeds ↦ ?_
      rw [show (fun i : Fin 0 ↦ f (seeds i)) = (fun i ↦ i.elim0) from Subsingleton.elim _ _]
  | succ n ih =>
      rw [← avg_equiv (Fin.consEquiv fun _ : Fin (n + 1) ↦ Seed), avg_prod, QComp.pi_succ]
      simp only [QuantumComp₂.bind_eq, QuantumComp₂.bind_assoc, QuantumComp₂.pure_bind]
      rw [seed_bind b σ _ E MeasurableSpace.measurableSet_top]
      refine avg_congr fun z ↦ ?_
      rw [QuantumRuntime.evalDist₂, QuantumRuntime.run₂_bind, hg, SubInstrument.pure_bind]
      refine (ih (fun xs ↦ k (Fin.cons (f z) xs))).trans ?_
      refine avg_congr fun seeds ↦ ?_
      have h : (Fin.cons (f z) (fun i ↦ f (seeds i)) : Fin (n + 1) → α) =
          (fun i ↦ f (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Seed) (z, seeds) i)) := by
        funext i
        refine Fin.cases ?_ (fun i ↦ ?_) i <;> rfl
      rw [h]

end SeedVector

/-! ## Coordinate translation between `Model.Quantum` and `Parallel.RpmC` -/

section Translate

variable {n P : ℕ}

/-- Slot-wise bit-coordinate equivalence between `Model.Quantum.Slot` and `Choice.rpmChoiceReg`. -/
def slotEquiv : Model.Quantum.Slot ≃ Choice.rpmChoiceReg (X × Z) :=
  (Equiv.refl Bool).prodCongr (keccakStateEquiv.prodCongr keccakStateEquiv)

/-- Layer-wise coordinate equivalence on `P` slots. -/
def layerEquiv (P : ℕ) :
    Model.Quantum.QuantumPermutationOracles.In P ≃ (RpmC P).carrier :=
  Equiv.piCongrRight fun _ ↦ slotEquiv

theorem layerEquiv_oracle (σ : Equiv.Perm KeccakState)
    (s : Fin P → Model.Quantum.Slot) :
    layerEquiv P (Model.Quantum.permutationOracle P σ s) =
      rpmCAct σ P (layerEquiv P s) := by
  funext i
  rcases h : s i with ⟨_ | _, x, y⟩
  · simp [layerEquiv, slotEquiv, Model.Quantum.permutationOracle, rpmCAct, Choice.perm,
      Choice.rpmSplit, Equiv.boolProdEquivSum, rpmAction, rpmAct, oracleEquiv,
      spongeView, keccakStateEquiv_xor, h]
  · simp [layerEquiv, slotEquiv, Model.Quantum.permutationOracle, rpmCAct, Choice.perm,
      Choice.rpmSplit, Equiv.boolProdEquivSum, rpmAction, rpmAct, oracleEquiv,
      spongeView, keccakStateEquiv_xor, h]
    exact (Equiv.eq_symm_apply (keccakStateEquiv.permCongr σ)).mpr (by simp [Equiv.permCongr_apply])

/-- Restore the model's slot register after one parallel query, leaving the workspace `E` untouched. -/
noncomputable def decode {C D : QReg} (f : C ≃ D) (E : QReg) :
    SubInstrument (D × E) (C × E) Unit :=
  SubInstrument.relabel (f.symm.prodCongr (Equiv.refl E))

private theorem queryStep_permRuntime (σ : Equiv.Perm KeccakState) {A E : QReg}
    (ℓ : A ≃ Model.Quantum.QuantumPermutationOracles.In P × E) :
    (Model.Quantum.permutationRuntime σ).queryStep (A := A) (.inl P) E ℓ =
      (SubInstrument.relabel (ℓ.trans
        ((Model.Quantum.permutationOracle P σ).prodCongr (Equiv.refl E)))).frame Unit := by
  let : DecidableEq (Fin P → Model.Quantum.Slot) :=
    (Model.Quantum.QuantumPermutationOracles.In P).decEq
  let S := Model.Quantum.QuantumPermutationOracles.In P
  change (SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ Unit)).bind (fun _ ↦
    (((SubInstrument.relabel (Model.Quantum.permutationOracle P σ)).frame Unit).frame E).bind fun _ ↦
      (SubInstrument.relabel (QuantumRuntime.queryEquivOut S Unit E)).bind
        fun _ ↦ SubInstrument.pure ()) = _
  simp only [SubInstrument.frame_relabel, ← SubInstrument.bind_assoc,
    SubInstrument.relabel_bind_relabel]
  have hp : ∀ {R S' : Type} [Fintype R] [Fintype S'] (K : SubInstrument R S' Unit),
      (K.bind fun _ ↦ SubInstrument.pure ()) = K := fun K ↦ SubInstrument.bind_pure K
  rw [hp]
  exact congrArg SubInstrument.relabel (Equiv.ext fun ⟨a, u⟩ ↦ by
    obtain rfl : u = () := rfl
    simp [QuantumRuntime.queryEquivIn, QuantumRuntime.queryEquivOut, Prod.map])

private theorem direct_step (σ : Equiv.Perm KeccakState) (sign : Fin n → Req → Resp)
    {A E : QReg} (e : A ≃ Model.Quantum.QuantumPermutationOracles.In P × E) :
    (Model.Quantum.permutationRuntime σ).queryStep (A := A) (.inl P) E e =
      ((runtimeOf (unitaryOracle (rpmCAct σ)) sign).queryStep (A := A) (.direct P) E
        (e.trans ((layerEquiv P).prodCongr (Equiv.refl E)))).bind fun _ ↦
        (decode (layerEquiv P) E).frame Unit := by
  let : DecidableEq (Fin P → Model.Quantum.Slot) :=
    (Model.Quantum.QuantumPermutationOracles.In P).decEq
  let : DecidableEq (Fin P → Choice.rpmChoiceReg (X × Z)) := (RpmC P).decEq
  erw [queryStep_permRuntime, queryStep_unitaryOracle, decode, ← SubInstrument.frame_bind,
    SubInstrument.relabel_bind_relabel]
  refine congrArg (fun z : A ≃ Model.Quantum.QuantumPermutationOracles.In P × E ↦
    (SubInstrument.relabel z).frame Unit) (Equiv.ext fun a ↦ ?_)
  exact Prod.ext ((layerEquiv P).eq_symm_apply.mpr (layerEquiv_oracle σ (e a).1)) rfl

/-- Embed a pruned leaf index `Fin (2 ^ b)` into `Idx = Fin (2 ^ H)`. -/
def liftIdx (b : Fin (H + 1)) (e : Fin (2 ^ b.val)) : Idx :=
  Fin.castLE (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ b.isLt)) e

/-- Lift a pruned signing request into `Req = Idx × Msg`. -/
def liftReq (b : Fin (H + 1)) (r : Fin (2 ^ b.val) × Msg) : Req :=
  (liftIdx b r.1, r.2)

/-- Lift a pruned signing log into `Log n`. -/
def liftLog (b : Fin (H + 1)) (log : Model.Quantum.SigningLog n (Fin (2 ^ b.val)) Msg Bytes) :
    Log n :=
  log.map fun entry ↦ ((entry.1.1, liftReq b entry.1.2), entry.2)

/-- Translate a `Model.Quantum` program for pruning `b` into a `spec RpmC n` program. -/
noncomputable def translateProgram (b : Fin (H + 1)) {B : QReg} {α : Type} :
    {A : QReg} →
      QComp (Model.Quantum.QuantumPermutationOracles +
        Model.Quantum.SigningOracle n (Fin (2 ^ b.val)) Msg Bytes) A B α →
      QComp (spec RpmC n) A B α
  | _, .pure x => .pure x
  | _, .liftBind (.prim op) k => .liftBind (.prim op) fun r ↦ translateProgram b (k r)
  | _, .liftBind (.query (.inl P) E e) k =>
      .liftBind (.query (.direct P) E
        (e.trans ((layerEquiv P).prodCongr (Equiv.refl E)))) fun r ↦
          (QComp.act (B := QReg.of ((Fin P → Model.Quantum.Slot) × E))
            (decode (layerEquiv P) E)).bind fun _ ↦ translateProgram b (k r)
  | _, .liftBind (.query (.inr m) E e) k =>
      .liftBind (.query (.sign m.1 (liftReq b m.2)) E e) fun r ↦ translateProgram b (k r)

/-- Translate a public-model adversary for pruning `b` to the `RpmC` game adversary. -/
noncomputable def translate (b : Fin (H + 1))
    (a : Model.Quantum.Adversary n PK (Fin (2 ^ b.val)) Msg Bytes) :
    Adversary RpmC n :=
  fun pk ↦ translateProgram b (a pk)

/-- Raw return type of `Model.Quantum.runAdversary` at pruning `b`. -/
abbrev Run (b : Fin (H + 1)) (n : ℕ) :=
  Forgery n × Model.Quantum.SigningLog n (Fin (2 ^ b.val)) Msg Bytes × ℕ × ℕ × ℕ

/-- The parallel game retains depth, total slots and signing requests. -/
def pack (b : Fin (H + 1)) (r : Run b n) : Output n × ℕ × ℕ × ℕ :=
  ((r.1, liftLog b r.2.1), (r.2.2.1, r.2.2.2.1, r.2.1.length))

/-- Convert a `Model.Quantum.runAdversary` output into a `Model.Quantum.GameResult` using `h`. -/
def judge (b : Fin (H + 1)) (h : Honest n) (keygenCalls verifierCalls : ℕ)
    (r : Run b n) : Model.Quantum.GameResult where
  won := h.verify r.1.1 r.1.2.1 r.1.2.2 && decide (Model.Quantum.NoTargetIndexReused r.1.1 r.2.1) &&
    decide (¬∃ entry ∈ r.2.1,
      entry.1.1 = r.1.1 ∧ entry.1.2.2 = r.1.2.1 ∧ entry.2 = some r.1.2.2)
  depth := r.2.2.1
  counts := fun kind ↦ match kind with
    | .direct => r.2.2.2.1
    | .signingRequests => r.2.1.length
    | .targetSigningRequests => r.2.1.countP fun entry ↦ entry.1.1 = r.1.1
    | .keygen => keygenCalls
    | .signer => r.2.2.2.2
    | .verifier => verifierCalls

private theorem noTargetIndexReused_liftLog (b : Fin (H + 1)) (u : Fin n)
    (log : Model.Quantum.SigningLog n (Fin (2 ^ b.val)) Msg Bytes) :
    NoTargetIndexReused u (liftLog b log) ↔ Model.Quantum.NoTargetIndexReused u log := by
  unfold NoTargetIndexReused Model.Quantum.NoTargetIndexReused liftLog
  rw [List.filter_map, List.map_map]
  have hcomp : ((fun entry : (Fin n × Req) × Resp ↦ entry.1.2.1) ∘
      fun entry : (Fin n × Fin (2 ^ b.val) × Msg) × Option Bytes ↦
        ((entry.1.1, liftReq b entry.1.2), entry.2)) =
      liftIdx b ∘ fun entry ↦ entry.1.2.1 := rfl
  have hfilt : ((fun entry : (Fin n × Req) × Resp ↦ decide (entry.1.1 = u)) ∘
      fun entry : (Fin n × Fin (2 ^ b.val) × Msg) × Option Bytes ↦
        ((entry.1.1, liftReq b entry.1.2), entry.2)) =
      fun entry ↦ decide (entry.1.1 = u) := rfl
  rw [hfilt, hcomp, ← List.map_map]
  exact List.nodup_map_iff (Fin.castLE_injective (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ b.isLt)))

theorem judge_won_iff (b : Fin (H + 1)) (h : Honest n) (k v : ℕ) (r : Run b n) :
    (judge b h k v r).won = true ↔ Wins h (pack b r).1 := by
  simp only [judge, pack, Wins, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  refine and_congr_right fun _ ↦ and_congr (noTargetIndexReused_liftLog b r.1.1 r.2.1).symm ?_
  constructor
  · rintro hno ⟨entry, hmem, hu, hm, hs⟩
    rw [liftLog, List.mem_map] at hmem
    obtain ⟨e', he', rfl⟩ := hmem
    exact hno ⟨e', he', hu, hm, hs⟩
  · rintro hno ⟨e', he', hu, hm, hs⟩
    exact hno ⟨((e'.1.1, liftReq b e'.1.2), e'.2), List.mem_map.mpr ⟨e', he', rfl⟩, hu, hm, hs⟩

private noncomputable def record (b : Fin (H + 1)) {A : QReg}
    (x : QComp (Model.Quantum.QuantumPermutationOracles +
      Model.Quantum.SigningOracle n (Fin (2 ^ b.val)) Msg Bytes) A U (Forgery n))
    (log : Model.Quantum.SigningLog n (Fin (2 ^ b.val)) Msg Bytes) (depth slots : ℕ) :
    QComp (spec RpmC n) A U (Output n × ℕ × ℕ × ℕ) :=
  countFrom (charge directPort) (charge (workPort id)) (charge signPort) countLeaf
    (logSigns logLeaf (translateProgram b x) (liftLog b log)) (depth, slots, log.length)

private theorem sign_step (O : QuantumRuntime (directSpec RpmC))
    (sign : Fin n → Req → Resp) (u : Fin n) (r : Req) {A E : QReg} (e : A ≃ U × E) :
    (runtimeOf O sign).queryStep (A := A) (.sign u r) E e =
      ((SubInstrument.relabel e).frame O.D).bind fun _ ↦ SubInstrument.pure (sign u r) := by
  change (SubInstrument.relabel (QuantumRuntime.queryEquivIn e O.D)).bind (fun _ ↦
    (((SubInstrument.pure (sign u r) : SubInstrument Unit Unit Resp).frame O.D).frame E).bind fun a ↦
      (SubInstrument.relabel (QuantumRuntime.queryEquivOut Unit O.D E)).bind fun _ ↦
        SubInstrument.pure a) = _
  rw [SubInstrument.frame_pure, SubInstrument.frame_pure, SubInstrument.pure_bind,
    ← SubInstrument.bind_assoc, SubInstrument.relabel_bind_relabel, SubInstrument.frame_relabel]
  refine congrArg (SubInstrument.bind · _) (congrArg SubInstrument.relabel (Equiv.ext fun ⟨a, d⟩ ↦ ?_))
  rfl

private theorem bind_direct_step {A E : QReg} {α : Type}
    (σ : Equiv.Perm KeccakState) (sign : Fin n → Req → Resp)
    (e : A ≃ Model.Quantum.QuantumPermutationOracles.In P × E)
    (k : Unit → SubInstrument ((Model.Quantum.QuantumPermutationOracles.In P × E) × Unit)
      (Unit × Unit) α) :
    ((Model.Quantum.permutationRuntime σ).queryStep (A := A) (.inl P) E e).bind k =
      ((runtimeOf (unitaryOracle (rpmCAct σ)) sign).queryStep (A := A) (.direct P) E
        (e.trans ((layerEquiv P).prodCongr (Equiv.refl E)))).bind fun b ↦
          ((decode (layerEquiv P) E).frame Unit).bind fun _ ↦ k b := by
  rw [direct_step σ sign e]
  exact SubInstrument.bind_assoc _ _ _

private theorem bind_sign_step {A E : QReg} {α : Type} (e : A ≃ U × E) (answer : Resp)
    (k : Resp → SubInstrument ((U × E) × Unit) (Unit × Unit) α) :
    (((SubInstrument.relabel e).frame Unit).bind fun _ ↦ SubInstrument.pure answer).bind k =
      ((SubInstrument.relabel e).frame Unit).bind (fun _ ↦ k answer) := by
  rw [SubInstrument.bind_assoc]
  exact congrArg (SubInstrument.bind _) (funext fun _ ↦ SubInstrument.pure_bind answer k)

private theorem translate_record (b : Fin (H + 1)) (w : PermWorld n) :
    let h := permHonest b n w
    let sk := fun u ↦ (Spec.runFixed w.1 ((Spec.scheme b).generateKeys (w.2 u))).2
    ∀ {A : QReg}
      (x : QComp (Model.Quantum.QuantumPermutationOracles +
        Model.Quantum.SigningOracle n (Fin (2 ^ b.val)) Msg Bytes) A U (Forgery n))
      (log : Model.Quantum.SigningLog n (Fin (2 ^ b.val)) Msg Bytes) (depth slots signerCalls : ℕ),
      (Model.Quantum.permutationRuntime w.1).run₂ .instruments
          ((Model.Quantum.runAdversary.go (Spec.scheme b) sk x log depth slots signerCalls).map (pack b)) =
        (runtimeOf (unitaryOracle (rpmCAct w.1)) h.sign).run₂ .instruments
          (record b x log depth slots) := by
  intro h sk A x log depth slots signerCalls
  induction x using IFreeM.inductionOn generalizing log depth slots signerCalls with
  | pure _ l =>
      rcases l with ⟨rfl, f⟩
      rfl
  | liftBind A c k ih =>
      let R := Model.Quantum.permutationRuntime w.1
      let T := runtimeOf (unitaryOracle (rpmCAct w.1)) h.sign
      let next (r : _) (l : Model.Quantum.SigningLog n (Fin (2 ^ b.val)) Msg Bytes) (d w : ℕ) :=
        (Model.Quantum.runAdversary.go (Spec.scheme b) sk (k r) l d w signerCalls).map (pack b)
      rcases c with op | ⟨P | m, E, e⟩
      · refine (R.run₂_primBind .instruments op (fun r ↦ next ⟨r⟩ log depth slots)).trans ?_
        refine Eq.trans ?_
          (T.run₂_primBind .instruments op (fun r ↦ record b (k ⟨r⟩) log depth slots)).symm
        exact congrArg (DSubInstrument.bind _) (funext fun r ↦ ih ⟨r⟩ log depth slots signerCalls)
      · refine (R.run₂_queryBind .instruments (.inl P) E e
          (fun r ↦ next ⟨r⟩ log (depth + 1) (slots + P))).trans ?_
        let layout := e.trans ((layerEquiv P).prodCongr (Equiv.refl E))
        refine Eq.trans ?_ (T.run₂_queryBind .instruments (.direct P) E layout
          (fun r ↦ (QComp.act (B := QReg.of ((Fin P → Model.Quantum.Slot) × E))
            (decode (layerEquiv P) E)).bind fun _ ↦ record b (k ⟨r⟩) log (depth + 1) (slots + P))).symm
        refine (bind_direct_step w.1 h.sign e
          (fun r ↦ R.run₂ .instruments (next ⟨r⟩ log (depth + 1) (slots + P)))).trans ?_
        refine congrArg (SubInstrument.bind _) (funext fun r ↦ ?_)
        rw [QuantumRuntime.run₂_act_bind]
        exact congrArg (SubInstrument.bind _) (funext fun _ ↦ ih ⟨r⟩ log (depth + 1) (slots + P) signerCalls)
      · let answer := h.sign m.1 (liftReq b m.2)
        obtain ⟨c, hc⟩ := run_counted w.1 ((Spec.scheme b).sign (sk m.1) m.2.1 m.2.2)
          (Spec.fixed_sign (answers_fixedProbImpl w.1) (sk m.1) m.2.1.val m.2.2.toList)
        have hs : R.run₂ .instruments
            (Model.Quantum.runClassical (B := A) (withQueryCost permutationCallCost
              ((Spec.scheme b).sign (sk m.1) m.2.1 m.2.2))) =
            SubInstrument.pure (answer, c) := hc
        have step : T.queryStep (.sign m.1 (liftReq b m.2)) E e =
            ((SubInstrument.relabel e).frame Unit).bind fun _ ↦ SubInstrument.pure answer :=
          sign_step (unitaryOracle (rpmCAct w.1)) h.sign m.1 (liftReq b m.2) e
        rw [Model.Quantum.runAdversary.go.eq_4, QuantumComp₂.map_eq_bind_pure,
          QuantumComp₂.bind_assoc, QuantumRuntime.run₂_bind, hs, SubInstrument.pure_bind,
          QuantumComp₂.bind_assoc, QuantumRuntime.run₂_act_bind]
        change _ = T.run₂ .instruments (QuantumComp₂.queryBind (.sign m.1 (liftReq b m.2)) E e fun r ↦
          countFrom (charge directPort) (charge (workPort id)) (charge signPort) countLeaf
            (logSigns logLeaf (translateProgram b (k ⟨r⟩))
              (liftLog b log ++ [((m.1, liftReq b m.2), r)]))
            (depth, slots, log.length + 1))
        refine Eq.trans ?_ (T.run₂_queryBind .instruments (.sign m.1 (liftReq b m.2)) E e _).symm
        rw [step]
        refine Eq.trans ?_ (bind_sign_step e answer _).symm
        refine congrArg (DSubInstrument.bind _) (funext fun _ ↦ ?_)
        have tail := ih ⟨answer⟩ (log ++ [(m, answer)]) depth slots (signerCalls + c)
        rw [QuantumComp₂.map_eq_bind_pure] at tail
        refine tail.trans ?_
        simp only [record, liftLog, List.map_append, List.map_singleton, List.length_append,
          List.length_singleton]
        rfl

theorem run_eq (b : Fin (H + 1)) (w : PermWorld n)
    (a : Model.Quantum.Adversary n PK (Fin (2 ^ b.val)) Msg Bytes)
    (E : Set (Output n × ℕ × ℕ × ℕ)) :
    letI : MeasurableSpace (Run b n) := ⊤
    let h := permHonest b n w
    let sk := fun u ↦ (Spec.runFixed w.1 ((Spec.scheme b).generateKeys (w.2 u))).2
    (Model.Quantum.permutationRuntime w.1).evalDist₂ (α := Run b n) .instruments
        (Model.Quantum.runAdversary (Spec.scheme b) sk (a h.pk))
        (SubState.basis ()) (pack b ⁻¹' E) =
      countLawOf id (unitaryOracle (rpmCAct w.1)) h (translate b a) E := by
  let : MeasurableSpace (Run b n) := ⊤
  let : MeasurableSpace (Output n × ℕ × ℕ × ℕ) := ⊤
  intro h sk
  unfold countLawOf QuantumRuntime.evalDist₂
  have hr := translate_record b w (a h.pk) [] 0 0 0
  have hmap : (DSubInstrument.outcomeMeasure
      ((Model.Quantum.permutationRuntime w.1).run₂ .instruments
        ((Model.Quantum.runAdversary (Spec.scheme b) sk (a h.pk)).map (pack b)))
      ((SubState.basis ()).prod (Model.Quantum.permutationRuntime w.1).init)) E =
      (DSubInstrument.outcomeMeasure
        ((Model.Quantum.permutationRuntime w.1).run₂ (α := Run b n) .instruments
          (Model.Quantum.runAdversary (Spec.scheme b) sk (a h.pk)))
        ((SubState.basis ()).prod (Model.Quantum.permutationRuntime w.1).init))
      (pack b ⁻¹' E) := by
    rw [QuantumRuntime.run₂_map,
      SubInstrument.outcomeMeasure_map_eq_map (f := pack b) measurable_from_top,
      Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]
  rw [← hmap]
  exact congrArg (fun d ↦ DSubInstrument.outcomeMeasure d
    ((SubState.basis ()).prod (SubState.basis ())) E) hr

end Translate

/-! ## Bridging `Model.Quantum.advantage` to `Parallel` -/

private theorem event_eq (b : Fin (H + 1)) {n : ℕ}
    (a : Model.Quantum.Adversary n PK (Fin (2 ^ b.val)) Msg Bytes)
    (E : Set Model.Quantum.GameResult)
    (F : Honest n → Set (Output n × ℕ × ℕ × ℕ))
    (hEF : ∀ h k v r, judge b h k v r ∈ E ↔ pack b r ∈ F h) :
    Model.Quantum.runWithRandomPermutation
        (Model.Quantum.forgeryGame (Spec.scheme b) a) E =
      avg fun w : PermWorld n ↦
        countLawOf id (unitaryOracle (rpmCAct w.1)) (permHonest b n w) (translate b a)
          (F (permHonest b n w)) := by
  rw [avg_prod]
  let : MeasurableSpace Model.Quantum.GameResult := ⊤
  let : MeasurableSpace (Run b n) := ⊤
  change avg (fun σ : Equiv.Perm KeccakState ↦
    (Model.Quantum.permutationRuntime σ).evalDist₂ .instruments
      (Model.Quantum.forgeryGame (Spec.scheme b) a) (SubState.basis ()) E) = _
  refine avg_congr fun σ ↦ ?_
  rw [Model.Quantum.forgeryGame, QuantumComp₂.bind_eq]
  choose keygenCalls hkey using fun z : Seed ↦
    run_counted σ ((Spec.scheme b).generateKeys z)
      (Spec.fixed_keygen (answers_fixedProbImpl σ) z.toList b)
  rw [seed_vector (n := n) b σ
    (fun z ↦ Model.Quantum.runClassical
      (withQueryCost permutationCallCost ((Spec.scheme b).generateKeys z)))
    (fun z ↦ (Spec.runFixed σ ((Spec.scheme b).generateKeys z), keygenCalls z))
    (fun z ↦ hkey z)]
  refine avg_congr fun z ↦ ?_
  let h := permHonest b n (σ, z)
  let sk := fun u ↦ (Spec.runFixed σ ((Spec.scheme b).generateKeys (z u))).2
  choose verifierCalls hver using fun (pk : PK) (m : Msg) (sig : Bytes) ↦
    run_counted σ ((Spec.scheme b).verify pk m sig)
      (Spec.fixed_verify (answers_fixedProbImpl σ) pk m.toList sig)
  let test := fun r : Run b n ↦ judge b h (∑ u, keygenCalls (z u))
    (verifierCalls (h.pk r.1.1) r.1.2.1 r.1.2.2) r
  trans (Model.Quantum.permutationRuntime σ).evalDist₂ .instruments
      ((Model.Quantum.runAdversary (Spec.scheme b) sk (a h.pk)).map test) (SubState.basis ()) E
  · simp only [QuantumRuntime.evalDist₂, QuantumComp₂.bind_eq, QuantumRuntime.run₂_bind,
      hver, SubInstrument.pure_bind, QuantumComp₂.pure_eq, QuantumRuntime.run₂_pure,
      QuantumRuntime.run₂_map, SubInstrument.map_eq_bind_pure]
    rfl
  refine Eq.trans ?_ (run_eq b (σ, z) a (F h))
  have tests : test ⁻¹' E = pack b ⁻¹' F h := Set.ext fun r ↦ hEF h _ _ r
  rw [QuantumRuntime.evalDist₂, QuantumRuntime.run₂_map (α := Run b n),
    SubInstrument.outcomeMeasure_map_eq_map (f := test) measurable_from_top,
    Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top, tests]
  rfl

/-- On a winning transcript, distinct target leaf indices already imply the target request cap. -/
private theorem target_bound (b : Fin (H + 1)) {n : ℕ} (h : Honest n) (k v : ℕ) (r : Run b n)
    (hw : (judge b h k v r).won = true) :
    (judge b h k v r).counts .targetSigningRequests ≤ 2 ^ 32 := by
  simp only [judge, Bool.and_eq_true, decide_eq_true_eq] at hw
  have hn := hw.1.2
  unfold Model.Quantum.NoTargetIndexReused at hn
  have hle := hn.length_le_card
  rw [List.length_map, ← List.countP_eq_length_filter, Fintype.card_fin] at hle
  exact hle.trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ b.isLt))

/-- The public and internal events agree on depth, direct slots and total signing requests. -/
theorem advantage_eq (b : Fin (H + 1)) {n : ℕ} (d W s : ℕ)
    (a : Model.Quantum.Adversary n PK (Fin (2 ^ b.val)) Msg Bytes) :
    Model.Quantum.advantage (Spec.scheme b) d (2 ^ 32) s {.direct} W a =
      rpmChoiceWinWithin b n d W s (translate b a) := by
  unfold Model.Quantum.advantage rpmChoiceWinWithin winWithin
  refine event_eq b a _ (fun h ↦ {y | Wins h y.1 ∧ y.2.1 ≤ d ∧ y.2.2.1 ≤ W ∧ y.2.2.2 ≤ s})
    fun h k v r ↦ ?_
  simp only [Set.mem_ofPred_eq, Model.Quantum.QueryCounts.work, Finset.sum_singleton]
  constructor
  · rintro ⟨won, hd, hw, _, hs⟩
    exact ⟨(judge_won_iff b h k v r).mp won, hd, hw, hs⟩
  · rintro ⟨won, hd, hw, hs⟩
    have hwin := (judge_won_iff b h k v r).mpr won
    exact ⟨hwin, hd, hw, target_bound b h k v r hwin, hs⟩

end leanXMSS.QuantumGame.ModelBridge
