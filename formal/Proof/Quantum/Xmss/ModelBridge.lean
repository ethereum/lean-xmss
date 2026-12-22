module

public import Model.Quantum.SufCma
public import Proof.Quantum.Xmss.Parallel
public import Proof.Spec.LiftSpec
public import QuantumFoundations.SubInstrument.Relabel

@[expose] public section

/-!
# Bridging the public QRPM SUF-CMA game to the parallel game

Translates a `Model.Quantum.Adversary` (which queries `QuantumPermutationOracles P` and
`SigningOracle n`) into a `QuantumGame.Adversary (Parallel.RpmC P) n` using `keccakStateEquiv`
on each slot, proves that classical scheme calls (`generateKeys`, `sign`, `verify`) execute as
`Spec.runFixed σ`, integrates out the `n` uniform independent seeds via `QComp.pi`, and derives:

* `advantage_one_eq_rpmWin`: exact equality between single-user `{.direct}` advantage and
  `Parallel.rpmWin 1 (2 * P) (Parallel.widen (stopNoReuse q (translate a)))`.
* `advantage_multi_le_rpmWin`: upper bound from `n`-user (`n ≤ N`) `{.direct, .signingRequests}` advantage
  to `Parallel.rpmWin N (2 * P) (Parallel.pad (Fin.castLEEmb hn) (Parallel.widen (stop q q (translate a))))`.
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

private theorem run_callClassical (P : ℕ) (σ : Equiv.Perm KeccakState)
    (q : PermutationQuery KeccakState) {B : QReg} :
    (Model.Quantum.permutationRuntime P σ).run₂ .instruments
        (Model.Quantum.callClassical (width := P) (B := B) q) =
      SubInstrument.pure (answerPerm σ q) := by
  have step : (Model.Quantum.permutationRuntime P σ).step (.inr q) =
      (SubInstrument.pure (answerPerm σ q) : SubInstrument Unit Unit KeccakState).frame Unit := by
    cases q <;> rfl
  have call : (Model.Quantum.permutationRuntime P σ).queryStep (A := B) (.inr q) B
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

private theorem run_fixed (P : ℕ) (σ : Equiv.Perm KeccakState) {α : Type}
    (x : OracleComp RandomPermutationOracles α) {y : α}
    (h : simulateQ (fixedProbImpl σ) x = pure y) {B : QReg} :
    (Model.Quantum.permutationRuntime P σ).run₂ .instruments
        (Model.Quantum.runClassical (width := P) (B := B) x) =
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
          change (Model.Quantum.permutationRuntime P σ).run₂ .instruments
            ((Model.Quantum.callClassical (width := P) (B := B) q).bind fun a ↦
              Model.Quantum.runClassical (width := P) (B := B) (k a)) = _
          rw [QuantumRuntime.run₂_bind, run_callClassical, SubInstrument.pure_bind]
          exact ih (answerPerm σ q) h

theorem run_generate (b : Fin (H + 1)) (P : ℕ) (σ : Equiv.Perm KeccakState) (s : Seed) {B : QReg} :
    (Model.Quantum.permutationRuntime P σ).run₂ .instruments
        (Model.Quantum.runClassical (width := P) (B := B)
          ((Spec.scheme b).generateKeys s)) =
      SubInstrument.pure (Spec.runFixed σ ((Spec.scheme b).generateKeys s)) :=
  run_fixed P σ _ (Spec.fixed_keygen (answers_fixedProbImpl σ) s.toList b)

theorem run_sign (b : Fin (H + 1)) (P : ℕ) (σ : Equiv.Perm KeccakState) (sk : SecretKey)
    (e : Fin (2 ^ b.val)) (m : Msg) {B : QReg} :
    (Model.Quantum.permutationRuntime P σ).run₂ .instruments
        (Model.Quantum.runClassical (width := P) (B := B)
          ((Spec.scheme b).sign sk e m)) =
      SubInstrument.pure (Spec.runFixed σ ((Spec.scheme b).sign sk e m)) :=
  run_fixed P σ _ (Spec.fixed_sign (answers_fixedProbImpl σ) sk e.val m.toList)

theorem run_verify (b : Fin (H + 1)) (P : ℕ) (σ : Equiv.Perm KeccakState) (pk : PK) (m : Msg)
    (sig : Bytes) {B : QReg} :
    (Model.Quantum.permutationRuntime P σ).run₂ .instruments
        (Model.Quantum.runClassical (width := P) (B := B)
          ((Spec.scheme b).verify pk m sig)) =
      SubInstrument.pure (Spec.runFixed σ ((Spec.scheme b).verify pk m sig)) :=
  run_fixed P σ _ (Spec.fixed_verify (answers_fixedProbImpl σ) pk m.toList sig)

end HonestCalls

/-! ## Independent uniform seed vector -/

section SeedVector

private theorem seed_bind (b : Fin (H + 1)) {P : ℕ} {β : Type} (σ : Equiv.Perm KeccakState)
    (k : Seed → Model.Quantum.QuantumOracleComp (Model.Quantum.QuantumRandomPermutationOracles P) β)
    [MeasurableSpace β] (E : Set β) (hE : MeasurableSet E) :
    (Model.Quantum.permutationRuntime P σ).evalDist₂ .instruments
        ((Model.Quantum.runProb (Spec.scheme b).sampleSeed).bind k) (SubState.basis ()) E =
      avg (fun z ↦ (Model.Quantum.permutationRuntime P σ).evalDist₂ .instruments
        (k z) (SubState.basis ()) E) := by
  have coin (z : Seed) :
      ((Model.Quantum.permutationRuntime P σ).run₂ .instruments
        (Model.Quantum.runProb (B := Model.Quantum.UnitRegister)
          (Spec.scheme b).sampleSeed)).branch z =
        (((Fintype.card Seed : ℝ≥0∞)⁻¹).toReal : ℂ) • LinearMap.id := by
    have h := branch_run₂_toQuantumAt_coinImpl (Model.Quantum.permutationRuntime P σ)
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

theorem seed_vector (b : Fin (H + 1)) {n P : ℕ} {α β : Type} (σ : Equiv.Perm KeccakState)
    (g : Seed → Model.Quantum.QuantumOracleComp (Model.Quantum.QuantumRandomPermutationOracles P) α)
    (f : Seed → α)
    (hg : ∀ z, (Model.Quantum.permutationRuntime P σ).run₂ .instruments (g z) =
      SubInstrument.pure (f z))
    (k : (Fin n → α) →
      Model.Quantum.QuantumOracleComp (Model.Quantum.QuantumRandomPermutationOracles P) β)
    (E : Set β) :
    letI : MeasurableSpace β := ⊤
    (Model.Quantum.permutationRuntime P σ).evalDist₂ .instruments
        ((QComp.pi fun _ : Fin n ↦ do
          let z ← Model.Quantum.runProb (Spec.scheme b).sampleSeed
          g z).bind k) (SubState.basis ()) E =
      avg (fun seeds : Fin n → Seed ↦ (Model.Quantum.permutationRuntime P σ).evalDist₂ .instruments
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
    (Model.Quantum.QuantumPermutationOracles P).In () ≃ (RpmC P ()).carrier :=
  Equiv.piCongrRight fun _ ↦ slotEquiv

theorem layerEquiv_oracle (σ : Equiv.Perm KeccakState)
    (s : Fin P → Model.Quantum.Slot) :
    layerEquiv P (Model.Quantum.permutationOracle P σ s) =
      rpmCAct P σ () (layerEquiv P s) := by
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
    (ℓ : A ≃ (Model.Quantum.QuantumPermutationOracles P).In () × E) :
    (Model.Quantum.permutationRuntime P σ).queryStep (A := A) (.inl ()) E ℓ =
      (SubInstrument.relabel (ℓ.trans
        ((Model.Quantum.permutationOracle P σ).prodCongr (Equiv.refl E)))).frame Unit := by
  let : DecidableEq (Fin P → Model.Quantum.Slot) :=
    ((Model.Quantum.QuantumPermutationOracles P).In ()).decEq
  let S := (Model.Quantum.QuantumPermutationOracles P).In ()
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
    {A E : QReg} (e : A ≃ (Model.Quantum.QuantumPermutationOracles P).In () × E) :
    (Model.Quantum.permutationRuntime P σ).queryStep (A := A) (.inl ()) E e =
      ((runtimeOf (unitaryOracle (rpmCAct P σ)) sign).queryStep (A := A) (.direct ()) E
        (e.trans ((layerEquiv P).prodCongr (Equiv.refl E)))).bind fun _ ↦
        (decode (layerEquiv P) E).frame Unit := by
  let : DecidableEq (Fin P → Model.Quantum.Slot) :=
    ((Model.Quantum.QuantumPermutationOracles P).In ()).decEq
  let : DecidableEq (Fin P → Choice.rpmChoiceReg (X × Z)) := (RpmC P ()).decEq
  erw [queryStep_permRuntime, queryStep_unitaryOracle, decode, ← SubInstrument.frame_bind,
    SubInstrument.relabel_bind_relabel]
  refine congrArg (fun z : A ≃ (Model.Quantum.QuantumPermutationOracles P).In () × E ↦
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

/-- Translate a `Model.Quantum` program for pruning `b` into a `spec (RpmC P) n` program. -/
noncomputable def translateProgram (b : Fin (H + 1)) {B : QReg} {α : Type} :
    {A : QReg} →
      QComp (Model.Quantum.QuantumPermutationOracles P +
        Model.Quantum.SigningOracle n (Fin (2 ^ b.val)) Msg Bytes) A B α →
      QComp (spec (RpmC P) n) A B α
  | _, .pure x => .pure x
  | _, .liftBind (.prim op) k => .liftBind (.prim op) fun r ↦ translateProgram b (k r)
  | _, .liftBind (.query (.inl _) E e) k =>
      .liftBind (.query (.direct ()) E
        (e.trans ((layerEquiv P).prodCongr (Equiv.refl E)))) fun r ↦
          (QComp.act (B := QReg.of ((Fin P → Model.Quantum.Slot) × E))
            (decode (layerEquiv P) E)).bind fun _ ↦ translateProgram b (k r)
  | _, .liftBind (.query (.inr m) E e) k =>
      .liftBind (.query (.sign m.1 (liftReq b m.2)) E e) fun r ↦ translateProgram b (k r)

/-- Translate a public-model adversary for pruning `b` to the `RpmC P` game adversary. -/
noncomputable def translate (b : Fin (H + 1))
    (a : Model.Quantum.Adversary n P PK (Fin (2 ^ b.val)) Msg Bytes) :
    Adversary (RpmC P) n :=
  fun pk ↦ translateProgram b (a pk)

/-- Raw return type of `Model.Quantum.runAdversary` at pruning `b`. -/
abbrev Run (b : Fin (H + 1)) (n : ℕ) :=
  Forgery n × Model.Quantum.SigningLog n (Fin (2 ^ b.val)) Msg Bytes × ℕ

/-- Convert a `Model.Quantum.runAdversary` output into a `Output n × ℕ × ℕ` outcome. -/
def pack (b : Fin (H + 1)) (r : Run b n) : Output n × ℕ × ℕ :=
  ((r.1, liftLog b r.2.1), (r.2.2, r.2.1.length))

/-- Convert a `Model.Quantum.runAdversary` output into a `Model.Quantum.GameResult` using `h`. -/
def judge (b : Fin (H + 1)) (h : Honest n) (r : Run b n) : Model.Quantum.GameResult where
  won := h.verify r.1.1 r.1.2.1 r.1.2.2 && decide (Model.Quantum.NoTargetIndexReused r.1.1 r.2.1) &&
    decide (¬∃ entry ∈ r.2.1,
      entry.1.1 = r.1.1 ∧ entry.1.2.2 = r.1.2.1 ∧ entry.2 = some r.1.2.2)
  counts := fun kind ↦ match kind with
    | .direct => r.2.2
    | .signingRequests => r.2.1.length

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

theorem judge_won_iff (b : Fin (H + 1)) (h : Honest n) (r : Run b n) :
    (judge b h r).won = true ↔ Wins h (pack b r).1 := by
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
    (x : QComp (Model.Quantum.QuantumPermutationOracles P +
      Model.Quantum.SigningOracle n (Fin (2 ^ b.val)) Msg Bytes) A U (Forgery n))
    (log : Model.Quantum.SigningLog n (Fin (2 ^ b.val)) Msg Bytes) (calls : ℕ) :
    QComp (spec (RpmC P) n) A U (Output n × ℕ × ℕ) :=
  countFrom (charge directPort) (charge signPort) countLeaf
    (logSigns logLeaf (translateProgram b x) (liftLog b log)) (calls, log.length)

private theorem sign_step (O : QuantumRuntime (directSpec (RpmC P)))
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
    (e : A ≃ (Model.Quantum.QuantumPermutationOracles P).In () × E)
    (k : Unit → SubInstrument (((Model.Quantum.QuantumPermutationOracles P).In () × E) × Unit)
      (Unit × Unit) α) :
    ((Model.Quantum.permutationRuntime P σ).queryStep (A := A) (.inl ()) E e).bind k =
      ((runtimeOf (unitaryOracle (rpmCAct P σ)) sign).queryStep (A := A) (.direct ()) E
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
      (x : QComp (Model.Quantum.QuantumPermutationOracles P +
        Model.Quantum.SigningOracle n (Fin (2 ^ b.val)) Msg Bytes) A U (Forgery n))
      (log : Model.Quantum.SigningLog n (Fin (2 ^ b.val)) Msg Bytes) (calls : ℕ),
      (Model.Quantum.permutationRuntime P w.1).run₂ .instruments
          ((Model.Quantum.runAdversary.go (Spec.scheme b) sk x log calls).map (pack b)) =
        (runtimeOf (unitaryOracle (rpmCAct P w.1)) h.sign).run₂ .instruments
          (record b x log calls) := by
  intro h sk A x log calls
  induction x using IFreeM.inductionOn generalizing log calls with
  | pure _ l =>
      rcases l with ⟨rfl, f⟩
      rfl
  | liftBind A c k ih =>
      let R := Model.Quantum.permutationRuntime P w.1
      let T := runtimeOf (unitaryOracle (rpmCAct P w.1)) h.sign
      let next (r : _) (l : Model.Quantum.SigningLog n (Fin (2 ^ b.val)) Msg Bytes) (d : ℕ) :=
        (Model.Quantum.runAdversary.go (Spec.scheme b) sk (k r) l d).map (pack b)
      rcases c with op | ⟨i | m, E, e⟩
      · refine (R.run₂_primBind .instruments op (fun r ↦ next ⟨r⟩ log calls)).trans ?_
        refine Eq.trans ?_
          (T.run₂_primBind .instruments op (fun r ↦ record b (k ⟨r⟩) log calls)).symm
        exact congrArg (DSubInstrument.bind _) (funext fun r ↦ ih ⟨r⟩ log calls)
      · refine (R.run₂_queryBind .instruments (.inl i) E e
          (fun r ↦ next ⟨r⟩ log (calls + 1))).trans ?_
        let layout := e.trans ((layerEquiv P).prodCongr (Equiv.refl E))
        refine Eq.trans ?_ (T.run₂_queryBind .instruments (.direct ()) E layout
          (fun r ↦ (QComp.act (B := QReg.of ((Fin P → Model.Quantum.Slot) × E))
            (decode (layerEquiv P) E)).bind fun _ ↦ record b (k ⟨r⟩) log (calls + 1))).symm
        refine (bind_direct_step w.1 h.sign e
          (fun r ↦ R.run₂ .instruments (next ⟨r⟩ log (calls + 1)))).trans ?_
        refine congrArg (SubInstrument.bind _) (funext fun r ↦ ?_)
        rw [QuantumRuntime.run₂_act_bind]
        exact congrArg (SubInstrument.bind _) (funext fun _ ↦ ih ⟨r⟩ log (calls + 1))
      · let answer := h.sign m.1 (liftReq b m.2)
        have hs : R.run₂ .instruments
            (Model.Quantum.runClassical (width := P) (B := A)
              ((Spec.scheme b).sign (sk m.1) m.2.1 m.2.2)) =
            SubInstrument.pure answer := run_sign b P w.1 (sk m.1) m.2.1 m.2.2
        have step : T.queryStep (.sign m.1 (liftReq b m.2)) E e =
            ((SubInstrument.relabel e).frame Unit).bind fun _ ↦ SubInstrument.pure answer :=
          sign_step (unitaryOracle (rpmCAct P w.1)) h.sign m.1 (liftReq b m.2) e
        rw [Model.Quantum.runAdversary.go.eq_4, QuantumComp₂.map_eq_bind_pure,
          QuantumComp₂.bind_assoc, QuantumRuntime.run₂_bind, hs, SubInstrument.pure_bind,
          QuantumComp₂.bind_assoc, QuantumRuntime.run₂_act_bind]
        change _ = T.run₂ .instruments (QuantumComp₂.queryBind (.sign m.1 (liftReq b m.2)) E e fun r ↦
          countFrom (charge directPort) (charge signPort) countLeaf
            (logSigns logLeaf (translateProgram b (k ⟨r⟩))
              (liftLog b log ++ [((m.1, liftReq b m.2), r)]))
            (calls, log.length + 1))
        refine Eq.trans ?_ (T.run₂_queryBind .instruments (.sign m.1 (liftReq b m.2)) E e _).symm
        rw [step]
        refine Eq.trans ?_ (bind_sign_step e answer _).symm
        refine congrArg (DSubInstrument.bind _) (funext fun _ ↦ ?_)
        have tail := ih ⟨answer⟩ (log ++ [(m, answer)]) calls
        rw [QuantumComp₂.map_eq_bind_pure] at tail
        refine tail.trans ?_
        simp only [record, liftLog, List.map_append, List.map_singleton, List.length_append,
          List.length_singleton]
        rfl

theorem run_eq (b : Fin (H + 1)) (w : PermWorld n)
    (a : Model.Quantum.Adversary n P PK (Fin (2 ^ b.val)) Msg Bytes)
    (E : Set (Output n × ℕ × ℕ)) :
    letI : MeasurableSpace (Run b n) := ⊤
    let h := permHonest b n w
    let sk := fun u ↦ (Spec.runFixed w.1 ((Spec.scheme b).generateKeys (w.2 u))).2
    (Model.Quantum.permutationRuntime P w.1).evalDist₂ (α := Run b n) .instruments
        (Model.Quantum.runAdversary (Spec.scheme b) sk (a h.pk))
        (SubState.basis ()) (pack b ⁻¹' E) =
      countLawOf (unitaryOracle (rpmCAct P w.1)) h (translate b a) E := by
  let : MeasurableSpace (Run b n) := ⊤
  let : MeasurableSpace (Output n × ℕ × ℕ) := ⊤
  intro h sk
  unfold countLawOf QuantumRuntime.evalDist₂
  have hr := translate_record (P := P) b w (a h.pk) [] 0
  have hmap : (DSubInstrument.outcomeMeasure
      ((Model.Quantum.permutationRuntime P w.1).run₂ .instruments
        ((Model.Quantum.runAdversary (Spec.scheme b) sk (a h.pk)).map (pack b)))
      ((SubState.basis ()).prod (Model.Quantum.permutationRuntime P w.1).init)) E =
      (DSubInstrument.outcomeMeasure
        ((Model.Quantum.permutationRuntime P w.1).run₂ (α := Run b n) .instruments
          (Model.Quantum.runAdversary (Spec.scheme b) sk (a h.pk)))
        ((SubState.basis ()).prod (Model.Quantum.permutationRuntime P w.1).init))
      (pack b ⁻¹' E) := by
    rw [QuantumRuntime.run₂_map,
      SubInstrument.outcomeMeasure_map_eq_map (f := pack b) measurable_from_top,
      Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]
  rw [← hmap]
  exact congrArg (fun d ↦ DSubInstrument.outcomeMeasure d
    ((SubState.basis ()).prod (SubState.basis ())) E) hr

end Translate

/-! ## Bridging `Model.Quantum.advantage` to `Parallel` -/

private theorem event_eq (b : Fin (H + 1)) {n P : ℕ}
    (a : Model.Quantum.Adversary n P PK (Fin (2 ^ b.val)) Msg Bytes)
    (E : Set Model.Quantum.GameResult)
    (F : Honest n → Set (Output n × ℕ × ℕ))
    (hEF : ∀ h r, judge b h r ∈ E ↔ pack b r ∈ F h) :
    Model.Quantum.runWithRandomPermutation P
        (Model.Quantum.forgeryGame (Spec.scheme b) P a) E =
      avg fun w : PermWorld n ↦
        countLawOf (unitaryOracle (rpmCAct P w.1)) (permHonest b n w) (translate b a)
          (F (permHonest b n w)) := by
  rw [avg_prod]
  let : MeasurableSpace Model.Quantum.GameResult := ⊤
  let : MeasurableSpace (Run b n) := ⊤
  change avg (fun σ : Equiv.Perm KeccakState ↦
    (Model.Quantum.permutationRuntime P σ).evalDist₂ .instruments
      (Model.Quantum.forgeryGame (Spec.scheme b) P a) (SubState.basis ()) E) = _
  refine avg_congr fun σ ↦ ?_
  rw [Model.Quantum.forgeryGame, QuantumComp₂.bind_eq]
  rw [seed_vector (n := n) (P := P) b σ
    (fun z ↦ Model.Quantum.runClassical ((Spec.scheme b).generateKeys z))
    (fun z ↦ Spec.runFixed σ ((Spec.scheme b).generateKeys z))
    (fun z ↦ run_generate b P σ z)]
  refine avg_congr fun z ↦ ?_
  let h := permHonest b n (σ, z)
  let sk := fun u ↦ (Spec.runFixed σ ((Spec.scheme b).generateKeys (z u))).2
  have hrun : (Model.Quantum.permutationRuntime P σ).evalDist₂ .instruments
      ((Model.Quantum.runAdversary (Spec.scheme b) sk (a h.pk)).bind fun r ↦
        (Model.Quantum.runClassical ((Spec.scheme b).verify (h.pk r.1.1) r.1.2.1 r.1.2.2)).bind
          fun verified ↦
            QuantumComp₂.pure
              { won := verified && decide (Model.Quantum.NoTargetIndexReused r.1.1 r.2.1) &&
                  decide (¬∃ entry ∈ r.2.1,
                    entry.1.1 = r.1.1 ∧ entry.1.2.2 = r.1.2.1 ∧ entry.2 = some r.1.2.2)
                counts := fun kind ↦ match kind with
                  | .direct => r.2.2
                  | .signingRequests => r.2.1.length })
      (SubState.basis ()) E =
      (Model.Quantum.permutationRuntime P σ).evalDist₂ .instruments
        ((Model.Quantum.runAdversary (Spec.scheme b) sk (a h.pk)).map (judge b h))
        (SubState.basis ()) E := by
    simp only [QuantumRuntime.evalDist₂, QuantumRuntime.run₂_bind,
      run_verify, SubInstrument.pure_bind, QuantumRuntime.run₂_pure,
      QuantumRuntime.run₂_map, SubInstrument.map_eq_bind_pure]
    rfl
  refine hrun.trans ?_
  refine Eq.trans ?_ (run_eq b (σ, z) a (F h))
  have tests : judge b h ⁻¹' E = pack b ⁻¹' F h := Set.ext (hEF h)
  rw [QuantumRuntime.evalDist₂, QuantumRuntime.run₂_map (α := Run b n),
    SubInstrument.outcomeMeasure_map_eq_map (f := judge b h) measurable_from_top,
    Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top, tests]
  rfl

/-- Single-user `{.direct}` advantage equals `rpmChoiceWinOne` exactly (zero loss). -/
theorem advantage_one (b : Fin (H + 1)) (P q : ℕ)
    (a : Model.Quantum.Adversary 1 P PK (Fin (2 ^ b.val)) Msg Bytes) :
    Model.Quantum.advantage (Spec.scheme b) P {.direct} q a =
      rpmChoiceWinOne b P q (translate b a) := by
  unfold Model.Quantum.advantage rpmChoiceWinOne
  refine event_eq b a _ (fun h ↦ {y | Wins h y.1 ∧ y.2.1 ≤ q}) fun h r ↦ ?_
  simp only [Set.mem_ofPred_eq, judge_won_iff, Model.Quantum.QueryCounts.work,
    Finset.sum_singleton]
  rfl

/-- Single-user `{.direct}` advantage reduces exactly to a `Bounded _ q (2^H)` adversary at
width `2 * P` with classical direction ports. -/
theorem advantage_one_eq_rpmWin (b : Fin (H + 1)) (P q : ℕ)
    (a : Model.Quantum.Adversary 1 P PK (Fin (2 ^ b.val)) Msg Bytes) :
    Model.Quantum.advantage (Spec.scheme b) P {.direct} q a =
      rpmWin b 1 (2 * P) (widen (stopNoReuse q (translate b a))) := by
  rw [advantage_one, rpmChoiceWinOne_eq_rpmWin]

/-- Multi-user `{.direct, .signingRequests}` advantage is bounded by `rpmChoiceWinWithin b n P q q`. -/
theorem advantage_multi_le (b : Fin (H + 1)) (n P q : ℕ)
    (a : Model.Quantum.Adversary n P PK (Fin (2 ^ b.val)) Msg Bytes) :
    Model.Quantum.advantage (Spec.scheme b) P {.direct, .signingRequests} q a ≤
      rpmChoiceWinWithin b n P q q (translate b a) := by
  have heq : Model.Quantum.runWithRandomPermutation P
        (Model.Quantum.forgeryGame (Spec.scheme b) P a)
      {r | r.won = true ∧ r.counts .direct ≤ q ∧ r.counts .signingRequests ≤ q} =
      rpmChoiceWinWithin b n P q q (translate b a) := by
    unfold rpmChoiceWinWithin winWithin
    refine event_eq b a _ (fun h ↦ {y | Wins h y.1 ∧ y.2.1 ≤ q ∧ y.2.2 ≤ q}) fun h r ↦ ?_
    simp only [Set.mem_ofPred_eq, judge_won_iff]
    rfl
  rw [Model.Quantum.advantage, ← heq]
  unfold Model.Quantum.runWithRandomPermutation
  refine mul_le_mul' le_rfl (Finset.sum_le_sum fun _ _ ↦ measure_mono ?_)
  rintro r ⟨hw, hq⟩
  have hwork : r.counts.work {.direct, .signingRequests} = r.counts .direct + r.counts .signingRequests := by
    rw [Model.Quantum.QueryCounts.work, Finset.sum_pair (by decide)]
  rw [hwork] at hq
  exact ⟨hw, (Nat.le_add_right _ _).trans hq, (Nat.le_add_left _ _).trans hq⟩

/-- Multi-user `{.direct, .signingRequests}` advantage for `n ≤ N` users reduces to a `Bounded _ q q`
adversary against `N` users at width `2 * P` with classical direction ports. -/
theorem advantage_multi_le_rpmWin (b : Fin (H + 1)) {n N : ℕ} (hn : n ≤ N) (P q : ℕ)
    (a : Model.Quantum.Adversary n P PK (Fin (2 ^ b.val)) Msg Bytes) :
    Model.Quantum.advantage (Spec.scheme b) P {.direct, .signingRequests} q a ≤
      rpmWin b N (2 * P) (pad (Fin.castLEEmb hn) (widen (stop q q (translate b a)))) := by
  refine (advantage_multi_le b n P q a).trans ?_
  rw [rpmChoiceWinWithin_eq_rpmWin, rpmWin_pad b hn]

end leanXMSS.QuantumGame.ModelBridge
