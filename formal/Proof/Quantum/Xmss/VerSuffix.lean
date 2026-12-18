module

public import Proof.Quantum.Xmss.VerifyBound
public import Proof.Quantum.Read.NoBot
public import Proof.Quantum.Read.Recorded
public import Proof.Quantum.Read.Sqrt

@[expose] public section

/-!
# Verification suffix (`verSuffix`) and lifting across `evalRun cfgUncut`

Implements the classical read-only post-verification suffix `verSuffix` on `mixR`, proves its
deterministic soundness against `Classify.classify_detached_win`, and bounds its `true`-branch
probability by `diagMass (liveEv W_tree (TargetBad7 ...))` plus negligible verification read
error using `NoBot`, `Recorded.readsRecorded`, and `Sqrt.rpow_inv_two_tsum_potential_run_le_sqrtCalls`.
-/

open IPFunctor Matrix MeasureTheory
open scoped ENNReal Kronecker ComplexOrder

namespace leanXMSS.QuantumGame.Xmss.VerSuffix

open Model Spec Keccak
open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Sponge.Short _root_.Quantum.QuantumRuntime
open _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly _root_.Quantum.Parallel
open leanXMSS.QuantumGame leanXMSS.QuantumGame.Parallel
open leanXMSS.QuantumGame.Parallel.Qrpm leanXMSS.QuantumGame.Parallel.Qrpm.Round
open leanXMSS.QuantumGame.Xmss
open leanXMSS.QuantumGame.Xmss.Schedule
open leanXMSS.QuantumGame.Xmss.MixBridge
open leanXMSS.QuantumGame.Xmss.CompileBridge
open leanXMSS.QuantumGame.Xmss.StaticTree
open leanXMSS.QuantumGame.Xmss.UnopenedBound
open leanXMSS.QuantumGame.Xmss.Window
open leanXMSS.QuantumGame.Xmss.WindowCut
open leanXMSS.QuantumGame.Xmss.WindowCuts
open leanXMSS.QuantumGame.Xmss.VerifyBound QuantumBridge

/-! ## Section 1: Polymorphic `NoBotState`, `DecompLog`, and `KeepUpd` read-only bounds -/

section PolyVerRead

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Nonempty X]
  [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z]

/-- A substate on `A × HwReg X Z M0` has no decompressed `⊥` cells. -/
def NoBotState {A : QReg}
    (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))) : Prop :=
  QuerySupportedOn (fun m : A × HwReg X Z M0 ↦ m.2) {s | NoBot s}
    (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M0) ρ.matrix)

/-- Decompressed support on `{s | NoBot s ∧ DbReg.Agrees log (hwView s.2.1 s.1)}`. -/
def DecompLog {A : QReg} (log : OracleSpec.QueryLog (spongeOSpec X Z))
    (ρ : Matrix (A × HwReg X Z M0) (A × HwReg X Z M0) ℂ) : Prop :=
  QuerySupportedOn (fun m : A × HwReg X Z M0 ↦ m.2)
    {s | NoBot s ∧ DbReg.Agrees log (hwView s.2.1 s.1)}
    (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M0) ρ)

theorem decompLog_nil_of_noBotState {A : QReg}
    {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (h : NoBotState ρ) : DecompLog (A := A) [] ρ.matrix :=
  h.imp fun _ hs ↦ ⟨hs, fun _ hm ↦ nomatch hm⟩

theorem noBotState_initAt (W : Hw X Z) :
    NoBotState (A := U) ((SubState.basis ()).prod (initAt W)) := by
  simpa only [NoBotState, SubState.matrix_prod, initAt] using
    noBot_init (X := X) (Z := Z) (M' := M0) W m0 (SubState.basis ()).matrix

private theorem querySupportedOn_sum {α β γ : Type*} [Fintype γ] {q : α → β} {S : Set β}
    {s : Finset γ} {f : γ → Matrix α α ℂ} (hf : ∀ i ∈ s, QuerySupportedOn q S (f i)) :
    QuerySupportedOn q S (∑ i ∈ s, f i) := fun a b hab ↦ by
  rw [Matrix.sum_apply] at hab
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
  exact hf i hi a b hne

theorem noBotState_frame {A : QReg} {Ω : Type} {nextO : Ω → QReg}
    (ins : DSubInstrument A Ω (fun ω ↦ (nextO ω).carrier))
    {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (h : NoBotState ρ) (ω : Ω) :
    NoBotState (A := nextO ω) ((ins.frame (QReg.of (HwReg X Z M0))).post ρ ω) := by
  unfold NoBotState at h ⊢
  have hcomm :
      MatrixMap.conj ((1 : Matrix (nextO ω) (nextO ω) ℂ) ⊗ₖ compressReg X Z M0)
        (((ins.branch ω).amplify (QReg.of (HwReg X Z M0))) ρ.matrix) =
      ((ins.branch ω).amplify (QReg.of (HwReg X Z M0)))
        (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M0) ρ.matrix) := by
    have h1 := LinearMap.congr_fun
      (MatrixMap.amplify_comp_amplifyLeft (ins.branch ω) (MatrixMap.conj (compressReg X Z M0))) ρ.matrix
    simp only [LinearMap.comp_apply, MatrixMap.amplifyLeft_conj] at h1
    exact h1.symm
  change QuerySupportedOn (fun m : nextO ω × HwReg X Z M0 ↦ m.2) {s | NoBot s}
    (MatrixMap.conj ((1 : Matrix (nextO ω) (nextO ω) ℂ) ⊗ₖ compressReg X Z M0)
      ((ins.frame (QReg.of (HwReg X Z M0))).branch ω ρ.matrix))
  rw [DSubInstrument.branch_frame_apply, hcomm]
  exact QuerySupportedOn.amplify_snd (q := id) h (ins.branch ω)

theorem noBotState_relabel {A B : QReg} (e : A ≃ B)
    {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (h : NoBotState ρ) :
    NoBotState (A := B) (((SubInstrument.relabel e).frame (QReg.of (HwReg X Z M0))).post ρ ()) :=
  noBotState_frame (SubInstrument.relabel e) h ()

/-- Every step of `mixR X Z m m0` preserves `NoBot` in the decompressed basis. -/
theorem stepsKeepNoBot_mixR (m : ℕ) :
    StepsKeepNoBot (X := X) (Z := Z) (M' := M0) (mixR X Z m m0).step := by
  refine stepsKeepNoBot_of_kraus _ (mixKraus2 X Z Unit Unit m m0) (mixR_branch m m0)
    fun i r m' m_in hK hm ↦ ?_
  rcases i with (((p | c) | c) | T) | b
  · cases p <;> exact noBot_of_hwPort _ m' m_in hK hm
  · cases c with
    | readH z upd =>
      refine noBot_of_clsKraus _ _ _ (fun b ↦ ?_) m' m_in hK hm
      rw [← one_kronecker_one]
      exact keepsNoBot_of_cells (cellKeeps_compressAll_cellRead _ _ _)
        cellKeeps_compressAll_one cellKeeps_compressAll_one
    | readK x upd =>
      refine noBot_of_clsKraus _ _ _ (fun b ↦ ?_) m' m_in hK hm
      exact keepsNoBot_of_cells cellKeeps_compressAll_one
        (cellKeeps_compressAll_cellRead _ _ _) cellKeeps_compressAll_one
    | readK' x upd =>
      refine noBot_of_clsKraus _ _ _ (fun b ↦ ?_) m' m_in hK hm
      exact keepsNoBot_of_cells cellKeeps_compressAll_one
        cellKeeps_compressAll_one (cellKeeps_compressAll_cellRead _ _ _)
  · cases c with
    | programH z v =>
      refine noBot_of_clsKraus _ _ _ (fun b ↦ ?_) m' m_in hK hm
      rw [← one_kronecker_one]
      exact keepsNoBot_of_cells (cellKeeps_compressAll_cellDiscard _ _)
        cellKeeps_compressAll_one cellKeeps_compressAll_one
    | programK x v =>
      refine noBot_of_clsKraus _ _ _ (fun b ↦ ?_) m' m_in hK hm
      exact keepsNoBot_of_cells cellKeeps_compressAll_one
        (cellKeeps_compressAll_cellDiscard _ _) cellKeeps_compressAll_one
    | programK' x v =>
      refine noBot_of_clsKraus _ _ _ (fun b ↦ ?_) m' m_in hK hm
      exact keepsNoBot_of_cells cellKeeps_compressAll_one
        cellKeeps_compressAll_one (cellKeeps_compressAll_cellDiscard _ _)
  · exact noBot_of_clsKraus _ _ _ (fun _ ↦ keepsNoBot_one) m' m_in hK hm
  · exact noBot_of_hwPort _ m' m_in hK hm

/-- Every branch of any `mixR` run preserves `NoBotState`. -/
theorem noBotState_mixR_run {m : ℕ} {Y' : QReg → Type} {A : QReg}
    (prog : QuantumComp LocalSig.instruments.{0} (mixSpec X Z Unit Unit m) Y' A)
    {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (h : NoBotState ρ) (y : Σ u, Y' u) :
    NoBotState (A := y.1) (((mixR X Z m m0).run .instruments prog).post ρ y) := by
  have hsupp := supportedOn_run_of_steps
    (conjReg (mixR X Z m m0) (compressReg X Z M0) compressReg_mul_self conjTranspose_compressReg)
    {s | NoBot s} (fun i r σ hσ ↦ stepsKeepNoBot_mixR m i r σ hσ)
    LocalSig.Interp.instruments.{0} prog h y
  have hrc := run_conjReg (mixR X Z m m0) (compressReg X Z M0) compressReg_mul_self
    conjTranspose_compressReg LocalSig.Interp.instruments.{0} prog y ρ.matrix
  unfold NoBotState
  change QuerySupportedOn (fun m : y.1 × HwReg X Z M0 ↦ m.2) {s | NoBot s}
    (MatrixMap.conj ((1 : Matrix y.1 y.1 ℂ) ⊗ₖ compressReg X Z M0)
      (((mixR X Z m m0).run LocalSig.Interp.instruments.{0} prog).branch y ρ.matrix))
  erw [← hrc]
  exact hsupp

private theorem conj_compress_mul_apply {A : Type} [Fintype A] [DecidableEq A]
    (K : Matrix (A × HwReg X Z M0) (A × HwReg X Z M0) ℂ)
    (M : Matrix (A × HwReg X Z M0) (A × HwReg X Z M0) ℂ) :
    MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M0) (MatrixMap.conj K M) =
      MatrixMap.conj (((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M0) * K *
        ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M0))
        (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M0) M) := by
  have h1 := LinearMap.congr_fun (MatrixMap.conj_mul ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M0) K) M
  have h2 := LinearMap.congr_fun (MatrixMap.conj_mul
    (((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M0) * K * ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M0))
    ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M0)) M
  simp only [LinearMap.comp_apply] at h1 h2
  rw [← h1, ← h2]
  congr 1
  rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, compressReg_mul_self,
    one_kronecker_one, Matrix.mul_one]

/-- Every branch of `readOptInst A c` preserves `NoBotState`. -/
theorem noBotState_readOptInst (A : QReg) (c : HwRead X Z M0)
    {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (h : NoBotState ρ) (o : hwReadOptResult c) :
    NoBotState (A := A) ((readOptInst A c).post ρ o) := by
  unfold NoBotState at h ⊢
  rw [matrix_post_readOptInst, map_sum]
  refine querySupportedOn_sum fun m' _ ↦ ?_
  have hbr : ((readInst A c).post ρ (hwReadPair c o m')).matrix =
      MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ hwReadMat c (hwReadPair c o m')) ρ.matrix := rfl
  rw [hbr, conj_compress_mul_apply]
  refine QuerySupportedOn.conj h fun p q hK hm ↦ ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul] at hK
  have hK' := (one_kronecker_ne_zero (a := q.1) (a' := p.1) (b := q.2) (b' := p.2) hK).2
  cases c with
  | readH z upd =>
      dsimp only [hwReadMat, hwReadPair, readKrausH] at hK'
      rw [compressReg, kron_one_mul_clsKraus_mul_kron_one, clsKraus_apply] at hK'
      split_ifs at hK' with hc
      · rw [← one_kronecker_one] at hK'
        exact keepsNoBot_of_cells (cellKeeps_compressAll_cellRead _ _ _)
          cellKeeps_compressAll_one cellKeeps_compressAll_one _ _ hK' hm
      · exact absurd rfl hK'
  | readK x upd =>
      dsimp only [hwReadMat, hwReadPair, readKrausK] at hK'
      rw [compressReg, kron_one_mul_clsKraus_mul_kron_one, clsKraus_apply] at hK'
      split_ifs at hK' with hc
      · exact keepsNoBot_of_cells cellKeeps_compressAll_one
          (cellKeeps_compressAll_cellRead _ _ _) cellKeeps_compressAll_one _ _ hK' hm
      · exact absurd rfl hK'
  | readK' x upd =>
      dsimp only [hwReadMat, hwReadPair, readKrausK'] at hK'
      rw [compressReg, kron_one_mul_clsKraus_mul_kron_one, clsKraus_apply] at hK'
      split_ifs at hK' with hc
      · exact keepsNoBot_of_cells cellKeeps_compressAll_one cellKeeps_compressAll_one
          (cellKeeps_compressAll_cellRead _ _ _) _ _ hK' hm
      · exact absurd rfl hK'

/-- Predicate selecting only `KeepUpd` read ports on `mixSpec`. -/
def KeepReadOnlyPort {m : ℕ} : (mixSpec X Z Unit Unit m).Port → Prop
  | .inl (.inl (.inl (.inr c))) => KeepUpd c
  | _ => False

/-- Zero charge on `KeepUpd` read ports, charge `1` on every other port. -/
noncomputable def nonKeepMix (m : ℕ) : (mixSpec X Z Unit Unit m).Port → ℕ
  | .inl (.inl (.inl (.inr c))) => by classical exact if KeepUpd c then 0 else 1
  | _ => 1

private theorem isChargeBound_nonKeepMix_zero_of_onlyPorts {m : ℕ} {Y' : QReg → Type} {A : QReg}
    {x : QuantumComp LocalSig.instruments.{0} (mixSpec X Z Unit Unit m) Y' A}
    (hp : OnlyPorts (KeepReadOnlyPort (X := X) (Z := Z) (m := m)) x) :
    IFreeM.IsChargeBound x (portCharge (nonKeepMix (X := X) (Z := Z) m)) 0 := by
  induction x using QuantumComp.inductionOn with
  | pure _ _ => exact IFreeM.isChargeBound_pure _ _
  | primBind _ _ _ ih =>
      exact (isChargeBound_portCharge_primBind_iff _ _ _ _).2 fun b ↦ ih b (hp ⟨b⟩)
  | queryBind _ i _ _ _ ih =>
      refine (isChargeBound_portCharge_queryBind_iff _ _ _ _ _ _).2 ⟨?_, fun r ↦ ?_⟩
      · rcases i with (((p | c) | c) | T) | b
        · exact hp.1.elim
        · have hc : KeepUpd c := hp.1
          simp [nonKeepMix, hc]
        · exact hp.1.elim
        · exact hp.1.elim
        · exact hp.1.elim
      · rw [Nat.zero_sub]; exact ih r (hp.2 ⟨r⟩)

private theorem diagMass_eq_potential_hwProjector_psd {A : Type} [Fintype A] [DecidableEq A]
    (S : Set (HwReg X Z M0)) [DecidablePred (· ∈ S)]
    {M : Matrix (A × HwReg X Z M0) (A × HwReg X Z M0) ℂ} (hM : M.PosSemidef) :
    diagMass (liftHw (A := QReg.of A) S) M =
      QuantumRuntime.potential (hwProjector S) M := by
  have h1 : ENNReal.ofReal (((1 : Matrix A A ℂ) ⊗ₖ
        diagonal (fun r : HwReg X Z M0 ↦ (Complex.ofReal (if r ∈ S then (1 : ℝ) else 0)))) *
        M).trace.re = diagMass (liftHw (A := QReg.of A) S) M := by
    unfold diagMass
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply,
      diagonal_apply, Complex.re_sum]
    rw [ENNReal.ofReal_sum_of_nonneg fun p _ ↦ by
      rw [Finset.sum_eq_single p]
      · by_cases hp : p.2 ∈ S
        · simp [hp, (Complex.nonneg_iff.mp hM.diag_nonneg).1]
        · simp [hp]
      · intro q _ hq
        by_cases h1 : p.1 = q.1
        · have h2 : p.2 ≠ q.2 := fun h ↦ hq (Prod.ext h1.symm h.symm)
          simp [h2]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ p) h]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p]
    · by_cases hp : p.2 ∈ S
      · simp [liftHw, hp, Set.indicator_of_mem]
      · simp [liftHw, hp, Set.indicator_of_notMem, ENNReal.ofReal_zero]
    · intro q _ hq
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h ↦ hq (Prod.ext h1.symm h.symm)
        simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ p) h
  rw [← h1]
  unfold QuantumRuntime.potential
  have hproj : (hwProjector S)ᴴ * hwProjector S =
      diagonal fun r : HwReg X Z M0 ↦ (Complex.ofReal (if r ∈ S then (1 : ℝ) else 0)) := by
    rw [hwProjector_eq_ind]
    ext r₁ r₂
    simp only [Matrix.mul_apply, conjTranspose_apply, ind_apply, diagonal_apply]
    by_cases h12 : r₁ = r₂
    · subst h12
      rw [Finset.sum_eq_single r₁ (fun x _ hx ↦ by simp [hx]) (by simp)]
      by_cases hs : r₁ ∈ S <;> simp [hs]
    · rw [ite_eq_right h12]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx : x = r₁
      · subst hx; simp [h12]
      · simp [hx]
  have htr : (((1 : Matrix A A ℂ) ⊗ₖ hwProjector S) * M *
      ((1 : Matrix A A ℂ) ⊗ₖ hwProjector S)ᴴ).trace =
      (((1 : Matrix A A ℂ) ⊗ₖ ((hwProjector S)ᴴ * hwProjector S)) * M).trace := by
    rw [Matrix.trace_mul_cycle, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Matrix.one_mul]
  rw [MatrixMap.amplifyLeft_conj, MatrixMap.conj_apply, htr, hproj]

/-- **Polymorphic `KeepUpd`-read event-weight bound on `mixR`**: for any `KeepReadOnlyPort`
program of at most `n` calls, starting from a `NoBotState` of database grade `≤ t` and any
up-closed event `B` with `FreshBound` `ε` at `N + 1 ≥ t + n + 1`, the final `diagMass` satisfies
`√(∑' y, diagMass B post_y) ≤ n · √(ε · wt ρ) + √(diagMass B ρ + n · keepCost ε · wt ρ)`. -/
theorem rpow_eventWeight_mixR_keepReads_le {m : ℕ} {Y' : QReg → Type} {A : QReg}
    (B : Set (HwReg X Z M0)) [DecidablePred (· ∈ B)]
    (hup : ∀ W m', UpClosed (slice B W m'))
    {N : ℕ} {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤) (hε : ∀ W m', FreshBound (slice B W m') (N + 1) ε)
    (prog : QuantumComp LocalSig.instruments.{0} (mixSpec X Z Unit Unit m) Y' A)
    {n t : ℕ}
    (hp : OnlyPorts (KeepReadOnlyPort (X := X) (Z := Z) (m := m)) prog)
    (hchg : IFreeM.IsChargeBound prog (portCharge fun _ ↦ 1) n)
    (htn : t + n ≤ N)
    {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (hg : QuerySupportedOn (fun q : A × HwReg X Z M0 ↦ dbGrade q.2.1) (Set.Iic t) ρ.matrix)
    (hnb : NoBotState ρ) :
    (∑' y : Σ u, Y' u, diagMass (liftHw (A := y.1) B)
        (((mixR X Z m m0).run .instruments prog).post ρ y).matrix) ^ (2⁻¹ : ℝ) ≤
      (n : ℝ≥0∞) * (ε * wt ρ) ^ (2⁻¹ : ℝ) +
        (diagMass (liftHw (A := A) B) ρ.matrix + (n : ℝ≥0∞) * keepCost X Z ε * wt ρ) ^ (2⁻¹ : ℝ) := by
  let R := mixR (S := Unit) (M' := Unit) X Z m m0
  let κ : (mixSpec X Z Unit Unit m).Port → ℕ
    | .inr _ => m
    | _ => 1
  have hchgκ : IFreeM.IsChargeBound prog (portCharge κ) n := by
    have hgo : ∀ {C : QReg} (x : QuantumComp LocalSig.instruments.{0} (mixSpec X Z Unit Unit m) Y' C) (k : ℕ),
        OnlyPorts (KeepReadOnlyPort (X := X) (Z := Z) (m := m)) x →
        IFreeM.IsChargeBound x (portCharge fun _ ↦ 1) k →
        IFreeM.IsChargeBound x (portCharge κ) k := by
      intro C x k hpx hcx
      induction x using QuantumComp.inductionOn generalizing k with
      | pure _ _ => exact IFreeM.isChargeBound_pure _ _
      | primBind _ _ _ ih =>
          rw [isChargeBound_portCharge_primBind_iff] at hcx ⊢
          exact fun b ↦ ih b k (hpx ⟨b⟩) (hcx b)
      | queryBind _ i _ _ _ ih =>
          rw [isChargeBound_portCharge_queryBind_iff] at hcx ⊢
          rcases i with (((p | c) | c) | T) | b
          · exact hpx.1.elim
          · exact ⟨hcx.1, fun r ↦ ih r (k - 1) (hpx.2 ⟨r⟩) (hcx.2 r)⟩
          · exact hpx.1.elim
          · exact hpx.1.elim
          · exact hpx.1.elim
    exact hgo prog n hp hchg
  have hstepg : ∀ (i : (mixSpec X Z Unit Unit m).Port) (r : (mixSpec X Z Unit Unit m).Result i) (t' : ℕ)
      (σ : Matrix ((mixSpec X Z Unit Unit m).In i × R.D) ((mixSpec X Z Unit Unit m).In i × R.D) ℂ),
      QuerySupportedOn (fun q : (mixSpec X Z Unit Unit m).In i × R.D ↦ dbGrade q.2.1) (Set.Iic t') σ →
      QuerySupportedOn (fun q : (mixSpec X Z Unit Unit m).Out i × R.D ↦ dbGrade q.2.1)
        (Set.Iic (t' + κ i)) ((R.step i).branch r σ) := by
    intro i r t' σ hσ
    rcases i with (((p | c) | c) | T) | b
    · exact querySupportedOn_spongeHardwiredRuntime_step (X := X) (Z := Z)
        (hwEmpty X Z) m0 (.inl (.inl p)) r t' σ hσ
    · exact querySupportedOn_spongeHardwiredRuntime_step (X := X) (Z := Z)
        (hwEmpty X Z) m0 (.inl (.inr c)) r t' σ hσ
    · exact querySupportedOn_spongeHardwiredRuntime_step (X := X) (Z := Z)
        (hwEmpty X Z) m0 (.inr c) r t' σ hσ
    · rw [mixR_branch]
      refine QuerySupportedOn.conj hσ fun p q hK hm ↦ ?_
      dsimp only [mixKraus2, sumKraus, recKraus] at hK
      have hK' := (one_kronecker_ne_zero (a := q.1) (a' := p.1) (b := q.2) (b' := p.2) hK).2
      rcases p with ⟨_, dp, bp⟩; rcases q with ⟨_, dq, bq⟩
      rw [clsKraus_apply] at hK'
      split_ifs at hK' with hc
      · rw [Matrix.one_apply] at hK'
        split_ifs at hK' with heq
        · rw [heq]; exact Nat.le_succ_of_le hm
        · exact absurd rfl hK'
      · exact absurd rfl hK'
    · rw [mixR_branch]
      exact querySupportedOn_hwPort_layerRead b (read2 (X := X) (Z := Z) (M := M0))
        (fun s : HwReg X Z M0 ↦ dbGrade s.1) growsBy_dbGrade_hwPort_read2 hσ
  have hP_grade := forallQueries_grade_of_charge R LocalSig.Interp.instruments.{0}
    (fun s ↦ dbGrade s.1) κ (nonKeepMix (X := X) (Z := Z) m) hstepg prog hchgκ
    (isChargeBound_nonKeepMix_zero_of_onlyPorts hp) hg
  have hP_noBot := forallQueries_noBot_of_steps LocalSig.Interp.instruments.{0}
    (hwEmpty X Z) m0 (mixR X Z m m0).step (stepsKeepNoBot_mixR m) prog hnb
  have hP := forallQueries_inter R LocalSig.Interp.instruments.{0} hP_grade hP_noBot
  have hmain := rpow_inv_two_tsum_potential_run_le_sqrtCalls R LocalSig.Interp.instruments.{0}
    (hwProjector B) _ ε (fun _ σ ↦ keepCost X Z ε * ENNReal.ofReal σ.trace.re)
    (fun i E τ hτ hτp ↦ by
      obtain ⟨⟨h0, hgr⟩, hnb'⟩ := hτ
      rcases i with (((p | c) | c) | T) | b
      · exact absurd (h0 : (1 : ℕ) = 0) one_ne_zero
      · have hk : KeepUpd c := by
          by_contra hk
          have h1 : nonKeepMix (X := X) (Z := Z) m (.inl (.inl (.inl (.inr c)))) = 1 := by
            simp only [nonKeepMix, hk, ↓reduceIte]
          omega
        have hstep : ∀ r, (R.step (.inl (.inl (.inl (.inr c))))).branch r =
            MatrixMap.conj (hwReadKraus c r) := fun r ↦ mixR_branch m m0 _ r
        simp only [hstep]
        exact tsum_potential_readKeep_le B hup c hk hεtop hε hτp.traceRight
          ((querySupportedOn_traceRight (q := fun q : Unit × HwReg X Z M0 ↦ dbGrade q.2.1) hgr).mono
            (Set.Iic_subset_Iic.mpr htn)) hnb'
      · exact absurd (h0 : (1 : ℕ) = 0) one_ne_zero
      · exact absurd (h0 : (1 : ℕ) = 0) one_ne_zero
      · exact absurd (h0 : (1 : ℕ) = 0) one_ne_zero)
    prog n (fun j ↦ if j < n then ε else 0) (fun j hj ↦ by simp [hj]) hchg ρ.posSemidef hP
  have htsum_eq : ∑' y : Σ u, Y' u, diagMass (liftHw (A := y.1) B)
        (((mixR X Z m m0).run .instruments prog).post ρ y).matrix =
      ∑' y : Σ u, Y' u, QuantumRuntime.potential (hwProjector B)
        (((mixR X Z m m0).run .instruments prog).branch y ρ.matrix) :=
    tsum_congr fun y ↦ diagMass_eq_potential_hwProjector_psd B
      (((mixR X Z m m0).run .instruments prog).post ρ y).posSemidef
  rw [htsum_eq]
  refine hmain.trans ?_
  have htsum_ite : (∑' j : ℕ, ((if j < n then ε else 0) * ENNReal.ofReal ρ.matrix.trace.re) ^ (2⁻¹ : ℝ)) =
      (n : ℝ≥0∞) * (ε * wt ρ) ^ (2⁻¹ : ℝ) := tsum_rpow_inv_two_ite n ε (wt ρ)
  erw [htsum_ite, ← diagMass_eq_potential_hwProjector_psd B ρ.posSemidef]
  refine add_le_add le_rfl (ENNReal.rpow_le_rpow (add_le_add le_rfl ?_) (by norm_num))
  refine (totalWeight_const_mul_weight R LocalSig.Interp.instruments.{0} (keepCost X Z ε)
    (fun _ σ ↦ ENNReal.ofReal σ.trace.re) prog ρ.matrix).trans_le ?_
  have h1 := totalWeight_chargeTrace_le R LocalSig.Interp.instruments.{0} (fun _ ↦ 1) prog hchg ρ.posSemidef
  simp only [Nat.cast_one, one_mul] at h1
  calc keepCost X Z ε * R.totalWeight LocalSig.Interp.instruments.{0}
        (fun _ σ ↦ ENNReal.ofReal σ.trace.re) prog ρ.matrix
      ≤ keepCost X Z ε * ((n : ℝ≥0∞) * wt ρ) := mul_le_mul_of_nonneg_left h1 zero_le
    _ = (n : ℝ≥0∞) * keepCost X Z ε * wt ρ := by ring

/-! ### Log-recording classical reads (`logReadK`, `logReadK'`, `logReadH`, `logSpongeHash`) -/

private theorem eq_zero_of_conj_compress_eq_zero {A : Type} [Fintype A] [DecidableEq A]
    (τ : Matrix (A × HwReg X Z M0) (A × HwReg X Z M0) ℂ)
    (h0 : MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M0) τ = 0) : τ = 0 := by
  have h1 := congrArg (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M0)) h0
  have hm := LinearMap.congr_fun (MatrixMap.conj_mul ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M0)
    ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M0)) τ
  simp only [LinearMap.comp_apply] at hm
  rw [← hm, ← mul_kronecker_mul, Matrix.one_mul, compressReg_mul_self,
    one_kronecker_one, MatrixMap.conj_one, LinearMap.id_apply, map_zero] at h1
  exact h1

private theorem decompLog_hwReadKraus_h_none (z : Z) (m' : M0)
    {log : OracleSpec.QueryLog (spongeOSpec X Z)}
    {σ : Matrix (U × HwReg X Z M0) (U × HwReg X Z M0) ℂ}
    (hlog : DecompLog (A := U) log σ) :
    MatrixMap.conj (hwReadKraus (.readH z fun m' _ ↦ m') (none, m')) σ = 0 := by
  apply eq_zero_of_conj_compress_eq_zero
  rw [conj_compress_mul_apply]
  have hsupp : QuerySupportedOn (fun m : U × HwReg X Z M0 ↦ m.2) ∅
      (MatrixMap.conj (((1 : Matrix U U ℂ) ⊗ₖ compressReg X Z M0) *
        hwReadKraus (.readH z fun m' _ ↦ m') (none, m') *
        ((1 : Matrix U U ℂ) ⊗ₖ compressReg X Z M0))
        (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ compressReg X Z M0) σ)) := by
    refine QuerySupportedOn.conj hlog fun a b hK hb ↦ ?_
    dsimp only [hwReadKraus, readKrausH] at hK
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
      compressReg, kron_one_mul_clsKraus_mul_kron_one] at hK
    have hK' := (one_kronecker_ne_zero (a := b.1) (a' := a.1) (b := b.2) (b' := a.2) hK).2
    rcases a with ⟨_, ⟨ah, ak, ak'⟩, aw, am⟩; rcases b with ⟨_, ⟨bh, bk, bk'⟩, bw, bm⟩
    rw [clsKraus_apply] at hK'
    split_ifs at hK' with hcond
    · rw [← one_kronecker_one, compressDbs_mul_kron_mul_compressDbs,
        compressAll_mul_cellRead_mul_compressAll, kroneckerMap_apply] at hK'
      have h1 := left_ne_zero_of_mul hK'
      rw [diagonal_apply] at h1
      split_ifs at h1 with _ hnone
      · have his : (bh z).isSome := hb.1.1 z
        cases hW : bw.1 z <;> cases hD : bh z <;> simp_all
      · exact absurd rfl h1
      · exact absurd rfl h1
    · exact absurd rfl hK'
  ext p q; by_contra hne; exact (hsupp p q hne).1

private theorem decompLog_hwReadKraus_h_some (z : Z) (v : X) (m' : M0)
    {log : OracleSpec.QueryLog (spongeOSpec X Z)}
    {σ : Matrix (U × HwReg X Z M0) (U × HwReg X Z M0) ℂ}
    (hlog : DecompLog (A := U) log σ) :
    DecompLog (A := U) (⟨.h z, v⟩ :: log)
      (MatrixMap.conj (hwReadKraus (.readH z fun m' _ ↦ m') (some v, m')) σ) := by
  unfold DecompLog; rw [conj_compress_mul_apply]
  refine QuerySupportedOn.conj hlog fun a b hK hb ↦ ?_
  dsimp only [hwReadKraus, readKrausH] at hK
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
    compressReg, kron_one_mul_clsKraus_mul_kron_one] at hK
  have hK' := (one_kronecker_ne_zero (a := b.1) (a' := a.1) (b := b.2) (b' := a.2) hK).2
  rcases a with ⟨_, ⟨ah, ak, ak'⟩, aw, am⟩; rcases b with ⟨_, ⟨bh, bk, bk'⟩, bw, bm⟩
  rw [clsKraus_apply] at hK'
  split_ifs at hK' with hcond
  · rw [← one_kronecker_one, compressDbs_mul_kron_mul_compressDbs,
      compressAll_mul_cellRead_mul_compressAll] at hK'
    simp only [Matrix.mul_one, compressAll_mul_self, kroneckerMap_apply] at hK'
    have h1 := left_ne_zero_of_mul hK'
    have h2 := left_ne_zero_of_mul (right_ne_zero_of_mul hK')
    have h3 := right_ne_zero_of_mul (right_ne_zero_of_mul hK')
    rw [diagonal_apply] at h1; rw [Matrix.one_apply] at h2 h3
    split_ifs at h1 with heq1 hval
    · split_ifs at h2 with heq2
      · split_ifs at h3 with heq3
        · dsimp only at hcond hb heq2 heq3
          have hwm : (aw, am) = (bw, bm) := by rw [hcond.2, hcond.1]
          have haw : aw = bw := congrArg Prod.fst hwm
          have ham : am = bm := congrArg Prod.snd hwm
          change NoBot ((ah, ak, ak'), (aw, am)) ∧ DbReg.Agrees (⟨.h z, v⟩ :: log) (hwView aw (ah, ak, ak'))
          rw [heq1, heq2, heq3, haw, ham]
          refine ⟨hb.1, fun e he ↦ ?_⟩
          rcases List.mem_cons.1 he with rfl | he'
          · simpa only [dbAns, hwView, heq1] using hval
          · exact hb.2 e he'
        · exact absurd rfl h3
      · exact absurd rfl h2
    · exact absurd rfl h1
    · exact absurd rfl h1
  · exact absurd rfl hK'

private theorem decompLog_hwReadKraus_k_none (x : X) (m' : M0)
    {log : OracleSpec.QueryLog (spongeOSpec X Z)}
    {σ : Matrix (U × HwReg X Z M0) (U × HwReg X Z M0) ℂ}
    (hlog : DecompLog (A := U) log σ) :
    MatrixMap.conj (hwReadKraus (.readK x fun m' _ ↦ m') (none, m')) σ = 0 := by
  apply eq_zero_of_conj_compress_eq_zero
  rw [conj_compress_mul_apply]
  have hsupp : QuerySupportedOn (fun m : U × HwReg X Z M0 ↦ m.2) ∅
      (MatrixMap.conj (((1 : Matrix U U ℂ) ⊗ₖ compressReg X Z M0) *
        hwReadKraus (.readK x fun m' _ ↦ m') (none, m') *
        ((1 : Matrix U U ℂ) ⊗ₖ compressReg X Z M0))
        (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ compressReg X Z M0) σ)) := by
    refine QuerySupportedOn.conj hlog fun a b hK hb ↦ ?_
    dsimp only [hwReadKraus, readKrausK] at hK
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
      compressReg, kron_one_mul_clsKraus_mul_kron_one] at hK
    have hK' := (one_kronecker_ne_zero (a := b.1) (a' := a.1) (b := b.2) (b' := a.2) hK).2
    rcases a with ⟨_, ⟨ah, ak, ak'⟩, aw, am⟩; rcases b with ⟨_, ⟨bh, bk, bk'⟩, bw, bm⟩
    rw [clsKraus_apply] at hK'
    split_ifs at hK' with hcond
    · rw [compressDbs_mul_kron_mul_compressDbs, compressAll_mul_cellRead_mul_compressAll,
        kroneckerMap_apply, kroneckerMap_apply] at hK'
      have h2 := left_ne_zero_of_mul (right_ne_zero_of_mul hK')
      rw [diagonal_apply] at h2
      split_ifs at h2 with _ hnone
      · have his : (bk x).isSome := hb.1.2.1 x
        cases hW : bw.2.1 x <;> cases hD : bk x <;> simp_all
      · exact absurd rfl h2
      · exact absurd rfl h2
    · exact absurd rfl hK'
  ext p q; by_contra hne; exact (hsupp p q hne).1

private theorem decompLog_hwReadKraus_k_some (x : X) (v : Z) (m' : M0)
    {log : OracleSpec.QueryLog (spongeOSpec X Z)}
    {σ : Matrix (U × HwReg X Z M0) (U × HwReg X Z M0) ℂ}
    (hlog : DecompLog (A := U) log σ) :
    DecompLog (A := U) (⟨.k x, v⟩ :: log)
      (MatrixMap.conj (hwReadKraus (.readK x fun m' _ ↦ m') (some v, m')) σ) := by
  unfold DecompLog; rw [conj_compress_mul_apply]
  refine QuerySupportedOn.conj hlog fun a b hK hb ↦ ?_
  dsimp only [hwReadKraus, readKrausK] at hK
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
    compressReg, kron_one_mul_clsKraus_mul_kron_one] at hK
  have hK' := (one_kronecker_ne_zero (a := b.1) (a' := a.1) (b := b.2) (b' := a.2) hK).2
  rcases a with ⟨_, ⟨ah, ak, ak'⟩, aw, am⟩; rcases b with ⟨_, ⟨bh, bk, bk'⟩, bw, bm⟩
  rw [clsKraus_apply] at hK'
  split_ifs at hK' with hcond
  · rw [compressDbs_mul_kron_mul_compressDbs, compressAll_mul_cellRead_mul_compressAll] at hK'
    simp only [Matrix.mul_one, compressAll_mul_self, kroneckerMap_apply] at hK'
    have h1 := left_ne_zero_of_mul hK'
    have h2 := left_ne_zero_of_mul (right_ne_zero_of_mul hK')
    have h3 := right_ne_zero_of_mul (right_ne_zero_of_mul hK')
    rw [diagonal_apply] at h2; rw [Matrix.one_apply] at h1 h3
    split_ifs at h1 with heq1
    · split_ifs at h2 with heq2 hval
      · split_ifs at h3 with heq3
        · dsimp only at hcond hb heq1 heq3
          have hwm : (aw, am) = (bw, bm) := by rw [hcond.2, hcond.1]
          have haw : aw = bw := congrArg Prod.fst hwm
          have ham : am = bm := congrArg Prod.snd hwm
          change NoBot ((ah, ak, ak'), (aw, am)) ∧ DbReg.Agrees (⟨.k x, v⟩ :: log) (hwView aw (ah, ak, ak'))
          rw [heq1, heq2, heq3, haw, ham]
          refine ⟨hb.1, fun e he ↦ ?_⟩
          rcases List.mem_cons.1 he with rfl | he'
          · simpa only [dbAns, hwView, heq2] using hval
          · exact hb.2 e he'
        · exact absurd rfl h3
      · exact absurd rfl h2
      · exact absurd rfl h2
    · exact absurd rfl h1
  · exact absurd rfl hK'

private theorem decompLog_hwReadKraus_k'_none (x : X) (m' : M0)
    {log : OracleSpec.QueryLog (spongeOSpec X Z)}
    {σ : Matrix (U × HwReg X Z M0) (U × HwReg X Z M0) ℂ}
    (hlog : DecompLog (A := U) log σ) :
    MatrixMap.conj (hwReadKraus (.readK' x fun m' _ ↦ m') (none, m')) σ = 0 := by
  apply eq_zero_of_conj_compress_eq_zero
  rw [conj_compress_mul_apply]
  have hsupp : QuerySupportedOn (fun m : U × HwReg X Z M0 ↦ m.2) ∅
      (MatrixMap.conj (((1 : Matrix U U ℂ) ⊗ₖ compressReg X Z M0) *
        hwReadKraus (.readK' x fun m' _ ↦ m') (none, m') *
        ((1 : Matrix U U ℂ) ⊗ₖ compressReg X Z M0))
        (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ compressReg X Z M0) σ)) := by
    refine QuerySupportedOn.conj hlog fun a b hK hb ↦ ?_
    dsimp only [hwReadKraus, readKrausK'] at hK
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
      compressReg, kron_one_mul_clsKraus_mul_kron_one] at hK
    have hK' := (one_kronecker_ne_zero (a := b.1) (a' := a.1) (b := b.2) (b' := a.2) hK).2
    rcases a with ⟨_, ⟨ah, ak, ak'⟩, aw, am⟩; rcases b with ⟨_, ⟨bh, bk, bk'⟩, bw, bm⟩
    rw [clsKraus_apply] at hK'
    split_ifs at hK' with hcond
    · rw [compressDbs_mul_kron_mul_compressDbs, compressAll_mul_cellRead_mul_compressAll,
        kroneckerMap_apply, kroneckerMap_apply] at hK'
      have h3 := right_ne_zero_of_mul (right_ne_zero_of_mul hK')
      rw [diagonal_apply] at h3
      split_ifs at h3 with _ hnone
      · have his : (bk' x).isSome := hb.1.2.2 x
        cases hW : bw.2.2 x <;> cases hD : bk' x <;> simp_all
      · exact absurd rfl h3
      · exact absurd rfl h3
    · exact absurd rfl hK'
  ext p q; by_contra hne; exact (hsupp p q hne).1

private theorem decompLog_hwReadKraus_k'_some (x : X) (v : Z) (m' : M0)
    {log : OracleSpec.QueryLog (spongeOSpec X Z)}
    {σ : Matrix (U × HwReg X Z M0) (U × HwReg X Z M0) ℂ}
    (hlog : DecompLog (A := U) log σ) :
    DecompLog (A := U) (⟨.k' x, v⟩ :: log)
      (MatrixMap.conj (hwReadKraus (.readK' x fun m' _ ↦ m') (some v, m')) σ) := by
  unfold DecompLog; rw [conj_compress_mul_apply]
  refine QuerySupportedOn.conj hlog fun a b hK hb ↦ ?_
  dsimp only [hwReadKraus, readKrausK'] at hK
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
    compressReg, kron_one_mul_clsKraus_mul_kron_one] at hK
  have hK' := (one_kronecker_ne_zero (a := b.1) (a' := a.1) (b := b.2) (b' := a.2) hK).2
  rcases a with ⟨_, ⟨ah, ak, ak'⟩, aw, am⟩; rcases b with ⟨_, ⟨bh, bk, bk'⟩, bw, bm⟩
  rw [clsKraus_apply] at hK'
  split_ifs at hK' with hcond
  · rw [compressDbs_mul_kron_mul_compressDbs, compressAll_mul_cellRead_mul_compressAll] at hK'
    simp only [Matrix.mul_one, compressAll_mul_self, kroneckerMap_apply] at hK'
    have h1 := left_ne_zero_of_mul hK'
    have h2 := left_ne_zero_of_mul (right_ne_zero_of_mul hK')
    have h3 := right_ne_zero_of_mul (right_ne_zero_of_mul hK')
    rw [diagonal_apply] at h3; rw [Matrix.one_apply] at h1 h2
    split_ifs at h1 with heq1
    · split_ifs at h2 with heq2
      · split_ifs at h3 with heq3 hval
        · dsimp only at hcond hb heq1 heq2
          have hwm : (aw, am) = (bw, bm) := by rw [hcond.2, hcond.1]
          have haw : aw = bw := congrArg Prod.fst hwm
          have ham : am = bm := congrArg Prod.snd hwm
          change NoBot ((ah, ak, ak'), (aw, am)) ∧ DbReg.Agrees (⟨.k' x, v⟩ :: log) (hwView aw (ah, ak, ak'))
          rw [heq1, heq2, heq3, haw, ham]
          refine ⟨hb.1, fun e he ↦ ?_⟩
          rcases List.mem_cons.1 he with rfl | he'
          · simpa only [dbAns, hwView, heq3] using hval
          · exact hb.2 e he'
        · exact absurd rfl h3
        · exact absurd rfl h3
      · exact absurd rfl h2
    · exact absurd rfl h1
  · exact absurd rfl hK'

/-- Classical `KeepUpd` read of `k(x)` that records its entry into `log`. -/
noncomputable def logReadK {m : ℕ} (x : X) (log : OracleSpec.QueryLog (spongeOSpec X Z)) :
    QComp (mixSpec X Z Unit Unit m) U U (Z × Bool × OracleSpec.QueryLog (spongeOSpec X Z)) :=
  (mixReadK x fun m' _ ↦ m').bind fun o ↦
    match o with
    | none => IFreeM.pure ⟨rfl, (0, false, log)⟩
    | some v => IFreeM.pure ⟨rfl, (v, true, ⟨.k x, v⟩ :: log)⟩

/-- Classical `KeepUpd` read of `k'(x)` that records its entry into `log`. -/
noncomputable def logReadK' {m : ℕ} (x : X) (log : OracleSpec.QueryLog (spongeOSpec X Z)) :
    QComp (mixSpec X Z Unit Unit m) U U (Z × Bool × OracleSpec.QueryLog (spongeOSpec X Z)) :=
  (mixReadK' x fun m' _ ↦ m').bind fun o ↦
    match o with
    | none => IFreeM.pure ⟨rfl, (0, false, log)⟩
    | some v => IFreeM.pure ⟨rfl, (v, true, ⟨.k' x, v⟩ :: log)⟩

/-- Classical `KeepUpd` read of `h(z)` that records its entry into `log`. -/
noncomputable def logReadH {m : ℕ} (z : Z) (log : OracleSpec.QueryLog (spongeOSpec X Z)) :
    QComp (mixSpec X Z Unit Unit m) U U (X × Bool × OracleSpec.QueryLog (spongeOSpec X Z)) :=
  (mixReadH z fun m' _ ↦ m').bind fun o ↦
    match o with
    | none => IFreeM.pure ⟨rfl, (0, false, log)⟩
    | some v => IFreeM.pure ⟨rfl, (v, true, ⟨.h z, v⟩ :: log)⟩

/-- One classical sponge absorption step recording all 3 reads (`k`, `k'`, `h`) and its XORed rate input. -/
noncomputable def logReadStep {m : ℕ} (π : Equiv.Perm (X × Z)) (s : X × Z) (tl : List X)
    (ok : Bool) (log : OracleSpec.QueryLog (spongeOSpec X Z)) (b : X) :
    QComp (mixSpec X Z Unit Unit m) U U ((X × Z) × List X × Bool × OracleSpec.QueryLog (spongeOSpec X Z)) :=
  (logReadK (s.1 + b) log).bind fun r1 ↦
    let p := π (s.1 + b, s.2 + r1.1)
    (logReadK' p.1 r1.2.2).bind fun r2 ↦
      (logReadH (p.2 + r2.1) r2.2.2).bind fun r3 ↦
        IFreeM.pure ⟨rfl, ((p.1 + r3.1, p.2 + r2.1), tl ++ [s.1 + b],
          ok && r1.2.1 && r2.2.1 && r3.2.1, r3.2.2)⟩

/-- Classical sponge absorption of `bs`, tracking state, XORed tail, validity, and read log. -/
noncomputable def logReadAbsorb {m : ℕ} (π : Equiv.Perm (X × Z)) :
    X × Z → List X → Bool → OracleSpec.QueryLog (spongeOSpec X Z) → List X →
      QComp (mixSpec X Z Unit Unit m) U U ((X × Z) × List X × Bool × OracleSpec.QueryLog (spongeOSpec X Z))
  | s, tl, ok, log, [] => IFreeM.pure ⟨rfl, (s, tl, ok, log)⟩
  | s, tl, ok, log, b :: bs =>
      (logReadStep π s tl ok log b).bind fun r ↦
        logReadAbsorb π r.1 r.2.1 r.2.2.1 r.2.2.2 bs

/-- Classical sponge hash recording its full `QueryLog` and XORed input tail. -/
noncomputable def logSpongeHash {m : ℕ} (π : Equiv.Perm (X × Z))
    (log : OracleSpec.QueryLog (spongeOSpec X Z)) (bs : List X) :
    QComp (mixSpec X Z Unit Unit m) U U (X × List X × Bool × OracleSpec.QueryLog (spongeOSpec X Z)) :=
  (logReadAbsorb π (0, 0) [] true log bs).bind fun r ↦
    IFreeM.pure ⟨rfl, (r.1.1, r.2.1, r.2.2.1, r.2.2.2)⟩

/-- `mixR` branch formula for a `QComp.bind` on `U → U`. -/
theorem mixR_run_bind_branch {m : ℕ} {α β : Type}
    (c1 : QComp (mixSpec X Z Unit Unit m) U U α)
    (c2 : α → QComp (mixSpec X Z Unit Unit m) U U β)
    (b : β) (σ : Matrix (U × HwReg X Z M0) (U × HwReg X Z M0) ℂ) :
    ((mixR X Z m m0).run .instruments (c1.bind c2)).branch ⟨U, ⟨rfl, b⟩⟩ σ =
      ∑' a : α, ((mixR X Z m m0).run .instruments (c2 a)).branch ⟨U, ⟨rfl, b⟩⟩
        (((mixR X Z m m0).run .instruments c1).branch ⟨U, ⟨rfl, a⟩⟩ σ) := by
  change ((mixR X Z m m0).run LocalSig.Interp.instruments.{0}
    (QuantumComp.bind (Y := QuantumComp₂.Leaf U β) c1
      fun _ l ↦ by obtain ⟨hEq, a⟩ := l; subst hEq; exact c2 a)).branch ⟨U, ⟨rfl, b⟩⟩ σ = _
  erw [QuantumRuntime.run_bind, DSubInstrument.branch_bind_apply]
  rw [← (QuantumComp₂.leafEquiv U α).tsum_eq]
  rfl

private theorem act_prodPUnit_branch {m : ℕ} {α : Type} (v : α)
    (τ : Matrix (QReg.of (U × U) × HwReg X Z M0) (QReg.of (U × U) × HwReg X Z M0) ℂ) :
    ((mixR X Z m m0).run LocalSig.Interp.instruments.{0}
      (QuantumComp.bind (Y := QuantumComp₂.Leaf U α)
        (QComp.act (B := U) (SubInstrument.relabel (Equiv.prodPUnit Unit)))
        fun _ l ↦ by obtain ⟨hEq, _⟩ := l; subst hEq; exact (IFreeM.pure ⟨rfl, v⟩ : QComp (mixSpec X Z Unit Unit m) U U α))).branch
      ⟨U, ⟨rfl, v⟩⟩ τ =
    ((SubInstrument.relabel (Equiv.prodPUnit Unit)).frame (mixR X Z m m0).D).branch () τ := by
  erw [QuantumRuntime.run_bind, DSubInstrument.branch_bind_apply]
  rw [tsum_eq_single (⟨U, ⟨rfl, ()⟩⟩ : Σ u, QuantumComp₂.Leaf U Unit u)]
  · erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_self, LinearMap.id_apply]
    have hact : (mixR X Z m m0).run LocalSig.Interp.instruments.{0}
        (QComp.act (spec := mixSpec X Z Unit Unit m) (B := U) (SubInstrument.relabel (Equiv.prodPUnit Unit))) =
        DSubInstrument.bind ((SubInstrument.relabel (Equiv.prodPUnit Unit)).frame (mixR X Z m m0).D) fun a ↦
          DSubInstrument.ret (fun p : Σ u, QuantumComp₂.Leaf U Unit u ↦ p.1 × (mixR X Z m m0).D) ⟨U, ⟨rfl, a⟩⟩ :=
      (QuantumRuntime.run_primBind (mixR X Z m m0) .instruments (X := QuantumComp₂.Leaf U Unit)
        (o := (⟨Unit, fun _ ↦ U, SubInstrument.relabel (Equiv.prodPUnit Unit)⟩ : LocalSig.instruments.Op (QReg.of (U × U))))
        (fun a ↦ QuantumComp.pure (⟨rfl, a⟩ : QuantumComp₂.Leaf U Unit U))).trans
        (congrArg _ (funext fun _ ↦ QuantumRuntime.run_pure (mixR X Z m m0) .instruments _))
    rw [hact]
    erw [DSubInstrument.branch_bind_apply, tsum_fintype, Fintype.sum_unique,
      DSubInstrument.branch_ret_self, LinearMap.id_apply]
  · intro p hp
    rcases p with ⟨u, ⟨hEq, uval⟩⟩; subst hEq
    have hu : uval = () := Subsingleton.elim _ _; subst hu
    exact absurd rfl hp

private theorem act_prodPUnit_branch_ne {m : ℕ} {α : Type} {v w : α} (hne : v ≠ w)
    (τ : Matrix (QReg.of (U × U) × HwReg X Z M0) (QReg.of (U × U) × HwReg X Z M0) ℂ) :
    ((mixR X Z m m0).run LocalSig.Interp.instruments.{0}
      (QuantumComp.bind (Y := QuantumComp₂.Leaf U α)
        (QComp.act (B := U) (SubInstrument.relabel (Equiv.prodPUnit Unit)))
        fun _ l ↦ by obtain ⟨hEq, _⟩ := l; subst hEq; exact (IFreeM.pure ⟨rfl, v⟩ : QComp (mixSpec X Z Unit Unit m) U U α))).branch
      ⟨U, ⟨rfl, w⟩⟩ τ = 0 := by
  erw [QuantumRuntime.run_bind, DSubInstrument.branch_bind_apply]
  refine (tsum_congr fun p : Σ u, QuantumComp₂.Leaf U Unit u ↦ ?_).trans tsum_zero
  rcases p with ⟨u, ⟨hEq, uval⟩⟩; subst hEq
  erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_of_ne _ (by
    intro h; exact hne (by cases h; rfl)), LinearMap.zero_apply]

private theorem branch_queryStep_apply' {sp : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime sp)
    (i : sp.Port) (E : QReg) {A : QReg} (ℓ : A ≃ sp.In i × E) (r : sp.Result i)
    (ρ : Matrix (A × R.D) (A × R.D) ℂ) (b₁ b₂ : sp.Out i) (e₁ e₂ : E) (d₁ d₂ : R.D) :
    ((R.queryStep i E ℓ).branch r ρ) ((b₁, e₁), d₁) ((b₂, e₂), d₂) =
      ((R.step i).branch r (ρ.submatrix
        (fun p : sp.In i × R.D ↦ (ℓ.symm (p.1, e₁), p.2))
        (fun p : sp.In i × R.D ↦ (ℓ.symm (p.1, e₂), p.2)))) (b₁, d₁) (b₂, d₂) := by
  have h1 : (R.queryStep i E ℓ).branch r =
      (SubInstrument.relabel (QuantumRuntime.queryEquivOut (sp.Out i) R.D E)).branch () ∘ₗ
        (((R.step i).frame E).branch r) ∘ₗ
          (SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ R.D)).branch () := by
    rw [QuantumRuntime.queryStep, SubInstrument.bind, DSubInstrument.branch_bind_unit,
      DSubInstrument.branch_bind_bind_unit_ret, LinearMap.comp_assoc]
  rw [h1, LinearMap.comp_apply, LinearMap.comp_apply, SubInstrument.relabel_branch_apply,
    submatrix_apply, DSubInstrument.branch_frame_apply, MatrixMap.amplify_apply,
    SubInstrument.relabel_branch_apply, submatrix_submatrix]
  rfl

private theorem mixR_queryRead_relabel {m : ℕ} (c : HwRead X Z M0) (r : HwRead.Result c)
    (σ : Matrix (U × HwReg X Z M0) (U × HwReg X Z M0) ℂ) :
    ((SubInstrument.relabel (Equiv.prodPUnit Unit)).frame (mixR X Z m m0).D).branch ()
      (((mixR X Z m m0).queryStep (A := U) (.inl (.inl (.inl (.inr c)))) U
        (Equiv.prodPUnit Unit).symm).branch r σ) =
      MatrixMap.conj (hwReadKraus c r) σ := by
  ext ⟨u1, s1⟩ ⟨u2, s2⟩
  have hu1 : u1 = () := Subsingleton.elim _ _; subst hu1
  have hu2 : u2 = () := Subsingleton.elim _ _; subst hu2
  erw [DSubInstrument.branch_frame_apply, MatrixMap.amplify_apply, SubInstrument.relabel_branch_apply,
    submatrix_apply]
  have hqs := branch_queryStep_apply' (mixR X Z m m0) (.inl (.inl (.inl (.inr c)))) U
    (A := U) (Equiv.prodPUnit Unit).symm r σ () () () () s1 s2
  have hsub : σ.submatrix (fun p : Unit × HwReg X Z M0 ↦ ((), p.2))
      (fun p : Unit × HwReg X Z M0 ↦ ((), p.2)) = σ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    have ha1 : a1 = () := Subsingleton.elim _ _; subst ha1
    have ha2 : a2 = () := Subsingleton.elim _ _; subst ha2
    rfl
  change (((mixR X Z m m0).queryStep (A := U) (.inl (.inl (.inl (.inr c)))) U
      (Equiv.prodPUnit Unit).symm).branch r σ) (((), ()), s1) (((), ()), s2) = _
  rw [hqs]
  change (((mixR X Z m m0).step (.inl (.inl (.inl (.inr c))))).branch r
    (σ.submatrix (fun p : Unit × HwReg X Z M0 ↦ ((), p.2))
      (fun p : Unit × HwReg X Z M0 ↦ ((), p.2)))) ((), s1) ((), s2) = _
  erw [hsub, mixR_branch]
  rfl

private theorem mixR_run_mixRead_aux {m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (c : HwRead X Z M0) (e : HwRead.Result c ≃ α × M0) (o : α)
    (σ : Matrix (U × HwReg X Z M0) (U × HwReg X Z M0) ℂ) :
    ((mixR X Z m m0).run LocalSig.Interp.instruments.{0}
      (QuantumComp.queryBind (spec := mixSpec X Z Unit Unit m) (X := QuantumComp₂.Leaf U α)
        (A := U) (.inl (.inl (.inl (.inr c)))) U (Equiv.prodPUnit Unit).symm fun r ↦
          QuantumComp.bind (Y := QuantumComp₂.Leaf U α)
            (QComp.act (A := QReg.of (U × U)) (B := U) (SubInstrument.relabel (Equiv.prodPUnit Unit)))
            fun _ l ↦ by
              obtain ⟨hEq, _⟩ := l; subst hEq
              exact (IFreeM.pure ⟨rfl, (e r).1⟩ : QComp (mixSpec X Z Unit Unit m) U U α))).branch
      ⟨U, ⟨rfl, o⟩⟩ σ =
      ∑ m' : M0, MatrixMap.conj (hwReadKraus c (e.symm (o, m'))) σ := by
  erw [QuantumRuntime.run_queryBind, DSubInstrument.branch_bind_apply]
  change (∑' r : HwRead.Result c,
    ((mixR X Z m m0).run LocalSig.Interp.instruments.{0}
      (QuantumComp.bind (Y := QuantumComp₂.Leaf U α)
        (QComp.act (A := QReg.of (U × U)) (B := U) (SubInstrument.relabel (Equiv.prodPUnit Unit)))
        fun _ l ↦ by
          obtain ⟨hEq, _⟩ := l; subst hEq
          exact (IFreeM.pure ⟨rfl, (e r).1⟩ : QComp (mixSpec X Z Unit Unit m) U U α))).branch
      ⟨U, ⟨rfl, o⟩⟩
      (((mixR X Z m m0).queryStep (A := U) (.inl (.inl (.inl (.inr c)))) U
        (Equiv.prodPUnit Unit).symm).branch r σ)) = _
  rw [tsum_fintype]
  have heq : (∑ r : HwRead.Result c,
      ((mixR X Z m m0).run LocalSig.Interp.instruments.{0}
        (QuantumComp.bind (Y := QuantumComp₂.Leaf U α)
          (QComp.act (A := QReg.of (U × U)) (B := U) (SubInstrument.relabel (Equiv.prodPUnit Unit)))
          fun _ l ↦ by
            obtain ⟨hEq, _⟩ := l; subst hEq
            exact (IFreeM.pure ⟨rfl, (e r).1⟩ : QComp (mixSpec X Z Unit Unit m) U U α))).branch
        ⟨U, ⟨rfl, o⟩⟩
        (((mixR X Z m m0).queryStep (A := U) (.inl (.inl (.inl (.inr c)))) U
          (Equiv.prodPUnit Unit).symm).branch r σ)) =
      ∑ p : α × M0, ((mixR X Z m m0).run LocalSig.Interp.instruments.{0}
        (QuantumComp.bind (Y := QuantumComp₂.Leaf U α)
          (QComp.act (A := QReg.of (U × U)) (B := U) (SubInstrument.relabel (Equiv.prodPUnit Unit)))
          fun _ l ↦ by
            obtain ⟨hEq, _⟩ := l; subst hEq
            exact (IFreeM.pure ⟨rfl, p.1⟩ : QComp (mixSpec X Z Unit Unit m) U U α))).branch
        ⟨U, ⟨rfl, o⟩⟩
        (((mixR X Z m m0).queryStep (A := U) (.inl (.inl (.inl (.inr c)))) U
          (Equiv.prodPUnit Unit).symm).branch (e.symm p) σ) := by
    rw [← Fintype.sum_equiv e]
    intro r
    rw [Equiv.symm_apply_apply]
  rw [heq, Fintype.sum_prod_type, Finset.sum_eq_single o]
  · refine Finset.sum_congr rfl fun m' _ ↦ ?_
    erw [act_prodPUnit_branch, mixR_queryRead_relabel]
  · intro o' _ ho'
    exact Finset.sum_eq_zero fun m' _ ↦ act_prodPUnit_branch_ne ho' _
  · intro h; exact absurd (Finset.mem_univ o) h

theorem mixR_run_mixReadK_branch {m : ℕ} (x : X) (o : Option Z)
    (σ : Matrix (U × HwReg X Z M0) (U × HwReg X Z M0) ℂ) :
    ((mixR X Z m m0).run .instruments (mixReadK (S := Unit) (M' := Unit) (m := m) x fun m' _ ↦ m')).branch
      ⟨U, ⟨rfl, o⟩⟩ σ =
      ∑ m' : M0, MatrixMap.conj (hwReadKraus (.readK x fun m' _ ↦ m') (o, m')) σ := by
  exact mixR_run_mixRead_aux (.readK x fun m' _ ↦ m') (Equiv.refl _) o σ

theorem mixR_run_mixReadK'_branch {m : ℕ} (x : X) (o : Option Z)
    (σ : Matrix (U × HwReg X Z M0) (U × HwReg X Z M0) ℂ) :
    ((mixR X Z m m0).run .instruments (mixReadK' (S := Unit) (M' := Unit) (m := m) x fun m' _ ↦ m')).branch
      ⟨U, ⟨rfl, o⟩⟩ σ =
      ∑ m' : M0, MatrixMap.conj (hwReadKraus (.readK' x fun m' _ ↦ m') (o, m')) σ := by
  exact mixR_run_mixRead_aux (.readK' x fun m' _ ↦ m') (Equiv.refl _) o σ

theorem mixR_run_mixReadH_branch {m : ℕ} (z : Z) (o : Option X)
    (σ : Matrix (U × HwReg X Z M0) (U × HwReg X Z M0) ℂ) :
    ((mixR X Z m m0).run .instruments (mixReadH (S := Unit) (M' := Unit) (m := m) z fun m' _ ↦ m')).branch
      ⟨U, ⟨rfl, o⟩⟩ σ =
      ∑ m' : M0, MatrixMap.conj (hwReadKraus (.readH z fun m' _ ↦ m') (o, m')) σ := by
  exact mixR_run_mixRead_aux (.readH z fun m' _ ↦ m') (Equiv.refl _) o σ

/-- Generic branch formula for `c.bind (fun o => pure (f o))` on `mixR`. -/
private theorem mixR_run_bind_pure_branch {m : ℕ} {α β : Type} [Fintype α] [DecidableEq β]
    (c : QComp (mixSpec X Z Unit Unit m) U U α) (f : α → β) (b : β)
    (σ : Matrix (U × HwReg X Z M0) (U × HwReg X Z M0) ℂ) :
    ((mixR X Z m m0).run .instruments (c.bind fun a ↦ IFreeM.pure ⟨rfl, f a⟩)).branch
      ⟨U, ⟨rfl, b⟩⟩ σ =
      ∑ a : α, if f a = b then ((mixR X Z m m0).run .instruments c).branch ⟨U, ⟨rfl, a⟩⟩ σ else 0 := by
  erw [mixR_run_bind_branch, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : f a = b
  · subst h
    rw [ite_eq_left rfl]
    erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_self, LinearMap.id_apply]
  · rw [ite_eq_right h]
    erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_of_ne _ (by
      intro h'; exact h (by cases h'; rfl)), LinearMap.zero_apply]

/-- `logReadK` preserves `DecompLog`, zeros out `ok = false`, and appends `⟨.k x, v⟩`. -/
theorem decompLog_logReadK {m : ℕ} (x : X) (log : OracleSpec.QueryLog (spongeOSpec X Z))
    {σ : Matrix (U × HwReg X Z M0) (U × HwReg X Z M0) ℂ} (hlog : DecompLog (A := U) log σ)
    (r : Z × Bool × OracleSpec.QueryLog (spongeOSpec X Z))
    (hne : ((mixR X Z m m0).run .instruments (logReadK (m := m) x log)).branch ⟨U, ⟨rfl, r⟩⟩ σ ≠ 0) :
    r.2.1 = true ∧ r.2.2 = ⟨.k x, r.1⟩ :: log ∧
    DecompLog (A := U) r.2.2
      (((mixR X Z m m0).run .instruments (logReadK (m := m) x log)).branch ⟨U, ⟨rfl, r⟩⟩ σ) := by
  let f : Option Z → Z × Bool × OracleSpec.QueryLog (spongeOSpec X Z)
    | none => (0, false, log)
    | some v => (v, true, ⟨.k x, v⟩ :: log)
  have hbr : ((mixR X Z m m0).run .instruments (logReadK (m := m) x log)).branch ⟨U, ⟨rfl, r⟩⟩ σ =
      ∑ o : Option Z, if f o = r then
        ((mixR X Z m m0).run .instruments (mixReadK (S := Unit) (M' := Unit) (m := m) x fun m' _ ↦ m')).branch
          ⟨U, ⟨rfl, o⟩⟩ σ else 0 := by
    have heq : logReadK (m := m) x log =
        (mixReadK (S := Unit) (M' := Unit) (m := m) x fun m' _ ↦ m').bind fun o ↦ IFreeM.pure ⟨rfl, f o⟩ := by
      unfold logReadK; congr 1; funext o; cases o <;> rfl
    rw [heq]; exact mixR_run_bind_pure_branch _ f r σ
  have hnone0 : ((mixR X Z m m0).run .instruments
      (mixReadK (S := Unit) (M' := Unit) (m := m) x fun m' _ ↦ m')).branch ⟨U, ⟨rfl, none⟩⟩ σ = 0 := by
    rw [mixR_run_mixReadK_branch]
    exact Finset.sum_eq_zero fun m' _ ↦ decompLog_hwReadKraus_k_none x m' hlog
  have hnone_ite : (if f none = r then
      ((mixR X Z m m0).run .instruments (mixReadK (S := Unit) (M' := Unit) (m := m) x fun m' _ ↦ m')).branch
        ⟨U, ⟨rfl, none⟩⟩ σ else 0) = 0 := by
    rw [hnone0]; simp
  rw [hbr, Fintype.sum_option, hnone_ite, zero_add] at hne ⊢
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hfr : f (some v) = r := by by_contra hc; exact hv (ite_eq_right hc)
  have hgood : r.2.1 = true ∧ r.2.2 = ⟨.k x, r.1⟩ :: log := by rw [← hfr]; exact ⟨rfl, rfl⟩
  refine ⟨hgood.1, hgood.2, ?_⟩
  unfold DecompLog
  erw [map_sum]
  refine querySupportedOn_sum fun v' _ ↦ ?_
  by_cases hfv' : f (some v') = r
  · rw [ite_eq_left hfv', ← hfv', mixR_run_mixReadK_branch]
    erw [map_sum]
    exact querySupportedOn_sum fun m' _ ↦ decompLog_hwReadKraus_k_some x v' m' hlog
  · rw [ite_eq_right hfv']; erw [map_zero]; exact querySupportedOn_zero _ _

/-- `logReadK'` preserves `DecompLog`, zeros out `ok = false`, and appends `⟨.k' x, v⟩`. -/
theorem decompLog_logReadK' {m : ℕ} (x : X) (log : OracleSpec.QueryLog (spongeOSpec X Z))
    {σ : Matrix (U × HwReg X Z M0) (U × HwReg X Z M0) ℂ} (hlog : DecompLog (A := U) log σ)
    (r : Z × Bool × OracleSpec.QueryLog (spongeOSpec X Z))
    (hne : ((mixR X Z m m0).run .instruments (logReadK' (m := m) x log)).branch ⟨U, ⟨rfl, r⟩⟩ σ ≠ 0) :
    r.2.1 = true ∧ r.2.2 = ⟨.k' x, r.1⟩ :: log ∧
    DecompLog (A := U) r.2.2
      (((mixR X Z m m0).run .instruments (logReadK' (m := m) x log)).branch ⟨U, ⟨rfl, r⟩⟩ σ) := by
  let f : Option Z → Z × Bool × OracleSpec.QueryLog (spongeOSpec X Z)
    | none => (0, false, log)
    | some v => (v, true, ⟨.k' x, v⟩ :: log)
  have hbr : ((mixR X Z m m0).run .instruments (logReadK' (m := m) x log)).branch ⟨U, ⟨rfl, r⟩⟩ σ =
      ∑ o : Option Z, if f o = r then
        ((mixR X Z m m0).run .instruments (mixReadK' (S := Unit) (M' := Unit) (m := m) x fun m' _ ↦ m')).branch
          ⟨U, ⟨rfl, o⟩⟩ σ else 0 := by
    have heq : logReadK' (m := m) x log =
        (mixReadK' (S := Unit) (M' := Unit) (m := m) x fun m' _ ↦ m').bind fun o ↦ IFreeM.pure ⟨rfl, f o⟩ := by
      unfold logReadK'; congr 1; funext o; cases o <;> rfl
    rw [heq]; exact mixR_run_bind_pure_branch _ f r σ
  have hnone0 : ((mixR X Z m m0).run .instruments
      (mixReadK' (S := Unit) (M' := Unit) (m := m) x fun m' _ ↦ m')).branch ⟨U, ⟨rfl, none⟩⟩ σ = 0 := by
    rw [mixR_run_mixReadK'_branch]
    exact Finset.sum_eq_zero fun m' _ ↦ decompLog_hwReadKraus_k'_none x m' hlog
  have hnone_ite : (if f none = r then
      ((mixR X Z m m0).run .instruments (mixReadK' (S := Unit) (M' := Unit) (m := m) x fun m' _ ↦ m')).branch
        ⟨U, ⟨rfl, none⟩⟩ σ else 0) = 0 := by
    rw [hnone0]; simp
  rw [hbr, Fintype.sum_option, hnone_ite, zero_add] at hne ⊢
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hfr : f (some v) = r := by by_contra hc; exact hv (ite_eq_right hc)
  have hgood : r.2.1 = true ∧ r.2.2 = ⟨.k' x, r.1⟩ :: log := by rw [← hfr]; exact ⟨rfl, rfl⟩
  refine ⟨hgood.1, hgood.2, ?_⟩
  unfold DecompLog
  erw [map_sum]
  refine querySupportedOn_sum fun v' _ ↦ ?_
  by_cases hfv' : f (some v') = r
  · rw [ite_eq_left hfv', ← hfv', mixR_run_mixReadK'_branch]
    erw [map_sum]
    exact querySupportedOn_sum fun m' _ ↦ decompLog_hwReadKraus_k'_some x v' m' hlog
  · rw [ite_eq_right hfv']; erw [map_zero]; exact querySupportedOn_zero _ _

/-- `logReadH` preserves `DecompLog`, zeros out `ok = false`, and appends `⟨.h z, v⟩`. -/
theorem decompLog_logReadH {m : ℕ} (z : Z) (log : OracleSpec.QueryLog (spongeOSpec X Z))
    {σ : Matrix (U × HwReg X Z M0) (U × HwReg X Z M0) ℂ} (hlog : DecompLog (A := U) log σ)
    (r : X × Bool × OracleSpec.QueryLog (spongeOSpec X Z))
    (hne : ((mixR X Z m m0).run .instruments (logReadH (m := m) z log)).branch ⟨U, ⟨rfl, r⟩⟩ σ ≠ 0) :
    r.2.1 = true ∧ r.2.2 = ⟨.h z, r.1⟩ :: log ∧
    DecompLog (A := U) r.2.2
      (((mixR X Z m m0).run .instruments (logReadH (m := m) z log)).branch ⟨U, ⟨rfl, r⟩⟩ σ) := by
  let f : Option X → X × Bool × OracleSpec.QueryLog (spongeOSpec X Z)
    | none => (0, false, log)
    | some v => (v, true, ⟨.h z, v⟩ :: log)
  have hbr : ((mixR X Z m m0).run .instruments (logReadH (m := m) z log)).branch ⟨U, ⟨rfl, r⟩⟩ σ =
      ∑ o : Option X, if f o = r then
        ((mixR X Z m m0).run .instruments (mixReadH (S := Unit) (M' := Unit) (m := m) z fun m' _ ↦ m')).branch
          ⟨U, ⟨rfl, o⟩⟩ σ else 0 := by
    have heq : logReadH (m := m) z log =
        (mixReadH (S := Unit) (M' := Unit) (m := m) z fun m' _ ↦ m').bind fun o ↦ IFreeM.pure ⟨rfl, f o⟩ := by
      unfold logReadH; congr 1; funext o; cases o <;> rfl
    rw [heq]; exact mixR_run_bind_pure_branch _ f r σ
  have hnone0 : ((mixR X Z m m0).run .instruments
      (mixReadH (S := Unit) (M' := Unit) (m := m) z fun m' _ ↦ m')).branch ⟨U, ⟨rfl, none⟩⟩ σ = 0 := by
    rw [mixR_run_mixReadH_branch]
    exact Finset.sum_eq_zero fun m' _ ↦ decompLog_hwReadKraus_h_none z m' hlog
  have hnone_ite : (if f none = r then
      ((mixR X Z m m0).run .instruments (mixReadH (S := Unit) (M' := Unit) (m := m) z fun m' _ ↦ m')).branch
        ⟨U, ⟨rfl, none⟩⟩ σ else 0) = 0 := by
    rw [hnone0]; simp
  rw [hbr, Fintype.sum_option, hnone_ite, zero_add] at hne ⊢
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hfr : f (some v) = r := by by_contra hc; exact hv (ite_eq_right hc)
  have hgood : r.2.1 = true ∧ r.2.2 = ⟨.h z, r.1⟩ :: log := by rw [← hfr]; exact ⟨rfl, rfl⟩
  refine ⟨hgood.1, hgood.2, ?_⟩
  unfold DecompLog
  erw [map_sum]
  refine querySupportedOn_sum fun v' _ ↦ ?_
  by_cases hfv' : f (some v') = r
  · rw [ite_eq_left hfv', ← hfv', mixR_run_mixReadH_branch]
    erw [map_sum]
    exact querySupportedOn_sum fun m' _ ↦ decompLog_hwReadKraus_h_some z v' m' hlog
  · rw [ite_eq_right hfv']; erw [map_zero]; exact querySupportedOn_zero _ _

/-- Generic bind-lifting of a branch property across `mixR.run`. -/
theorem branch_bind_exists_ne_zero {m : ℕ} {α β : Type}
    (c1 : QComp (mixSpec X Z Unit Unit m) U U α)
    (c2 : α → QComp (mixSpec X Z Unit Unit m) U U β)
    (b : β) (σ : Matrix (U × HwReg X Z M0) (U × HwReg X Z M0) ℂ)
    (hne : ((mixR X Z m m0).run .instruments (c1.bind c2)).branch ⟨U, ⟨rfl, b⟩⟩ σ ≠ 0) :
    ∃ a : α,
      ((mixR X Z m m0).run .instruments c1).branch ⟨U, ⟨rfl, a⟩⟩ σ ≠ 0 ∧
      ((mixR X Z m m0).run .instruments (c2 a)).branch ⟨U, ⟨rfl, b⟩⟩
        (((mixR X Z m m0).run .instruments c1).branch ⟨U, ⟨rfl, a⟩⟩ σ) ≠ 0 := by
  rw [mixR_run_bind_branch] at hne
  by_contra hall
  push Not at hall
  apply hne
  rw [tsum_congr fun a ↦ by
    by_cases h1 : ((mixR X Z m m0).run .instruments c1).branch ⟨U, ⟨rfl, a⟩⟩ σ = 0
    · rw [h1, map_zero]
    · exact hall a h1, tsum_zero]

private theorem summable_run_bind_branch {sp : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime sp)
    {α β : Type} (c1 : QComp sp U U α) (c2 : α → QComp sp U U β) (b : β)
    (σ : Matrix (U × R.D) (U × R.D) ℂ) :
    Summable fun a : α ↦
      (R.run .instruments (c2 a)).branch ⟨U, ⟨rfl, b⟩⟩
        ((R.run .instruments c1).branch ⟨U, ⟨rfl, a⟩⟩ σ) := by
  let cont : (p : Σ u, QuantumComp₂.Leaf U α u) →
      QuantumComp LocalSig.instruments sp (QuantumComp₂.Leaf U β) p.1
    | ⟨_, ⟨hEq, a⟩⟩ => by subst hEq; exact c2 a
  have h1 := ((R.run .instruments c1).isCPTNIFamily.comp_eval
    (fun p ↦ (R.run .instruments (cont p)).isCPTNIFamily)
    ⟨U, ⟨rfl, b⟩⟩).summable_apply σ
  have h2 := h1.comp_injective (QuantumComp₂.leafEquiv U α).injective
  have hfun : (fun a : α ↦ (R.run .instruments (c2 a)).branch ⟨U, ⟨rfl, b⟩⟩
      ((R.run .instruments c1).branch ⟨U, ⟨rfl, a⟩⟩ σ)) =
      ((fun p ↦ ((R.run .instruments (cont p)).branch ⟨U, ⟨rfl, b⟩⟩ ∘ₗ
        (R.run .instruments c1).branch p) σ) ∘ QuantumComp₂.leafEquiv U α) := by
    funext a; rfl
  exact hfun ▸ h2

/-- Generic `QuerySupportedOn` preservation across `QComp.bind` on `mixR`. -/
theorem decompLog_bind_of_pointwise {m : ℕ} {α β : Type}
    (c1 : QComp (mixSpec X Z Unit Unit m) U U α)
    (c2 : α → QComp (mixSpec X Z Unit Unit m) U U β)
    (b : β) (log : OracleSpec.QueryLog (spongeOSpec X Z))
    (σ : Matrix (U × HwReg X Z M0) (U × HwReg X Z M0) ℂ)
    (hstep : ∀ a : α,
      ((mixR X Z m m0).run .instruments c1).branch ⟨U, ⟨rfl, a⟩⟩ σ ≠ 0 →
      ((mixR X Z m m0).run .instruments (c2 a)).branch ⟨U, ⟨rfl, b⟩⟩
        (((mixR X Z m m0).run .instruments c1).branch ⟨U, ⟨rfl, a⟩⟩ σ) ≠ 0 →
      DecompLog (A := U) log
        (((mixR X Z m m0).run .instruments (c2 a)).branch ⟨U, ⟨rfl, b⟩⟩
          (((mixR X Z m m0).run .instruments c1).branch ⟨U, ⟨rfl, a⟩⟩ σ))) :
    DecompLog (A := U) log
      (((mixR X Z m m0).run .instruments (c1.bind c2)).branch ⟨U, ⟨rfl, b⟩⟩ σ) := by
  rw [mixR_run_bind_branch]
  unfold DecompLog
  have hsumm : Summable fun a : α ↦
      ((mixR X Z m m0).run .instruments (c2 a)).branch ⟨U, ⟨rfl, b⟩⟩
        (((mixR X Z m m0).run .instruments c1).branch ⟨U, ⟨rfl, a⟩⟩ σ) :=
    summable_run_bind_branch (mixR X Z m m0) c1 c2 b σ
  have hmat_tsum : ∀ (f : α → Matrix (U × HwReg X Z M0) (U × HwReg X Z M0) ℂ),
      Summable f →
      MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ compressReg X Z M0) (∑' a, f a) =
        ∑' a, MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ compressReg X Z M0) (f a) := fun f hf ↦ by
    let K := (1 : Matrix U U ℂ) ⊗ₖ compressReg X Z M0
    have hterm_summ (p q r s : U × HwReg X Z M0) : Summable fun a ↦ K p s * f a s r * Kᴴ r q := by
      have hfs : Summable fun a ↦ f a s r := ((Pi.hasSum.mp (Pi.hasSum.mp hf.hasSum s)) r).summable
      simpa [mul_assoc] using (hfs.mul_right (Kᴴ r q)).mul_left (K p s)
    have hconj_summ : Summable fun a ↦ MatrixMap.conj K (f a) := by
      change Summable fun a p q ↦ (MatrixMap.conj K (f a)) p q
      rw [Pi.summable]; intro p; rw [Pi.summable]; intro q
      have heq : (fun a ↦ (MatrixMap.conj K (f a)) p q) =
          fun a ↦ ∑ r, ∑ s, K p s * f a s r * Kᴴ r q := by
        funext a; simp only [MatrixMap.conj_apply, Matrix.mul_apply, Finset.sum_mul]
      rw [heq]
      exact summable_sum fun r _ ↦ summable_sum fun s _ ↦ hterm_summ p q r s
    ext p q
    have hlhs : (MatrixMap.conj K (∑' a, f a)) p q =
        ∑ r, ∑ s, K p s * (∑' a, f a s r) * Kᴴ r q := by
      simp only [MatrixMap.conj_apply, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      have hent := ((Pi.hasSum.mp (Pi.hasSum.mp hf.hasSum s)) r).tsum_eq
      rw [← hent]
    have hrhs : (∑' a, MatrixMap.conj K (f a)) p q =
        ∑' a, ∑ r, ∑ s, K p s * f a s r * Kᴴ r q := by
      have hent := ((Pi.hasSum.mp (Pi.hasSum.mp hconj_summ.hasSum p)) q).tsum_eq
      rw [← hent]
      refine tsum_congr fun a ↦ ?_
      simp only [MatrixMap.conj_apply, Matrix.mul_apply, Finset.sum_mul]
    rw [hlhs, hrhs]
    symm
    rw [Summable.tsum_finsetSum fun r _ ↦ summable_sum fun s _ ↦ hterm_summ p q r s]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Summable.tsum_finsetSum fun s _ ↦ hterm_summ p q r s]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [tsum_mul_right, tsum_mul_left]
  erw [hmat_tsum _ hsumm]
  refine QuerySupportedOn.tsum fun a ↦ ?_
  by_cases h1 : ((mixR X Z m m0).run .instruments c1).branch ⟨U, ⟨rfl, a⟩⟩ σ = 0
  · rw [h1, map_zero]; erw [map_zero]; exact querySupportedOn_zero _ _
  · by_cases h2 : ((mixR X Z m m0).run .instruments (c2 a)).branch ⟨U, ⟨rfl, b⟩⟩
        (((mixR X Z m m0).run .instruments c1).branch ⟨U, ⟨rfl, a⟩⟩ σ) = 0
    · rw [h2]; erw [map_zero]; exact querySupportedOn_zero _ _
    · exact hstep a h1 h2

/-- Single-step `logReadStep` invariant on any nonzero leaf. -/
theorem decompLog_logReadStep {m : ℕ} (π : Equiv.Perm (X × Z)) (s : X × Z) (tl : List X)
    (ok : Bool) (log : OracleSpec.QueryLog (spongeOSpec X Z)) (b : X)
    {σ : Matrix (U × HwReg X Z M0) (U × HwReg X Z M0) ℂ} (hlog : DecompLog (A := U) log σ)
    (rstep : (X × Z) × List X × Bool × OracleSpec.QueryLog (spongeOSpec X Z))
    (hne : ((mixR X Z m m0).run .instruments (logReadStep (m := m) π s tl ok log b)).branch
      ⟨U, ⟨rfl, rstep⟩⟩ σ ≠ 0) :
    (∃ (a c : Z) (w : X),
      let p := π (s.1 + b, s.2 + a)
      rstep = ((p.1 + w, p.2 + c), tl ++ [s.1 + b], ok,
        ⟨.h (p.2 + c), w⟩ :: ⟨.k' p.1, c⟩ :: ⟨.k (s.1 + b), a⟩ :: log)) ∧
    DecompLog (A := U) rstep.2.2.2
      (((mixR X Z m m0).run .instruments (logReadStep (m := m) π s tl ok log b)).branch
        ⟨U, ⟨rfl, rstep⟩⟩ σ) := by
  constructor
  · unfold logReadStep at hne
    obtain ⟨r1, hr1_ne, hr1_next⟩ := branch_bind_exists_ne_zero _ _ rstep σ hne
    obtain ⟨hr1_ok, hr1_log, hdl1⟩ := decompLog_logReadK (s.1 + b) log hlog r1 hr1_ne
    obtain ⟨r2, hr2_ne, hr2_next⟩ := branch_bind_exists_ne_zero _ _ rstep _ hr1_next
    obtain ⟨hr2_ok, hr2_log, hdl2⟩ := decompLog_logReadK' _ r1.2.2 hdl1 r2 hr2_ne
    obtain ⟨r3, hr3_ne, hr3_next⟩ := branch_bind_exists_ne_zero _ _ rstep _ hr2_next
    obtain ⟨hr3_ok, hr3_log, _⟩ := decompLog_logReadH _ r2.2.2 hdl2 r3 hr3_ne
    have hrstep_eq : rstep = (((π (s.1 + b, s.2 + r1.1)).1 + r3.1, (π (s.1 + b, s.2 + r1.1)).2 + r2.1),
        tl ++ [s.1 + b], ok && r1.2.1 && r2.2.1 && r3.2.1, r3.2.2) := by
      by_contra h; apply hr3_next
      erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_of_ne _ (by
        intro h'; exact h (by cases h'; rfl)), LinearMap.zero_apply]
    refine ⟨r1.1, r2.1, r3.1, ?_⟩
    have h1 : (ok && r1.2.1 && r2.2.1 && r3.2.1) = ok := by rw [hr1_ok, hr2_ok, hr3_ok]; simp
    dsimp only
    rw [hrstep_eq, h1, hr3_log, hr2_log, hr1_log]
  · unfold logReadStep
    refine decompLog_bind_of_pointwise _ _ rstep rstep.2.2.2 σ fun r1 hr1_ne _ ↦ ?_
    obtain ⟨_, _, hdl1⟩ := decompLog_logReadK (s.1 + b) log hlog r1 hr1_ne
    refine decompLog_bind_of_pointwise _ _ rstep rstep.2.2.2 _ fun r2 hr2_ne _ ↦ ?_
    obtain ⟨_, _, hdl2⟩ := decompLog_logReadK' _ r1.2.2 hdl1 r2 hr2_ne
    refine decompLog_bind_of_pointwise _ _ rstep rstep.2.2.2 _ fun r3 hr3_ne hr3_next ↦ ?_
    obtain ⟨_, _, hdl3⟩ := decompLog_logReadH _ r2.2.2 hdl2 r3 hr3_ne
    have heq : rstep = (((π (s.1 + b, s.2 + r1.1)).1 + r3.1, (π (s.1 + b, s.2 + r1.1)).2 + r2.1),
        tl ++ [s.1 + b], ok && r1.2.1 && r2.2.1 && r3.2.1, r3.2.2) := by
      by_contra h; apply hr3_next
      erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_of_ne _ (by
        intro h'; exact h (by cases h'; rfl)), LinearMap.zero_apply]
    subst heq
    set τ := (((mixR X Z m m0).run .instruments
        (logReadH (m := m) ((π (s.1 + b, s.2 + r1.1)).2 + r2.1) r2.2.2)).branch ⟨U, ⟨rfl, r3⟩⟩
      ((((mixR X Z m m0).run .instruments (logReadK' (m := m) (π (s.1 + b, s.2 + r1.1)).1 r1.2.2)).branch ⟨U, ⟨rfl, r2⟩⟩)
        ((((mixR X Z m m0).run .instruments (logReadK (m := m) (s.1 + b) log)).branch ⟨U, ⟨rfl, r1⟩⟩) σ)))
    have hbr : ((mixR X Z m m0).run .instruments
        (IFreeM.pure ⟨rfl, (((π (s.1 + b, s.2 + r1.1)).1 + r3.1, (π (s.1 + b, s.2 + r1.1)).2 + r2.1),
          tl ++ [s.1 + b], ok && r1.2.1 && r2.2.1 && r3.2.1, r3.2.2)⟩ :
          QComp (mixSpec X Z Unit Unit m) U U ((X × Z) × List X × Bool × OracleSpec.QueryLog (spongeOSpec X Z)))).branch
        ⟨U, ⟨rfl, (((π (s.1 + b, s.2 + r1.1)).1 + r3.1, (π (s.1 + b, s.2 + r1.1)).2 + r2.1),
          tl ++ [s.1 + b], ok && r1.2.1 && r2.2.1 && r3.2.1, r3.2.2)⟩⟩ τ = τ := by
      erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_self]
      rfl
    rw [hbr]
    exact hdl3

/-- `logReadAbsorb` master invariant on every nonzero leaf. -/
theorem decompLog_logReadAbsorb {m : ℕ} (π : Equiv.Perm (X × Z)) :
    ∀ (bs pre : List X) (s : X × Z) (tl : List X) (ok : Bool)
      (log : OracleSpec.QueryLog (spongeOSpec X Z))
      {σ : Matrix (U × HwReg X Z M0) (U × HwReg X Z M0) ℂ}
      (_ : DecompLog (A := U) log σ)
      (res : (X × Z) × List X × Bool × OracleSpec.QueryLog (spongeOSpec X Z))
      (_ : ((mixR X Z m m0).run .instruments (logReadAbsorb (m := m) π s tl ok log bs)).branch
        ⟨U, ⟨rfl, res⟩⟩ σ ≠ 0),
      res.2.2.1 = ok ∧
      DecompLog (A := U) res.2.2.2
        (((mixR X Z m m0).run .instruments (logReadAbsorb (m := m) π s tl ok log bs)).branch
          ⟨U, ⟨rfl, res⟩⟩ σ) ∧
      (∀ e ∈ log, e ∈ res.2.2.2) ∧
      readCount .h res.2.2.2 ≤ readCount .h log + bs.length ∧
      readCount .k res.2.2.2 ≤ readCount .k log + bs.length ∧
      readCount .k' res.2.2.2 ≤ readCount .k' log + bs.length ∧
      res.2.1.length = tl.length + bs.length ∧
      (∀ (x0 : X), (tl = [] → ∀ hbs : bs ≠ [], x0 = s.1 + bs.head hbs) →
        (∀ htl : tl ≠ [], x0 = tl.head htl) →
        ∀ hne_res : res.2.1 ≠ [], res.2.1.head hne_res = x0) ∧
      (∀ (W : Hw X Z) (D : DbReg X Z),
        DbReg.Agrees res.2.2.2 (hwView W D) →
        (IsTail π (union W D) tl s.2 →
          IsTail π (union W D) res.2.1 res.1.2 ∧
          (bs ≠ [] → ∃ xi w, IsHeadTail π (union W D) res.2.1 res.1.2 xi ∧
            (union W D).h res.1.2 = some w ∧ res.1.1 = xi + w)) ∧
        (∀ t : (Z → X) × (X → Z) × (X → Z), Consistent (hwView W D) t →
          s = absorb (spongePerm t π) pre → tl = absorbTail (spongePerm t π) pre →
          res.1 = absorb (spongePerm t π) (pre ++ bs) ∧
          res.2.1 = absorbTail (spongePerm t π) (pre ++ bs))) := by
  intro bs
  induction bs with
  | nil =>
      intro pre s tl ok log σ hlog res hne
      have heq : res = (s, tl, ok, log) := by
        by_contra h; apply hne
        unfold logReadAbsorb
        erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_of_ne _ (by
          intro h'; exact h (by cases h'; rfl)), LinearMap.zero_apply]
      subst heq
      have hbr : ((mixR X Z m m0).run .instruments
          (logReadAbsorb (m := m) π s tl ok log [])).branch ⟨U, ⟨rfl, (s, tl, ok, log)⟩⟩ σ = σ := by
        unfold logReadAbsorb
        erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_self, LinearMap.id_apply]
      rw [hbr]
      refine ⟨rfl, hlog, fun _ h ↦ h, by simp, by simp, by simp, by simp,
        fun x0 _ htl hne_res ↦ (htl hne_res).symm,
        fun W D _ ↦ ⟨fun ht ↦ ⟨ht, fun h ↦ absurd rfl h⟩,
          fun t _ hs htl ↦ by simp [hs, htl]⟩⟩
  | cons b bs ih =>
      intro pre s tl ok log σ hlog res hne
      unfold logReadAbsorb at hne ⊢
      obtain ⟨rstep, hrstep_ne, htail_ne⟩ := branch_bind_exists_ne_zero _ _ res σ hne
      obtain ⟨⟨a, c, w, hrstep_eq⟩, hdl_step⟩ := decompLog_logReadStep π s tl ok log b hlog rstep hrstep_ne
      obtain ⟨hok_res, _, hsub_res, hrc_h, hrc_k, hrc_k', hlen_res, hhead_res, hag_res⟩ :=
        ih (pre ++ [b]) rstep.1 rstep.2.1 rstep.2.2.1 rstep.2.2.2 hdl_step res htail_ne
      have hdl_full : DecompLog (A := U) res.2.2.2
          (((mixR X Z m m0).run .instruments
            ((logReadStep (m := m) π s tl ok log b).bind fun r ↦
              logReadAbsorb π r.1 r.2.1 r.2.2.1 r.2.2.2 bs)).branch ⟨U, ⟨rfl, res⟩⟩ σ) :=
        decompLog_bind_of_pointwise _ _ res res.2.2.2 σ fun r' hr'_ne hres'_ne ↦
          let ⟨_, hdl_r'⟩ := decompLog_logReadStep π s tl ok log b hlog r' hr'_ne
          (ih (pre ++ [b]) r'.1 r'.2.1 r'.2.2.1 r'.2.2.2 hdl_r' res hres'_ne).2.1
      have hrstep_ok : rstep.2.2.1 = ok := by rw [hrstep_eq]
      have hrstep_tl : rstep.2.1 = tl ++ [s.1 + b] := by rw [hrstep_eq]
      have hrstep_log : rstep.2.2.2 = ⟨.h ((π (s.1 + b, s.2 + a)).2 + c), w⟩ ::
          ⟨.k' (π (s.1 + b, s.2 + a)).1, c⟩ :: ⟨.k (s.1 + b), a⟩ :: log := by rw [hrstep_eq]
      have hrc_step_h : readCount .h rstep.2.2.2 = readCount .h log + 1 := by
        rw [hrstep_log]; simp [readCount, SpongeQuery.port]
      have hrc_step_k : readCount .k rstep.2.2.2 = readCount .k log + 1 := by
        rw [hrstep_log]; simp [readCount, SpongeQuery.port]
      have hrc_step_k' : readCount .k' rstep.2.2.2 = readCount .k' log + 1 := by
        rw [hrstep_log]; simp [readCount, SpongeQuery.port]
      refine ⟨hok_res.trans hrstep_ok, hdl_full,
        fun e he ↦ hsub_res e (by rw [hrstep_log]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))),
        by rw [List.length_cons]; omega,
        by rw [List.length_cons]; omega,
        by rw [List.length_cons]; omega,
        by rw [hlen_res, hrstep_tl, List.length_append, List.length_singleton, List.length_cons]; omega,
        fun x0 hnil hnn hne_res ↦ ?_,
        fun W D hD ↦ ?_⟩
      · have hne1 : rstep.2.1 ≠ [] := by rw [hrstep_tl]; simp
        have hx0 : x0 = rstep.2.1.head hne1 := by
          by_cases htl_nil : tl = []
          · rw [hnil htl_nil (List.cons_ne_nil b bs)]
            simp [hrstep_tl, htl_nil]
          · rw [hnn htl_nil]
            have htl_hd : (tl ++ [s.1 + b]).head (by simp) = tl.head htl_nil := List.head_append_of_ne_nil htl_nil
            simpa only [hrstep_tl] using htl_hd.symm
        exact hhead_res x0 (fun h ↦ absurd h hne1) (fun _ ↦ hx0) hne_res
      · set p := π (s.1 + b, s.2 + a)
        have hmem_h : ⟨.h (p.2 + c), w⟩ ∈ res.2.2.2 := hsub_res _ (by rw [hrstep_log]; simp [p])
        have hmem_k' : ⟨.k' p.1, c⟩ ∈ res.2.2.2 := hsub_res _ (by rw [hrstep_log]; simp [p])
        have hmem_k : ⟨.k (s.1 + b), a⟩ ∈ res.2.2.2 := hsub_res _ (by rw [hrstep_log]; simp)
        have hDh : (union W D).h (p.2 + c) = some w := by
          exact (hD : ∀ e ∈ res.2.2.2, dbAns (hwView W D) e.1 = some e.2) ⟨.h (p.2 + c), w⟩ hmem_h
        have hDk' : (union W D).k' p.1 = some c := by
          exact (hD : ∀ e ∈ res.2.2.2, dbAns (hwView W D) e.1 = some e.2) ⟨.k' p.1, c⟩ hmem_k'
        have hDk : (union W D).k (s.1 + b) = some a := by
          exact (hD : ∀ e ∈ res.2.2.2, dbAns (hwView W D) e.1 = some e.2) ⟨.k (s.1 + b), a⟩ hmem_k
        have hrstep_s : rstep.1 = (p.1 + w, p.2 + c) := by rw [hrstep_eq]
        obtain ⟨hih_tail, hih_abs⟩ := hag_res W D hD
        refine ⟨fun htl_tail ↦ ?_, fun t hct hs_eq htl_eq ↦ ?_⟩
        · have htail1 : IsTail π (union W D) rstep.2.1 rstep.1.2 := by
            rw [hrstep_tl, hrstep_s]
            exact IsTail.snoc htl_tail hDk (by rfl : π (s.1 + b, s.2 + a) = (p.1, p.2)) hDk'
          obtain ⟨ht_res, hhd_res⟩ := hih_tail htail1
          refine ⟨ht_res, fun _ ↦ ?_⟩
          cases bs with
          | nil =>
              have hres_eq : res = rstep := by
                by_contra h; apply htail_ne
                unfold logReadAbsorb
                erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_of_ne _ (by
                  intro h'; exact h (by cases h'; rfl)), LinearMap.zero_apply]
              rw [hres_eq, hrstep_tl, hrstep_s]
              exact ⟨p.1, w, ⟨tl, s.2, s.1 + b, a, p.2, c, rfl, htl_tail, hDk, rfl, hDk', rfl⟩, hDh, rfl⟩
          | cons b' bs' => exact hhd_res (List.cons_ne_nil _ _)
        · have ha_t : t.2.1 (s.1 + b) = a := by
            have h1 := congrFun (congrArg (fun q ↦ q.2.1) hct) (s.1 + b)
            dsimp only [overwrite] at h1
            rw [show (hwView W D).2.1 (s.1 + b) = some a from hDk] at h1
            exact h1.symm
          have hc_t : t.2.2 p.1 = c := by
            have h1 := congrFun (congrArg (fun q ↦ q.2.2) hct) p.1
            dsimp only [overwrite] at h1
            rw [show (hwView W D).2.2 p.1 = some c from hDk'] at h1
            exact h1.symm
          have hw_t : t.1 (p.2 + c) = w := by
            have h1 := congrFun (congrArg Prod.fst hct) (p.2 + c)
            dsimp only [overwrite] at h1
            rw [show (hwView W D).1 (p.2 + c) = some w from hDh] at h1
            exact h1.symm
          have hs1 : rstep.1 = absorb (spongePerm t π) (pre ++ [b]) := by
            rw [absorb_append_singleton, ← hs_eq, hrstep_s]
            change (p.1 + w, p.2 + c) = spongePerm t π (s.1 + b, s.2)
            simp only [spongePerm, rateRound, capacityRound, Equiv.Perm.mul_apply,
              Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodShear_apply, Equiv.refl_apply,
              Equiv.coe_addRight, Prod.swap_prod_mk, ha_t, p, hc_t, hw_t]
          have htl1 : rstep.2.1 = absorbTail (spongePerm t π) (pre ++ [b]) := by
            rw [absorbTail_append_singleton, ← htl_eq, ← hs_eq, hrstep_tl]
          have h := hih_abs t hct hs1 htl1
          simpa only [List.append_assoc, List.singleton_append] using h

/-- `logSpongeHash` master invariant on any nonzero leaf. -/
theorem decompLog_logSpongeHash {m : ℕ} (π : Equiv.Perm (X × Z))
    (log : OracleSpec.QueryLog (spongeOSpec X Z)) (bs : List X) (hbs : bs ≠ [])
    {σ : Matrix (U × HwReg X Z M0) (U × HwReg X Z M0) ℂ} (hlog : DecompLog (A := U) log σ)
    (res : X × List X × Bool × OracleSpec.QueryLog (spongeOSpec X Z))
    (hne : ((mixR X Z m m0).run .instruments (logSpongeHash (m := m) π log bs)).branch
      ⟨U, ⟨rfl, res⟩⟩ σ ≠ 0) :
    res.2.2.1 = true ∧
    DecompLog (A := U) res.2.2.2
      (((mixR X Z m m0).run .instruments (logSpongeHash (m := m) π log bs)).branch
        ⟨U, ⟨rfl, res⟩⟩ σ) ∧
    (∀ e ∈ log, e ∈ res.2.2.2) ∧
    readCount .h res.2.2.2 ≤ readCount .h log + bs.length ∧
    readCount .k res.2.2.2 ≤ readCount .k log + bs.length ∧
    readCount .k' res.2.2.2 ≤ readCount .k' log + bs.length ∧
    res.2.1.length = bs.length ∧
    (∀ hne_res : res.2.1 ≠ [], res.2.1.head hne_res = bs.head hbs) ∧
    (∀ (W : Hw X Z) (D : DbReg X Z),
      DbReg.Agrees res.2.2.2 (hwView W D) →
      (∃ z xi w, IsHeadTail π (union W D) res.2.1 z xi ∧ (union W D).h z = some w ∧ res.1 = xi + w) ∧
      (∀ t : (Z → X) × (X → Z) × (X → Z), Consistent (hwView W D) t →
        res.1 = spongeHash (spongePerm t π) bs ∧ res.2.1 = absorbTail (spongePerm t π) bs)) := by
  unfold logSpongeHash at hne ⊢
  obtain ⟨r0, hr0_ne, hr0_next⟩ := branch_bind_exists_ne_zero _ _ res σ hne
  have hres_eq : res = (r0.1.1, r0.2.1, r0.2.2.1, r0.2.2.2) := by
    by_contra h; apply hr0_next
    erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_of_ne _ (by
      intro h'; exact h (by cases h'; rfl)), LinearMap.zero_apply]
  obtain ⟨hok, _, hsub, hrh, hrk, hrk', hlen, hhead0, hag⟩ :=
    decompLog_logReadAbsorb π bs [] (0, 0) [] true log hlog r0 hr0_ne
  have hdl_full : DecompLog (A := U) res.2.2.2
      (((mixR X Z m m0).run .instruments ((logReadAbsorb (m := m) π (0, 0) [] true log bs).bind
        fun r ↦ IFreeM.pure ⟨rfl, (r.1.1, r.2.1, r.2.2.1, r.2.2.2)⟩)).branch ⟨U, ⟨rfl, res⟩⟩ σ) :=
    decompLog_bind_of_pointwise _ _ res res.2.2.2 σ fun r' hr'_ne hr'_next ↦ by
      have heq' : res = (r'.1.1, r'.2.1, r'.2.2.1, r'.2.2.2) := by
        by_contra h; apply hr'_next
        erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_of_ne _ (by
          intro h'; exact h (by cases h'; rfl)), LinearMap.zero_apply]
      rw [heq']
      erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_self, LinearMap.id_apply]
      exact (decompLog_logReadAbsorb π bs [] (0, 0) [] true log hlog r' hr'_ne).2.1
  have hlen_res : res.2.1.length = bs.length := by rw [hres_eq]; simpa using hlen
  have hhead_res : ∀ hne_res : res.2.1 ≠ [], res.2.1.head hne_res = bs.head hbs := fun hne_res ↦ by
    have hne0 : r0.2.1 ≠ [] := by rw [hres_eq] at hne_res; exact hne_res
    have h1 := hhead0 (bs.head hbs) (fun _ _ ↦ by simp) (fun h ↦ absurd rfl h) hne0
    simpa only [hres_eq] using h1
  refine ⟨by rw [hres_eq]; exact hok, hdl_full,
    fun e he ↦ by rw [hres_eq]; exact hsub e he,
    by rw [hres_eq]; exact hrh,
    by rw [hres_eq]; exact hrk,
    by rw [hres_eq]; exact hrk',
    hlen_res, hhead_res, fun W D hD ↦ ?_⟩
  rw [hres_eq] at hD ⊢
  obtain ⟨ht1, habs⟩ := hag W D hD
  obtain ⟨_, hhd⟩ := ht1 IsTail.nil
  obtain ⟨xi, w, hht, hhw, hx⟩ := hhd hbs
  refine ⟨⟨r0.1.2, xi, w, hht, hhw, hx⟩, fun t hct ↦ ?_⟩
  obtain ⟨h1, h2⟩ := habs t hct rfl rfl
  exact ⟨congrArg Prod.fst h1, h2⟩

/-- `KeepReadOnlyPort` and charge bounds for `logReadK`, `logReadK'`, `logReadH`, `logReadStep`,
`logReadAbsorb`, `logSpongeHash`. -/
theorem onlyPorts_logReadK {m : ℕ} (x : X) (log : OracleSpec.QueryLog (spongeOSpec X Z)) :
    OnlyPorts (KeepReadOnlyPort (X := X) (Z := Z) (m := m)) (logReadK (m := m) x log) := by
  refine onlyPorts_qcomp_bind ⟨fun _ _ ↦ rfl, fun _ ↦ onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by subst hEq; trivial⟩
    fun o ↦ by cases o <;> trivial

theorem onlyPorts_logReadK' {m : ℕ} (x : X) (log : OracleSpec.QueryLog (spongeOSpec X Z)) :
    OnlyPorts (KeepReadOnlyPort (X := X) (Z := Z) (m := m)) (logReadK' (m := m) x log) := by
  refine onlyPorts_qcomp_bind ⟨fun _ _ ↦ rfl, fun _ ↦ onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by subst hEq; trivial⟩
    fun o ↦ by cases o <;> trivial

theorem onlyPorts_logReadH {m : ℕ} (z : Z) (log : OracleSpec.QueryLog (spongeOSpec X Z)) :
    OnlyPorts (KeepReadOnlyPort (X := X) (Z := Z) (m := m)) (logReadH (m := m) z log) := by
  refine onlyPorts_qcomp_bind ⟨fun _ _ ↦ rfl, fun _ ↦ onlyPorts_bind (onlyPorts_act _) fun _ ⟨hEq, _⟩ ↦ by subst hEq; trivial⟩
    fun o ↦ by cases o <;> trivial

theorem onlyPorts_logReadStep {m : ℕ} (π : Equiv.Perm (X × Z)) (s : X × Z) (tl : List X)
    (ok : Bool) (log : OracleSpec.QueryLog (spongeOSpec X Z)) (b : X) :
    OnlyPorts (KeepReadOnlyPort (X := X) (Z := Z) (m := m)) (logReadStep (m := m) π s tl ok log b) :=
  onlyPorts_qcomp_bind (onlyPorts_logReadK _ _) fun _ ↦
    onlyPorts_qcomp_bind (onlyPorts_logReadK' _ _) fun _ ↦
      onlyPorts_qcomp_bind (onlyPorts_logReadH _ _) fun _ ↦ trivial

theorem onlyPorts_logReadAbsorb {m : ℕ} (π : Equiv.Perm (X × Z)) :
    ∀ (s : X × Z) (tl : List X) (ok : Bool) (log : OracleSpec.QueryLog (spongeOSpec X Z)) (bs : List X),
      OnlyPorts (KeepReadOnlyPort (X := X) (Z := Z) (m := m)) (logReadAbsorb (m := m) π s tl ok log bs)
  | _, _, _, _, [] => trivial
  | s, tl, ok, log, b :: bs =>
      onlyPorts_qcomp_bind (onlyPorts_logReadStep π s tl ok log b) fun r ↦
        onlyPorts_logReadAbsorb π r.1 r.2.1 r.2.2.1 r.2.2.2 bs

theorem onlyPorts_logSpongeHash {m : ℕ} (π : Equiv.Perm (X × Z))
    (log : OracleSpec.QueryLog (spongeOSpec X Z)) (bs : List X) :
    OnlyPorts (KeepReadOnlyPort (X := X) (Z := Z) (m := m)) (logSpongeHash (m := m) π log bs) :=
  onlyPorts_qcomp_bind (onlyPorts_logReadAbsorb π (0, 0) [] true log bs) fun _ ↦ trivial

theorem isChargeBound_logReadK {m : ℕ} (x : X) (log : OracleSpec.QueryLog (spongeOSpec X Z)) :
    IFreeM.IsChargeBound (logReadK (m := m) x log) (portCharge fun _ ↦ 1) 1 := by
  unfold logReadK
  exact (FreeM₂.isChargeBound_bind
    (isChargeBound_mixReadK (X := X) (Z := Z) (S := Unit) (M' := Unit) (m := m) (fun _ ↦ 1) x _ le_rfl)
    fun o ↦ by cases o <;> exact IFreeM.isChargeBound_pure _ 0).mono (by simp)

theorem isChargeBound_logReadK' {m : ℕ} (x : X) (log : OracleSpec.QueryLog (spongeOSpec X Z)) :
    IFreeM.IsChargeBound (logReadK' (m := m) x log) (portCharge fun _ ↦ 1) 1 := by
  unfold logReadK'
  exact (FreeM₂.isChargeBound_bind
    (isChargeBound_mixReadK' (X := X) (Z := Z) (S := Unit) (M' := Unit) (m := m) (fun _ ↦ 1) x _ le_rfl)
    fun o ↦ by cases o <;> exact IFreeM.isChargeBound_pure _ 0).mono (by simp)

theorem isChargeBound_logReadH {m : ℕ} (z : Z) (log : OracleSpec.QueryLog (spongeOSpec X Z)) :
    IFreeM.IsChargeBound (logReadH (m := m) z log) (portCharge fun _ ↦ 1) 1 := by
  unfold logReadH
  exact (FreeM₂.isChargeBound_bind
    (isChargeBound_mixReadH (X := X) (Z := Z) (S := Unit) (M' := Unit) (m := m) (fun _ ↦ 1) z _ le_rfl)
    fun o ↦ by cases o <;> exact IFreeM.isChargeBound_pure _ 0).mono (by simp)

theorem isChargeBound_logReadStep {m : ℕ} (π : Equiv.Perm (X × Z)) (s : X × Z) (tl : List X)
    (ok : Bool) (log : OracleSpec.QueryLog (spongeOSpec X Z)) (b : X) :
    IFreeM.IsChargeBound (logReadStep (m := m) π s tl ok log b) (portCharge fun _ ↦ 1) 3 := by
  unfold logReadStep
  exact (FreeM₂.isChargeBound_bind (isChargeBound_logReadK (s.1 + b) log) fun r1 ↦
    (FreeM₂.isChargeBound_bind (isChargeBound_logReadK' (π (s.1 + b, s.2 + r1.1)).1 r1.2.2) fun r2 ↦
      (FreeM₂.isChargeBound_bind (isChargeBound_logReadH ((π (s.1 + b, s.2 + r1.1)).2 + r2.1) r2.2.2) fun _ ↦
        IFreeM.isChargeBound_pure _ 0).mono (by omega : 1 + 0 ≤ 1)).mono (by omega : 1 + 1 ≤ 2)).mono
    (by omega : 1 + 2 ≤ 3)

theorem isChargeBound_logReadAbsorb {m : ℕ} (π : Equiv.Perm (X × Z)) :
    ∀ (s : X × Z) (tl : List X) (ok : Bool) (log : OracleSpec.QueryLog (spongeOSpec X Z)) (bs : List X),
      IFreeM.IsChargeBound (logReadAbsorb (m := m) π s tl ok log bs) (portCharge fun _ ↦ 1) (3 * bs.length)
  | _, _, _, _, [] => IFreeM.isChargeBound_pure _ _
  | s, tl, ok, log, b :: bs => by
      unfold logReadAbsorb
      exact (FreeM₂.isChargeBound_bind (isChargeBound_logReadStep π s tl ok log b) fun r ↦
        isChargeBound_logReadAbsorb π r.1 r.2.1 r.2.2.1 r.2.2.2 bs).mono (by simp; omega)

theorem isChargeBound_logSpongeHash {m : ℕ} (π : Equiv.Perm (X × Z))
    (log : OracleSpec.QueryLog (spongeOSpec X Z)) (bs : List X) :
    IFreeM.IsChargeBound (logSpongeHash (m := m) π log bs) (portCharge fun _ ↦ 1) (3 * bs.length) := by
  unfold logSpongeHash
  exact (FreeM₂.isChargeBound_bind (isChargeBound_logReadAbsorb π (0, 0) [] true log bs) fun _ ↦
    IFreeM.isChargeBound_pure _ 0).mono (by omega)

/-- `DetOn` for `logReadK`, `logReadK'`, `logReadH`, `logReadStep`, `logReadAbsorb`, `logSpongeHash`. -/
theorem detOn_logReadK {m : ℕ} (t : (Z → X) × (X → Z) × (X → Z)) (x : X)
    (log : OracleSpec.QueryLog (spongeOSpec X Z)) :
    DetOn (m := m) t m0 (logReadK (m := m) x log) (t.2.1 x, true, ⟨.k x, t.2.1 x⟩ :: log) :=
  detOn_bind (detOn_mixReadK t m0 x _) (detOn_pure t m0 _)

theorem detOn_logReadK' {m : ℕ} (t : (Z → X) × (X → Z) × (X → Z)) (x : X)
    (log : OracleSpec.QueryLog (spongeOSpec X Z)) :
    DetOn (m := m) t m0 (logReadK' (m := m) x log) (t.2.2 x, true, ⟨.k' x, t.2.2 x⟩ :: log) :=
  detOn_bind (detOn_mixReadK' t m0 x _) (detOn_pure t m0 _)

theorem detOn_logReadH {m : ℕ} (t : (Z → X) × (X → Z) × (X → Z)) (z : Z)
    (log : OracleSpec.QueryLog (spongeOSpec X Z)) :
    DetOn (m := m) t m0 (logReadH (m := m) z log) (t.1 z, true, ⟨.h z, t.1 z⟩ :: log) :=
  detOn_bind (detOn_mixReadH t m0 z _) (detOn_pure t m0 _)

/-- Pure deterministic log produced by `logReadAbsorb` on a triple `t`. -/
def detLogAbsorb (π : Equiv.Perm (X × Z)) (t : (Z → X) × (X → Z) × (X → Z)) :
    X × Z → OracleSpec.QueryLog (spongeOSpec X Z) → List X → OracleSpec.QueryLog (spongeOSpec X Z)
  | _, log, [] => log
  | s, log, b :: bs =>
      let a := t.2.1 (s.1 + b)
      let p := π (s.1 + b, s.2 + a)
      let c := t.2.2 p.1
      let w := t.1 (p.2 + c)
      detLogAbsorb π t (p.1 + w, p.2 + c)
        (⟨.h (p.2 + c), w⟩ :: ⟨.k' p.1, c⟩ :: ⟨.k (s.1 + b), a⟩ :: log) bs

theorem detOn_logReadAbsorb {m : ℕ} (π : Equiv.Perm (X × Z)) (t : (Z → X) × (X → Z) × (X → Z)) :
    ∀ (pre bs : List X) (tl : List X) (ok : Bool) (log : OracleSpec.QueryLog (spongeOSpec X Z)),
      tl = absorbTail (spongePerm t π) pre →
      DetOn (m := m) t m0 (logReadAbsorb (m := m) π (absorb (spongePerm t π) pre) tl ok log bs)
        (absorb (spongePerm t π) (pre ++ bs), absorbTail (spongePerm t π) (pre ++ bs), ok,
          detLogAbsorb π t (absorb (spongePerm t π) pre) log bs)
  | pre, [], tl, ok, log, htl => by
      subst htl; simp only [List.append_nil, detLogAbsorb, logReadAbsorb]
      exact detOn_pure t m0 _
  | pre, b :: bs, tl, ok, log, htl => by
      subst htl
      unfold logReadAbsorb
      set s := absorb (spongePerm t π) pre
      set a := t.2.1 (s.1 + b)
      set p := π (s.1 + b, s.2 + a)
      set c := t.2.2 p.1
      set w := t.1 (p.2 + c)
      have hs1 : (p.1 + w, p.2 + c) = absorb (spongePerm t π) (pre ++ [b]) := by
        rw [absorb_append_singleton]
        change (p.1 + w, p.2 + c) = spongePerm t π (s.1 + b, s.2)
        simp only [spongePerm, rateRound, capacityRound, Equiv.Perm.mul_apply,
          Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodShear_apply, Equiv.refl_apply,
          Equiv.coe_addRight, Prod.swap_prod_mk, s, a, p, c, w]
      have htl1 : absorbTail (spongePerm t π) pre ++ [s.1 + b] = absorbTail (spongePerm t π) (pre ++ [b]) := by
        rw [absorbTail_append_singleton]
      have hstep : DetOn (m := m) t m0 (logReadStep (m := m) π s (absorbTail (spongePerm t π) pre) ok log b)
          ((p.1 + w, p.2 + c), absorbTail (spongePerm t π) pre ++ [s.1 + b], ok,
            ⟨.h (p.2 + c), w⟩ :: ⟨.k' p.1, c⟩ :: ⟨.k (s.1 + b), a⟩ :: log) := by
        unfold logReadStep
        refine detOn_bind (detOn_logReadK t (s.1 + b) log) ?_
        refine detOn_bind (detOn_logReadK' t p.1 _) ?_
        refine detOn_bind (detOn_logReadH t (p.2 + c) _) ?_
        simpa [Bool.and_true] using detOn_pure (m := m) t m0
          ((p.1 + w, p.2 + c), absorbTail (spongePerm t π) pre ++ [s.1 + b], ok,
            ⟨.h (p.2 + c), w⟩ :: ⟨.k' p.1, c⟩ :: ⟨.k (s.1 + b), a⟩ :: log)
      refine detOn_bind hstep ?_
      dsimp only
      rw [hs1, htl1]
      have hih := detOn_logReadAbsorb (m := m) π t (pre ++ [b]) bs (absorbTail (spongePerm t π) (pre ++ [b]))
        ok (⟨.h (p.2 + c), w⟩ :: ⟨.k' p.1, c⟩ :: ⟨.k (s.1 + b), a⟩ :: log) rfl
      have hdet_eq : detLogAbsorb π t (absorb (spongePerm t π) (pre ++ [b]))
          (⟨.h (p.2 + c), w⟩ :: ⟨.k' p.1, c⟩ :: ⟨.k (s.1 + b), a⟩ :: log) bs =
          detLogAbsorb π t s log (b :: bs) := by
        rw [← hs1]; rfl
      simpa only [List.append_assoc, List.singleton_append, hdet_eq] using hih

theorem detOn_logSpongeHash {m : ℕ} (π : Equiv.Perm (X × Z)) (t : (Z → X) × (X → Z) × (X → Z))
    (log : OracleSpec.QueryLog (spongeOSpec X Z)) (bs : List X) :
    DetOn (m := m) t m0 (logSpongeHash (m := m) π log bs)
      (spongeHash (spongePerm t π) bs, absorbTail (spongePerm t π) bs, true,
        detLogAbsorb π t (0, 0) log bs) :=
  detOn_bind (detOn_logReadAbsorb π t [] bs [] true log rfl) (detOn_pure t m0 _)

theorem length_absorbTail (φ : Equiv.Perm (X × Z)) (bs : List X) :
    (absorbTail φ bs).length = bs.length := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton pre b ih =>
      rw [absorbTail_append_singleton, List.length_append, List.length_append,
        List.length_singleton, List.length_singleton, ih]

/-- `absorbTail φ` is injective for every permutation `φ`. -/
theorem absorbTail_injective (φ : Equiv.Perm (X × Z)) :
    Function.Injective (absorbTail φ) := by
  intro bs1 bs2 h
  have hlen : bs1.length = bs2.length := by
    have := congrArg List.length h
    rwa [length_absorbTail, length_absorbTail] at this
  induction bs1 using List.reverseRecOn generalizing bs2 with
  | nil => exact (List.eq_nil_of_length_eq_zero hlen.symm).symm
  | append_singleton pre1 b1 ih =>
      obtain ⟨pre2, b2, rfl⟩ := List.eq_nil_or_concat bs2 |>.resolve_left (by
        intro hnil; subst hnil; simp at hlen)
      rw [List.concat_eq_append] at h hlen ⊢
      rw [absorbTail_append_singleton, absorbTail_append_singleton] at h
      have hlen' : pre1.length = pre2.length := by simp at hlen; omega
      have ⟨hpre, hb⟩ := List.append_inj h (by rw [length_absorbTail, length_absorbTail, hlen'])
      have hpre_eq : pre1 = pre2 := ih hpre hlen'
      subst hpre_eq
      have hb' := (List.cons.inj hb).1
      have hb_eq : b1 = b2 := add_left_cancel hb'
      subst hb_eq; rfl

end PolyVerRead

/-! ## Section 2: XMSS verification suffix `verSuffixLog`, `verSuffix`, and `verPred` -/

section VerSuffixDef

/-- Maximum number of sponge blocks absorbed by `verSuffixLog`:
`1 (DIGITS) + 3 * V (CHAIN) + 13 (WOTS_PK) + H (TREE) = 286`. -/
def verBlocks : ℕ := 1 + 3 * V + 13 + H

/-- Maximum number of classical `KeepUpd` reads executed by `verSuffixLog`: `3 * 286 = 858`. -/
def verReads : ℕ := 3 * verBlocks

/-! ### Consistency of `treeHw` fixes `honWotsPkTail` -/

private theorem subHw_refl' {X Z : Type} (W : Hw X Z) : SubHw W W :=
  ⟨fun _ _ h ↦ h, fun _ _ h ↦ h, fun _ _ h ↦ h⟩

private theorem subHw_trans' {X Z : Type} {W₁ W₂ W₃ : Hw X Z} (h1 : SubHw W₁ W₂) (h2 : SubHw W₂ W₃) :
    SubHw W₁ W₃ :=
  ⟨fun z v hv ↦ h2.1 z v (h1.1 z v hv),
   fun x v hv ↦ h2.2.1 x v (h1.2.1 x v hv),
   fun x v hv ↦ h2.2.2 x v (h1.2.2 x v hv)⟩

private theorem absorb_tail_eq_of_consistent {X Z : Type} [Fintype X] [DecidableEq X]
    [AddCommGroup X] [Fintype Z] [DecidableEq Z] [AddCommGroup Z]
    (π : Equiv.Perm (X × Z)) (t₀ t : Triple X Z) :
    ∀ (bs pre : List X) (W : Hw X Z),
      Consistent W t₀ →
      Consistent ((HwRun.absorb π (absorb (spongePerm t₀ π) pre) bs).run t₀ W).1 t →
      absorb (spongePerm t π) pre = absorb (spongePerm t₀ π) pre →
      absorbTail (spongePerm t π) pre = absorbTail (spongePerm t₀ π) pre →
      absorb (spongePerm t π) (pre ++ bs) = absorb (spongePerm t₀ π) (pre ++ bs) ∧
      absorbTail (spongePerm t π) (pre ++ bs) = absorbTail (spongePerm t₀ π) (pre ++ bs)
  | [], pre, _, _, _, hs, htl => by simp [hs, htl]
  | b :: bs, pre, W, hc₀, hct, hs, htl => by
      set s := absorb (spongePerm t₀ π) pre
      set r1 := HwRun.step π s b
      set W1 := (r1.run t₀ W).1
      set s1 := (r1.run t₀ W).2
      have hs1_val : s1 = absorb (spongePerm t₀ π) (pre ++ [b]) := by
        rw [absorb_append_singleton]
        rfl
      have hc1_0 : Consistent W1 t₀ := r1.cons t₀ W hc₀
      have hsub1 : SubHw W1 ((HwRun.absorb π (absorb (spongePerm t₀ π) pre) (b :: bs)).run t₀ W).1 := by
        have hm := (HwRun.absorb π s1 bs).mono t₀ W1 hc1_0
        simpa only [HwRun.absorb, HwRun.castCost, HwRun.bind, r1, W1, s1, s] using hm
      have hc1_t : Consistent W1 t := consistent_of_subHw hsub1 hct
      rw [consistent_iff_forall] at hc1_t
      set a := t₀.2.1 (s.1 + b)
      set p := π (s.1 + b, s.2 + a)
      set c := t₀.2.2 p.1
      set w := t₀.1 (p.2 + c)
      have ha_eq : t.2.1 (s.1 + b) = a := by
        have hW1k : W1.2.1 (s.1 + b) = some a := by
          simp [W1, r1, HwRun.step, addSpongeStepHw, a]
        exact hc1_t.2.1 (s.1 + b) a hW1k
      have hc_eq : t.2.2 p.1 = c := by
        have hW1k' : W1.2.2 p.1 = some c := by
          simp [W1, r1, HwRun.step, addSpongeStepHw, a, p, c]
        exact hc1_t.2.2 p.1 c hW1k'
      have hw_eq : t.1 (p.2 + c) = w := by
        have hW1h : W1.1 (p.2 + c) = some w := by
          simp [W1, r1, HwRun.step, addSpongeStepHw, a, p, c, w]
        exact hc1_t.1 (p.2 + c) w hW1h
      have hs1_eq : absorb (spongePerm t π) (pre ++ [b]) = absorb (spongePerm t₀ π) (pre ++ [b]) := by
        rw [absorb_append_singleton, absorb_append_singleton, hs]
        change spongePerm t π (s.1 + b, s.2) = spongePerm t₀ π (s.1 + b, s.2)
        simp only [spongePerm, rateRound, capacityRound, Equiv.Perm.mul_apply,
          Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodShear_apply, Equiv.refl_apply,
          Equiv.coe_addRight, Prod.swap_prod_mk, ha_eq, a, p, hc_eq, c, hw_eq, w]
      have htl1_eq : absorbTail (spongePerm t π) (pre ++ [b]) = absorbTail (spongePerm t₀ π) (pre ++ [b]) := by
        rw [absorbTail_append_singleton, absorbTail_append_singleton, hs, htl]
      have hct' : Consistent ((HwRun.absorb π (absorb (spongePerm t₀ π) (pre ++ [b])) bs).run t₀ W1).1 t := by
        rw [← hs1_val]
        simpa only [HwRun.absorb, HwRun.castCost, HwRun.bind, r1, W1, s1, s] using hct
      have hih := absorb_tail_eq_of_consistent π t₀ t bs (pre ++ [b]) W1 hc1_0 hct' hs1_eq htl1_eq
      simpa only [List.append_assoc, List.singleton_append] using hih

/-- Any triple `t` consistent with `treeHw b π P starts surr t₀` produces the exact same 13-block
`WOTS_PK` sponge tail `honWotsPkTail t₀ π P starts u e` for every active leaf `e < 2^b`. -/
theorem treeHw_wotsPk_absorbTail_eq {b : Fin (H + 1)} {n : ℕ}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {P : Fin n → Word} {starts : Fin n → Idx → Fin V → Word} {surr : Fin n → Fin H → Word}
    {t₀ t : Triple QuantumBridge.X QuantumBridge.Z}
    (hc : Consistent (treeHw b π P starts surr t₀) t) (u : Fin n) (e : Idx)
    (he : e.val < 2 ^ b.val) :
    absorbTail (spongePerm t π)
      (blocks (wotsPkInput (P u) e.val (endsBytes fun i ↦ chainVal (spongePerm t₀ π) (P u) (starts u) e i 3))) =
      honWotsPkTail t₀ π P starts u e := by
  have hc_empty : Consistent (hwEmpty QuantumBridge.X QuantumBridge.Z) t₀ := rfl
  obtain ⟨Wu, hcu, _, hsub_u⟩ :=
    forFinRec_step_subHw n (fun u' ↦ userTreeFullRun b π (P u') (starts u') (surr u')) u t₀ _ hc_empty
  have hc_u_end : Consistent ((userTreeFullRun b π (P u) (starts u) (surr u)).run t₀ Wu).1 t :=
    consistent_of_subHw hsub_u hc
  let rL := userLeavesFullRun b π (P u) (starts u)
  let WL := (rL.run t₀ Wu).1
  have hc_L0 : Consistent WL t₀ := rL.cons t₀ Wu hcu
  let rM := merkleLevelsRunRec b π (P u) (fun e' ↦ ((rL.run t₀ Wu).2 e').2) b.val le_rfl
  let WM := (rM.run t₀ WL).1
  have hc_M0 : Consistent WM t₀ := rM.cons t₀ WL hc_L0
  have hsub_LM : SubHw WL WM := rM.mono t₀ WL hc_L0
  have hsub_Mu : SubHw WM ((userTreeFullRun b π (P u) (starts u) (surr u)).run t₀ Wu).1 := by
    have hm := (spineRunRec π (P u) (surr u) (H - b.val) b.val
      ((rM.run t₀ WL).2 ⟨b.val, Nat.lt_succ_self _⟩ ⟨0, by simp⟩)).mono t₀ WM hc_M0
    dsimp only [userTreeFullRun, HwRun.castCost, HwRun.bind, HwRun.pure]
    exact hm
  have hc_Mt : Consistent WM t := consistent_of_subHw hsub_Mu hc_u_end
  have hc_Lt : Consistent WL t := consistent_of_subHw hsub_LM hc_Mt
  obtain ⟨We, hce, _, hsub_e⟩ :=
    forFinRec_step_subHw (2 ^ b.val) (fun e' ↦ userLeafFullRun π (P u) (starts u) (prunedIdx b e'))
      ⟨e.val, he⟩ t₀ Wu hcu
  have hpr : prunedIdx b ⟨e.val, he⟩ = e := Fin.ext rfl
  rw [hpr] at hsub_e
  have hc_et : Consistent ((userLeafFullRun π (P u) (starts u) e).run t₀ We).1 t :=
    consistent_of_subHw hsub_e hc_Lt
  let rCh := forFinRec V fun i ↦ singleChainRun π (P u) e i (starts u e i)
  let Wch := (rCh.run t₀ We).1
  have hc_ch0 : Consistent Wch t₀ := rCh.cons t₀ We hce
  have hch_val : (fun i ↦ (rCh.run t₀ We).2 i 3) =
      fun i ↦ chainVal (spongePerm t₀ π) (P u) (starts u) e i 3 := by
    funext i
    have hv := forFinRec_val V (fun i' ↦ singleChainRun π (P u) e i' (starts u e i'))
      (fun i' t' j' ↦ chainVal (spongePerm t' π) (P u) (starts u) e i' j'.val)
      (fun i' t' W' ↦ funext fun j' ↦ singleChainRun_val π (P u) (starts u) e i' t' W' j') t₀ We
    exact congrFun (congrFun hv i) 3
  let bs := blocks (wotsPkInput (P u) e.val (endsBytes fun i ↦ chainVal (spongePerm t₀ π) (P u) (starts u) e i 3))
  have hc_abs : Consistent ((HwRun.absorb π (absorb (spongePerm t₀ π) []) bs).run t₀ Wch).1 t := by
    have heq : ((userLeafFullRun π (P u) (starts u) e).run t₀ We).1 =
        ((HwRun.absorb π (0, 0) bs).run t₀ Wch).1 := by
      dsimp only [userLeafFullRun, HwRun.castCost, HwRun.bind, HwRun.pure, HwRun.hashMap]
      change ((HwRun.absorb π (0, 0)
        (blocks (wotsPkInput (P u) e.val (endsBytes fun i ↦ (rCh.run t₀ We).2 i 3)))).run t₀ Wch).1 = _
      rw [hch_val]
    change Consistent ((HwRun.absorb π (0, 0) bs).run t₀ Wch).1 t
    rw [← heq]; exact hc_et
  exact (absorb_tail_eq_of_consistent π t₀ t bs [] Wch hc_ch0 hc_abs rfl rfl).2

/-! ### Classical `KeepUpd`-read verification suffix `verSuffixLog` and pure `verPred` -/

/-- Walk `k` chain steps from position `j`, recording all reads in `log` and flagging any
1-block `CHAIN` second preimage against `chainVal (spongePerm t₀ π) (P u) (starts u) e i (j+1)`
for active leaves `e < 2^b`. -/
noncomputable def verChainStepLoop (b : Fin (H + 1)) {n m : ℕ}
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (u : Fin n) (e : Idx) (i : Fin V) :
    ℕ → ℕ → Word → Bool → OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z) →
      QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U
        (Word × Bool × OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z))
  | _, 0, cur, hit, log => IFreeM.pure ⟨rfl, (cur, hit, log)⟩
  | j, k + 1, cur, hit, log =>
      let φ₀ := spongePerm t₀ π
      let bs := blocks (chainInput (P u) e.val i.val j cur.toList)
      (logSpongeHash (m := m) π log bs).bind fun r ↦
        let next := xmssOut r.1
        let isHit := decide (e.val < 2 ^ b.val ∧ j < 3 ∧
          cur ≠ chainVal φ₀ (P u) (starts u) e i j ∧
          next = chainVal φ₀ (P u) (starts u) e i (j + 1))
        verChainStepLoop b t₀ π P starts u e i (j + 1) k next (hit || isHit) r.2.2.2

/-- Walk all remaining WOTS chains `idx .. idx + rem - 1`, filling `ends`. -/
noncomputable def verChainLoop (b : Fin (H + 1)) {n m : ℕ}
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (u : Fin n) (e : Idx) (x : List ℕ) (vals : Fin V → Word) :
    ℕ → ℕ → (Fin V → Word) → Bool →
      OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z) →
      QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U
        ((Fin V → Word) × Bool × OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z))
  | _, 0, ends, hit, log => IFreeM.pure ⟨rfl, (ends, hit, log)⟩
  | idx, rem + 1, ends, hit, log =>
      if hidx : idx < V then
        let fi : Fin V := ⟨idx, hidx⟩
        let d := x.getD idx 0
        (verChainStepLoop (m := m) b t₀ π P starts u e fi d (3 - d) (vals fi) hit log).bind fun r ↦
          verChainLoop b t₀ π P starts u e x vals (idx + 1) rem
            (Function.update ends fi r.1) r.2.1 r.2.2
      else IFreeM.pure ⟨rfl, (ends, hit, log)⟩

open scoped Classical in
/-- Climb `rem` Merkle levels from height `z`, flagging any 1-block `TREE` second preimage on an
active node or preimage of a surrogate sibling node. -/
noncomputable def verTreeLoop (b : Fin (H + 1)) {n m : ℕ}
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (u : Fin n) (e : Idx) (path : Fin H → Word) :
    ℕ → ℕ → Word → Bool → OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z) →
      QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U
        (Word × Bool × OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z))
  | _, 0, cur, hit, log => IFreeM.pure ⟨rfl, (cur, hit, log)⟩
  | z, rem + 1, cur, hit, log =>
      if hz : z < H then
        let φ₀ := spongePerm t₀ π
        let sib := path ⟨z, hz⟩
        let idx := e.val / 2 ^ z
        let j := idx / 2
        let lr := if idx % 2 = 0 then (cur, sib) else (sib, cur)
        let bs := blocks (treeInput (P u) (z + 1) j (lr.1.toList ++ lr.2.toList))
        (logSpongeHash (m := m) π log bs).bind fun r ↦
          let next := xmssOut r.1
          let isHit := decide (
            ((IsActiveNode b (z + 1) j ∧
              lr ≠ (nodeVal b φ₀ (P u) (starts u) (surr u) z (2 * j),
                    nodeVal b φ₀ (P u) (starts u) (surr u) z (2 * j + 1))) ∨
             IsSurrogateNode b (z + 1) j) ∧
            next = nodeVal b φ₀ (P u) (starts u) (surr u) (z + 1) j)
          verTreeLoop b t₀ π P starts surr u e path (z + 1) rem next (hit || isHit) r.2.2.2
      else IFreeM.pure ⟨rfl, (cur, hit, log)⟩

open scoped Classical in
/-- Classical `KeepUpd`-read verification suffix returning `(hit, log)` (≤ 286 blocks = 858 reads). -/
noncomputable def verSuffixLog (b : Fin (H + 1)) {n m : ℕ}
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word) (o : Output n) :
    QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U
      (Bool × OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z)) :=
  let φ₀ := spongePerm t₀ π
  let u := o.1.1
  let msg := o.1.2.1
  let sig := o.1.2.2
  let tlog := o.2
  let e := sigIdx sig
  let R := sigRand sig
  let rt := rootVal b φ₀ (P u) (starts u) (surr u)
  let bsDig := blocks (digitsInput R.toList (P u).toList rt.toList msg.toList e.val)
  (logSpongeHash (m := m) π [] bsDig).bind fun r1 ↦
    let hDig := xmssOut r1.1
    let x := digitsOfWord hDig
    let digHit := decide (NoTargetIndexReused u tlog ∧
      ∃ entry ∈ tlog, entry.1.1 = u ∧ entry.1.2.1 = e ∧
        ∃ sig_s, entry.2 = some sig_s ∧
          (msg, R) ≠ (entry.1.2.2, sigRand sig_s) ∧
          hDig = wordOfDigits (recoverDigits t₀ π P starts u e sig_s))
    (verChainLoop (m := m) b t₀ π P starts u e x (sigVals sig) 0 V
      (fun _ ↦ Vector.replicate N 0) digHit r1.2.2.2).bind fun r2 ↦
      let ends := r2.1
      let bsPk := blocks (wotsPkInput (P u) e.val (endsBytes ends))
      (logSpongeHash (m := m) π r2.2.2 bsPk).bind fun r3 ↦
        let leaf := xmssOut r3.1
        let leafHit := decide (
          ((e.val < 2 ^ b.val ∧ ends ≠ (fun i ↦ chainVal φ₀ (P u) (starts u) e i 3)) ∨
           (b.val = 0 ∧ e.val = 1)) ∧
          leaf = nodeVal b φ₀ (P u) (starts u) (surr u) 0 e.val)
        (verTreeLoop (m := m) b t₀ π P starts surr u e (sigPath sig) 0 H leaf
          (r2.2.1 || leafHit) r3.2.2.2).bind fun r4 ↦
          IFreeM.pure ⟨rfl, (r4.2.1, r4.2.2)⟩

/-- Verification suffix projecting `(hit, log)` down to `hit : Bool`. -/
noncomputable def verSuffix (b : Fin (H + 1)) {n m : ℕ}
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word) (o : Output n) :
    QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U Bool :=
  (verSuffixLog (m := m) b t₀ π P starts surr o).bind fun p ↦ IFreeM.pure ⟨rfl, p.1⟩

/-- Pure deterministic predicate corresponding to `verChainStepLoop` on triple `t`. -/
noncomputable def verChainStepPred (b : Fin (H + 1)) {n : ℕ}
    (t₀ t : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (u : Fin n) (e : Idx) (i : Fin V) :
    ℕ → ℕ → Word → Bool → Word × Bool
  | _, 0, cur, hit => (cur, hit)
  | j, k + 1, cur, hit =>
      let φ₀ := spongePerm t₀ π
      let φ := spongePerm t π
      let next := chainStep φ (P u) e.val i.val j cur
      let isHit := decide (e.val < 2 ^ b.val ∧ j < 3 ∧
        cur ≠ chainVal φ₀ (P u) (starts u) e i j ∧
        next = chainVal φ₀ (P u) (starts u) e i (j + 1))
      verChainStepPred b t₀ t π P starts u e i (j + 1) k next (hit || isHit)

/-- Pure deterministic predicate corresponding to `verChainLoop` on triple `t`. -/
noncomputable def verChainPred (b : Fin (H + 1)) {n : ℕ}
    (t₀ t : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (u : Fin n) (e : Idx) (x : List ℕ) (vals : Fin V → Word) :
    ℕ → ℕ → (Fin V → Word) → Bool → (Fin V → Word) × Bool
  | _, 0, ends, hit => (ends, hit)
  | idx, rem + 1, ends, hit =>
      if hidx : idx < V then
        let fi : Fin V := ⟨idx, hidx⟩
        let d := x.getD idx 0
        let r := verChainStepPred b t₀ t π P starts u e fi d (3 - d) (vals fi) hit
        verChainPred b t₀ t π P starts u e x vals (idx + 1) rem (Function.update ends fi r.1) r.2
      else (ends, hit)

open scoped Classical in
/-- Pure deterministic predicate corresponding to `verTreeLoop` on triple `t`. -/
noncomputable def verTreePred (b : Fin (H + 1)) {n : ℕ}
    (t₀ t : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (u : Fin n) (e : Idx) (path : Fin H → Word) :
    ℕ → ℕ → Word → Bool → Word × Bool
  | _, 0, cur, hit => (cur, hit)
  | z, rem + 1, cur, hit =>
      if hz : z < H then
        let φ₀ := spongePerm t₀ π
        let φ := spongePerm t π
        let sib := path ⟨z, hz⟩
        let idx := e.val / 2 ^ z
        let j := idx / 2
        let lr := if idx % 2 = 0 then (cur, sib) else (sib, cur)
        let next := H160 φ (treeInput (P u) (z + 1) j (lr.1.toList ++ lr.2.toList))
        let isHit := decide (
          ((IsActiveNode b (z + 1) j ∧
            lr ≠ (nodeVal b φ₀ (P u) (starts u) (surr u) z (2 * j),
                  nodeVal b φ₀ (P u) (starts u) (surr u) z (2 * j + 1))) ∨
           IsSurrogateNode b (z + 1) j) ∧
          next = nodeVal b φ₀ (P u) (starts u) (surr u) (z + 1) j)
        verTreePred b t₀ t π P starts surr u e path (z + 1) rem next (hit || isHit)
      else (cur, hit)

open scoped Classical in
/-- Pure deterministic predicate computed by `verSuffix` on triple `t`. -/
noncomputable def verPred (b : Fin (H + 1)) {n : ℕ} (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (t : Triple QuantumBridge.X QuantumBridge.Z) (o : Output n) : Bool :=
  let φ₀ := spongePerm t₀ π
  let φ := spongePerm t π
  let u := o.1.1
  let msg := o.1.2.1
  let sig := o.1.2.2
  let tlog := o.2
  let e := sigIdx sig
  let R := sigRand sig
  let rt := rootVal b φ₀ (P u) (starts u) (surr u)
  let hDig := H160 φ (digitsInput R.toList (P u).toList rt.toList msg.toList e.val)
  let x := digitsOfWord hDig
  let digHit := decide (NoTargetIndexReused u tlog ∧
    ∃ entry ∈ tlog, entry.1.1 = u ∧ entry.1.2.1 = e ∧
      ∃ sig_s, entry.2 = some sig_s ∧
        (msg, R) ≠ (entry.1.2.2, sigRand sig_s) ∧
        hDig = wordOfDigits (recoverDigits t₀ π P starts u e sig_s))
  let r2 := verChainPred b t₀ t π P starts u e x (sigVals sig) 0 V (fun _ ↦ Vector.replicate N 0) digHit
  let ends := r2.1
  let leaf := H160 φ (wotsPkInput (P u) e.val (endsBytes ends))
  let leafHit := decide (
    ((e.val < 2 ^ b.val ∧ ends ≠ (fun i ↦ chainVal φ₀ (P u) (starts u) e i 3)) ∨
     (b.val = 0 ∧ e.val = 1)) ∧
    leaf = nodeVal b φ₀ (P u) (starts u) (surr u) 0 e.val)
  (verTreePred b t₀ t π P starts surr u e (sigPath sig) 0 H leaf (r2.2 || leafHit)).2

/-! ### `OnlyPorts` and `IsChargeBound` for `verSuffixLog` and `verSuffix` -/

theorem onlyPorts_verChainStepLoop (b : Fin (H + 1)) {n m : ℕ}
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (u : Fin n) (e : Idx) (i : Fin V) :
    ∀ (j k : ℕ) (cur : Word) (hit : Bool) (log : OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z)),
      OnlyPorts (KeepReadOnlyPort (X := QuantumBridge.X) (Z := QuantumBridge.Z) (m := m))
        (verChainStepLoop (m := m) b t₀ π P starts u e i j k cur hit log)
  | _, 0, _, _, _ => trivial
  | j, k + 1, _, _, log =>
      onlyPorts_qcomp_bind (onlyPorts_logSpongeHash π log _) fun r ↦
        onlyPorts_verChainStepLoop b t₀ π P starts u e i (j + 1) k _ _ r.2.2.2

theorem onlyPorts_verChainLoop (b : Fin (H + 1)) {n m : ℕ}
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (u : Fin n) (e : Idx) (x : List ℕ) (vals : Fin V → Word) :
    ∀ (idx rem : ℕ) (ends : Fin V → Word) (hit : Bool)
      (log : OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z)),
      OnlyPorts (KeepReadOnlyPort (X := QuantumBridge.X) (Z := QuantumBridge.Z) (m := m))
        (verChainLoop (m := m) b t₀ π P starts u e x vals idx rem ends hit log)
  | _, 0, _, _, _ => trivial
  | idx, rem + 1, ends, hit, log => by
      unfold verChainLoop
      by_cases hidx : idx < V
      · erw [dite_eq_left hidx]
        exact onlyPorts_qcomp_bind (onlyPorts_verChainStepLoop b t₀ π P starts u e ⟨idx, hidx⟩ _ _ _ _ _)
          fun r ↦ onlyPorts_verChainLoop b t₀ π P starts u e x vals (idx + 1) rem _ r.2.1 r.2.2
      · erw [dite_eq_right hidx]; trivial

theorem onlyPorts_verTreeLoop (b : Fin (H + 1)) {n m : ℕ}
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (u : Fin n) (e : Idx) (path : Fin H → Word) :
    ∀ (z rem : ℕ) (cur : Word) (hit : Bool)
      (log : OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z)),
      OnlyPorts (KeepReadOnlyPort (X := QuantumBridge.X) (Z := QuantumBridge.Z) (m := m))
        (verTreeLoop (m := m) b t₀ π P starts surr u e path z rem cur hit log)
  | _, 0, _, _, _ => trivial
  | z, rem + 1, cur, hit, log => by
      unfold verTreeLoop
      by_cases hz : z < H
      · erw [dite_eq_left hz]
        exact onlyPorts_qcomp_bind (onlyPorts_logSpongeHash π log _) fun r ↦
          onlyPorts_verTreeLoop b t₀ π P starts surr u e path (z + 1) rem _ _ r.2.2.2
      · erw [dite_eq_right hz]; trivial

theorem onlyPorts_verSuffixLog (b : Fin (H + 1)) {n m : ℕ}
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word) (o : Output n) :
    OnlyPorts (KeepReadOnlyPort (X := QuantumBridge.X) (Z := QuantumBridge.Z) (m := m))
      (verSuffixLog (m := m) b t₀ π P starts surr o) :=
  onlyPorts_qcomp_bind (onlyPorts_logSpongeHash π [] _) fun _ ↦
    onlyPorts_qcomp_bind (onlyPorts_verChainLoop b t₀ π P starts _ _ _ _ 0 V _ _ _) fun _ ↦
      onlyPorts_qcomp_bind (onlyPorts_logSpongeHash π _ _) fun _ ↦
        onlyPorts_qcomp_bind (onlyPorts_verTreeLoop b t₀ π P starts surr _ _ _ 0 H _ _ _) fun _ ↦ trivial

theorem onlyPorts_verSuffix (b : Fin (H + 1)) {n m : ℕ}
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word) (o : Output n) :
    OnlyPorts (NoProgPort (X := QuantumBridge.X) (Z := QuantumBridge.Z) (m := m))
      (verSuffix (m := m) b t₀ π P starts surr o) :=
  onlyPorts_mono
    (fun i hi ↦ by
      cases i with
      | inr _ => exact hi.elim
      | inl i1 =>
          cases i1 with
          | inr _ => exact hi.elim
          | inl i2 =>
              cases i2 with
              | inr _ => exact hi.elim
              | inl i3 =>
                  cases i3 with
                  | inl _ => exact hi.elim
                  | inr _ => exact trivial)
    (onlyPorts_qcomp_bind (onlyPorts_verSuffixLog b t₀ π P starts surr o) fun _ ↦ trivial)

theorem isChargeBound_verChainStepLoop (b : Fin (H + 1)) {n m : ℕ}
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (u : Fin n) (e : Idx) (i : Fin V) :
    ∀ (j k : ℕ) (cur : Word) (hit : Bool) (log : OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z)),
      IFreeM.IsChargeBound (verChainStepLoop (m := m) b t₀ π P starts u e i j k cur hit log)
        (portCharge fun _ ↦ 1) (3 * k)
  | _, 0, _, _, _ => IFreeM.isChargeBound_pure _ _
  | j, k + 1, cur, hit, log => by
      unfold verChainStepLoop
      have hlen : (blocks (chainInput (P u) e.val i.val j cur.toList)).length = 1 :=
        blocks_chain_length (P u) e.val i.val j Vector.length_toList
      refine (FreeM₂.isChargeBound_bind (isChargeBound_logSpongeHash π log _) fun r ↦
        isChargeBound_verChainStepLoop b t₀ π P starts u e i (j + 1) k _ _ r.2.2.2).mono ?_
      rw [hlen]; omega

theorem isChargeBound_verChainLoop (b : Fin (H + 1)) {n m : ℕ}
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (u : Fin n) (e : Idx) (x : List ℕ) (vals : Fin V → Word) :
    ∀ (idx rem : ℕ) (ends : Fin V → Word) (hit : Bool)
      (log : OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z)),
      IFreeM.IsChargeBound (verChainLoop (m := m) b t₀ π P starts u e x vals idx rem ends hit log)
        (portCharge fun _ ↦ 1) (9 * rem)
  | _, 0, _, _, _ => IFreeM.isChargeBound_pure _ _
  | idx, rem + 1, ends, hit, log => by
      unfold verChainLoop
      by_cases hidx : idx < V
      · erw [dite_eq_left hidx]
        refine (FreeM₂.isChargeBound_bind
          (isChargeBound_verChainStepLoop b t₀ π P starts u e ⟨idx, hidx⟩ (x.getD idx 0) (3 - x.getD idx 0) _ hit log)
          fun r ↦ isChargeBound_verChainLoop b t₀ π P starts u e x vals (idx + 1) rem _ r.2.1 r.2.2).mono ?_
        omega
      · erw [dite_eq_right hidx]; exact IFreeM.isChargeBound_pure _ _

theorem isChargeBound_verTreeLoop (b : Fin (H + 1)) {n m : ℕ}
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (u : Fin n) (e : Idx) (path : Fin H → Word) :
    ∀ (z rem : ℕ) (cur : Word) (hit : Bool)
      (log : OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z)),
      IFreeM.IsChargeBound (verTreeLoop (m := m) b t₀ π P starts surr u e path z rem cur hit log)
        (portCharge fun _ ↦ 1) (3 * rem)
  | _, 0, _, _, _ => IFreeM.isChargeBound_pure _ _
  | z, rem + 1, cur, hit, log => by
      unfold verTreeLoop
      by_cases hz : z < H
      · erw [dite_eq_left hz]
        have hlr : ∀ a c : Word, (a.toList ++ c.toList).length = 2 * N := fun a c ↦ by
          rw [List.length_append, Vector.length_toList, Vector.length_toList]; omega
        have hlen : (blocks (treeInput (P u) (z + 1) (e.val / 2 ^ z / 2)
            ((if e.val / 2 ^ z % 2 = 0 then (cur, path ⟨z, hz⟩) else (path ⟨z, hz⟩, cur)).1.toList ++
             (if e.val / 2 ^ z % 2 = 0 then (cur, path ⟨z, hz⟩) else (path ⟨z, hz⟩, cur)).2.toList))).length = 1 :=
          blocks_tree_length (P u) (z + 1) _ (hlr _ _)
        refine (FreeM₂.isChargeBound_bind (isChargeBound_logSpongeHash π log _) fun r ↦
          isChargeBound_verTreeLoop b t₀ π P starts surr u e path (z + 1) rem _ _ r.2.2.2).mono ?_
        rw [hlen]; omega
      · erw [dite_eq_right hz]; exact IFreeM.isChargeBound_pure _ _

theorem isChargeBound_verSuffixLog (b : Fin (H + 1)) {n m : ℕ}
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word) (o : Output n) :
    IFreeM.IsChargeBound (verSuffixLog (m := m) b t₀ π P starts surr o) (portCharge fun _ ↦ 1) verReads := by
  dsimp only [verSuffixLog]
  have hdig : (blocks (digitsInput (sigRand o.1.2.2).toList (P o.1.1).toList
      (rootVal b (spongePerm t₀ π) (P o.1.1) (starts o.1.1) (surr o.1.1)).toList o.1.2.1.toList (sigIdx o.1.2.2).val)).length = 1 :=
    blocks_digits_length Vector.length_toList Vector.length_toList
      Vector.length_toList Vector.length_toList (sigIdx o.1.2.2).val
  have hpk : ∀ ends : Fin V → Word, (blocks (wotsPkInput (P o.1.1) (sigIdx o.1.2.2).val (endsBytes ends))).length = 13 :=
    fun ends ↦ blocks_wotsPk_length (P o.1.1) (sigIdx o.1.2.2).val (wordsBytes_length ends)
  refine (FreeM₂.isChargeBound_bind (isChargeBound_logSpongeHash π [] _) fun r1 ↦
    FreeM₂.isChargeBound_bind (isChargeBound_verChainLoop b t₀ π P starts _ _ _ _ 0 V _ _ r1.2.2.2) fun r2 ↦
      (FreeM₂.isChargeBound_bind
        ((isChargeBound_logSpongeHash π r2.2.2 _).mono (by rw [hpk r2.1] : 3 * _ ≤ 3 * 13)) fun r3 ↦
        (FreeM₂.isChargeBound_bind (isChargeBound_verTreeLoop b t₀ π P starts surr _ _ _ 0 H _ _ r3.2.2.2) fun _ ↦
          IFreeM.isChargeBound_pure _ 0).mono (by omega : 3 * H + 0 ≤ 3 * H)).mono
        (le_rfl : 3 * 13 + 3 * H ≤ 3 * 13 + 3 * H)).mono ?_
  rw [hdig]
  simp only [verReads, verBlocks]; omega

/-! ### `DetOn` for `verSuffixLog` and `verSuffix`, and classification completeness -/

private theorem detOn_verChainStepLoop (b : Fin (H + 1)) {n m : ℕ}
    (t₀ t : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (u : Fin n) (e : Idx) (i : Fin V) :
    ∀ (j k : ℕ) (cur : Word) (hit : Bool) (log : OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z)),
      ∃ log', DetOn (m := m) t m0 (verChainStepLoop (m := m) b t₀ π P starts u e i j k cur hit log)
        ((verChainStepPred b t₀ t π P starts u e i j k cur hit).1,
         (verChainStepPred b t₀ t π P starts u e i j k cur hit).2, log')
  | _, 0, _, _, log => ⟨log, detOn_pure t m0 _⟩
  | j, k + 1, cur, hit, log => by
      unfold verChainStepLoop verChainStepPred
      obtain ⟨log', hih⟩ := detOn_verChainStepLoop (m := m) b t₀ t π P starts u e i (j + 1) k
        (chainStep (spongePerm t π) (P u) e.val i.val j cur) _
        (detLogAbsorb π t (0, 0) log (blocks (chainInput (P u) e.val i.val j cur.toList)))
      exact ⟨log', detOn_bind (detOn_logSpongeHash π t log _) hih⟩

private theorem detOn_verChainLoop (b : Fin (H + 1)) {n m : ℕ}
    (t₀ t : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (u : Fin n) (e : Idx) (x : List ℕ) (vals : Fin V → Word) :
    ∀ (idx rem : ℕ) (ends : Fin V → Word) (hit : Bool)
      (log : OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z)),
      ∃ log', DetOn (m := m) t m0 (verChainLoop (m := m) b t₀ π P starts u e x vals idx rem ends hit log)
        ((verChainPred b t₀ t π P starts u e x vals idx rem ends hit).1,
         (verChainPred b t₀ t π P starts u e x vals idx rem ends hit).2, log')
  | _, 0, _, _, log => ⟨log, detOn_pure t m0 _⟩
  | idx, rem + 1, ends, hit, log => by
      unfold verChainLoop verChainPred
      by_cases hidx : idx < V
      · rw [dite_eq_left hidx]; erw [dite_eq_left hidx]
        obtain ⟨log1, h1⟩ := detOn_verChainStepLoop (m := m) b t₀ t π P starts u e ⟨idx, hidx⟩
          (x.getD idx 0) (3 - x.getD idx 0) (vals ⟨idx, hidx⟩) hit log
        obtain ⟨log2, h2⟩ := detOn_verChainLoop (m := m) b t₀ t π P starts u e x vals
          (idx + 1) rem _ _ log1
        exact ⟨log2, detOn_bind h1 h2⟩
      · rw [dite_eq_right hidx]; erw [dite_eq_right hidx]
        exact ⟨log, detOn_pure t m0 _⟩

private theorem detOn_verTreeLoop (b : Fin (H + 1)) {n m : ℕ}
    (t₀ t : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (u : Fin n) (e : Idx) (path : Fin H → Word) :
    ∀ (z rem : ℕ) (cur : Word) (hit : Bool)
      (log : OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z)),
      ∃ log', DetOn (m := m) t m0 (verTreeLoop (m := m) b t₀ π P starts surr u e path z rem cur hit log)
        ((verTreePred b t₀ t π P starts surr u e path z rem cur hit).1,
         (verTreePred b t₀ t π P starts surr u e path z rem cur hit).2, log')
  | _, 0, _, _, log => ⟨log, detOn_pure t m0 _⟩
  | z, rem + 1, cur, hit, log => by
      unfold verTreeLoop verTreePred
      by_cases hz : z < H
      · rw [dite_eq_left hz]; erw [dite_eq_left hz]
        obtain ⟨log', hih⟩ := detOn_verTreeLoop (m := m) b t₀ t π P starts surr u e path (z + 1) rem _ _
          (detLogAbsorb π t (0, 0) log _)
        exact ⟨log', detOn_bind (detOn_logSpongeHash π t log _) hih⟩
      · rw [dite_eq_right hz]; erw [dite_eq_right hz]
        exact ⟨log, detOn_pure t m0 _⟩

open scoped Classical in
theorem detOn_verSuffix (b : Fin (H + 1)) {n m : ℕ} (t₀ t : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word) (o : Output n) :
    DetOn (m := m) t m0 (verSuffix (m := m) b t₀ π P starts surr o)
      (verPred b t₀ π P starts surr t o) := by
  let φ₀ := spongePerm t₀ π
  let φ := spongePerm t π
  let u := o.1.1
  let msg := o.1.2.1
  let sig := o.1.2.2
  let e := sigIdx sig
  let R := sigRand sig
  let rt := rootVal b φ₀ (P u) (starts u) (surr u)
  let bsDig := blocks (digitsInput R.toList (P u).toList rt.toList msg.toList e.val)
  let hDig := H160 φ (digitsInput R.toList (P u).toList rt.toList msg.toList e.val)
  let x := digitsOfWord hDig
  let digHit := decide (NoTargetIndexReused u o.2 ∧
    ∃ entry ∈ o.2, entry.1.1 = u ∧ entry.1.2.1 = e ∧
      ∃ sig_s, entry.2 = some sig_s ∧
        (msg, R) ≠ (entry.1.2.2, sigRand sig_s) ∧
        hDig = wordOfDigits (recoverDigits t₀ π P starts u e sig_s))
  let log1 := detLogAbsorb π t (0, 0) [] bsDig
  obtain ⟨log2, h2⟩ := detOn_verChainLoop (m := m) b t₀ t π P starts u e x (sigVals sig)
    0 V (fun _ ↦ Vector.replicate N 0) digHit log1
  let r2 := verChainPred b t₀ t π P starts u e x (sigVals sig) 0 V (fun _ ↦ Vector.replicate N 0) digHit
  let bsPk := blocks (wotsPkInput (P u) e.val (endsBytes r2.1))
  let leaf := H160 φ (wotsPkInput (P u) e.val (endsBytes r2.1))
  let leafHit := decide (
    ((e.val < 2 ^ b.val ∧ r2.1 ≠ (fun i ↦ chainVal φ₀ (P u) (starts u) e i 3)) ∨
     (b.val = 0 ∧ e.val = 1)) ∧
    leaf = nodeVal b φ₀ (P u) (starts u) (surr u) 0 e.val)
  let log3 := detLogAbsorb π t (0, 0) log2 bsPk
  obtain ⟨log4, h4⟩ := detOn_verTreeLoop (m := m) b t₀ t π P starts surr u e (sigPath sig)
    0 H leaf (r2.2 || leafHit) log3
  have hlog : DetOn (m := m) t m0 (verSuffixLog (m := m) b t₀ π P starts surr o)
      (verPred b t₀ π P starts surr t o, log4) :=
    detOn_bind (detOn_logSpongeHash π t [] bsDig)
      (detOn_bind h2
        (detOn_bind (detOn_logSpongeHash π t log2 bsPk)
          (detOn_bind h4 (detOn_pure t m0 _))))
  exact detOn_bind hlog (detOn_pure t m0 _)

/-! ### Completeness: winning forgery without `UnopenedChainHit` forces `verPred = true` -/

private theorem verChainStepPred_spec (b : Fin (H + 1)) {n : ℕ}
    (t₀ t : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (u : Fin n) (e : Idx) (i : Fin V) :
    ∀ (k j : ℕ) (cur : Word) (hit : Bool),
      (verChainStepPred b t₀ t π P starts u e i j k cur hit).1 =
        walkChain (spongePerm t π) (P u) e.val i.val j k cur ∧
      ((hit = true → (verChainStepPred b t₀ t π P starts u e i j k cur hit).2 = true) ∧
       (e.val < 2 ^ b.val → ∀ s : ℕ, s < k → j + s < 3 →
         let w := walkChain (spongePerm t π) (P u) e.val i.val j s cur
         w ≠ chainVal (spongePerm t₀ π) (P u) (starts u) e i (j + s) →
         chainStep (spongePerm t π) (P u) e.val i.val (j + s) w =
           chainVal (spongePerm t₀ π) (P u) (starts u) e i (j + s + 1) →
         (verChainStepPred b t₀ t π P starts u e i j k cur hit).2 = true))
  | 0, _, _, _ => ⟨rfl, ⟨fun h ↦ h, fun _ _ hs ↦ by omega⟩⟩
  | k + 1, j, cur, hit => by
      unfold verChainStepPred
      set next := chainStep (spongePerm t π) (P u) e.val i.val j cur
      obtain ⟨hval, hmono, hhit⟩ := verChainStepPred_spec b t₀ t π P starts u e i k (j + 1) next _
      refine ⟨?_, ⟨fun hh ↦ hmono (by simp [hh]), fun he s hs hjs hne hstep ↦ ?_⟩⟩
      · rw [hval]
        have h1 := walkChain_add (spongePerm t π) (P u) e.val i.val j 1 k cur
        rw [Nat.add_comm 1 k] at h1
        exact h1.symm
      · cases s with
        | zero =>
            apply hmono
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            exact Or.inr ⟨he, hjs, hne, hstep⟩
        | succ s' =>
            have hw : walkChain (spongePerm t π) (P u) e.val i.val (j + 1) s' next =
                walkChain (spongePerm t π) (P u) e.val i.val j (s' + 1) cur := by
              have h1 := walkChain_add (spongePerm t π) (P u) e.val i.val j 1 s' cur
              rw [Nat.add_comm 1 s'] at h1
              exact h1.symm
            have hjs' : j + 1 + s' = j + (s' + 1) := by omega
            have hne' : walkChain (spongePerm t π) (P u) e.val i.val (j + 1) s' next ≠
                chainVal (spongePerm t₀ π) (P u) (starts u) e i (j + 1 + s') := by
              rw [hw, hjs']; exact hne
            have hstep' : chainStep (spongePerm t π) (P u) e.val i.val (j + 1 + s')
                (walkChain (spongePerm t π) (P u) e.val i.val (j + 1) s' next) =
                chainVal (spongePerm t₀ π) (P u) (starts u) e i (j + 1 + s' + 1) := by
              rw [hw, hjs']; exact hstep
            exact hhit he s' (by omega) (by omega) hne' hstep'

private theorem verChainPred_spec (b : Fin (H + 1)) {n : ℕ}
    (t₀ t : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (u : Fin n) (e : Idx) (x : List ℕ) (vals : Fin V → Word) :
    ∀ (rem idx : ℕ), idx + rem = V → ∀ (ends : Fin V → Word) (hit : Bool),
      (∀ i : Fin V, idx ≤ i.val →
        (verChainPred b t₀ t π P starts u e x vals idx rem ends hit).1 i =
          walkChain (spongePerm t π) (P u) e.val i.val (x.getD i.val 0) (3 - x.getD i.val 0) (vals i)) ∧
      (∀ i : Fin V, i.val < idx →
        (verChainPred b t₀ t π P starts u e x vals idx rem ends hit).1 i = ends i) ∧
      (hit = true → (verChainPred b t₀ t π P starts u e x vals idx rem ends hit).2 = true) ∧
      (e.val < 2 ^ b.val → ∀ (i : Fin V) (j : Fin 3), idx ≤ i.val → x.getD i.val 0 ≤ j.val →
        let w := walkChain (spongePerm t π) (P u) e.val i.val (x.getD i.val 0) (j.val - x.getD i.val 0) (vals i)
        w ≠ chainVal (spongePerm t₀ π) (P u) (starts u) e i j.val →
        chainStep (spongePerm t π) (P u) e.val i.val j.val w =
          chainVal (spongePerm t₀ π) (P u) (starts u) e i (j.val + 1) →
        (verChainPred b t₀ t π P starts u e x vals idx rem ends hit).2 = true)
  | 0, idx, hsum, _, _ => ⟨fun i hi ↦ by omega, fun _ _ ↦ rfl, fun h ↦ h, fun _ i _ hi ↦ by omega⟩
  | rem + 1, idx, hsum, ends, hit => by
      unfold verChainPred
      have hidx : idx < V := by omega
      rw [dite_eq_left hidx]
      let fi : Fin V := ⟨idx, hidx⟩
      let d := x.getD idx 0
      obtain ⟨hstep_val, hstep_mono, hstep_hit⟩ :=
        verChainStepPred_spec b t₀ t π P starts u e fi (3 - d) d (vals fi) hit
      obtain ⟨hge, hlt, hmono, hhit⟩ :=
        verChainPred_spec b t₀ t π P starts u e x vals rem (idx + 1) (by omega)
          (Function.update ends fi (verChainStepPred b t₀ t π P starts u e fi d (3 - d) (vals fi) hit).1)
          (verChainStepPred b t₀ t π P starts u e fi d (3 - d) (vals fi) hit).2
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun hh ↦ hmono (hstep_mono hh), fun he i j hi hle hne hst ↦ ?_⟩
      · by_cases heq : i.val = idx
        · have hfi : i = fi := Fin.ext heq
          subst hfi
          have hfi_lt : fi.val < idx + 1 := by simp [fi]
          rw [hlt fi hfi_lt, Function.update_self, hstep_val]
        · exact hge i (by omega)
      · rw [hlt i (by omega), Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; simp [fi] at this; omega)]
      · by_cases heq : i.val = idx
        · have hfi : i = fi := Fin.ext heq
          subst hfi
          apply hmono
          have hfi_val : fi.val = idx := rfl
          have hs : j.val - d < 3 - d := by
            have hj3 : j.val < 3 := j.isLt
            simp only [d, ← hfi_val] at hle ⊢; omega
          have hjs : d + (j.val - d) = j.val := by
            simp only [d, ← hfi_val] at hle ⊢; omega
          have hle_d : d ≤ j.val := by simpa only [d, hfi_val] using hle
          refine hstep_hit he (j.val - d) hs (by omega) ?_ ?_
          · simpa only [hjs, d, hfi_val] using hne
          · simpa only [hjs, d, hfi_val] using hst
        · exact hhit he i j (by omega) hle hne hst

open scoped Classical in
private theorem verTreePred_spec (b : Fin (H + 1)) {n : ℕ}
    (t₀ t : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (u : Fin n) (e : Idx) (path : Fin H → Word) (leaf : Word) :
    ∀ (rem z : ℕ), z + rem = H → ∀ (hit : Bool),
      let cur := climbWord (spongePerm t π) (P u) leaf e
        (fun k ↦ if h : k < H then path ⟨k, h⟩ else Vector.replicate N 0) z
      (hit = true → (verTreePred b t₀ t π P starts surr u e path z rem cur hit).2 = true) ∧
      (∀ z' : Fin H, z ≤ z'.val →
        let j := e.val / 2 ^ (z'.val + 1)
        let cur' := climbWord (spongePerm t π) (P u) leaf e
          (fun k ↦ if h : k < H then path ⟨k, h⟩ else Vector.replicate N 0) z'.val
        let sib' := path z'
        let l := if e.val / 2 ^ z'.val % 2 = 0 then cur' else sib'
        let r := if e.val / 2 ^ z'.val % 2 = 0 then sib' else cur'
        ((IsActiveNode b (z'.val + 1) j ∧
          (l, r) ≠ (nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) z'.val (2 * j),
                    nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) z'.val (2 * j + 1))) ∨
         IsSurrogateNode b (z'.val + 1) j) →
        H160 (spongePerm t π) (treeInput (P u) (z'.val + 1) j (l.toList ++ r.toList)) =
          nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) (z'.val + 1) j →
        (verTreePred b t₀ t π P starts surr u e path z rem cur hit).2 = true)
  | 0, z, hsum, _ => ⟨fun h ↦ h, fun z' hz' ↦ by omega⟩
  | rem + 1, z, hsum, hit => by
      dsimp only
      unfold verTreePred
      have hz : z < H := by omega
      rw [dite_eq_left hz]
      dsimp only
      have hj_eq : e.val / 2 ^ z / 2 = e.val / 2 ^ (z + 1) := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
      have hnext_eq :
          H160 (spongePerm t π) (treeInput (P u) (z + 1) (e.val / 2 ^ z / 2)
            ((if e.val / 2 ^ z % 2 = 0 then (climbWord (spongePerm t π) (P u) leaf e
                (fun k ↦ if h : k < H then path ⟨k, h⟩ else Vector.replicate N 0) z, path ⟨z, hz⟩)
              else (path ⟨z, hz⟩, climbWord (spongePerm t π) (P u) leaf e
                (fun k ↦ if h : k < H then path ⟨k, h⟩ else Vector.replicate N 0) z)).1.toList ++
             (if e.val / 2 ^ z % 2 = 0 then (climbWord (spongePerm t π) (P u) leaf e
                (fun k ↦ if h : k < H then path ⟨k, h⟩ else Vector.replicate N 0) z, path ⟨z, hz⟩)
              else (path ⟨z, hz⟩, climbWord (spongePerm t π) (P u) leaf e
                (fun k ↦ if h : k < H then path ⟨k, h⟩ else Vector.replicate N 0) z)).2.toList)) =
          climbWord (spongePerm t π) (P u) leaf e
            (fun k ↦ if h : k < H then path ⟨k, h⟩ else Vector.replicate N 0) (z + 1) := by
        rw [climbWord_succ, dite_eq_left hz, hj_eq]
        split_ifs <;> rfl
      set cur := climbWord (spongePerm t π) (P u) leaf e
        (fun k ↦ if h : k < H then path ⟨k, h⟩ else Vector.replicate N 0) z
      set lr := if e.val / 2 ^ z % 2 = 0 then (cur, path ⟨z, hz⟩) else (path ⟨z, hz⟩, cur)
      have hnext_eq' : H160 (spongePerm t π) (treeInput (P u) (z + 1) (e.val / 2 ^ z / 2) (lr.1.toList ++ lr.2.toList)) =
          climbWord (spongePerm t π) (P u) leaf e
            (fun k ↦ if h : k < H then path ⟨k, h⟩ else Vector.replicate N 0) (z + 1) := hnext_eq
      change (hit = true → (verTreePred b t₀ t π P starts surr u e path (z + 1) rem
          (H160 (spongePerm t π) (treeInput (P u) (z + 1) (e.val / 2 ^ z / 2) (lr.1.toList ++ lr.2.toList))) _).2 = true) ∧ _
      rw [hnext_eq']
      obtain ⟨hmono, hhit⟩ := verTreePred_spec b t₀ t π P starts surr u e path leaf rem (z + 1) (by omega) _
      refine ⟨fun hh ↦ hmono (by simp [hh]), fun z' hz' hcond hstep ↦ ?_⟩
      by_cases heq : z'.val = z
      · have hfz : z' = ⟨z, hz⟩ := Fin.ext heq
        subst hfz
        apply hmono
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        right
        rw [hj_eq]
        refine ⟨?_, ?_⟩
        · rcases hcond with ⟨hact, hne⟩ | hsurr
          · left; refine ⟨hact, ?_⟩
            dsimp only [lr]; split_ifs at hne ⊢ <;> exact hne
          · exact Or.inr hsurr
        · rw [← hnext_eq', hj_eq]
          dsimp only [lr]; split_ifs at hstep ⊢ <;> exact hstep
      · exact hhit z' (by omega) hcond hstep

open scoped Classical in
/-- Every valid, fresh, no-reuse strong forgery on a `t` consistent with `treeHw` (under
`DistinctChains`) that is NOT an `UnopenedChainHit` is caught by `verPred` (`verPred = true`). -/
theorem verPred_eq_true_of_win_not_unopened (b : Fin (H + 1)) {n : ℕ}
    {t₀ t : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {P : Fin n → Word} {starts : Fin n → Idx → Fin V → Word}
    {surr : Fin n → Fin H → Word} {R0 : Fin n → Idx → Msg → Word}
    (hc : Consistent (treeHw b π P starts surr t₀) t)
    (hDC : DistinctChains b (spongePerm t₀ π) P starts)
    (o : Output n)
    (hlog : ∀ entry ∈ o.2, entry.2 =
      (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t π))).sign entry.1.1 entry.1.2)
    (hwin : Wins (detachedHonest b n (P, starts, surr, R0) (spongeViewInv (spongePerm t π))) o)
    (hnoU : ¬UnopenedChainHit b (spongePerm t π) (P, starts, surr, R0) o) :
    verPred b t₀ π P starts surr t o = true := by
  set φ₀ := spongePerm t₀ π
  set φ := spongePerm t π
  set σ := spongeViewInv φ
  have hφ_eq : spongeView σ = φ := spongeView_spongeViewInv φ
  have hvals := treeHw_vals_eq hc o.1.1
  have hchain_eq : ∀ e : Idx, e.val < 2 ^ b.val → ∀ i (j : Fin 4),
      chainVal φ (P o.1.1) (starts o.1.1) e i j.val = chainVal φ₀ (P o.1.1) (starts o.1.1) e i j.val :=
    hvals.1
  have hnode_eq : ∀ (z j : ℕ), IsActiveNode b z j ∨ IsSurrogateNode b z j →
      nodeVal b φ (P o.1.1) (starts o.1.1) (surr o.1.1) z j =
      nodeVal b φ₀ (P o.1.1) (starts o.1.1) (surr o.1.1) z j :=
    hvals.2
  have hleaf_eq : ∀ e : Idx, e.val < 2 ^ b.val →
      leafVal φ (P o.1.1) (starts o.1.1) e = leafVal φ₀ (P o.1.1) (starts o.1.1) e :=
    fun e he ↦ by
      have h0 := hnode_eq 0 e.val (Or.inl (Or.inl ⟨Nat.zero_le _, by simpa using he⟩))
      simp only [nodeVal_zero, he, ↓reduceDIte] at h0
      exact h0
  have hroot_eq : rootVal b φ (P o.1.1) (starts o.1.1) (surr o.1.1) =
      rootVal b φ₀ (P o.1.1) (starts o.1.1) (surr o.1.1) := by
    have hact_root : IsActiveNode b H 0 := by
      by_cases hbh : b.val = H
      · left; exact ⟨by omega, by simp [hbh]⟩
      · right; have := b.isLt; exact ⟨by omega, le_rfl, rfl⟩
    simpa [rootVal] using hnode_eq H 0 (Or.inl hact_root)
  have hcls := classify_detached_win b (P, starts, surr, R0) σ o hlog hwin
  rw [hφ_eq] at hcls
  unfold verPred
  dsimp only
  set u := o.1.1
  set msg := o.1.2.1
  set sig := o.1.2.2
  set e := sigIdx sig
  set R := sigRand sig
  set rt := rootVal b φ₀ (P u) (starts u) (surr u)
  set hDig := H160 φ (digitsInput R.toList (P u).toList rt.toList msg.toList e.val)
  set x := digitsOfWord hDig
  set digHit := decide (NoTargetIndexReused u o.2 ∧
    ∃ entry ∈ o.2, entry.1.1 = u ∧ entry.1.2.1 = e ∧
      ∃ sig_s, entry.2 = some sig_s ∧
        (msg, R) ≠ (entry.1.2.2, sigRand sig_s) ∧
        hDig = wordOfDigits (recoverDigits t₀ π P starts u e sig_s))
  obtain ⟨hch_ge, _, hch_mono, hch_hit⟩ :=
    verChainPred_spec b t₀ t π P starts u e x (sigVals sig) V 0 (by omega) (fun _ ↦ Vector.replicate N 0) digHit
  set r2 := verChainPred b t₀ t π P starts u e x (sigVals sig) 0 V (fun _ ↦ Vector.replicate N 0) digHit
  have hends_eq : r2.1 = verEnds b φ P starts surr o := by
    funext i
    rw [hch_ge i (Nat.zero_le _)]
    unfold verEnds verDigits
    dsimp only [u, msg, sig, e, R, rt, hDig, x]
    rw [hroot_eq]
  have hleaf_ver : H160 φ (wotsPkInput (P u) e.val (endsBytes r2.1)) = verLeaf b φ P starts surr o := by
    rw [hends_eq]; rfl
  set leaf := H160 φ (wotsPkInput (P u) e.val (endsBytes r2.1))
  set leafHit := decide (
    ((e.val < 2 ^ b.val ∧ r2.1 ≠ fun i ↦ chainVal φ₀ (P u) (starts u) e i 3) ∨
     (b.val = 0 ∧ e.val = 1)) ∧
    leaf = nodeVal b φ₀ (P u) (starts u) (surr u) 0 e.val)
  have hclimb_ver : ∀ k, climbWord φ (P u) leaf e
      (fun m ↦ if h : m < H then sigPath sig ⟨m, h⟩ else Vector.replicate N 0) k =
      verClimb b φ P starts surr o k := fun k ↦ by
    rw [show leaf = verLeaf b φ P starts surr o from hleaf_ver]; rfl
  obtain ⟨htree_mono, htree_hit⟩ :=
    verTreePred_spec b t₀ t π P starts surr u e (sigPath sig) leaf H 0 (by omega) (r2.2 || leafHit)
  rw [climbWord_zero] at htree_mono htree_hit
  change (verTreePred b t₀ t π P starts surr u e (sigPath sig) 0 H leaf (r2.2 || leafHit)).2 = true
  rcases hcls with htree | hleaf | hchain | hunop | hdig | hsurr
  · -- Case 1: TreeCollision
    obtain ⟨z, hact, hne_z, hstep_z⟩ := htree
    have hact' : IsActiveNode b (z.val + 1) (e.val / 2 ^ (z.val + 1)) := hact
    have hchild_l : IsActiveNode b z.val (2 * (e.val / 2 ^ (z.val + 1))) ∨
        IsSurrogateNode b z.val (2 * (e.val / 2 ^ (z.val + 1))) := by
      rcases hact' with ⟨hzb, hlt⟩ | ⟨hbz, _, hj0⟩
      · left; left
        have hpow : 2 ^ (b.val - z.val) = 2 * 2 ^ (b.val - (z.val + 1)) := by
          rw [← pow_succ', show b.val - (z.val + 1) + 1 = b.val - z.val by omega]
        exact ⟨by omega, by omega⟩
      · left
        by_cases hzb' : z.val ≤ b.val
        · left; rw [hj0]; exact ⟨hzb', by positivity⟩
        · right; rw [hj0]; exact ⟨by omega, by omega, rfl⟩
    have hchild_r : IsActiveNode b z.val (2 * (e.val / 2 ^ (z.val + 1)) + 1) ∨
        IsSurrogateNode b z.val (2 * (e.val / 2 ^ (z.val + 1)) + 1) := by
      rcases hact' with ⟨hzb, hlt⟩ | ⟨hbz, _, hj0⟩
      · left; left
        have hpow : 2 ^ (b.val - z.val) = 2 * 2 ^ (b.val - (z.val + 1)) := by
          rw [← pow_succ', show b.val - (z.val + 1) + 1 = b.val - z.val by omega]
        exact ⟨by omega, by omega⟩
      · right; rw [hj0]; exact ⟨by omega, z.isLt, rfl⟩
    have hn1 := hnode_eq z.val (2 * (e.val / 2 ^ (z.val + 1))) hchild_l
    have hn2 := hnode_eq z.val (2 * (e.val / 2 ^ (z.val + 1)) + 1) hchild_r
    have hn3 := hnode_eq (z.val + 1) (e.val / 2 ^ (z.val + 1)) (Or.inl hact')
    refine htree_hit z (Nat.zero_le _) ?_ ?_
    · left; refine ⟨hact', ?_⟩
      rw [hclimb_ver z.val, ← hn1, ← hn2]; exact hne_z
    · rw [hclimb_ver z.val, ← hn3]; exact hstep_z
  · -- Case 2: LeafCollision
    obtain ⟨he, hne_ends, hlf_eq⟩ := hleaf
    apply htree_mono
    simp only [leafHit, Bool.or_eq_true, decide_eq_true_eq]
    right
    refine ⟨Or.inl ⟨he, ?_⟩, ?_⟩
    · rw [hends_eq]
      intro hEq; apply hne_ends
      funext i; exact (congrFun hEq i).trans (hchain_eq e he i 3).symm
    · rw [nodeVal_zero, dite_eq_left he]
      rw [show leaf = verLeaf b φ P starts surr o from hleaf_ver, ← hleaf_eq e he]
      exact hlf_eq
  · -- Case 3: ChainCollision
    obtain ⟨he, i, j, hle, hne_w, hstep_w⟩ := hchain
    apply htree_mono
    simp only [Bool.or_eq_true]
    left
    have hdx : verDigits b φ P starts surr o = x := by
      unfold verDigits; dsimp only [u, msg, sig, e, R, rt, hDig, x]; rw [hroot_eq]
    rw [hdx] at hle hne_w hstep_w
    refine hch_hit he i j (Nat.zero_le _) hle ?_ ?_
    · rw [← hchain_eq e he i ⟨j.val, by omega⟩]; exact hne_w
    · rw [← hchain_eq e he i ⟨j.val + 1, by omega⟩]; exact hstep_w
  · -- Case 4: UnopenedChainHit (contradicts `hnoU`)
    exact absurd hunop hnoU
  · -- Case 5: DigitsCollision
    obtain ⟨entry, hmem, hu_e, he_e, sig_s, hsig_s, hne_mr, hH_eq⟩ := hdig
    apply htree_mono
    simp only [Bool.or_eq_true]
    left
    apply hch_mono
    simp only [digHit, decide_eq_true_eq]
    refine ⟨hwin.2.1, entry, hmem, hu_e, he_e, sig_s, hsig_s, hne_mr, ?_⟩
    have hsign_s : (detachedHonest b n (P, starts, surr, R0) σ).sign u (e, entry.1.2.2) = some sig_s := by
      have h1 := hlog entry hmem
      change entry.1.1 = u at hu_e
      change entry.1.2.1 = e at he_e
      rw [← hu_e, ← he_e]
      exact h1.symm.trans hsig_s
    obtain ⟨he, R_s, _, hsig_s_eq⟩ := detachedSign_eq_some b (P, starts, surr, R0) σ u e entry.1.2.2 hsign_s
    rw [hφ_eq] at hsig_s_eq
    have hsig_s_len : sig_s.length = SIG := by
      rw [hsig_s_eq]
      simp only [List.length_append, Spec.Calls.be_length, Vector.length_toList, wordsBytes_length, SIG]
    have hR_s_eq : sigRand sig_s = R_s := by
      apply Vector.ext; intro j hj
      have h1 := sigRand_toList hsig_s_len
      have h2 : (sig_s.drop 4).take N = R_s.toList := by
        rw [hsig_s_eq, List.append_assoc, List.append_assoc]
        have hbe : (be 4 e.val).length = 4 := Spec.Calls.be_length 4 e.val
        rw [List.drop_append_of_le_length (le_of_eq hbe.symm), List.drop_of_length_le (le_of_eq hbe),
          List.nil_append, List.take_append_of_le_length (by rw [Vector.length_toList]),
          List.take_of_length_le (by rw [Vector.length_toList])]
      have h3 := congrArg (fun l : Bytes ↦ l.getD j 0) (h1.trans h2)
      rw [List.getD_eq_getElem _ _ (by rw [Vector.length_toList]; exact hj),
        List.getD_eq_getElem _ _ (by rw [Vector.length_toList]; exact hj),
        Vector.getElem_toList, Vector.getElem_toList] at h3
      exact h3
    set h_s := H160 φ (digitsInput R_s.toList (P u).toList (rootVal b φ (P u) (starts u) (surr u)).toList entry.1.2.2.toList e.val)
    have hsig_asm : sig_s = assembleSig b t₀ π P starts surr u e R_s.toList (digitsOfWord h_s) := by
      rw [hsig_s_eq]
      unfold assembleSig
      have h1 : (fun i : Fin V ↦ chainVal φ (P u) (starts u) e i ((digitsOfWord h_s).getD i.val 0)) =
          fun i : Fin V ↦ chainVal φ₀ (P u) (starts u) e i ((digitsOfWord h_s).getD i.val 0) := by
        funext i
        exact hchain_eq e he i ⟨(digitsOfWord h_s).getD i.val 0, digitsOfWord_getD_lt _ i.isLt⟩
      have h2 : honestPath b φ (P u) (starts u) (surr u) e =
          honestPath b φ₀ (P u) (starts u) (surr u) e := by
        funext z
        have hmem_sib : IsActiveNode b z.val ((e.val / 2 ^ z.val).xor 1) ∨
            IsSurrogateNode b z.val ((e.val / 2 ^ z.val).xor 1) := by
          have hxor : ∀ q : ℕ, q.xor 1 = if q % 2 = 0 then q + 1 else q - 1 := fun q ↦ by
            apply Nat.eq_of_testBit_eq; intro k; change (_ ^^^ 1).testBit k = _; rw [Nat.testBit_xor]
            cases k with
            | zero =>
                simp only [Nat.testBit_zero, Nat.one_mod, decide_true, Bool.xor_true]
                split_ifs with hp
                · simp [show (q + 1) % 2 = 1 by omega, hp]
                · simp [show (q - 1) % 2 = 0 by omega, show q % 2 = 1 by omega]
            | succ k =>
                have h1' : (1 : ℕ).testBit (k + 1) = false := by rw [Nat.testBit_succ]; simp
                rw [h1', Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
                split_ifs with hp
                · rw [show (q + 1) / 2 = q / 2 by omega]
                · rw [show (q - 1) / 2 = q / 2 by omega]
          by_cases hzb : z.val < b.val
          · left; left; refine ⟨by omega, ?_⟩
            have hdiv : e.val / 2 ^ z.val < 2 ^ (b.val - z.val) := by
              rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (by omega)]
              exact he
            obtain ⟨m2, hm2⟩ : 2 ∣ 2 ^ (b.val - z.val) := dvd_pow_self 2 (by omega)
            rw [hm2] at hdiv ⊢
            generalize e.val / 2 ^ z.val = q at hdiv ⊢
            rw [hxor]
            split_ifs <;> omega
          · right
            have hdiv0 : e.val / 2 ^ z.val = 0 :=
              Nat.div_eq_of_lt (lt_of_lt_of_le he (Nat.pow_le_pow_right (by decide) (by omega)))
            rw [hdiv0, hxor]
            exact ⟨by omega, z.isLt, rfl⟩
        exact hnode_eq z.val ((e.val / 2 ^ z.val).xor 1) hmem_sib
      rw [h1, h2]
    have hrec := recoverDigits_assembleSig (surr := surr) hDC u e he R_s h_s
    rw [← hsig_asm] at hrec
    rw [hrec, wordOfDigits_digitsOfWord]
    dsimp only [hDig, h_s]
    rw [← hroot_eq, ← hR_s_eq]
    exact hH_eq
  · -- Case 6: SurrogateHit (pruned trees `b < H`)
    obtain ⟨_, z₀, hbz₀, hdiv1, hclimb_eq⟩ := hsurr
    cases hz0 : z₀.val with
    | zero =>
        have hb0 : b.val = 0 := by omega
        have he1 : e.val = 1 := by simpa [hz0] using hdiv1
        have h0H : 0 < H := by simp [H]
        apply htree_mono
        simp only [leafHit, Bool.or_eq_true, decide_eq_true_eq]
        right
        refine ⟨Or.inr ⟨hb0, he1⟩, ?_⟩
        rw [he1, nodeVal_surr (b := b) φ₀ (P u) (starts u) (surr u) (by omega) h0H]
        have h0 : verClimb b φ P starts surr o 0 = verLeaf b φ P starts surr o := by
          unfold verClimb; exact climbWord_zero _ _ _ _ _
        have hz0_eq : z₀ = ⟨0, h0H⟩ := Fin.ext hz0
        rw [← hz0_eq, show leaf = verLeaf b φ P starts surr o from hleaf_ver, ← h0, ← hz0]
        exact hclimb_eq
    | succ z' =>
        have hz0_lt : z' + 1 < H := hz0 ▸ z₀.isLt
        have hz' : z' < H := by omega
        let zf : Fin H := ⟨z', hz'⟩
        have hsurr_node : IsSurrogateNode b (zf.val + 1) (e.val / 2 ^ (zf.val + 1)) := by
          refine ⟨by dsimp only [zf]; omega, by dsimp only [zf]; exact hz0_lt, ?_⟩
          simpa [zf, hz0] using hdiv1
        refine htree_hit zf (Nat.zero_le _) (Or.inr hsurr_node) ?_
        have hstep :
            H160 φ (treeInput (P u) (zf.val + 1) (e.val / 2 ^ (zf.val + 1))
              ((if e.val / 2 ^ zf.val % 2 = 0
                then climbWord φ (P u) leaf e (fun k ↦ if h : k < H then sigPath sig ⟨k, h⟩ else Vector.replicate N 0) zf.val
                else sigPath sig zf).toList ++
               (if e.val / 2 ^ zf.val % 2 = 0
                then sigPath sig zf
                else climbWord φ (P u) leaf e (fun k ↦ if h : k < H then sigPath sig ⟨k, h⟩ else Vector.replicate N 0) zf.val).toList)) =
            verClimb b φ P starts surr o (zf.val + 1) := by
          rw [← hclimb_ver (zf.val + 1), climbWord_succ, dite_eq_left hz']
          dsimp only [zf]
          split_ifs <;> rfl
        have hdiv_eq : e.val / 2 ^ (zf.val + 1) = 1 := hsurr_node.2.2
        have hnv : nodeVal b φ₀ (P u) (starts u) (surr u) (zf.val + 1) (e.val / 2 ^ (zf.val + 1)) =
            surr u z₀ := by
          rw [hdiv_eq, nodeVal_surr (b := b) φ₀ (P u) (starts u) (surr u) hsurr_node.1 hsurr_node.2.1]
          exact congrArg (surr u) (Fin.ext (by dsimp only [zf]; omega))
        rw [hstep, hnv]
        have hcl_eq : verClimb b φ P starts surr o (zf.val + 1) = verClimb b φ P starts surr o z₀.val :=
          congrArg (verClimb b φ P starts surr o) (by dsimp only [zf]; omega)
        rw [hcl_eq]
        exact hclimb_eq

/-! ### Nonzero `(true, log)` leaves of `verSuffixLog` witness `TargetBad7` -/

private theorem targetBad7_of_chainStep_hit (b : Fin (H + 1)) {n : ℕ}
    {t₀ : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {P : Fin n → Word} (hP : GoodP P) {starts : Fin n → Idx → Fin V → Word}
    {surr : Fin n → Fin H → Word}
    (sm : SlotMemo n) (u : Fin n) (e : Idx) (he : e.val < 2 ^ b.val) (i : Fin V) (j : ℕ) (hj3 : j < 3)
    (cur : Word) (hcur_ne : cur ≠ chainVal (spongePerm t₀ π) (P u) (starts u) e i j)
    (outX : QuantumBridge.X) (hnext_eq : xmssOut outX = chainVal (spongePerm t₀ π) (P u) (starts u) e i (j + 1))
    (tl : List QuantumBridge.X)
    (htl_len : tl.length = (blocks (chainInput (P u) e.val i.val j cur.toList)).length)
    (htl_hd : ∀ hne : tl ≠ [], tl.head hne =
      (blocks (chainInput (P u) e.val i.val j cur.toList)).head (blocks_ne_nil _))
    (W : Hw QuantumBridge.X QuantumBridge.Z) (D : DbReg QuantumBridge.X QuantumBridge.Z)
    (hreach : ∃ z xi w, IsHeadTail π (union W D) tl z xi ∧ (union W D).h z = some w ∧ outX = xi + w) :
    union W D ∈ TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr sm) := by
  have hbs_len : (blocks (chainInput (P u) e.val i.val j cur.toList)).length = 1 :=
    blocks_chain_length (P u) e.val i.val j Vector.length_toList
  have hlen1 : tl.length = 1 := htl_len.trans hbs_len
  set x0 := tl.head (List.ne_nil_of_length_pos (by omega))
  have htl_eq : tl = [x0] := by
    rcases h : tl with _ | ⟨a, as⟩
    · rw [h] at hlen1; simp at hlen1
    · rw [h] at hlen1; have := List.eq_nil_of_length_eq_zero (by simpa using hlen1)
      subst this; simp [x0, h]
  have hbs_eq : blocks (chainInput (P u) e.val i.val j cur.toList) = [x0] := by
    have h1 := htl_hd (List.ne_nil_of_length_pos (by omega))
    rcases h : blocks (chainInput (P u) e.val i.val j cur.toList) with _ | ⟨a, as⟩
    · rw [h] at hbs_len; simp at hbs_len
    · rw [h] at hbs_len; have := List.eq_nil_of_length_eq_zero (by simpa using hbs_len)
      subst this; simp only [h, List.head_cons] at h1; exact congrArg (fun v ↦ [v]) h1.symm
  have hcb : IsChainBlock P x0 u e i ⟨j, hj3⟩ cur := hbs_eq
  have htgt' := xmssTarget_chain (b := b) (t₀ := t₀) (π := π) (starts := starts) (surr := surr) hP sm hcb he hcur_ne
  have htgt : xmssTarget b t₀ π P starts surr sm tl =
      some (chainVal (spongePerm t₀ π) (P u) (starts u) e i (j + 1)) :=
    (congrArg (xmssTarget b t₀ π P starts surr sm) htl_eq).trans htgt'
  obtain ⟨z, xi, w, hht, hhw, hxw⟩ := hreach
  exact Or.inr ⟨tl, chainVal (spongePerm t₀ π) (P u) (starts u) e i (j + 1), htgt,
    ⟨⟨z, xi, w, hht, hhw, by rw [← hxw, ← hnext_eq]⟩, by omega⟩⟩

private theorem decompLog_verChainStepLoop (b : Fin (H + 1)) {n m : ℕ}
    {t₀ : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {P : Fin n → Word} (hP : GoodP P) {starts : Fin n → Idx → Fin V → Word}
    {surr : Fin n → Fin H → Word}
    (sm : SlotMemo n) (u : Fin n) (e : Idx) (i : Fin V) :
    ∀ (k j : ℕ) (cur : Word) (hit : Bool)
      (log : OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z))
      {σ : Matrix (U × HwReg QuantumBridge.X QuantumBridge.Z M0)
        (U × HwReg QuantumBridge.X QuantumBridge.Z M0) ℂ}
      (_ : DecompLog (A := U) log σ)
      (res : Word × Bool × OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z))
      (_ : ((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
        (verChainStepLoop (m := m) b t₀ π P starts u e i j k cur hit log)).branch ⟨U, ⟨rfl, res⟩⟩ σ ≠ 0),
      DecompLog (A := U) res.2.2
        (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
          (verChainStepLoop (m := m) b t₀ π P starts u e i j k cur hit log)).branch ⟨U, ⟨rfl, res⟩⟩ σ) ∧
      (∀ ev ∈ log, ev ∈ res.2.2) ∧
      readCount .h res.2.2 ≤ readCount .h log + k ∧
      readCount .k res.2.2 ≤ readCount .k log + k ∧
      readCount .k' res.2.2 ≤ readCount .k' log + k ∧
      (res.2.1 = true → hit = true ∨
        ∀ (W : Hw QuantumBridge.X QuantumBridge.Z) (D : DbReg QuantumBridge.X QuantumBridge.Z),
          DbReg.Agrees res.2.2 (hwView W D) →
          union W D ∈ TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr sm))
  | 0, j, cur, hit, log, σ, hlog, res, hne => by
      have heq : res = (cur, hit, log) := by
        by_contra h; apply hne
        unfold verChainStepLoop
        erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_of_ne _ (by
          intro h'; exact h (by cases h'; rfl)), LinearMap.zero_apply]
      subst heq
      have hbr : ((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
          (verChainStepLoop (m := m) b t₀ π P starts u e i j 0 cur hit log)).branch
          ⟨U, ⟨rfl, (cur, hit, log)⟩⟩ σ = σ := by
        unfold verChainStepLoop
        erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_self]; rfl
      rw [hbr]
      exact ⟨hlog, fun _ h ↦ h, by simp, by simp, by simp, fun hh ↦ Or.inl hh⟩
  | k + 1, j, cur, hit, log, σ, hlog, res, hne => by
      unfold verChainStepLoop at hne ⊢
      dsimp only at hne ⊢
      let bs := blocks (chainInput (P u) e.val i.val j cur.toList)
      have hbs_len : bs.length = 1 := blocks_chain_length (P u) e.val i.val j Vector.length_toList
      have hbs_ne : bs ≠ [] := List.ne_nil_of_length_pos (by omega)
      obtain ⟨r, hr_ne, htail_ne⟩ := branch_bind_exists_ne_zero (logSpongeHash (m := m) π log bs) _ res σ hne
      obtain ⟨_, hdl_r, hsub_r, hrh_r, hrk_r, hrk'_r, htl_len, htl_hd, hag_r⟩ :=
        decompLog_logSpongeHash π log bs hbs_ne hlog r hr_ne
      let next := xmssOut r.1
      let isHit := decide (e.val < 2 ^ b.val ∧ j < 3 ∧
        cur ≠ chainVal (spongePerm t₀ π) (P u) (starts u) e i j ∧
        next = chainVal (spongePerm t₀ π) (P u) (starts u) e i (j + 1))
      obtain ⟨_, hsub_res, hrh_res, hrk_res, hrk'_res, hhit_res⟩ :=
        decompLog_verChainStepLoop b hP (surr := surr) sm u e i k (j + 1) next (hit || isHit) r.2.2.2 hdl_r res htail_ne
      refine ⟨decompLog_bind_of_pointwise (logSpongeHash (m := m) π log bs) _ res res.2.2 σ fun r' hr'_ne hres'_ne ↦
          let hdl_r' := (decompLog_logSpongeHash π log bs hbs_ne hlog r' hr'_ne).2.1
          (decompLog_verChainStepLoop b hP (surr := surr) sm u e i k (j + 1) (xmssOut r'.1)
            (hit || decide (e.val < 2 ^ b.val ∧ j < 3 ∧
              cur ≠ chainVal (spongePerm t₀ π) (P u) (starts u) e i j ∧
              xmssOut r'.1 = chainVal (spongePerm t₀ π) (P u) (starts u) e i (j + 1)))
            r'.2.2.2 hdl_r' res hres'_ne).1,
        fun ev hev ↦ hsub_res ev (hsub_r ev hev),
        by rw [hbs_len] at hrh_r; omega,
        by rw [hbs_len] at hrk_r; omega,
        by rw [hbs_len] at hrk'_r; omega,
        fun hres_true ↦ ?_⟩
      rcases hhit_res hres_true with hor | hbad
      · rcases (Bool.or_eq_true _ _).mp hor with hhit | his
        · exact Or.inl hhit
        · right
          intro W D hD_res
          have hD_r : DbReg.Agrees r.2.2.2 (hwView W D) := fun ev hev ↦ hD_res ev (hsub_res ev hev)
          obtain ⟨hreach, _⟩ := hag_r W D hD_r
          simp only [isHit, decide_eq_true_eq] at his
          obtain ⟨he_lt, hj3, hcur_ne, hnext_eq⟩ := his
          exact targetBad7_of_chainStep_hit b hP (surr := surr) sm u e he_lt i j hj3 cur hcur_ne r.1 hnext_eq
            r.2.1 htl_len htl_hd W D hreach
      · exact Or.inr hbad

private theorem decompLog_verChainLoop (b : Fin (H + 1)) {n m : ℕ}
    {t₀ : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {P : Fin n → Word} (hP : GoodP P) {starts : Fin n → Idx → Fin V → Word}
    {surr : Fin n → Fin H → Word}
    (sm : SlotMemo n) (u : Fin n) (e : Idx) (x : List ℕ) (vals : Fin V → Word) :
    ∀ (rem idx : ℕ) (ends : Fin V → Word) (hit : Bool)
      (log : OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z))
      {σ : Matrix (U × HwReg QuantumBridge.X QuantumBridge.Z M0)
        (U × HwReg QuantumBridge.X QuantumBridge.Z M0) ℂ}
      (_ : DecompLog (A := U) log σ)
      (res : (Fin V → Word) × Bool × OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z))
      (_ : ((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
        (verChainLoop (m := m) b t₀ π P starts u e x vals idx rem ends hit log)).branch ⟨U, ⟨rfl, res⟩⟩ σ ≠ 0),
      DecompLog (A := U) res.2.2
        (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
          (verChainLoop (m := m) b t₀ π P starts u e x vals idx rem ends hit log)).branch ⟨U, ⟨rfl, res⟩⟩ σ) ∧
      (∀ ev ∈ log, ev ∈ res.2.2) ∧
      readCount .h res.2.2 ≤ readCount .h log + 3 * rem ∧
      readCount .k res.2.2 ≤ readCount .k log + 3 * rem ∧
      readCount .k' res.2.2 ≤ readCount .k' log + 3 * rem ∧
      (res.2.1 = true → hit = true ∨
        ∀ (W : Hw QuantumBridge.X QuantumBridge.Z) (D : DbReg QuantumBridge.X QuantumBridge.Z),
          DbReg.Agrees res.2.2 (hwView W D) →
          union W D ∈ TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr sm))
  | 0, idx, ends, hit, log, σ, hlog, res, hne => by
      have heq : res = (ends, hit, log) := by
        by_contra h; apply hne
        unfold verChainLoop
        erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_of_ne _ (by
          intro h'; exact h (by cases h'; rfl)), LinearMap.zero_apply]
      subst heq
      have hbr : ((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
          (verChainLoop (m := m) b t₀ π P starts u e x vals idx 0 ends hit log)).branch
          ⟨U, ⟨rfl, (ends, hit, log)⟩⟩ σ = σ := by
        unfold verChainLoop
        erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_self]; rfl
      rw [hbr]
      exact ⟨hlog, fun _ h ↦ h, by simp, by simp, by simp, fun hh ↦ Or.inl hh⟩
  | rem + 1, idx, ends, hit, log, σ, hlog, res, hne => by
      unfold verChainLoop at hne ⊢
      dsimp only at hne ⊢
      by_cases hidx : idx < V
      · erw [dite_eq_left hidx] at hne ⊢
        obtain ⟨r, hr_ne, htail_ne⟩ := branch_bind_exists_ne_zero _ _ res σ hne
        obtain ⟨hdl_r, hsub_r, hrh_r, hrk_r, hrk'_r, hhit_r⟩ :=
          decompLog_verChainStepLoop b hP (surr := surr) sm u e ⟨idx, hidx⟩ (3 - x.getD idx 0) (x.getD idx 0)
            (vals ⟨idx, hidx⟩) hit log hlog r hr_ne
        obtain ⟨_, hsub_res, hrh_res, hrk_res, hrk'_res, hhit_res⟩ :=
          decompLog_verChainLoop b hP (surr := surr) sm u e x vals rem (idx + 1) _ r.2.1 r.2.2 hdl_r res htail_ne
        refine ⟨decompLog_bind_of_pointwise _ _ res res.2.2 σ fun r' hr'_ne hres'_ne ↦
            let hdl_r' := (decompLog_verChainStepLoop b hP (surr := surr) sm u e ⟨idx, hidx⟩ (3 - x.getD idx 0)
              (x.getD idx 0) (vals ⟨idx, hidx⟩) hit log hlog r' hr'_ne).1
            (decompLog_verChainLoop b hP (surr := surr) sm u e x vals rem (idx + 1) _ r'.2.1 r'.2.2 hdl_r' res hres'_ne).1,
          fun ev hev ↦ hsub_res ev (hsub_r ev hev), by omega, by omega, by omega,
          fun hres_true ↦ ?_⟩
        rcases hhit_res hres_true with hr_true | hbad
        · rcases hhit_r hr_true with hhit | hbad_r
          · exact Or.inl hhit
          · exact Or.inr fun W D hD ↦ hbad_r W D fun ev hev ↦ hD ev (hsub_res ev hev)
        · exact Or.inr hbad
      · erw [dite_eq_right hidx] at hne ⊢
        have heq : res = (ends, hit, log) := by
          by_contra h; apply hne
          erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_of_ne _ (by
            intro h'; exact h (by cases h'; rfl)), LinearMap.zero_apply]
        subst heq
        have hbr : ((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
            (IFreeM.pure ⟨rfl, (ends, hit, log)⟩ :
              QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U _)).branch
            ⟨U, ⟨rfl, (ends, hit, log)⟩⟩ σ = σ := by
          erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_self]; rfl
        rw [hbr]
        exact ⟨hlog, fun _ h ↦ h, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fun hh ↦ Or.inl hh⟩

open scoped Classical in
private theorem decompLog_verTreeLoop (b : Fin (H + 1)) {n m : ℕ}
    {t₀ : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {P : Fin n → Word} (hP : GoodP P) {starts : Fin n → Idx → Fin V → Word}
    {surr : Fin n → Fin H → Word}
    (sm : SlotMemo n) (u : Fin n) (e : Idx) (path : Fin H → Word) :
    ∀ (rem z : ℕ) (cur : Word) (hit : Bool)
      (log : OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z))
      {σ : Matrix (U × HwReg QuantumBridge.X QuantumBridge.Z M0)
        (U × HwReg QuantumBridge.X QuantumBridge.Z M0) ℂ}
      (_ : DecompLog (A := U) log σ)
      (res : Word × Bool × OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z))
      (_ : ((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
        (verTreeLoop (m := m) b t₀ π P starts surr u e path z rem cur hit log)).branch ⟨U, ⟨rfl, res⟩⟩ σ ≠ 0),
      DecompLog (A := U) res.2.2
        (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
          (verTreeLoop (m := m) b t₀ π P starts surr u e path z rem cur hit log)).branch ⟨U, ⟨rfl, res⟩⟩ σ) ∧
      (∀ ev ∈ log, ev ∈ res.2.2) ∧
      readCount .h res.2.2 ≤ readCount .h log + rem ∧
      readCount .k res.2.2 ≤ readCount .k log + rem ∧
      readCount .k' res.2.2 ≤ readCount .k' log + rem ∧
      (res.2.1 = true → hit = true ∨
        ∀ (W : Hw QuantumBridge.X QuantumBridge.Z) (D : DbReg QuantumBridge.X QuantumBridge.Z),
          DbReg.Agrees res.2.2 (hwView W D) →
          union W D ∈ TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr sm))
  | 0, z, cur, hit, log, σ, hlog, res, hne => by
      have heq : res = (cur, hit, log) := by
        by_contra h; apply hne
        unfold verTreeLoop
        erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_of_ne _ (by
          intro h'; exact h (by cases h'; rfl)), LinearMap.zero_apply]
      subst heq
      have hbr : ((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
          (verTreeLoop (m := m) b t₀ π P starts surr u e path z 0 cur hit log)).branch
          ⟨U, ⟨rfl, (cur, hit, log)⟩⟩ σ = σ := by
        unfold verTreeLoop
        erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_self]; rfl
      rw [hbr]
      exact ⟨hlog, fun _ h ↦ h, by simp, by simp, by simp, fun hh ↦ Or.inl hh⟩
  | rem + 1, z, cur, hit, log, σ, hlog, res, hne => by
      unfold verTreeLoop at hne ⊢
      dsimp only at hne ⊢
      by_cases hz : z < H
      · erw [dite_eq_left hz] at hne ⊢
        set sib := path ⟨z, hz⟩
        set idx := e.val / 2 ^ z
        set j := idx / 2
        set lr := if idx % 2 = 0 then (cur, sib) else (sib, cur)
        set bs := blocks (treeInput (P u) (z + 1) j (lr.1.toList ++ lr.2.toList))
        have hlr_len : (lr.1.toList ++ lr.2.toList).length = 2 * N := by
          rw [List.length_append, Vector.length_toList, Vector.length_toList]; omega
        have hbs_len : bs.length = 1 := blocks_tree_length (P u) (z + 1) j hlr_len
        have hbs_ne : bs ≠ [] := List.ne_nil_of_length_pos (by omega)
        obtain ⟨r, hr_ne, htail_ne⟩ := branch_bind_exists_ne_zero _ _ res σ hne
        obtain ⟨_, hdl_r, hsub_r, hrh_r, hrk_r, hrk'_r, htl_len, htl_hd, hag_r⟩ :=
          decompLog_logSpongeHash π log bs hbs_ne hlog r hr_ne
        set next := xmssOut r.1
        set isHit := decide (
          ((IsActiveNode b (z + 1) j ∧
            lr ≠ (nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) z (2 * j),
                  nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) z (2 * j + 1))) ∨
           IsSurrogateNode b (z + 1) j) ∧
          next = nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) (z + 1) j)
        obtain ⟨_, hsub_res, hrh_res, hrk_res, hrk'_res, hhit_res⟩ :=
          decompLog_verTreeLoop b hP (surr := surr) sm u e path rem (z + 1) next (hit || isHit) r.2.2.2 hdl_r res htail_ne
        refine ⟨decompLog_bind_of_pointwise _ _ res res.2.2 σ fun r' hr'_ne hres'_ne ↦
            let hdl_r' := (decompLog_logSpongeHash π log bs hbs_ne hlog r' hr'_ne).2.1
            (decompLog_verTreeLoop b hP (surr := surr) sm u e path rem (z + 1) _ _ r'.2.2.2 hdl_r' res hres'_ne).1,
          fun ev hev ↦ hsub_res ev (hsub_r ev hev),
          by rw [hbs_len] at hrh_r; omega,
          by rw [hbs_len] at hrk_r; omega,
          by rw [hbs_len] at hrk'_r; omega,
          fun hres_true ↦ ?_⟩
        rcases hhit_res hres_true with hor | hbad
        · rcases (Bool.or_eq_true _ _).mp hor with hhit | his
          · exact Or.inl hhit
          · right
            intro W D hD_res
            have hD_r : DbReg.Agrees r.2.2.2 (hwView W D) := fun ev hev ↦ hD_res ev (hsub_res ev hev)
            obtain ⟨⟨z', xi, w, hht, hhw, hxw⟩, _⟩ := hag_r W D hD_r
            simp only [isHit, decide_eq_true_eq] at his
            obtain ⟨hcond, hnext_eq⟩ := his
            have hlen1 : r.2.1.length = 1 := htl_len.trans hbs_len
            set x0 := r.2.1.head (List.ne_nil_of_length_pos (by omega))
            have htl_eq : r.2.1 = [x0] := by
              rcases h : r.2.1 with _ | ⟨a, as⟩
              · rw [h] at hlen1; simp at hlen1
              · rw [h] at hlen1; have := List.eq_nil_of_length_eq_zero (by simpa using hlen1)
                subst this; simp [x0, h]
            have hbs_eq : bs = [x0] := by
              have h1 := htl_hd (List.ne_nil_of_length_pos (by omega))
              rcases h : bs with _ | ⟨a, as⟩
              · rw [h] at hbs_len; simp at hbs_len
              · rw [h] at hbs_len; have := List.eq_nil_of_length_eq_zero (by simpa using hbs_len)
                subst this; simp only [h, List.head_cons] at h1; exact congrArg (fun v ↦ [v]) h1.symm
            have hj_lt : j < 2 ^ (H - (z + 1)) := by
              have hj_eq : j = e.val / 2 ^ (z + 1) := by
                simp only [j, idx]; rw [Nat.div_div_eq_div_mul, ← pow_succ]
              rw [hj_eq, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
                show H - (z + 1) + (z + 1) = H by omega]
              exact e.isLt
            have htb : IsTreeBlock P x0 u ⟨z, hz⟩ ⟨j, hj_lt⟩ lr.1 lr.2 := hbs_eq
            have htgt : xmssTarget b t₀ π P starts surr sm r.2.1 =
                some (nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) (z + 1) j) := by
              rw [htl_eq]
              rcases hcond with ⟨hact, hlr_ne⟩ | hsurr_n
              · exact xmssTarget_tree (b := b) (t₀ := t₀) (π := π) (starts := starts) (surr := surr) hP sm htb hact hlr_ne
              · rw [hsurr_n.2.2, nodeVal_surr (b := b) (spongePerm t₀ π) (P u) (starts u) (surr u) hsurr_n.1 hsurr_n.2.1]
                exact xmssTarget_tree_surr (b := b) (t₀ := t₀) (π := π) (starts := starts) (surr := surr) hP sm htb hsurr_n
            exact Or.inr ⟨r.2.1, nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) (z + 1) j, htgt,
              ⟨⟨z', xi, w, hht, hhw, by rw [← hxw, ← hnext_eq]⟩, by omega⟩⟩
        · exact Or.inr hbad
      · erw [dite_eq_right hz] at hne ⊢
        have heq : res = (cur, hit, log) := by
          by_contra h; apply hne
          erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_of_ne _ (by
            intro h'; exact h (by cases h'; rfl)), LinearMap.zero_apply]
        subst heq
        have hbr : ((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
            (IFreeM.pure ⟨rfl, (cur, hit, log)⟩ :
              QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U _)).branch
            ⟨U, ⟨rfl, (cur, hit, log)⟩⟩ σ = σ := by
          erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_self]; rfl
        rw [hbr]
        exact ⟨hlog, fun _ h ↦ h, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fun hh ↦ Or.inl hh⟩

/-- Master nonzero-leaf invariant for `verSuffixLog`: every nonzero `(true, log)` branch
carries `DecompLog log`, at most `verBlocks = 286` reads per port, and forces every database `D`
agreeing with `log` through `W_tree` into `TargetBad7 π xmssOut (xmssTarget ... sm)`. -/
theorem decompLog_verSuffixLog (b : Fin (H + 1)) {n m : ℕ}
    {t₀ : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {P : Fin n → Word} (hP : GoodP P) {starts : Fin n → Idx → Fin V → Word}
    {surr : Fin n → Fin H → Word}
    (hDC : DistinctChains b (spongePerm t₀ π) P starts)
    {memo : SigMemo n} {sm : SlotMemo n} (o : Output n)
    (hLSA : LogSlotAgree b t₀ π P starts surr o.2 memo sm)
    {σ : Matrix (U × HwReg QuantumBridge.X QuantumBridge.Z M0)
      (U × HwReg QuantumBridge.X QuantumBridge.Z M0) ℂ}
    (hlog0 : DecompLog (A := U) [] σ)
    (log : OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z))
    (hne : ((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
      (verSuffixLog (m := m) b t₀ π P starts surr o)).branch ⟨U, ⟨rfl, (true, log)⟩⟩ σ ≠ 0) :
    DecompLog (A := U) log
      (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
        (verSuffixLog (m := m) b t₀ π P starts surr o)).branch ⟨U, ⟨rfl, (true, log)⟩⟩ σ) ∧
    readCount .h log ≤ verBlocks ∧
    readCount .k log ≤ verBlocks ∧
    readCount .k' log ≤ verBlocks ∧
    ∀ D : DbReg QuantumBridge.X QuantumBridge.Z,
      DbReg.Agrees log (hwView (treeHw b π P starts surr t₀) D) →
      union (treeHw b π P starts surr t₀) D ∈
        TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr sm) := by
  set φ₀ := spongePerm t₀ π
  set W_tree := treeHw b π P starts surr t₀
  set u := o.1.1
  set msg := o.1.2.1
  set sig := o.1.2.2
  set e := sigIdx sig
  set R := sigRand sig
  set rt := rootVal b φ₀ (P u) (starts u) (surr u)
  set bsDig := blocks (digitsInput R.toList (P u).toList rt.toList msg.toList e.val)
  have hbsDig_len : bsDig.length = 1 :=
    blocks_digits_length Vector.length_toList Vector.length_toList
      Vector.length_toList Vector.length_toList e.val
  have hbsDig_ne : bsDig ≠ [] := List.ne_nil_of_length_pos (by omega)
  -- Extract witness chain `(r1, r2, r3, r4)` from `hne`
  unfold verSuffixLog at hne ⊢
  obtain ⟨r1, hr1_ne, hr1_next⟩ := branch_bind_exists_ne_zero _ _ (true, log) σ hne
  obtain ⟨_, hdl1, _, hrh1, hrk1, hrk'1, htl1_len, htl1_hd, hag1⟩ :=
    decompLog_logSpongeHash π [] bsDig hbsDig_ne hlog0 r1 hr1_ne
  obtain ⟨r2, hr2_ne, hr2_next⟩ := branch_bind_exists_ne_zero _ _ (true, log) _ hr1_next
  obtain ⟨hdl2, hsub2, hrh2, hrk2, hrk'2, hhit2⟩ :=
    decompLog_verChainLoop b hP (surr := surr) sm u e (digitsOfWord (xmssOut r1.1)) (sigVals sig) V 0
      (fun _ ↦ Vector.replicate N 0) _ r1.2.2.2 hdl1 r2 hr2_ne
  set bsPk := blocks (wotsPkInput (P u) e.val (endsBytes r2.1))
  have hbsPk_len : bsPk.length = 13 := blocks_wotsPk_length (P u) e.val (wordsBytes_length r2.1)
  have hbsPk_ne : bsPk ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨r3, hr3_ne, hr3_next⟩ := branch_bind_exists_ne_zero _ _ (true, log) _ hr2_next
  obtain ⟨_, hdl3, hsub3, hrh3, hrk3, hrk'3, htl3_len, htl3_hd, hag3⟩ :=
    decompLog_logSpongeHash π r2.2.2 bsPk hbsPk_ne hdl2 r3 hr3_ne
  obtain ⟨r4, hr4_ne, hr4_next⟩ := branch_bind_exists_ne_zero _ _ (true, log) _ hr3_next
  obtain ⟨_, hsub4, hrh4, hrk4, hrk'4, hhit4⟩ :=
    decompLog_verTreeLoop b hP (surr := surr) sm u e (sigPath sig) H 0 (xmssOut r3.1) _ r3.2.2.2 hdl3 r4 hr4_ne
  have hr4_eq : (true, log) = (r4.2.1, r4.2.2) := by
    by_contra h; apply hr4_next
    erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_of_ne _ (by
      intro h'; exact h (congrArg (fun p : Σ u, QuantumComp₂.Leaf U _ u ↦ p.2.2) h')),
      LinearMap.zero_apply]
  have hr4_hit : r4.2.1 = true := (Prod.mk.inj hr4_eq).1.symm
  have hr4_log : r4.2.2 = log := (Prod.mk.inj hr4_eq).2.symm
  -- `DecompLog log` across the 4 binds
  have hdl_full : DecompLog (A := U) log
      (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
        (verSuffixLog (m := m) b t₀ π P starts surr o)).branch ⟨U, ⟨rfl, (true, log)⟩⟩ σ) := by
    unfold verSuffixLog
    refine decompLog_bind_of_pointwise _ _ (true, log) log σ fun r1' hr1'_ne _ ↦ ?_
    have hdl1' := (decompLog_logSpongeHash π [] bsDig hbsDig_ne hlog0 r1' hr1'_ne).2.1
    set σ1 := (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
      (logSpongeHash (m := m) π [] bsDig)).branch ⟨U, ⟨rfl, r1'⟩⟩ σ)
    refine decompLog_bind_of_pointwise _ _ (true, log) log σ1 fun r2' hr2'_ne _ ↦ ?_
    have hdl2' := (decompLog_verChainLoop b hP (surr := surr) sm u e _ (sigVals sig) V 0 _ _ r1'.2.2.2 hdl1' r2' hr2'_ne).1
    set σ2 := (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
      (verChainLoop (m := m) b t₀ π P starts u e (digitsOfWord (xmssOut r1'.1)) (sigVals sig) 0 V
        (fun _ ↦ Vector.replicate N 0) _ r1'.2.2.2)).branch ⟨U, ⟨rfl, r2'⟩⟩ σ1)
    refine decompLog_bind_of_pointwise _ _ (true, log) log σ2 fun r3' hr3'_ne _ ↦ ?_
    have hbsPk'_ne : blocks (wotsPkInput (P u) e.val (endsBytes r2'.1)) ≠ [] :=
      List.ne_nil_of_length_pos (by rw [blocks_wotsPk_length (P u) e.val (wordsBytes_length r2'.1)]; omega)
    have hdl3' := (decompLog_logSpongeHash π r2'.2.2 _ hbsPk'_ne hdl2' r3' hr3'_ne).2.1
    set σ3 := (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
      (logSpongeHash (m := m) π r2'.2.2 (blocks (wotsPkInput (P u) e.val (endsBytes r2'.1))))).branch
      ⟨U, ⟨rfl, r3'⟩⟩ σ2)
    refine decompLog_bind_of_pointwise _ _ (true, log) log σ3 fun r4' hr4'_ne hr4'_next ↦ ?_
    have hdl4' := (decompLog_verTreeLoop b hP (surr := surr) sm u e (sigPath sig) H 0 _ _ r3'.2.2.2 hdl3' r4' hr4'_ne).1
    have hpair' : (true, log) = (r4'.2.1, r4'.2.2) := by
      by_contra h; apply hr4'_next
      erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_of_ne _ (by
        intro h'; exact h (congrArg (fun p : Σ u, QuantumComp₂.Leaf U _ u ↦ p.2.2) h')),
        LinearMap.zero_apply]
    have hlog_eq' : r4'.2.2 = log := (Prod.mk.inj hpair').2.symm
    have hhit_eq' : r4'.2.1 = true := (Prod.mk.inj hpair').1.symm
    set τ := (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
      (verTreeLoop (m := m) b t₀ π P starts surr u e (sigPath sig) 0 H _ _ r3'.2.2.2)).branch ⟨U, ⟨rfl, r4'⟩⟩ σ3)
    have hbr : ((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
        (IFreeM.pure ⟨rfl, (r4'.2.1, r4'.2.2)⟩ :
          QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U _)).branch
        ⟨U, ⟨rfl, (true, log)⟩⟩ τ = τ := by
      rw [← hhit_eq', ← hlog_eq']
      erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_self]; rfl
    rw [hbr, ← hlog_eq']
    exact hdl4'
  have hrc0_h : readCount (X := QuantumBridge.X) (Z := QuantumBridge.Z) .h [] = 0 := rfl
  have hrc0_k : readCount (X := QuantumBridge.X) (Z := QuantumBridge.Z) .k [] = 0 := rfl
  have hrc0_k' : readCount (X := QuantumBridge.X) (Z := QuantumBridge.Z) .k' [] = 0 := rfl
  refine ⟨hdl_full,
    by rw [← hr4_log]; rw [hbsDig_len, hrc0_h] at hrh1; rw [hbsPk_len] at hrh3; simp only [verBlocks]; omega,
    by rw [← hr4_log]; rw [hbsDig_len, hrc0_k] at hrk1; rw [hbsPk_len] at hrk3; simp only [verBlocks]; omega,
    by rw [← hr4_log]; rw [hbsDig_len, hrc0_k'] at hrk'1; rw [hbsPk_len] at hrk'3; simp only [verBlocks]; omega,
    fun D hD ↦ ?_⟩
  have hD4 : DbReg.Agrees r4.2.2 (hwView W_tree D) := by rwa [hr4_log]
  have hD3 : DbReg.Agrees r3.2.2.2 (hwView W_tree D) := fun ev hev ↦ hD4 ev (hsub4 ev hev)
  have hD2 : DbReg.Agrees r2.2.2 (hwView W_tree D) := fun ev hev ↦ hD3 ev (hsub3 ev hev)
  have hD1 : DbReg.Agrees r1.2.2.2 (hwView W_tree D) := fun ev hev ↦ hD2 ev (hsub2 ev hev)
  rcases hhit4 hr4_hit with hor3 | hbad4
  · rcases (Bool.or_eq_true _ _).mp hor3 with hr2_hit | hleaf_hit
    · rcases hhit2 hr2_hit with hdig_hit | hbad2
      · -- Case A: `digHit = true` → `xmssTarget_digits`!
        simp only [decide_eq_true_eq] at hdig_hit
        obtain ⟨hnd, entry, hmem, hu_e, he_e, sig_s, hsig_s, hne_mr, hhDig_eq⟩ := hdig_hit
        obtain ⟨he_lt, R_s, h_s, reused, hsm_s, hsig_s_asm⟩ := hLSA.2.2 u e hnd entry hmem hu_e he_e sig_s hsig_s
        have hR_s : sigRand sig_s = R_s := by
          rw [hsig_s_asm]
          exact sigRand_assembleSig b t₀ π P starts surr u e R_s (digitsOfWord h_s)
        have hrec_s : recoverDigits t₀ π P starts u e sig_s = digitsOfWord h_s := by
          rw [hsig_s_asm]
          exact recoverDigits_assembleSig hDC u e he_lt R_s h_s
        rw [hR_s] at hne_mr
        rw [hrec_s] at hhDig_eq
        obtain ⟨⟨z, xi, w, hht, hhw, hxw⟩, _⟩ := hag1 W_tree D hD1
        have htl1_eq : r1.2.1 = [digitsBlock (P u) rt e msg R] := by
          have hlen1 : r1.2.1.length = 1 := htl1_len.trans hbsDig_len
          have hne1 : r1.2.1 ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hhd := htl1_hd hne1
          have hbs_sing : bsDig = [digitsBlock (P u) rt e msg R] :=
            blocks_digitsInput_eq_singleton (P u) rt e msg R
          rcases h : r1.2.1 with _ | ⟨a, as⟩
          · exact absurd h hne1
          · rw [h] at hlen1
            have hnil := List.eq_nil_of_length_eq_zero (by simpa using hlen1)
            subst hnil
            have ha : a = digitsBlock (P u) rt e msg R := by
              simpa [h, hbs_sing] using hhd
            rw [ha]
        have htgt : xmssTarget b t₀ π P starts surr sm r1.2.1 = some (wordOfDigits (digitsOfWord h_s)) := by
          rw [htl1_eq]
          exact xmssTarget_digits hP hsm_s hne_mr
        exact Or.inr ⟨r1.2.1, wordOfDigits (digitsOfWord h_s), htgt,
          ⟨⟨z, xi, w, hht, hhw, by rw [← hxw, ← hhDig_eq]⟩, by rw [htl1_eq]; simp⟩⟩
      · exact hbad2 W_tree D hD2
    · -- Case B: `leafHit = true` → `xmssTarget_wotsPk` or `xmssTarget_wotsPk_surr`!
      simp only [decide_eq_true_eq] at hleaf_hit
      obtain ⟨hcond_lf, hleaf_eq⟩ := hleaf_hit
      obtain ⟨⟨z, xi, w, hht, hhw, hxw⟩, habs3⟩ := hag3 W_tree D hD3
      have hlen13 : r3.2.1.length = 13 := htl3_len.trans hbsPk_len
      have hne3 : r3.2.1 ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hhd3 : IsWotsPkHead P (r3.2.1.head hne3) u e := by
        rw [htl3_hd hne3]
        exact ⟨r2.1, rfl⟩
      rcases hcond_lf with ⟨he_lt, hends_ne⟩ | ⟨hb0, he1⟩
      · -- Active leaf second preimage
        let t_ext : Triple QuantumBridge.X QuantumBridge.Z :=
          (fun z' ↦ ((hwView W_tree D).1 z').getD 0,
           fun x' ↦ ((hwView W_tree D).2.1 x').getD 0,
           fun x' ↦ ((hwView W_tree D).2.2 x').getD 0)
        have hc_view : Consistent (hwView W_tree D) t_ext := by
          rw [consistent_iff_forall]
          exact ⟨fun z' v hv ↦ by simp [t_ext, hv],
                 fun x' v hv ↦ by simp [t_ext, hv],
                 fun x' v hv ↦ by simp [t_ext, hv]⟩
        have hc_W : Consistent W_tree t_ext := by
          rw [consistent_iff_forall]
          exact ⟨fun z' v hv ↦ by simp [t_ext, hwView, hv],
                 fun x' v hv ↦ by simp [t_ext, hwView, hv],
                 fun x' v hv ↦ by simp [t_ext, hwView, hv]⟩
        have htl3_ne : r3.2.1 ≠ honWotsPkTail t₀ π P starts u e := by
          intro heq_tl
          have h1 := (habs3 t_ext hc_view).2
          have h2 := treeHw_wotsPk_absorbTail_eq hc_W u e he_lt
          have hbs_eq : bsPk = blocks (wotsPkInput (P u) e.val
              (endsBytes fun i ↦ chainVal φ₀ (P u) (starts u) e i 3)) :=
            absorbTail_injective (spongePerm t_ext π) (h1.symm.trans (heq_tl.trans h2.symm))
          have hlen_in : (wotsPkInput (P u) e.val (endsBytes r2.1)).length =
              (wotsPkInput (P u) e.val (endsBytes fun i ↦ chainVal φ₀ (P u) (starts u) e i 3)).length := by
            simp [wotsPkInput, wordsBytes_length]
          have hin_eq : wotsPkInput (P u) e.val (endsBytes r2.1) =
              wotsPkInput (P u) e.val (endsBytes fun i ↦ chainVal φ₀ (P u) (starts u) e i 3) :=
            blocks_injective_of_length_eq hlen_in hbs_eq
          have hends_bytes_eq : endsBytes r2.1 = endsBytes fun i ↦ chainVal φ₀ (P u) (starts u) e i 3 := by
            unfold wotsPkInput at hin_eq
            exact List.append_cancel_left hin_eq
          exact hends_ne (wordsBytes_injective hends_bytes_eq)
        have htgt : xmssTarget b t₀ π P starts surr sm r3.2.1 = some (leafVal φ₀ (P u) (starts u) e) :=
          xmssTarget_wotsPk hP sm hlen13 he_lt hhd3 htl3_ne
        rw [nodeVal_zero, dite_eq_left he_lt] at hleaf_eq
        exact Or.inr ⟨r3.2.1, leafVal φ₀ (P u) (starts u) e, htgt,
          ⟨⟨z, xi, w, hht, hhw, by rw [← hxw, ← hleaf_eq]⟩, by omega⟩⟩
      · -- Pruned `b = 0`, `e = 1` surrogate leaf preimage
        have htgt : xmssTarget b t₀ π P starts surr sm r3.2.1 = some (surr u ⟨0, by decide⟩) :=
          xmssTarget_wotsPk_surr hP sm hlen13 hb0 he1 hhd3
        rw [he1, nodeVal_surr (b := b) φ₀ (P u) (starts u) (surr u) (by omega) (by decide)] at hleaf_eq
        exact Or.inr ⟨r3.2.1, surr u ⟨0, by decide⟩, htgt,
          ⟨⟨z, xi, w, hht, hhw, by rw [← hxw, ← hleaf_eq]⟩, by omega⟩⟩
  · exact hbad4 W_tree D hD4

end VerSuffixDef

/-! ## Section 3: Amplitude bound `wt (verSuffix = true)^(1/2) ≤ diagMass (TargetBad7)^(1/2) + verErr * wt^(1/2)` -/

section VerSuffixBound

/-- Fresh-cell bound parameter for the `verReads = 858` verification reads at database grade bound `T`. -/
noncomputable def verStepEps (T : ℕ) : ℝ≥0∞ :=
  max ((2 : ℝ≥0∞) ^ 160)⁻¹ ((crossBound T : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)

/-- Total square-root amplitude error introduced by running `verSuffix` (at most `verReads = 858`
`KeepUpd` reads and `verBlocks = 286` recorded reads per port) at database grade bound `T`. -/
noncomputable def verErr (T : ℕ) : ℝ≥0∞ :=
  (verReads : ℝ≥0∞) * verStepEps T ^ (2⁻¹ : ℝ) +
    ((verReads : ℝ≥0∞) * keepCost QuantumBridge.X QuantumBridge.Z (verStepEps T)) ^ (2⁻¹ : ℝ) +
    (ENNReal.ofReal (readError QuantumBridge.X QuantumBridge.Z verBlocks verBlocks verBlocks)) ^ (2⁻¹ : ℝ)

private theorem verStepEps_ne_top (T : ℕ) : verStepEps T ≠ ⊤ := by
  unfold verStepEps
  exact ne_of_lt (max_lt (ENNReal.inv_lt_top.mpr (by positivity))
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.inv_lt_top.mpr (by positivity))))

private theorem freshBound_of_portBound_poly {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {S : Set (Dbs X Z)} [DecidablePred (· ∈ S)]
    {t : ℕ} {εh εk εk' ε : ℝ≥0∞} (hpb : PortBound S t εh εk εk')
    (hh : εh ≤ ε) (hk : εk ≤ ε) (hk' : εk' ≤ ε) :
    FreshBound S t ε where
  h D hD h1 h2 h3 z hz := (hpb.h D hD h1 h2 h3 z hz).trans hh
  k D hD h1 h2 h3 x hx := (hpb.k D hD h1 h2 h3 x hx).trans hk
  k' D hD h1 h2 h3 x hx := (hpb.k' D hD h1 h2 h3 x hx).trans hk'

open scoped Classical in
private theorem freshBound_throughUnion_xmssTarget (b : Fin (H + 1)) {n : ℕ}
    {t₀ : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    (hπ : PermGood π 18) (hS : SparseLines π)
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (sm : SlotMemo n) (W : Hw QuantumBridge.X QuantumBridge.Z) (N : ℕ) :
    FreshBound (throughUnion W (TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr sm)))
      (N + 1) (verStepEps (dbGrade W + (N + 1))) :=
  freshBound_of_portBound_poly
    ((portBound_xmssTarget b hπ hS P starts surr sm (dbGrade W + (N + 1))).lift le_rfl)
    (le_max_left _ _) (le_max_right _ _) (le_max_right _ _)

private theorem wt_verSuffix_eq_tsum_verSuffixLog (b : Fin (H + 1)) {n m : ℕ}
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (o : Output n)
    (σ : SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))) :
    wt (A := QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
      (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
        (verSuffix (m := m) b t₀ π P starts surr o)).post σ ⟨U, ⟨rfl, true⟩⟩) =
      ∑' log : OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z),
        wt (A := QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
          (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
            (verSuffixLog (m := m) b t₀ π P starts surr o)).post σ ⟨U, ⟨rfl, (true, log)⟩⟩) := by
  let R := mixR QuantumBridge.X QuantumBridge.Z m m0
  let c1 := verSuffixLog (m := m) b t₀ π P starts surr o
  let c2 : Bool × OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z) →
      QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U Bool :=
    fun p ↦ IFreeM.pure ⟨rfl, p.1⟩
  have hbr : ((R.run .instruments (verSuffix (m := m) b t₀ π P starts surr o)).post σ ⟨U, ⟨rfl, true⟩⟩).matrix =
      ∑' p : Bool × OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z),
        (R.run .instruments (c2 p)).branch ⟨U, ⟨rfl, true⟩⟩
          ((R.run .instruments c1).branch ⟨U, ⟨rfl, p⟩⟩ σ.matrix) :=
    mixR_run_bind_branch c1 c2 true σ.matrix
  have hsumm := summable_run_bind_branch R c1 c2 true σ.matrix
  have hpsd : ∀ p, ((R.run .instruments (c2 p)).branch ⟨U, ⟨rfl, true⟩⟩
      ((R.run .instruments c1).branch ⟨U, ⟨rfl, p⟩⟩ σ.matrix)).PosSemidef := fun p ↦
    (R.run .instruments (c2 p)).posSemidef_branch_apply _
      ((R.run .instruments c1).posSemidef_branch_apply _ σ.posSemidef)
  unfold wt
  rw [hbr]
  erw [Matrix.ofReal_trace_re_tsum hsumm hpsd]
  rw [tsum_prod', tsum_bool]
  have hfalse : (∑' log : OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z),
      ENNReal.ofReal (((R.run .instruments (c2 (false, log))).branch ⟨U, ⟨rfl, true⟩⟩
        ((R.run .instruments c1).branch ⟨U, ⟨rfl, (false, log)⟩⟩ σ.matrix)).trace.re)) = 0 := by
    refine (tsum_congr fun log ↦ ?_).trans tsum_zero
    have h0 : (R.run .instruments (c2 (false, log))).branch ⟨U, ⟨rfl, true⟩⟩
        ((R.run .instruments c1).branch ⟨U, ⟨rfl, (false, log)⟩⟩ σ.matrix) = 0 := by
      dsimp only [c2]
      erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_of_ne _ (by
        intro h; cases h), LinearMap.zero_apply]
    simp [h0]
  rw [hfalse, zero_add]
  refine tsum_congr fun log ↦ ?_
  have h1 : (R.run .instruments (c2 (true, log))).branch ⟨U, ⟨rfl, true⟩⟩
      ((R.run .instruments c1).branch ⟨U, ⟨rfl, (true, log)⟩⟩ σ.matrix) =
      ((R.run .instruments c1).post σ ⟨U, ⟨rfl, (true, log)⟩⟩).matrix := by
    dsimp only [c2]
    erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_self]
    rfl
  change ENNReal.ofReal (((R.run .instruments (c2 (true, log))).branch ⟨U, ⟨rfl, true⟩⟩
      ((R.run .instruments c1).branch ⟨U, ⟨rfl, (true, log)⟩⟩ σ.matrix)).trace.re) = _
  rw [h1]; rfl

private theorem keepReads_preserves_hwLab {X Z : Type} [Fintype X] [DecidableEq X]
    [AddCommGroup X] [Nonempty X] [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z]
    {m : ℕ} (W : Hw X Z) {Y' : QReg → Type} :
    ∀ {A : QReg} (prog : QuantumComp LocalSig.instruments.{0} (mixSpec X Z Unit Unit m) Y' A),
      OnlyPorts (KeepReadOnlyPort (X := X) (Z := Z) (m := m)) prog →
      ∀ (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))),
        QuerySupportedOn (fun p : A × HwReg X Z M0 ↦ p.2.2.1) {W} ρ.matrix →
        ∀ y, QuerySupportedOn (fun p : y.1 × HwReg X Z M0 ↦ p.2.2.1) {W}
          (((mixR X Z m m0).run LocalSig.Interp.instruments.{0} prog).post ρ y).matrix
  | A, .pure y, _, ρ, hρ, y' => by
      change QuerySupportedOn _ _ (((mixR X Z m m0).run LocalSig.Interp.instruments.{0} (QuantumComp.pure y)).branch y' ρ.matrix)
      erw [QuantumRuntime.run_pure]
      by_cases hy : y' = ⟨A, y⟩
      · subst hy; erw [DSubInstrument.branch_ret_self]; exact hρ
      · erw [DSubInstrument.branch_ret_of_ne _ hy, LinearMap.zero_apply]; exact querySupportedOn_zero _ _
  | _, .liftBind (.prim o) k, hp, ρ, hρ, y' => by
      change QuerySupportedOn _ _ (((mixR X Z m m0).run LocalSig.Interp.instruments.{0}
        (QuantumComp.primBind o fun b ↦ k ⟨b⟩)).branch y' ρ.matrix)
      erw [QuantumRuntime.run_primBind, DSubInstrument.branch_bind_apply]
      refine QuerySupportedOn.tsum fun b ↦ ?_
      refine keepReads_preserves_hwLab W (k ⟨b⟩) (hp ⟨b⟩) ((o.2.2.frame (QReg.of (HwReg X Z M0))).post ρ b) ?_ y'
      intro q₁ q₂ hq
      change ((o.2.2.frame (QReg.of (HwReg X Z M0))).branch b ρ.matrix) q₁ q₂ ≠ 0 at hq
      erw [DSubInstrument.branch_frame_apply, MatrixMap.amplify_apply] at hq
      by_cases hz : ρ.matrix.submatrix (fun a ↦ (a, q₁.2)) (fun a ↦ (a, q₂.2)) = 0
      · rw [hz, map_zero] at hq; exact absurd rfl hq
      · obtain ⟨a₁, a₂, ha⟩ : ∃ a₁ a₂, ρ.matrix (a₁, q₁.2) (a₂, q₂.2) ≠ 0 := by
          by_contra hall; push Not at hall; apply hz; ext a₁ a₂; exact hall a₁ a₂
        exact hρ (a₁, q₁.2) (a₂, q₂.2) ha
  | _, .liftBind (.query i E ℓ) k, hp, ρ, hρ, y' => by
      change QuerySupportedOn _ _ (((mixR X Z m m0).run LocalSig.Interp.instruments.{0}
        (QuantumComp.queryBind i E ℓ fun r ↦ k ⟨r⟩)).branch y' ρ.matrix)
      erw [QuantumRuntime.run_queryBind, DSubInstrument.branch_bind_apply]
      refine QuerySupportedOn.tsum fun r ↦ ?_
      refine keepReads_preserves_hwLab W (k ⟨r⟩) (hp.2 ⟨r⟩) (((mixR X Z m m0).queryStep i E ℓ).post ρ r) ?_ y'
      cases i with
      | inr _ => exact hp.1.elim
      | inl i1 =>
          cases i1 with
          | inr _ => exact hp.1.elim
          | inl i2 =>
              cases i2 with
              | inr _ => exact hp.1.elim
              | inl i3 =>
                  cases i3 with
                  | inl _ => exact hp.1.elim
                  | inr c =>
                      intro ⟨⟨b₁, e₁⟩, s₁⟩ ⟨⟨b₂, e₂⟩, s₂⟩ hne
                      change (((mixR X Z m m0).queryStep (.inl (.inl (.inl (.inr c)))) E ℓ).branch r ρ.matrix)
                        ((b₁, e₁), s₁) ((b₂, e₂), s₂) ≠ 0 at hne
                      erw [branch_queryStep_apply' (mixR X Z m m0) (.inl (.inl (.inl (.inr c)))) E ℓ r
                        ρ.matrix b₁ b₂ e₁ e₂ s₁ s₂] at hne
                      erw [mixR_branch (X := X) (Z := Z) (S := Unit) (M' := Unit) m m0
                        (.inl (.inl (.inl (.inr c)))) r] at hne
                      change ((MatrixMap.conj (hwReadKraus c r))
                        (ρ.matrix.submatrix (fun p ↦ (ℓ.symm (p.1, e₁), p.2))
                          (fun p ↦ (ℓ.symm (p.1, e₂), p.2)))) (b₁, s₁) (b₂, s₂) ≠ 0 at hne
                      have hkeep : ∀ s' s, hwReadMat c r s' s ≠ 0 → s'.2.1 = s.2.1 := fun s' s h ↦ by
                        cases c with
                        | readH z upd => exact (readKrausH_keeps_dk_dk' z upd r h).2
                        | readK x upd => exact (readKrausK_keeps_dh_dk'_ne x upd r h).2.2.1
                        | readK' x upd => exact (readKrausK'_keeps_dh_dk_ne x upd r h).2.2.1
                      have hkraus : hwReadKraus c r = (1 : Matrix U U ℂ) ⊗ₖ hwReadMat c r := by
                        cases c <;> rfl
                      rw [hkraus, MatrixMap.conj_apply, Matrix.mul_apply] at hne
                      obtain ⟨q₂, _, hq₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
                      rw [Matrix.mul_apply] at hq₂
                      obtain ⟨q₁, _, hq₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hq₂)
                      have hρ0 := right_ne_zero_of_mul hq₁
                      simp only [submatrix_apply] at hρ0
                      obtain ⟨hW1, hW2⟩ := hρ _ _ hρ0
                      have hk1 : hwReadMat c r s₁ q₁.2 ≠ 0 := by
                        have h := left_ne_zero_of_mul hq₁
                        simp only [kroneckerMap_apply, mul_ne_zero_iff] at h
                        exact h.2
                      have hk2 : hwReadMat c r s₂ q₂.2 ≠ 0 := by
                        have h := right_ne_zero_of_mul hq₂
                        simp only [conjTranspose_apply, star_ne_zero, kroneckerMap_apply, mul_ne_zero_iff] at h
                        exact h.2
                      exact ⟨(hkeep s₁ q₁.2 hk1).trans hW1, (hkeep s₂ q₂.2 hk2).trans hW2⟩

private theorem upClosed_throughUnion_poly {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (W : Hw X Z) {S : Set (Dbs X Z)} (hS : UpClosed S) :
    UpClosed (throughUnion W S) where
  h D hD z u hz := by
    change union W (Function.update D.h z (some u), D.k, D.k') ∈ S
    by_cases hW : W.1 z = none
    · have heq : union W (Function.update D.h z (some u), D.k, D.k') =
          { union W (D.h, D.k, D.k') with h := Function.update (union W (D.h, D.k, D.k')).h z (some u) } := by
        cases D; simp only [union, hwView, DbReg.toDbs]; congr 1
        funext z'; by_cases h' : z' = z <;> simp [h', hW]
      rw [heq]; exact hS.h _ hD z u (by simp [union, hwView, DbReg.toDbs, hW, hz])
    · have heq : union W (Function.update D.h z (some u), D.k, D.k') = union W (D.h, D.k, D.k') := by
        cases D; simp only [union, hwView, DbReg.toDbs]; congr 1
        funext z'; by_cases h' : z' = z
        · subst h'; cases hWz : W.1 z' <;> simp_all
        · simp [h']
      rw [heq]; exact hD
  k D hD x u hx := by
    change union W (D.h, Function.update D.k x (some u), D.k') ∈ S
    by_cases hW : W.2.1 x = none
    · have heq : union W (D.h, Function.update D.k x (some u), D.k') =
          { union W (D.h, D.k, D.k') with k := Function.update (union W (D.h, D.k, D.k')).k x (some u) } := by
        cases D; simp only [union, hwView, DbReg.toDbs]; congr 1
        funext x'; by_cases h' : x' = x <;> simp [h', hW]
      rw [heq]; exact hS.k _ hD x u (by simp [union, hwView, DbReg.toDbs, hW, hx])
    · have heq : union W (D.h, Function.update D.k x (some u), D.k') = union W (D.h, D.k, D.k') := by
        cases D; simp only [union, hwView, DbReg.toDbs]; congr 1
        funext x'; by_cases h' : x' = x
        · subst h'; cases hWx : W.2.1 x' <;> simp_all
        · simp [h']
      rw [heq]; exact hD
  k' D hD x u hx := by
    change union W (D.h, D.k, Function.update D.k' x (some u)) ∈ S
    by_cases hW : W.2.2 x = none
    · have heq : union W (D.h, D.k, Function.update D.k' x (some u)) =
          { union W (D.h, D.k, D.k') with k' := Function.update (union W (D.h, D.k, D.k')).k' x (some u) } := by
        cases D; simp only [union, hwView, DbReg.toDbs]; congr 1
        funext x'; by_cases h' : x' = x <;> simp [h', hW]
      rw [heq]; exact hS.k' _ hD x u (by simp [union, hwView, DbReg.toDbs, hW, hx])
    · have heq : union W (D.h, D.k, Function.update D.k' x (some u)) = union W (D.h, D.k, D.k') := by
        cases D; simp only [union, hwView, DbReg.toDbs]; congr 1
        funext x'; by_cases h' : x' = x
        · subst h'; cases hWx : W.2.2 x' <;> simp_all
        · simp [h']
      rw [heq]; exact hD

private theorem wt_le_diagMass_of_readsRecorded_poly {X Z : Type}
    [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (W : Hw X Z) (B : Set (HwReg X Z M0))
    (log : OracleSpec.QueryLog (spongeOSpec X Z)) {errR : ℝ} (herr_nn : 0 ≤ errR)
    (τ : SubState (QReg.of (U × QReg.of (HwReg X Z M0))))
    (hrec : (1 - errR) * τ.matrix.trace.re ≤
      (((1 : Matrix U U ℂ) ⊗ₖ agreeReg (M' := M0) log) * τ.matrix).trace.re)
    (hW_τ : QuerySupportedOn (fun p : U × HwReg X Z M0 ↦ p.2.2.1) {W} τ.matrix)
    (hagree : ∀ D : DbReg X Z, DbReg.Agrees log (hwView W D) → ∀ m', (D, W, m') ∈ B) :
    wt τ ≤ diagMass (liftHw (A := U) B) τ.matrix + ENNReal.ofReal errR * wt τ := by
  classical
  have htr_eq : ((((1 : Matrix U U ℂ) ⊗ₖ agreeReg (M' := M0) log) * τ.matrix).trace.re) =
      ∑ p : U × HwReg X Z M0,
        (if DbReg.Agrees log (hwView p.2.2.1 p.2.1) then 1 else 0) * (τ.matrix p p).re := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply,
      agreeReg, diagonal_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte, one_mul]; split_ifs <;> simp
    · intro q _ hq
      have h1 : p.1 = q.1 := Subsingleton.elim _ _
      have h2 : p.2 ≠ q.2 := fun h ↦ hq (Prod.ext h1.symm h.symm)
      simp [h2]
    · intro h; exact absurd (Finset.mem_univ p) h
  have htr_ag_nn : 0 ≤ (((1 : Matrix U U ℂ) ⊗ₖ agreeReg (M' := M0) log) * τ.matrix).trace.re := by
    rw [htr_eq]
    exact Finset.sum_nonneg fun p _ ↦ by
      have hnn : 0 ≤ (τ.matrix p p).re := (Complex.nonneg_iff.mp τ.posSemidef.diag_nonneg).1
      split_ifs <;> linarith
  have hagree_le : ENNReal.ofReal ((((1 : Matrix U U ℂ) ⊗ₖ agreeReg (M' := M0) log) * τ.matrix).trace.re) ≤
      diagMass (liftHw (A := U) B) τ.matrix := by
    rw [htr_eq, ENNReal.ofReal_sum_of_nonneg fun p _ ↦ by
      have hnn : 0 ≤ (τ.matrix p p).re := (Complex.nonneg_iff.mp τ.posSemidef.diag_nonneg).1
      split_ifs <;> linarith]
    unfold diagMass
    refine Finset.sum_le_sum fun p _ ↦ ?_
    by_cases hdiag0 : τ.matrix p p = 0
    · simp [hdiag0]
    · by_cases hag : DbReg.Agrees log (hwView p.2.2.1 p.2.1)
      · have hWp : p.2.2.1 = W := (hW_τ p p hdiag0).1
        have hmem : p ∈ liftHw (A := U) B := by
          change p.2 ∈ B
          rcases p with ⟨a, D, W', m'⟩
          dsimp only at hWp hag ⊢
          subst hWp
          exact hagree D hag m'
        simp [hag, Set.indicator_of_mem hmem]
      · simp [hag]
  have hreal : τ.matrix.trace.re ≤
      (((1 : Matrix U U ℂ) ⊗ₖ agreeReg (M' := M0) log) * τ.matrix).trace.re + errR * τ.matrix.trace.re := by
    linarith
  have htr_nn : 0 ≤ τ.matrix.trace.re := τ.posSemidef.trace_re_nonneg
  calc wt τ
      = ENNReal.ofReal τ.matrix.trace.re := rfl
    _ ≤ ENNReal.ofReal ((((1 : Matrix U U ℂ) ⊗ₖ agreeReg (M' := M0) log) * τ.matrix).trace.re +
          errR * τ.matrix.trace.re) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal ((((1 : Matrix U U ℂ) ⊗ₖ agreeReg (M' := M0) log) * τ.matrix).trace.re) +
          ENNReal.ofReal (errR * τ.matrix.trace.re) :=
        ENNReal.ofReal_add htr_ag_nn (mul_nonneg herr_nn htr_nn)
    _ ≤ diagMass (liftHw (A := U) B) τ.matrix + ENNReal.ofReal errR * wt τ := by
        rw [ENNReal.ofReal_mul herr_nn]
        exact add_le_add hagree_le le_rfl

private theorem freshBound_congr_poly {X Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {S₁ S₂ : Set (Dbs X Z)}
    [inst₁ : DecidablePred (· ∈ S₁)] [inst₂ : DecidablePred (· ∈ S₂)] {t : ℕ} {ε : ℝ≥0∞}
    (heq : S₁ = S₂) (h : FreshBound S₁ t ε) : FreshBound S₂ t ε := by
  subst heq
  have hi : inst₁ = inst₂ := Subsingleton.elim _ _
  subst hi
  exact h

/-- **Core Verification Suffix Amplitude Bound**:
Starting from any `NoBotState` `σ` supported on `W_tree` with `dbGrade ≤ G`, the square-root
probability that `verSuffix` accepts `o` is bounded by the square-root `diagMass` of
`TargetBad7 π xmssOut (xmssTarget ... sm)` on `σ`, plus `verErr (dbGrade W_tree + G + verReads + 1) * wt σ ^ (1/2)`. -/
theorem rpow_wt_verSuffix_le_diagMass (b : Fin (H + 1)) {n m : ℕ}
    {t₀ : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    (hπ : PermGood π 18) (hS : SparseLines π)
    {P : Fin n → Word} (hP : GoodP P) {starts : Fin n → Idx → Fin V → Word}
    {surr : Fin n → Fin H → Word}
    (hDC : DistinctChains b (spongePerm t₀ π) P starts)
    {memo : SigMemo n} {sm : SlotMemo n} (o : Output n)
    (hLSA : LogSlotAgree b t₀ π P starts surr o.2 memo sm)
    {G : ℕ} (σ : SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))))
    (hsupp : SupportedW (treeHw b π P starts surr t₀) G σ)
    (hnb : NoBotState σ) :
    let W_tree := treeHw b π P starts surr t₀
    let B_sm : Set (HwReg QuantumBridge.X QuantumBridge.Z M0) :=
      {s | liveEv W_tree (TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr sm)) s}
    wt (A := QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
      (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
        (verSuffix (m := m) b t₀ π P starts surr o)).post σ ⟨U, ⟨rfl, true⟩⟩) ^ (2⁻¹ : ℝ) ≤
      diagMass (liftHw (A := U) B_sm) σ.matrix ^ (2⁻¹ : ℝ) +
        verErr (dbGrade W_tree + G + verReads + 1) * wt σ ^ (2⁻¹ : ℝ) := by
  classical
  dsimp only
  set W_tree := treeHw b π P starts surr t₀
  set S7 := TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr sm)
  set B_sm : Set (HwReg QuantumBridge.X QuantumBridge.Z M0) := {s | liveEv W_tree S7 s}
  set R := mixR QuantumBridge.X QuantumBridge.Z m m0
  set prog := verSuffixLog (m := m) b t₀ π P starts surr o
  set errR := readError QuantumBridge.X QuantumBridge.Z verBlocks verBlocks verBlocks
  have hlog0 : DecompLog (A := U) [] σ.matrix := decompLog_nil_of_noBotState hnb
  have hW_supp : QuerySupportedOn (fun p : U × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2.2.1) {W_tree} σ.matrix :=
    fun p q hne ↦ let ⟨h1, h2⟩ := hsupp p q hne; ⟨h1.1, h2.1⟩
  have hG_supp : QuerySupportedOn (fun p : U × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ dbGrade p.2.1)
      (Set.Iic G) σ.matrix :=
    fun p q hne ↦ let ⟨h1, h2⟩ := hsupp p q hne; ⟨h1.2.2, h2.2.2⟩
  have herr_nn : 0 ≤ errR := by unfold errR readError; positivity
  -- Step 1: Per-log `readsRecorded` inequality
  have hper_log (log : OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z)) :
      let τ : SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) :=
        (R.run .instruments prog).post σ ⟨U, ⟨rfl, (true, log)⟩⟩
      wt τ ≤ diagMass (liftHw (A := U) B_sm) τ.matrix + ENNReal.ofReal errR * wt τ := by
    intro τ
    by_cases h0 : τ.matrix = 0
    · simp [wt, h0]
    · obtain ⟨hdl, hrh, hrk, hrk', hagree⟩ := decompLog_verSuffixLog b hP hDC o hLSA hlog0 log h0
      have hrec := readsRecorded log hrh hrk hrk' τ.posSemidef hdl
      have hW_τ : QuerySupportedOn (fun p : U × HwReg QuantumBridge.X QuantumBridge.Z M0 ↦ p.2.2.1)
          {W_tree} τ.matrix :=
        keepReads_preserves_hwLab W_tree prog (onlyPorts_verSuffixLog b t₀ π P starts surr o) σ hW_supp
          ⟨U, ⟨rfl, (true, log)⟩⟩
      exact wt_le_diagMass_of_readsRecorded_poly W_tree B_sm log herr_nn τ hrec hW_τ
        (fun D hD _ ↦ hagree D hD)
  -- Step 2: Sum over `log` and embed into all leaves `y` of `verSuffixLog`
  have hsum_ver :
      wt (A := QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
        ((R.run .instruments (verSuffix (m := m) b t₀ π P starts surr o)).post σ ⟨U, ⟨rfl, true⟩⟩) ≤
      (∑' y : Σ u, QuantumComp₂.Leaf U (Bool × OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z)) u,
        diagMass (liftHw (A := y.1) B_sm) ((R.run .instruments prog).post σ y).matrix) +
      ENNReal.ofReal errR * wt σ := by
    rw [wt_verSuffix_eq_tsum_verSuffixLog]
    have h1 := tsum_le_tsum hper_log
    rw [tsum_add, ENNReal.tsum_mul_left] at h1
    refine h1.trans (add_le_add ?_ (mul_le_mul_right ?_ _))
    · let emb : OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z) →
          Σ u, QuantumComp₂.Leaf U (Bool × OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z)) u :=
        fun log ↦ ⟨U, ⟨rfl, (true, log)⟩⟩
      have hemb : Function.Injective emb := fun _ _ h ↦ by cases h; rfl
      exact tsum_comp_le_tsum_of_injective hemb
        (fun y ↦ diagMass (liftHw (A := y.1) B_sm) ((R.run .instruments prog).post σ y).matrix)
    · let emb : OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z) →
          Σ u, QuantumComp₂.Leaf U (Bool × OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z)) u :=
        fun log ↦ ⟨U, ⟨rfl, (true, log)⟩⟩
      have hemb : Function.Injective emb := fun _ _ h ↦ by cases h; rfl
      exact (tsum_comp_le_tsum_of_injective hemb
        (fun y ↦ ENNReal.ofReal (((R.run .instruments prog).branch y σ.matrix).trace.re))).trans
        ((R.run .instruments prog).isCPTNIFamily.tsum_ofReal_trace_re_le σ.posSemidef)
  -- Step 3: Take `^ (1/2)` and apply `rpow_eventWeight_mixR_keepReads_le`
  have hrpow1 : wt (A := QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
        ((R.run .instruments (verSuffix (m := m) b t₀ π P starts surr o)).post σ ⟨U, ⟨rfl, true⟩⟩) ^ (2⁻¹ : ℝ) ≤
      (∑' y : Σ u, QuantumComp₂.Leaf U (Bool × OracleSpec.QueryLog (spongeOSpec QuantumBridge.X QuantumBridge.Z)) u,
        diagMass (liftHw (A := y.1) B_sm) ((R.run .instruments prog).post σ y).matrix) ^ (2⁻¹ : ℝ) +
      (ENNReal.ofReal errR * wt σ) ^ (2⁻¹ : ℝ) :=
    (ENNReal.rpow_le_rpow hsum_ver (by norm_num)).trans
      (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num))
  have hup : ∀ W m', UpClosed (slice B_sm W m') := fun _ _ ↦
    upClosed_throughUnion_poly W_tree
      (upClosed_targetBad7 (π := π) (out := xmssOut) (tgt := xmssTarget b t₀ π P starts surr sm))
  have hfb : ∀ W m', FreshBound (slice B_sm W m') (G + verReads + 1) (verStepEps (dbGrade W_tree + G + verReads + 1)) :=
    fun _ _ ↦ by
      have h := freshBound_throughUnion_xmssTarget b (t₀ := t₀) hπ hS P starts surr sm W_tree (G + verReads)
      have heq : dbGrade W_tree + (G + verReads + 1) = dbGrade W_tree + G + verReads + 1 := by omega
      rw [heq] at h
      exact freshBound_congr_poly rfl h
  have hkeep := rpow_eventWeight_mixR_keepReads_le B_sm hup
    (verStepEps_ne_top (dbGrade W_tree + G + verReads + 1)) hfb prog
    (onlyPorts_verSuffixLog b t₀ π P starts surr o) (isChargeBound_verSuffixLog b t₀ π P starts surr o)
    (N := G + verReads) (t := G) le_rfl hG_supp hnb
  refine hrpow1.trans ((add_le_add hkeep le_rfl).trans ?_)
  have hsplit : (diagMass (liftHw (A := U) B_sm) σ.matrix +
      (verReads : ℝ≥0∞) * keepCost QuantumBridge.X QuantumBridge.Z (verStepEps (dbGrade W_tree + G + verReads + 1)) * wt σ) ^ (2⁻¹ : ℝ) ≤
      diagMass (liftHw (A := U) B_sm) σ.matrix ^ (2⁻¹ : ℝ) +
      ((verReads : ℝ≥0∞) * keepCost QuantumBridge.X QuantumBridge.Z (verStepEps (dbGrade W_tree + G + verReads + 1)) * wt σ) ^ (2⁻¹ : ℝ) :=
    ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
  refine (add_le_add (add_le_add le_rfl hsplit) le_rfl).trans ?_
  have hr1 : (verStepEps (dbGrade W_tree + G + verReads + 1) * wt σ) ^ (2⁻¹ : ℝ) =
      verStepEps (dbGrade W_tree + G + verReads + 1) ^ (2⁻¹ : ℝ) * wt σ ^ (2⁻¹ : ℝ) :=
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  have hr2 : ((verReads : ℝ≥0∞) * keepCost QuantumBridge.X QuantumBridge.Z
        (verStepEps (dbGrade W_tree + G + verReads + 1)) * wt σ) ^ (2⁻¹ : ℝ) =
      ((verReads : ℝ≥0∞) * keepCost QuantumBridge.X QuantumBridge.Z
        (verStepEps (dbGrade W_tree + G + verReads + 1))) ^ (2⁻¹ : ℝ) * wt σ ^ (2⁻¹ : ℝ) :=
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  have hr3 : (ENNReal.ofReal errR * wt σ) ^ (2⁻¹ : ℝ) =
      ENNReal.ofReal errR ^ (2⁻¹ : ℝ) * wt σ ^ (2⁻¹ : ℝ) :=
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  rw [hr1, hr2, hr3, verErr, add_mul, add_mul, ← mul_assoc]
  have hassoc : ∀ a b c d : ℝ≥0∞, (a + (b + c)) + d = b + (a + c + d) := fun a b c d ↦ by
    ac_rfl
  rw [hassoc]

end VerSuffixBound

/-! ## Section 4: Lifting `rpow_wt_verSuffix_le_diagMass` through `evalRun cfgUncut` -/

section EvalRunVerSuffix

/-- Every `some (R_b, digs)` outcome emitted by `mixRandomizerAux` consists of a valid 20-byte
word `R_w.toList` and a valid digit list `digitsOfWord h_w`. -/
def ValidRandRes (res : Option (Bytes × List ℕ)) : Prop :=
  ∀ R_b digs, res = some (R_b, digs) → ∃ R_w h_w : Word, R_b = R_w.toList ∧ digs = digitsOfWord h_w

private theorem verErr_mono {T₁ T₂ : ℕ} (h : T₁ ≤ T₂) : verErr T₁ ≤ verErr T₂ := by
  have hcb : crossBound T₁ ≤ crossBound T₂ := by unfold crossBound; gcongr
  have hstep : verStepEps T₁ ≤ verStepEps T₂ := by
    unfold verStepEps
    exact max_le_max le_rfl (by gcongr)
  have hkc : keepCost QuantumBridge.X QuantumBridge.Z (verStepEps T₁) ≤
      keepCost QuantumBridge.X QuantumBridge.Z (verStepEps T₂) := by
    unfold keepCost
    exact add_le_add (add_le_add hstep le_rfl) le_rfl
  unfold verErr
  gcongr

private theorem posSemidef_eq_zero_of_diag_eq_zero' {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) {p : α} (hp : M p p = 0) (q : α) :
    M p q = 0 ∧ M q p = 0 := by
  have hherm : M q p = star (M p q) := by
    simpa [conjTranspose_apply] using (congrFun (congrFun hM.isHermitian q) p).symm
  have h1 : M p q = 0 := by
    by_contra hne
    by_cases hpq : p = q
    · exact hne (hpq ▸ hp)
    · have hquad (t : ℝ) : 0 ≤ t * 2 + t ^ 2 * (M q q).re := by
        let z : ℂ := (t : ℂ) * star (M p q)
        let v : α → ℂ := fun a ↦ if a = p then 1 else if a = q then z else 0
        have hnn := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 v)).1
        have hmv (a : α) : (M *ᵥ v) a = M a p + z * M a q := by
          simp only [Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_add p q hpq (fun k _ hk ↦ by simp [v, hk.1, hk.2])
              (fun h ↦ absurd (Finset.mem_univ p) h) (fun h ↦ absurd (Finset.mem_univ q) h)]
          simp [v, Ne.symm hpq, mul_comm]
        have hdot : (star v ⬝ᵥ (M *ᵥ v)) =
            (t : ℂ) * (star (M p q) * M p q + M p q * star (M p q)) +
              ((t : ℂ) ^ 2 * (M p q * star (M p q))) * M q q := by
          simp only [dotProduct]
          rw [Finset.sum_eq_add p q hpq (fun k _ hk ↦ by simp [v, hk.1, hk.2])
              (fun h ↦ absurd (Finset.mem_univ p) h) (fun h ↦ absurd (Finset.mem_univ q) h)]
          rw [hmv p, hmv q]
          simp only [Pi.star_apply, v, z, ↓reduceIte, Ne.symm hpq, star_one, one_mul, hp, zero_add,
            star_mul', Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply, hherm]
          ring
        have hre : (star v ⬝ᵥ (M *ᵥ v)).re =
            Complex.normSq (M p q) * (t * 2 + t ^ 2 * (M q q).re) := by
          have hns : M p q * star (M p q) = (Complex.normSq (M p q) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj]
          have hns' : star (M p q) * M p q = (Complex.normSq (M p q) : ℂ) := by
            rw [mul_comm, hns]
          rw [hdot, hns, hns', ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
              ← Complex.ofReal_mul]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          ring
        rw [hre] at hnn
        exact nonneg_of_mul_nonneg_right hnn (Complex.normSq_pos.mpr hne)
      have hqq : 0 ≤ (M q q).re := (Complex.nonneg_iff.mp (hM.diag_nonneg (i := q))).1
      set d := (M q q).re
      have hd1 : 0 < d + 1 := by linarith
      have hbad := hquad (-(1 / (d + 1)))
      have hcalc : -(1 / (d + 1)) * 2 + (-(1 / (d + 1))) ^ 2 * d < 0 := by
        have h1' : (-(1 / (d + 1))) ^ 2 * d ≤ (-(1 / (d + 1))) ^ 2 * (d + 1) := by nlinarith
        have h2' : -(1 / (d + 1)) * 2 + (-(1 / (d + 1))) ^ 2 * (d + 1) = -(1 / (d + 1)) := by
          field_simp; ring
        have h3' : 0 < 1 / (d + 1) := by positivity
        linarith
      linarith
  exact ⟨h1, by rw [hherm, h1, star_zero]⟩

private theorem matrix_eq_zero_of_wt_eq_zero {A : QReg} {σ : SubState A} (h : wt σ = 0) :
    σ.matrix = 0 := by
  have htr : σ.matrix.trace.re = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp h) σ.posSemidef.trace_re_nonneg
  have hdiag : ∀ p : A, σ.matrix p p = 0 := fun p ↦ by
    have hsum : ∑ q : A, (σ.matrix q q).re = 0 := by
      simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using htr
    have hre0 : (σ.matrix p p).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ (Complex.nonneg_iff.mp σ.posSemidef.diag_nonneg).1).mp
        hsum p (Finset.mem_univ p)
    have him0 : (σ.matrix p p).im = 0 := (Complex.nonneg_iff.mp σ.posSemidef.diag_nonneg).2.symm
    exact Complex.ext hre0 him0
  ext p q
  exact (posSemidef_eq_zero_of_diag_eq_zero' σ.posSemidef (hdiag p) q).1

private theorem mixSpongeHash_singleton_bind' {X Z S M' : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] [AddCommGroup X] [AddCommGroup Z]
    [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M'] {m : ℕ} {β : Type}
    (π : Equiv.Perm (X × Z)) (x : X) (k : X → QComp (mixSpec X Z S M' m) U U β) :
    (mixSpongeHash π [x]).bind k =
      (mixReadK x fun m' _ ↦ m').bind fun ok ↦
        let p := π (x, ok.getD 0)
        (mixReadK' p.1 fun m' _ ↦ m').bind fun ok' ↦
          (mixReadH (p.2 + ok'.getD 0) fun m' _ ↦ m').bind fun oh ↦
            k (p.1 + oh.getD 0) := by
  unfold mixSpongeHash mixReadAbsorb mixReadStep
  simp only [zero_add]
  refine (FreeM₂.bind_assoc _ _ _).trans ?_
  refine (FreeM₂.bind_assoc _ _ _).trans ?_
  refine (FreeM₂.bind_assoc _ _ _).trans ?_
  refine congrArg _ (funext fun ok ↦ ?_)
  refine (FreeM₂.bind_assoc _ _ _).trans ?_
  refine congrArg _ (funext fun ok' ↦ ?_)
  refine (FreeM₂.bind_assoc _ _ _).trans ?_
  refine congrArg _ (funext fun oh ↦ ?_)
  rfl

private theorem qcomp_bind_congr' {X Z S M' : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M']
    {m : ℕ} {A B C : QReg} {α β : Type} (c : QComp (mixSpec X Z S M' m) A B α)
    {k₁ k₂ : α → QComp (mixSpec X Z S M' m) B C β} (h : ∀ a, k₁ a = k₂ a) :
    c.bind k₁ = c.bind k₂ := by
  simp only [funext h]

private theorem mixRandomizerAux_unfold' {m : ℕ}
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P root : Word) (e : Idx) (msg : Msg) (w : Word) (attempts c : ℕ) :
    mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π P root e.val msg
      (Spec.toNat w.toList) (attempts + 1) c =
      let x_c := digitsBlock P root e msg (shiftWord w c)
      (mixReadK x_c fun m' _ ↦ m').bind fun ok ↦
        let p := π (x_c, ok.getD 0)
        (mixReadK' p.1 fun m' _ ↦ m').bind fun ok' ↦
          (mixReadH (p.2 + ok'.getD 0) fun m' _ ↦ m').bind fun oh ↦
            if (digitsOfWord (wordOf160 (truncate160 (p.1 + oh.getD 0)))).sum = T then
              (IFreeM.pure ⟨rfl, some ((shiftWord w c).toList,
                digitsOfWord (wordOf160 (truncate160 (p.1 + oh.getD 0))))⟩ :
                QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U _)
            else mixRandomizerAux π P root e.val msg (Spec.toNat w.toList) attempts (c + 1) := by
  have h1 : mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π P root e.val msg
      (Spec.toNat w.toList) (attempts + 1) c =
      (mixRandStep (S := Unit) (M' := Unit) (m := m) π P root e.val msg (Spec.toNat w.toList) c).bind fun res ↦
        match res with
        | some a => (IFreeM.pure ⟨rfl, some a⟩ : QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U _)
        | none => mixRandomizerAux π P root e.val msg (Spec.toNat w.toList) attempts (c + 1) := by
    unfold mixRandomizerAux
    rw [mixRetry]
    exact qcomp_bind_congr' _ fun res ↦ by cases res <;> rfl
  rw [h1]
  unfold mixRandStep
  have hRw : be N ((Spec.toNat w.toList + c) % 2 ^ (8 * N)) = (shiftWord w c).toList :=
    (shiftWord_toList w c).symm
  dsimp only
  rw [hRw, blocks_digitsInput_eq_singleton]
  refine (FreeM₂.bind_assoc _ _ _).trans ?_
  refine (mixSpongeHash_singleton_bind' π _ _).trans ?_
  refine qcomp_bind_congr' _ fun ok ↦ qcomp_bind_congr' _ fun ok' ↦ qcomp_bind_congr' _ fun oh ↦ ?_
  generalize digitsOfWord (wordOf160 (truncate160 ((π (digitsBlock P root e msg (shiftWord w c), ok.getD 0)).1 + oh.getD 0))) = ds
  by_cases hsum : ds.sum = T
  · simp only [hsum, ↓reduceIte]; rfl
  · simp only [hsum, ↓reduceIte]; rfl

private theorem wt_sum_eq_poly {A : QReg} {ι : Type} [Fintype ι] (σ : SubState A)
    (τ : ι → SubState A) (hsum : σ.matrix = ∑ i, (τ i).matrix) :
    wt σ = ∑ i, wt (τ i) := by
  unfold wt
  rw [hsum, Matrix.trace_sum, Complex.re_sum,
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (τ i).posSemidef.trace_re_nonneg]

private theorem mul_rpow_inv_two_eq (E a : ℝ≥0∞) :
    E * a ^ (2⁻¹ : ℝ) = (E ^ 2 * a) ^ (2⁻¹ : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast E 2,
      ← ENNReal.rpow_mul]
  norm_num

private theorem rpow_inv_two_tsum_le_add_mul_wt {ι : Type} {f g w : ι → ℝ≥0∞} {E W : ℝ≥0∞}
    (h : ∀ i, f i ^ (2⁻¹ : ℝ) ≤ g i ^ (2⁻¹ : ℝ) + E * w i ^ (2⁻¹ : ℝ))
    (hw : ∑' i, w i ≤ W) :
    (∑' i, f i) ^ (2⁻¹ : ℝ) ≤ (∑' i, g i) ^ (2⁻¹ : ℝ) + E * W ^ (2⁻¹ : ℝ) := by
  have h' : ∀ i, f i ^ (2⁻¹ : ℝ) ≤ g i ^ (2⁻¹ : ℝ) + (E ^ 2 * w i) ^ (2⁻¹ : ℝ) := fun i ↦ by
    rw [← mul_rpow_inv_two_eq]; exact h i
  refine (rpow_inv_two_tsum_le_of_le_add h').trans (add_le_add le_rfl ?_)
  rw [ENNReal.tsum_mul_left, ← mul_rpow_inv_two_eq]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow hw (by norm_num)) E

private theorem rpow_inv_two_sum_le_add_mul_wt {ι : Type} [Fintype ι] {f g w : ι → ℝ≥0∞} {E W : ℝ≥0∞}
    (h : ∀ i, f i ^ (2⁻¹ : ℝ) ≤ g i ^ (2⁻¹ : ℝ) + E * w i ^ (2⁻¹ : ℝ))
    (hw : ∑ i, w i ≤ W) :
    (∑ i, f i) ^ (2⁻¹ : ℝ) ≤ (∑ i, g i) ^ (2⁻¹ : ℝ) + E * W ^ (2⁻¹ : ℝ) := by
  simpa only [tsum_fintype] using rpow_inv_two_tsum_le_add_mul_wt h (by simpa only [tsum_fintype] using hw)

private theorem rpow_inv_two_avg_le_add_mul_wt {ι : Type} [Fintype ι] [Nonempty ι]
    {f g : ι → ℝ≥0∞} {E W : ℝ≥0∞}
    (h : ∀ i, f i ^ (2⁻¹ : ℝ) ≤ g i ^ (2⁻¹ : ℝ) + E * W ^ (2⁻¹ : ℝ)) :
    (avg f) ^ (2⁻¹ : ℝ) ≤ (avg g) ^ (2⁻¹ : ℝ) + E * W ^ (2⁻¹ : ℝ) := by
  have h' : ∀ i, f i ^ (2⁻¹ : ℝ) ≤ g i ^ (2⁻¹ : ℝ) + (E ^ 2 * W) ^ (2⁻¹ : ℝ) := fun i ↦ by
    rw [← mul_rpow_inv_two_eq]; exact h i
  refine (rpow_inv_two_avg_le_of_le_add h').trans (add_le_add le_rfl ?_)
  rw [avg_const, ← mul_rpow_inv_two_eq]

/-- Every nonzero outcome of `mixRandomizerAux` satisfies `ValidRandRes`. -/
private theorem mixRandomizerAux_validRandRes {m : ℕ}
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P root : Word) (e : Idx) (msg : Msg) (w : Word) (E : QReg) :
    ∀ (attempts c : ℕ)
      (ρ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))))
      (res : Option (Bytes × List ℕ)),
      ¬ValidRandRes res →
      (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
        (frameComp E (mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π P root e.val msg
          (Spec.toNat w.toList) attempts c))).post
        ρ ⟨QReg.of (U × E), ⟨rfl, res⟩⟩).matrix = 0
  | 0, c, ρ, res, hinv => by
      have hne : res ≠ none := fun h ↦ hinv (fun _ _ h' ↦ by cases h.symm.trans h')
      have h0 : mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π P root e.val msg
          (Spec.toNat w.toList) 0 c =
          (QuantumComp.pure ⟨rfl, none⟩ : QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U _) := by
        unfold mixRandomizerAux; rw [mixRetry]; rfl
      rw [h0]
      ext ⟨⟨u₁, e₁⟩, s₁⟩ ⟨⟨u₂, e₂⟩, s₂⟩
      have hu₁ : u₁ = () := Subsingleton.elim _ _; subst hu₁
      have hu₂ : u₂ = () := Subsingleton.elim _ _; subst hu₂
      have hbr := run_frameComp_branch_apply (mixR QuantumBridge.X QuantumBridge.Z m m0) E
        (QuantumComp.pure ⟨rfl, none⟩ : QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U (Option (Bytes × List ℕ)))
        res ρ.matrix () () e₁ e₂ s₁ s₂
      change (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
        (frameComp E (QuantumComp.pure ⟨rfl, none⟩ :
          QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U (Option (Bytes × List ℕ))))).branch
        ⟨QReg.of (U × E), ⟨rfl, res⟩⟩ ρ.matrix) (((), e₁), s₁) (((), e₂), s₂) = 0
      rw [hbr]
      erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_of_ne _ (by
        intro h; exact hne (by cases h; rfl)), LinearMap.zero_apply]
      rfl
  | attempts + 1, c, ρ, res, hinv => by
      let F (b : Option (Bytes × List ℕ))
          (σ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))) : ℝ≥0∞ :=
        if b = res then wt σ else 0
      have hF0 : ∀ b σ, σ.matrix = 0 → F b σ = 0 := fun b σ h0 ↦ by
        dsimp only [F]; split_ifs <;> simp [h0, wt]
      have hFadd : ∀ b σ {ι : Type} [Fintype ι] (τ : ι → _), σ.matrix = ∑ i, (τ i).matrix →
          F b σ = ∑ i, F b (τ i) := fun b σ _ _ τ hsum ↦ by
        dsimp only [F]
        by_cases hb : b = res
        · simp only [hb, ↓reduceIte]; exact wt_sum_eq_poly σ τ hsum
        · simp only [hb, ↓reduceIte, Finset.sum_const_zero]
      have hzero : (∑' b : Option (Bytes × List ℕ),
          F b (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
            (frameComp E (mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π P root e.val msg
              (Spec.toNat w.toList) (attempts + 1) c))).post ρ ⟨QReg.of (U × E), ⟨rfl, b⟩⟩)) = 0 := by
        rw [mixRandomizerAux_unfold' π P root e msg w attempts c, tsum_post_frameComp_bind E _ _ F hFadd ρ]
        refine Finset.sum_eq_zero fun ok _ ↦ ?_
        rw [post_frameComp_mixReadK, tsum_post_frameComp_bind E _ _ F hFadd _]
        refine Finset.sum_eq_zero fun ok' _ ↦ ?_
        rw [post_frameComp_mixReadK', tsum_post_frameComp_bind E _ _ F hFadd _]
        refine Finset.sum_eq_zero fun oh _ ↦ ?_
        rw [post_frameComp_mixReadH]
        by_cases hsum : (digitsOfWord (wordOf160 (truncate160 ((π (digitsBlock P root e msg (shiftWord w c), ok.getD 0)).1 + oh.getD 0)))).sum = T
        · simp only [hsum, ↓reduceIte]
          change (∑' b : Option (Bytes × List ℕ), F b (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
            (frameComp E (IFreeM.pure ⟨rfl, some _⟩))).post _ ⟨QReg.of (U × E), ⟨rfl, b⟩⟩)) = 0
          rw [tsum_post_frameComp_pure E _ F hF0 _]
          dsimp only [F]
          have hne : some ((shiftWord w c).toList,
              digitsOfWord (wordOf160 (truncate160 ((π (digitsBlock P root e msg (shiftWord w c), ok.getD 0)).1 + oh.getD 0)))) ≠ res := by
            intro heq; apply hinv
            intro R_b digs h'
            have hp := Option.some.inj (heq.trans h')
            exact ⟨shiftWord w c, wordOf160 (truncate160 ((π (digitsBlock P root e msg (shiftWord w c), ok.getD 0)).1 + oh.getD 0)),
              (Prod.mk.inj hp).1.symm, (Prod.mk.inj hp).2.symm⟩
          simp [hne]
        · simp only [hsum, ↓reduceIte]
          refine tsum_eq_zero_iff.mpr fun b ↦ ?_
          dsimp only [F]
          by_cases hb : b = res
          · subst hb
            simp only [↓reduceIte]
            let ρ1 := (readOptInst (QReg.of (U × E)) (.readK (digitsBlock P root e msg (shiftWord w c)) fun m' _ ↦ m')).post ρ ok
            let ρ2 := (readOptInst (QReg.of (U × E)) (.readK' (π (digitsBlock P root e msg (shiftWord w c), ok.getD 0)).1 fun m' _ ↦ m')).post ρ1 ok'
            let ρ3 := (readOptInst (QReg.of (U × E)) (.readH ((π (digitsBlock P root e msg (shiftWord w c), ok.getD 0)).2 + ok'.getD 0) fun m' _ ↦ m')).post ρ2 oh
            have hih := mixRandomizerAux_validRandRes (m := m) π P root e msg w E attempts (c + 1) ρ3 b hinv
            simp only [wt]; erw [hih, Matrix.trace_zero, Complex.zero_re]; exact ENNReal.ofReal_zero
          · simp only [hb, ↓reduceIte]
      have hwt0 : wt (A := QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
          (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
          (frameComp E (mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π P root e.val msg
            (Spec.toNat w.toList) (attempts + 1) c))).post ρ ⟨QReg.of (U × E), ⟨rfl, res⟩⟩) = 0 := by
        have h := (tsum_eq_zero_iff.mp hzero) res
        simpa only [F, ↓reduceIte] using h
      exact matrix_eq_zero_of_wt_eq_zero hwt0

private theorem evalTries_cfgUncut_rpow_le (b : Fin (H + 1)) {n m : ℕ} (A : ℕ) (isFresh : Bool)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (u : Fin n) (r : Req) (w : Word) (E : QReg)
    (K₁ K₂ : Option (Bytes × List ℕ) →
      SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞)
    (hK₁0 : ∀ res σ, σ.matrix = 0 → K₁ res σ = 0)
    (err : ℝ≥0∞) :
    ∀ (rem c G : ℕ), rem + c ≤ A →
      ∀ (ρ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
        SupportedW W_tree G ρ → NoBotState ρ →
        (∀ res σ, ValidRandRes res → SupportedW W_tree (G + 3 * (A - c)) σ → NoBotState σ →
          K₁ res σ ^ (2⁻¹ : ℝ) ≤ K₂ res σ ^ (2⁻¹ : ℝ) + err * wt σ ^ (2⁻¹ : ℝ)) →
        evalTries (m := m) b cfgUncut A isFresh t₀ π P starts surr W_tree u r w E K₁ rem c ρ ^ (2⁻¹ : ℝ) ≤
          evalTries (m := m) b cfgUncut A isFresh t₀ π P starts surr W_tree u r w E K₂ rem c ρ ^ (2⁻¹ : ℝ) +
            err * wt ρ ^ (2⁻¹ : ℝ)
  | 0, c, G, hle, ρ, hsupp, hnb, hK => by
      unfold evalTries
      simp only [cfgUncut, Bool.false_eq_true, ↓reduceIte]
      let tail := frameComp E (mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π (P u)
        (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)) r.1.val r.2
        (Spec.toNat w.toList) (A - c) c)
      let d_tail : DSubInstrument (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
          (Option (Bytes × List ℕ))
          (fun _ ↦ (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))).carrier) :=
        leafInst ((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments tail)
      have hpost (res : Option (Bytes × List ℕ)) :
          (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments tail).post
            ρ ⟨QReg.of (U × E), ⟨rfl, res⟩⟩) = d_tail.post ρ res :=
        (post_leafInst _ ρ res).symm
      refine rpow_inv_two_tsum_le_add_mul_wt
        (w := fun res ↦ wt (d_tail.post ρ res))
        (fun res ↦ ?_) (tsum_wt_post_le d_tail ρ)
      rw [← hpost res]
      by_cases hv : ValidRandRes res
      · exact hK res _ hv
          (supportedW_mixRandomizerAux π (P u) (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)) r.1 r.2 w E (A - c) c G hsupp res)
          (noBotState_mixR_run tail hnb _)
      · have h0 := mixRandomizerAux_validRandRes (m := m) π (P u)
          (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)) r.1 r.2 w E (A - c) c ρ res hv
        rw [hK₁0 res _ h0, ENNReal.zero_rpow_of_pos (by norm_num)]
        exact zero_le
  | rem + 1, c, G, hle, ρ, hsupp, hnb, hK => by
      have hop : ∀ {A : QReg} (S : Set (HwReg QuantumBridge.X QuantumBridge.Z M0))
          (σ : SubState (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
          optRetain false S σ = σ := fun _ _ ↦ rfl
      unfold evalTries
      dsimp only
      simp only [show cfgUncut.cutK' = false from rfl, show cfgUncut.cutH = false from rfl,
        show cfgUncut.cutPre = false from rfl, Bool.false_and, hop]
      let roots := fun u' ↦ rootVal b (spongePerm t₀ π) (P u') (starts u') (surr u')
      let R_w := shiftWord w c
      let x_c := digitsBlock (P u) (roots u) r.1 r.2 R_w
      let dK := readOptInst (X := QuantumBridge.X) (Z := QuantumBridge.Z) (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')
      refine rpow_inv_two_sum_le_add_mul_wt (w := fun ok ↦ wt (dK.post ρ ok)) (fun ok ↦ ?_)
        (by simpa only [tsum_fintype] using tsum_wt_post_le dK ρ)
      let ρ1 := dK.post ρ ok
      have hsupp1 : SupportedW W_tree (G + 1) ρ1 := supportedW_readOptInst (.readK x_c fun m' _ ↦ m') rfl hsupp ok
      have hnb1 : NoBotState ρ1 := noBotState_readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m') hnb ok
      let p := π (x_c, ok.getD 0)
      let dK' := readOptInst (X := QuantumBridge.X) (Z := QuantumBridge.Z) (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')
      refine rpow_inv_two_sum_le_add_mul_wt (w := fun ok' ↦ wt (dK'.post ρ1 ok')) (fun ok' ↦ ?_)
        (by simpa only [tsum_fintype] using tsum_wt_post_le dK' ρ1)
      let ρ2 := dK'.post ρ1 ok'
      have hsupp2 : SupportedW W_tree (G + 1 + 1) ρ2 := supportedW_readOptInst (.readK' p.1 fun m' _ ↦ m') rfl hsupp1 ok'
      have hnb2 : NoBotState ρ2 := noBotState_readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m') hnb1 ok'
      let z_out := p.2 + ok'.getD 0
      let dH := readOptInst (X := QuantumBridge.X) (Z := QuantumBridge.Z) (QReg.of (U × E)) (.readH z_out fun m' _ ↦ m')
      refine rpow_inv_two_sum_le_add_mul_wt (w := fun oh ↦ wt (dH.post ρ2 oh)) (fun oh ↦ ?_)
        (by simpa only [tsum_fintype] using tsum_wt_post_le dH ρ2)
      let ρ3 := dH.post ρ2 oh
      have hsupp3 : SupportedW W_tree (G + 1 + 1 + 1) ρ3 := supportedW_readOptInst (.readH z_out fun m' _ ↦ m') rfl hsupp2 oh
      have hnb3 : NoBotState ρ3 := noBotState_readOptInst (QReg.of (U × E)) (.readH z_out fun m' _ ↦ m') hnb2 oh
      let h := wordOf160 (truncate160 (p.1 + oh.getD 0))
      let digs := digitsOfWord h
      change (if digs.sum = T then K₁ (some (R_w.toList, digs)) ρ3
          else evalTries (m := m) b cfgUncut A isFresh t₀ π P starts surr W_tree u r w E K₁ rem (c + 1) ρ3) ^ (2⁻¹ : ℝ) ≤
        (if digs.sum = T then K₂ (some (R_w.toList, digs)) ρ3
          else evalTries (m := m) b cfgUncut A isFresh t₀ π P starts surr W_tree u r w E K₂ rem (c + 1) ρ3) ^ (2⁻¹ : ℝ) +
        err * wt ρ3 ^ (2⁻¹ : ℝ)
      by_cases hsum : digs.sum = T
      · simp only [hsum, ↓reduceIte]
        have hv : ValidRandRes (some (R_w.toList, digs)) := fun R_b d' h' ↦ by
          have hp := Option.some.inj h'
          exact ⟨R_w, h, (Prod.mk.inj hp).1.symm, (Prod.mk.inj hp).2.symm⟩
        have hsupp3' : SupportedW W_tree (G + 3 * (A - c)) ρ3 :=
          fun p₁ p₂ hne ↦ let ⟨h1, h2⟩ := hsupp3 p₁ p₂ hne
            ⟨⟨h1.1, h1.2.1, h1.2.2.trans (by omega)⟩, ⟨h2.1, h2.2.1, h2.2.2.trans (by omega)⟩⟩
        exact hK (some (R_w.toList, digs)) ρ3 hv hsupp3' hnb3
      · simp only [hsum, ↓reduceIte]
        have hgrade_eq : G + 1 + 1 + 1 + 3 * (A - (c + 1)) = G + 3 * (A - c) := by omega
        exact evalTries_cfgUncut_rpow_le b A isFresh t₀ π P starts surr W_tree u r w E K₁ K₂ hK₁0 err
          rem (c + 1) (G + 1 + 1 + 1) (by omega) ρ3 hsupp3 hnb3
          (fun res σ hv hs hnb' ↦ hK res σ hv (hgrade_eq ▸ hs) hnb')

private theorem evalRun_zero_of_matrix_zero (b : Fin (H + 1)) {n m : ℕ} {α : Type} (cfg : RunCfg) (L A : ℕ)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (F : Option α → SlotMemo n →
      SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞)
    (hF : ∀ oa sm σ, F oa sm σ ≤ wt σ)
    {B : QReg} (x : QuantumComp LocalSig.instruments.{0} (spec (Rpm m) n) (QuantumComp₂.Leaf U (Option α)) B)
    (sm : SlotMemo n) (ρ : SubState (QReg.of (B × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))))
    (h0 : ρ.matrix = 0) :
    evalRun (m := m) b cfg L A t₀ π P starts surr W_tree F x sm ρ = 0 := by
  have hle := evalRun_le_wt (m := m) b cfg L A t₀ π P starts surr W_tree F hF x sm ρ
  have hwt0 : wt ρ = 0 := by simp [wt, h0]
  rw [hwt0] at hle
  exact le_antisymm hle zero_le

private theorem evalRun_uncut_verSuffix_aux (b : Fin (H + 1)) {n m : ℕ}
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (L : ℕ) (hLA : L ≤ ATTEMPTS) (G_max : ℕ) (err : ℝ≥0∞)
    (F₁ F₂ : Option (Output n) → SlotMemo n →
      SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞)
    (hF₁_le : ∀ oo sm σ, F₁ oo sm σ ≤ wt σ)
    (hnone_eq : ∀ sm σ, F₁ none sm σ = F₂ none sm σ)
    (hleaf : ∀ (fg : Forgery n) (log : Log n) (memo : SigMemo n) (sm : SlotMemo n) (G : ℕ)
      (σ : SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
      LogSlotAgree b t₀ π P starts surr log memo sm → G ≤ G_max → SupportedW W_tree G σ → NoBotState σ →
      F₁ (some (fg, log)) sm σ ^ (2⁻¹ : ℝ) ≤ F₂ (some (fg, log)) sm σ ^ (2⁻¹ : ℝ) + err * wt σ ^ (2⁻¹ : ℝ)) :
    ∀ {B : QReg} (x : QuantumComp LocalSig.instruments.{0} (spec (Rpm m) n) (QuantumComp₂.Leaf U (Forgery n)) B)
      (q s : ℕ),
      IFreeM.IsChargeBound x (charge directPort) q →
      IFreeM.IsChargeBound x (charge signPort) s →
      OnlyValidSign b x →
      ∀ (log : Log n) (memo : SigMemo n) (sm : SlotMemo n),
        LogSlotAgree b t₀ π P starts surr log memo sm →
        ∀ (G : ℕ), G + 6 * m * q + 3 * s * ATTEMPTS ≤ G_max →
          ∀ (ρ : SubState (QReg.of (B × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
            SupportedW W_tree G ρ → NoBotState ρ →
            evalRun (m := m) b cfgUncut L ATTEMPTS t₀ π P starts surr W_tree F₁
              (memoAbort (logSigns logLeaf x log) memo) sm ρ ^ (2⁻¹ : ℝ) ≤
            evalRun (m := m) b cfgUncut L ATTEMPTS t₀ π P starts surr W_tree F₂
              (memoAbort (logSigns logLeaf x log) memo) sm ρ ^ (2⁻¹ : ℝ) +
            err * wt ρ ^ (2⁻¹ : ℝ) := by
  intro B x
  induction x using IFreeM.inductionOn with
  | pure A v =>
      intro q s _ _ _ log memo sm hLSA G hG ρ hsupp hnb
      rcases v with ⟨hEq, fg⟩; subst hEq
      exact hleaf fg log memo sm G ρ hLSA (by omega) hsupp hnb
  | liftBind B cmd next ih =>
      intro q s hq hs hvalid log memo sm hLSA G hG ρ hsupp hnb
      have hq' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hq
      have hs' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hs
      cases cmd with
      | prim o =>
          rcases o with ⟨Ω, nextO, ins⟩
          let dF : DSubInstrument (QReg.of (B × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) Ω
              (fun ω ↦ (QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))).carrier) :=
            ins.frame (QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))
          refine rpow_inv_two_tsum_le_add_mul_wt
            (w := fun ω ↦ wt (A := QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) (dF.post ρ ω))
            (fun ω ↦ ?_)
            (tsum_wt_post_le (A := QReg.of (B × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
              (Y := fun ω ↦ QReg.of (nextO ω × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) dF ρ)
          exact ih ⟨ω⟩ q s
            (by simpa [charge, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hq'.2 ⟨ω⟩)
            (by simpa [charge, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hs'.2 ⟨ω⟩)
            (hvalid ⟨ω⟩)
            log memo sm hLSA G hG (dF.post ρ ω) (supportedW_frame ins hsupp ω) (noBotState_frame ins hnb ω)
      | query i E ℓ =>
          cases i with
          | direct d =>
              have hq1 : 1 ≤ q := by simpa [charge, directPort] using hq'.1
              have hq_next : IFreeM.IsChargeBound (next ⟨()⟩) (charge directPort) (q - 1) := by
                simpa [charge, directPort, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hq'.2 ⟨()⟩
              have hs_next : IFreeM.IsChargeBound (next ⟨()⟩) (charge signPort) s := by
                simpa [charge, signPort, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hs'.2 ⟨()⟩
              have hG' : G + 6 * m + 6 * m * (q - 1) + 3 * s * ATTEMPTS ≤ G_max := by
                have h1 := Nat.sub_add_cancel hq1; nlinarith
              let blk := layerBlock Unit Unit (m := m) π d E ℓ
              let ρ' := (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments blk).post
                ρ ⟨QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E), ⟨rfl, ()⟩⟩)
              have hstep := ih ⟨()⟩ (q - 1) s hq_next hs_next (hvalid ⟨()⟩) log memo sm hLSA (G + 6 * m) hG' ρ'
                (supportedW_layerBlock π d E ℓ hsupp)
                (noBotState_mixR_run blk hnb _)
              refine hstep.trans (add_le_add le_rfl (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (by norm_num)) _))
              exact wt_layerBlock_le π d E ℓ ρ
          | sign u r =>
              have hs1 : 1 ≤ s := by simpa [charge, signPort] using hs'.1
              have he_r : r.1.val < 2 ^ b.val := hvalid.1
              have hq_next (ans : Resp) : IFreeM.IsChargeBound (next ⟨ans⟩) (charge directPort) q := by
                simpa [charge, directPort, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hq'.2 ⟨ans⟩
              have hs_next (ans : Resp) : IFreeM.IsChargeBound (next ⟨ans⟩) (charge signPort) (s - 1) := by
                simpa [charge, signPort, QuantumComp.toIPFunctor, QuantumComp.onDown, QuantumComp.Cmd.next] using hs'.2 ⟨ans⟩
              let ρ0 : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) :=
                ((SubInstrument.relabel (B := QReg.of (U × E)) ℓ).frame
                  (QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))).post ρ ()
              have hwt0 : wt (A := QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) ρ0 =
                  wt (A := QReg.of (B × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) ρ :=
                wt_relabel_eq (B := QReg.of (U × E)) (D := QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)) ℓ ρ
              have hsupp0 : SupportedW W_tree G ρ0 := supportedW_relabel (B := QReg.of (U × E)) ℓ hsupp
              have hnb0 : NoBotState ρ0 := noBotState_relabel (B := QReg.of (U × E)) ℓ hnb
              cases hm : memo (u, r.1, r.2) with
              | some sig =>
                  have hma : memoAbort (logSigns logLeaf (IFreeM.liftBind (.query (.sign u r) E ℓ) next) log) memo =
                      QuantumComp.primBind (L := LocalSig.instruments.{0}) (spec := spec (Rpm m) n)
                        ⟨Unit, fun _ ↦ QReg.of (U × E), SubInstrument.relabel ℓ⟩
                        fun _ ↦ memoAbort (logSigns logLeaf (next ⟨some sig⟩) (log ++ [((u, r), some sig)])) memo := by
                    change memoAbort (IFreeM.liftBind (.query (.sign u r) E ℓ) _) memo = _
                    simp only [memoAbort, hm]
                    rfl
                  rw [hma]
                  change (∑' _ : Unit, evalRun (m := m) b cfgUncut L ATTEMPTS t₀ π P starts surr W_tree F₁
                      (memoAbort (logSigns logLeaf (next ⟨some sig⟩) (log ++ [((u, r), some sig)])) memo) sm ρ0) ^ (2⁻¹ : ℝ) ≤
                    (∑' _ : Unit, evalRun (m := m) b cfgUncut L ATTEMPTS t₀ π P starts surr W_tree F₂
                      (memoAbort (logSigns logLeaf (next ⟨some sig⟩) (log ++ [((u, r), some sig)])) memo) sm ρ0) ^ (2⁻¹ : ℝ) +
                    err * wt ρ ^ (2⁻¹ : ℝ)
                  simp only [tsum_fintype, Fintype.sum_unique]
                  have hG' : G + 6 * m * q + 3 * (s - 1) * ATTEMPTS ≤ G_max := by
                    have h1 := Nat.sub_add_cancel hs1; nlinarith
                  rw [← hwt0]
                  exact ih ⟨some sig⟩ q (s - 1) (hq_next (some sig)) (hs_next (some sig))
                    (hvalid.2 ⟨some sig⟩)
                    (log ++ [((u, r), some sig)]) memo sm (logSlotAgree_repeat hLSA hm) G hG' ρ0 hsupp0 hnb0
              | none =>
                  have hma : memoAbort (logSigns logLeaf (IFreeM.liftBind (.query (.sign u r) E ℓ) next) log) memo =
                      QuantumComp.queryBind (L := LocalSig.instruments.{0}) (spec := spec (Rpm m) n)
                        (Port.sign u r) E ℓ fun ans ↦
                        match ans with
                        | none => QuantumComp.primBind (L := LocalSig.instruments.{0}) (spec := spec (Rpm m) n)
                            ⟨QReg.of (U × E), fun _ ↦ U, measToU (QReg.of (U × E))⟩
                            fun _ ↦ QuantumComp.pure ⟨rfl, none⟩
                        | some sig => memoAbort (logSigns logLeaf (next ⟨some sig⟩) (log ++ [((u, r), some sig)]))
                            (Function.update memo (u, r.1, r.2) (some sig)) := by
                    change memoAbort (IFreeM.liftBind (.query (.sign u r) E ℓ) _) memo = _
                    simp only [memoAbort, hm]
                    rfl
                  rw [hma, evalRun_queryBind_sign, evalRun_queryBind_sign]
                  dsimp only
                  simp only [show cfgUncut.cutWin = false from rfl, optRetain, Bool.false_eq_true, ↓reduceIte]
                  rw [← hwt0]
                  refine rpow_inv_two_avg_le_add_mul_wt fun w ↦ ?_
                  refine evalTries_cfgUncut_rpow_le b ATTEMPTS (decide (sm (u, r.1) = .fresh))
                    t₀ π P starts surr W_tree u r w E _ _
                    (fun res σ h0 ↦ evalRun_zero_of_matrix_zero b cfgUncut L ATTEMPTS t₀ π P starts surr
                      W_tree F₁ hF₁_le _ _ σ h0)
                    err L 0 G (by omega) ρ0 hsupp0 hnb0
                    fun res ρ_end hv hsupp_e hnb_e ↦ ?_
                  cases res with
                  | none =>
                      dsimp only [Option.map]
                      have heq_none :
                          evalRun (m := m) b cfgUncut L ATTEMPTS t₀ π P starts surr W_tree F₁
                            (QuantumComp.primBind ⟨QReg.of (U × E), fun _ ↦ U, measToU (QReg.of (U × E))⟩
                              fun _ ↦ QuantumComp.pure ⟨rfl, none⟩)
                            (updateSlotMemo sm u r.1 r.2 none) ρ_end =
                          evalRun (m := m) b cfgUncut L ATTEMPTS t₀ π P starts surr W_tree F₂
                            (QuantumComp.primBind ⟨QReg.of (U × E), fun _ ↦ U, measToU (QReg.of (U × E))⟩
                              fun _ ↦ QuantumComp.pure ⟨rfl, none⟩)
                            (updateSlotMemo sm u r.1 r.2 none) ρ_end :=
                        tsum_congr fun ω ↦ hnone_eq _ _
                      rw [heq_none]
                      exact le_self_add
                  | some pair =>
                      rcases pair with ⟨R_b, digs⟩
                      obtain ⟨R_w, h_w, rfl, rfl⟩ := hv R_b digs rfl
                      dsimp only [Option.map]
                      have hG' : G + 3 * ATTEMPTS + 6 * m * q + 3 * (s - 1) * ATTEMPTS ≤ G_max := by
                        have h1 := Nat.sub_add_cancel hs1; nlinarith
                      have hsupp_e' : SupportedW W_tree (G + 3 * ATTEMPTS) ρ_end := by
                        simpa only [Nat.sub_zero] using hsupp_e
                      exact ih ⟨some (assembleSig b t₀ π P starts surr u r.1 R_w.toList (digitsOfWord h_w))⟩
                        q (s - 1) (hq_next _) (hs_next _)
                        (hvalid.2 _)
                        (log ++ [((u, r), some (assembleSig b t₀ π P starts surr u r.1 R_w.toList (digitsOfWord h_w)))])
                        (Function.update memo (u, r.1, r.2)
                          (some (assembleSig b t₀ π P starts surr u r.1 R_w.toList (digitsOfWord h_w))))
                        (updateSlotMemo sm u r.1 r.2 (some (R_w.toList, digitsOfWord h_w)))
                        (logSlotAgree_fresh hLSA u r he_r R_w h_w)
                        (G + 3 * ATTEMPTS) hG' ρ_end hsupp_e' hnb_e

/-- **Run-2 Uncut Verification-Suffix Elimination**:
Replacing the `verSuffix` leaf functional `F_uncut` by `F_target` (`wt` on `none`, `diagMass` of
`TargetBad7 π xmssOut (xmssTarget ... sm)` on `some`) in `evalRun cfgUncut` on `memoAbort (logged x)`
adds at most `verErr (dbGrade W_tree + 6 * m * q + 3 * s * ATTEMPTS + verReads + 1)` in square-root
amplitude. -/
theorem evalRun_uncut_verSuffix_le_target (b : Fin (H + 1)) {n m : ℕ}
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (hπ : PermGood π 18) (hS : SparseLines π)
    (P : Fin n → Word) (hP : GoodP P) (starts : Fin n → Idx → Fin V → Word)
    (surr : Fin n → Fin H → Word)
    (hDC : DistinctChains b (spongePerm t₀ π) P starts)
    (x : QComp (spec (Rpm m) n) U U (Forgery n)) (q s : ℕ)
    (hq : IFreeM.IsChargeBound x (charge directPort) q)
    (hs : IFreeM.IsChargeBound x (charge signPort) s)
    (hvalid : OnlyValidSign b x) :
    let W_tree := treeHw b π P starts surr t₀
    let ρ₀ : SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) :=
      (SubState.basis ()).prod (initAt W_tree)
    let x' := memoAbort (logged x) (fun _ ↦ none)
    let L := Spec.Gen.triesBound
    let postOpt : Option (Output n) → QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U Bool :=
      fun oo ↦ match oo with
        | none => IFreeM.pure ⟨rfl, true⟩
        | some o => verSuffix (m := m) b t₀ π P starts surr o
    let F_uncut : Option (Output n) → SlotMemo n →
        SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞ :=
      fun oo _ σ ↦ wt (A := QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
        (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments (postOpt oo)).post σ ⟨U, ⟨rfl, true⟩⟩)
    let F_target : Option (Output n) → SlotMemo n →
        SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞ :=
      fun oo sm σ ↦ match oo with
        | none => wt σ
        | some _ => diagMass (liftHw (A := U)
            {s | liveEv W_tree (TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr sm)) s}) σ.matrix
    evalRun (m := m) b cfgUncut L ATTEMPTS t₀ π P starts surr W_tree F_uncut x' (initSlotMemo n) ρ₀ ^ (2⁻¹ : ℝ) ≤
      evalRun (m := m) b cfgUncut L ATTEMPTS t₀ π P starts surr W_tree F_target x' (initSlotMemo n) ρ₀ ^ (2⁻¹ : ℝ) +
        verErr (dbGrade W_tree + (6 * m * q + 3 * s * ATTEMPTS) + verReads + 1) := by
  dsimp only
  let W_tree := treeHw b π P starts surr t₀
  let postOpt : Option (Output n) → QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U Bool :=
    fun oo ↦ match oo with
      | none => IFreeM.pure ⟨rfl, true⟩
      | some o => verSuffix (m := m) b t₀ π P starts surr o
  let F_uncut : Option (Output n) → SlotMemo n →
      SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞ :=
    fun oo _ σ ↦ wt (A := QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
      (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments (postOpt oo)).post σ ⟨U, ⟨rfl, true⟩⟩)
  let F_target : Option (Output n) → SlotMemo n →
      SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞ :=
    fun oo sm σ ↦ match oo with
      | none => wt σ
      | some _ => diagMass (liftHw (A := U)
          {s | liveEv W_tree (TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr sm)) s}) σ.matrix
  have hLA : Spec.Gen.triesBound ≤ ATTEMPTS := by norm_num [Spec.Gen.triesBound, ATTEMPTS]
  have hF₁_le : ∀ oo sm σ, F_uncut oo sm σ ≤ wt σ := fun oo _ σ ↦ by
    let d_run : DSubInstrument (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
        (Σ u, QuantumComp₂.Leaf U Bool u) (fun q ↦ q.1 × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)) :=
      (mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments (postOpt oo)
    let d0 := leafInst d_run
    have hle := (le_tsum (fun b ↦ wt (d0.post σ b)) true).trans (tsum_wt_post_le d0 σ)
    have hpost : d0.post σ true = d_run.post σ ⟨U, ⟨rfl, true⟩⟩ := post_leafInst d_run σ true
    change wt (A := QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) (d_run.post σ ⟨U, ⟨rfl, true⟩⟩) ≤ wt σ
    rw [← hpost]; exact hle
  have hnone_eq : ∀ sm σ, F_uncut none sm σ = F_target none sm σ := fun _ σ ↦ by
    dsimp only [F_uncut, F_target, postOpt]
    have hbr : (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
        (IFreeM.pure ⟨rfl, true⟩ :
          QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U Bool)).post
        σ ⟨U, ⟨rfl, true⟩⟩).matrix = σ.matrix := by
      change ((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
        (IFreeM.pure ⟨rfl, true⟩ :
          QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U Bool)).branch
        ⟨U, ⟨rfl, true⟩⟩ σ.matrix = σ.matrix
      erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_self]; rfl
    exact congrArg (fun M : Matrix _ _ ℂ ↦ ENNReal.ofReal M.trace.re) hbr
  have hleaf : ∀ (fg : Forgery n) (log : Log n) (memo : SigMemo n) (sm : SlotMemo n) (G : ℕ)
      (σ : SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
      LogSlotAgree b t₀ π P starts surr log memo sm → G ≤ 6 * m * q + 3 * s * ATTEMPTS →
      SupportedW W_tree G σ → NoBotState σ →
      F_uncut (some (fg, log)) sm σ ^ (2⁻¹ : ℝ) ≤
        F_target (some (fg, log)) sm σ ^ (2⁻¹ : ℝ) +
          verErr (dbGrade W_tree + (6 * m * q + 3 * s * ATTEMPTS) + verReads + 1) * wt σ ^ (2⁻¹ : ℝ) :=
    fun fg log memo sm G σ hLSA hG hsupp hnb ↦
      (rpow_wt_verSuffix_le_diagMass (m := m) b hπ hS hP hDC (fg, log) hLSA σ hsupp hnb).trans
        (add_le_add le_rfl (mul_le_mul_left (verErr_mono (by dsimp only [W_tree]; omega)) _))
  have h := evalRun_uncut_verSuffix_aux (m := m) b t₀ π P starts surr W_tree
    Spec.Gen.triesBound hLA (6 * m * q + 3 * s * ATTEMPTS)
    (verErr (dbGrade W_tree + (6 * m * q + 3 * s * ATTEMPTS) + verReads + 1))
    F_uncut F_target hF₁_le hnone_eq hleaf x q s hq hs hvalid
    [] (fun _ ↦ none) (initSlotMemo n) (logSlotAgree_init b t₀ π P starts surr)
    0 (by omega) ((SubState.basis ()).prod (initAt W_tree))
    (supportedW_initAt _) (noBotState_initAt _)
  have hwt1 : wt (A := QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))
      ((SubState.basis ()).prod (initAt W_tree)) = 1 :=
    wt_initAt_prod _
  rw [hwt1, ENNReal.one_rpow, mul_one] at h
  exact h

end EvalRunVerSuffix

end leanXMSS.QuantumGame.Xmss.VerSuffix
