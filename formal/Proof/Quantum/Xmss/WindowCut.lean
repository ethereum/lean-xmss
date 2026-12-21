module

public import Proof.Quantum.Xmss.Window
public import Proof.Quantum.Xmss.UnopenedBound

@[expose] public section

/-!
# Run-2 Truncation, Lazy `R0` Sampling, and the Four Amortized `Twin` Cuts

This module bridges the fixed-function detached XMSS game (for fixed `W_tree = treeHw π P starts t₀`
and `t : ConsistentT X Z W_tree`) to the clean-pruned game `evalRun cfgClean` on `mixR` where every
signing request has:

1. **Source-level memoization & truncation (`memoAbort`, `memoAbort_coupling`)**: on `runtimeOf O`,
   real `ATTEMPTS`-try signing is bounded by `memoAbort x` against `triesBound`-try signing,
   returning `none` (abort) on `TruncFail` and making at most one signing query per `(u, e, msg)`.
2. **Exact `fnMixR → mix1R → mixR` bridge (`avg_consistent_fnMixR_eq_mixR_initAt`)**: averaging
   `compileMix` over `t : ConsistentT X Z W_tree` equals running on `mixR` from `initAt W_tree`.
3. **Exact lazy `R0` equivalence (`avg_R0_evalDistMap_eq_evalRun_uncut`)**: averaging over eager
   `R0 : Fin n → Idx → Msg → Word` equals on-the-fly lazy sampling `evalRun cfgUncut`.
4. **Four amortized `Twin` cuts (`window_clean_bound`)**:
   - **Cut 1 (`ClearWindow`)**: `√((L / 2^160) * (K_tree + 6 * m * q))`
   - **Cut 2 (`FreshK'`)**: `√(s * L * (18 * T / 2^512))`
   - **Cut 3 (`FreshH`)**: `√(s * L * (T / 2^512))`
   - **Cut 4 (`PreSignGood` + `TruncFail → 0`)**:
     `√((K_tree + 6 * m * q) / codeWords + s * L / codeWords + s / 2^160)`
-/

open Matrix Finset MeasureTheory IPFunctor
open scoped ENNReal Kronecker ComplexOrder Classical

namespace leanXMSS.QuantumGame.Xmss.WindowCut

open Model Spec Keccak
open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Sponge.Short _root_.Quantum.QuantumRuntime
open _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly _root_.Quantum.Parallel
open leanXMSS.QuantumGame leanXMSS.QuantumGame.Parallel
open leanXMSS.QuantumGame.Parallel.Qrpm leanXMSS.QuantumGame.Parallel.Qrpm.Round
open leanXMSS.QuantumGame.Xmss leanXMSS.QuantumGame.Xmss.Schedule
open leanXMSS.QuantumGame.Xmss.MixBridge leanXMSS.QuantumGame.Xmss.CompileBridge
open leanXMSS.QuantumGame.Xmss.StaticTree leanXMSS.QuantumGame.Xmss.UnopenedBound
open leanXMSS.QuantumGame.Xmss.Window QuantumBridge

/-- Trivial metadata register `(∅, ())` for Run 2 (all memos live in the classical meta-recursion). -/
abbrev M0 := Finset Unit × Unit

def m0 : M0 := (∅, ())

/-- Initial `HwReg` state with `W` pre-installed and empty adversary database `D`. -/
noncomputable def initAt {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (W : Hw X Z) : SubState (QReg.of (HwReg X Z M0)) :=
  SubState.basis ((Database.empty, Database.empty, Database.empty), W, m0)

/-! ## Section 1: Signature assembly & source-level `memoAbort` coupling -/

section MemoAbort

/-- Deterministic signature assembly from `t₀` once `(R, x)` is obtained from `DIGITS` at pruning `b`.
For any `t : ConsistentT X Z (treeHw b π P starts surr t₀)` and `e.val < 2 ^ b.val`, this matches
`detachedSign b` with zero oracle calls. -/
def assembleSig (b : Fin (H + 1)) {n : ℕ} (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (u : Fin n) (e : Idx) (R : Bytes) (x : List ℕ) : Bytes :=
  let ends : Fin V → Word := fun i ↦ chainVal (spongePerm t₀ π) (P u) (starts u) e i (x.getD i.val 0)
  let path : Fin H → Word := honestPath b (spongePerm t₀ π) (P u) (starts u) (surr u) e
  be 4 e.val ++ R ++ wordsBytes ends ++ wordsBytes path

theorem detachedSign_eq_assembleSig {b : Fin (H + 1)} {n : ℕ}
    {t₀ t : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)} {P : Fin n → Word}
    {starts : Fin n → Idx → Fin V → Word} {surr : Fin n → Fin H → Word}
    {R0 : Fin n → Idx → Msg → Word}
    (hc : Consistent (treeHw b π P starts surr t₀) t) (u : Fin n) (r : Req)
    (he : r.1.val < 2 ^ b.val) :
    let σ := spongeViewInv (spongePerm t π)
    (detachedHonest b n (P, starts, surr, R0) σ).sign u r =
      (Spec.runFixed σ (Spec.randomizer (P u).toList
        (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)).toList
        r.1.val r.2.toList (Spec.toNat (R0 u r.1 r.2).toList) ATTEMPTS 0)).map
        fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2 := by
  intro σ
  have hge : ¬(2 ^ b.val ≤ r.1.val) := Nat.not_le.mpr he
  obtain ⟨hch, hnd⟩ := treeHw_vals_eq hc u
  have hroot_act : IsActiveNode b H 0 := by
    by_cases hbH : H ≤ b.val
    · exact Or.inl ⟨hbH, by positivity⟩
    · exact Or.inr ⟨by omega, le_rfl, rfl⟩
  have hroot_eq : rootVal b (spongePerm t π) (P u) (starts u) (surr u) =
      rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u) :=
    hnd H 0 (Or.inl hroot_act)
  cases hrand : Spec.runFixed σ (Spec.randomizer (P u).toList
      (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)).toList
      r.1.val r.2.toList (Spec.toNat (R0 u r.1 r.2).toList) ATTEMPTS 0) with
  | none =>
      simp only [detachedHonest, detachedSign, hge, ↓reduceIte, Spec.runFixed_bind]
      rw [(runFixed_treeFromStarts_eq b σ (P u) (starts u) (surr u)).1, spongeView_spongeViewInv,
        hroot_eq, hrand, Spec.runFixed_pure]
      rfl
  | some p =>
      rcases p with ⟨R, x⟩
      obtain ⟨_, hx_eq, _⟩ := randomizer_eq_some σ (P u)
        (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)) r.1 r.2
        (Spec.toNat (R0 u r.1 r.2).toList) ATTEMPTS 0 hrand
      simp only [detachedHonest, detachedSign, hge, ↓reduceIte, Spec.runFixed_bind]
      rw [(runFixed_treeFromStarts_eq b σ (P u) (starts u) (surr u)).1, spongeView_spongeViewInv,
        hroot_eq, hrand, Spec.runFixed_bind, Spec.runFixed_bind, Spec.runFixed_pure]
      have hvals := runFixed_mapM_zipIdx_ofFn σ
        (fun i : Fin V ↦ (starts u r.1 i).toList)
        (fun start i ↦ chain (P u).toList r.1.val i start 0 (x.getD i 0))
        (fun i : Fin V ↦ (chainVal (spongePerm t₀ π) (P u) (starts u) r.1 i (x.getD i.val 0)).toList)
        (fun i ↦ by
          have h1 := runFixed_chain_eq σ (P u) r.1.val i.val 0 (x.getD i.val 0) (starts u r.1 i)
          rw [spongeView_spongeViewInv, Nat.sub_zero] at h1
          have hlt : x.getD i.val 0 < 4 := by
            rw [hx_eq]; exact digitsOfWord_getD_lt _ i.isLt
          have hceq := hch r.1 he i ⟨x.getD i.val 0, hlt⟩
          rw [chainVal, chainVal] at hceq
          rw [hceq] at h1
          exact h1)
      have hpath_eq : honestPath b (spongePerm t π) (P u) (starts u) (surr u) r.1 =
          honestPath b (spongePerm t₀ π) (P u) (starts u) (surr u) r.1 := by
        funext z
        unfold honestPath
        refine hnd z.val ((r.1.val / 2 ^ z.val).xor 1) ?_
        by_cases hzb : z.val < b.val
        · left; left
          refine ⟨le_of_lt hzb, ?_⟩
          have h1 : r.1.val / 2 ^ z.val < 2 ^ (b.val - z.val) := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
              show b.val - z.val + z.val = b.val by omega]
            exact he
          exact Nat.xor_lt_two_pow h1 (lt_of_lt_of_le Nat.one_lt_two
            (Nat.pow_le_pow_right Nat.zero_lt_two (show 1 ≤ b.val - z.val by omega)))
        · right
          have hbz : b.val ≤ z.val := by omega
          have hltz : r.1.val < 2 ^ z.val := lt_of_lt_of_le he (Nat.pow_le_pow_right (by decide) hbz)
          have hq0 : r.1.val / 2 ^ z.val = 0 := Nat.div_eq_of_lt hltz
          exact ⟨hbz, z.isLt, by rw [hq0]; rfl⟩
      have hpath_run := runFixed_pathFromStarts_eq b σ (P u) (starts u) (surr u) r.1 he
      rw [spongeView_spongeViewInv, hpath_eq] at hpath_run
      rw [hvals, hpath_run]
      rfl

/-- Syntactic predicate asserting that every `.sign u r` query in `x` has `r.1.val < 2 ^ b.val`. -/
def OnlyValidSign (b : Fin (H + 1)) {n m : ℕ} {Y : QReg → Type} :
    ∀ {C : QReg}, QuantumComp LocalSig.instruments (spec (Rpm m) n) Y C → Prop
  | _, .pure _ => True
  | _, .liftBind (.prim _) next => ∀ ω, OnlyValidSign b (next ω)
  | _, .liftBind (.query (.direct _) _ _) next => ∀ ω, OnlyValidSign b (next ω)
  | _, .liftBind (.query (.sign _ r) _ _) next => r.1.val < 2 ^ b.val ∧ ∀ ω, OnlyValidSign b (next ω)

/-- Two signing oracles agreeing on all valid indices `r.1.val < 2 ^ b.val` induce the exact same
`DSubInstrument` on any `OnlyValidSign b` program. -/
theorem run_runtimeOf_congr_validSign {b : Fin (H + 1)} {n m : ℕ} {Y : QReg → Type}
    (O : QuantumRuntime (directSpec (Rpm m))) (sign₁ sign₂ : Fin n → Req → QuantumGame.Resp)
    (heq : ∀ u r, r.1.val < 2 ^ b.val → sign₁ u r = sign₂ u r) :
    ∀ {C : QReg} (x : QuantumComp LocalSig.instruments (spec (Rpm m) n) Y C),
      OnlyValidSign b x →
      (runtimeOf O sign₁).run .instruments x = (runtimeOf O sign₂).run .instruments x := by
  intro C x
  induction x using QuantumComp.inductionOn with
  | pure C l =>
      intro _
      rw [QuantumRuntime.run_pure, QuantumRuntime.run_pure]
      rfl
  | primBind C o next ih =>
      intro hv
      rw [QuantumRuntime.run_primBind, QuantumRuntime.run_primBind]
      congr 1; funext ω
      exact ih ω (hv ⟨ω⟩)
  | queryBind C p E ℓ next ih =>
      intro hv
      rw [QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind]
      cases p with
      | direct d =>
          congr 1; funext ω
          exact ih ω (hv ⟨ω⟩)
      | sign u r =>
          have hstep : (runtimeOf O sign₁).queryStep (.sign u r) E ℓ =
              (runtimeOf O sign₂).queryStep (.sign u r) E ℓ := by
            dsimp only [QuantumRuntime.queryStep, runtimeOf]
            rw [heq u r hv.1]
          rw [hstep]
          congr 1; funext ω
          exact ih ω (hv.2 ⟨ω⟩)

/-- Source-level filter replacing every out-of-range signing query (`2 ^ b ≤ r.1.val`) with a local
relabel feeding `none` directly to the continuation. -/
noncomputable def pruneOutOfRange (b : Fin (H + 1)) {n m : ℕ} {Y : QReg → Type} :
    ∀ {C : QReg}, QuantumComp LocalSig.instruments (spec (Rpm m) n) Y C →
      QuantumComp LocalSig.instruments (spec (Rpm m) n) Y C
  | _, .pure l => .pure l
  | _, .liftBind (.prim o) next => .liftBind (.prim o) fun ω ↦ pruneOutOfRange b (next ω)
  | _, .liftBind (.query (.direct d) E ℓ) next =>
      .liftBind (.query (.direct d) E ℓ) fun ω ↦ pruneOutOfRange b (next ω)
  | _, .liftBind (.query (.sign u r) E ℓ) next =>
      if 2 ^ b.val ≤ r.1.val then
        QuantumComp.primBind ⟨Unit, fun _ ↦ QReg.of (U × E), SubInstrument.relabel ℓ⟩
          fun _ ↦ pruneOutOfRange b (next ⟨none⟩)
      else
        .liftBind (.query (.sign u r) E ℓ) fun ω ↦ pruneOutOfRange b (next ω)

@[simp] private theorem pruneOutOfRange_pure (b : Fin (H + 1)) {n m : ℕ} {Y : QReg → Type} {C : QReg}
    (l : Y C) :
    pruneOutOfRange (n := n) (m := m) b (QuantumComp.pure l) = QuantumComp.pure l := rfl

@[simp] private theorem pruneOutOfRange_primBind (b : Fin (H + 1)) {n m : ℕ} {Y : QReg → Type} {C : QReg}
    (o : LocalSig.instruments.Op C)
    (next : (ω : LocalSig.instruments.Outcome o) →
      QuantumComp LocalSig.instruments (spec (Rpm m) n) Y (LocalSig.instruments.next o ω)) :
    pruneOutOfRange b (QuantumComp.primBind o next) =
      QuantumComp.primBind o fun ω ↦ pruneOutOfRange b (next ω) := rfl

@[simp] private theorem pruneOutOfRange_queryBind_direct (b : Fin (H + 1)) {n m : ℕ} {Y : QReg → Type} {C : QReg}
    (d : Fin m → Bool) (E : QReg) (ℓ : C ≃ (spec (Rpm m) n).In (Port.direct d) × E)
    (next : (spec (Rpm m) n).Result (Port.direct d) →
      QuantumComp LocalSig.instruments (spec (Rpm m) n) Y
        (QReg.of ((spec (Rpm m) n).Out (Port.direct d) × E))) :
    pruneOutOfRange b (QuantumComp.queryBind (Port.direct d) E ℓ next) =
      QuantumComp.queryBind (Port.direct d) E ℓ fun ω ↦ pruneOutOfRange b (next ω) := rfl

private theorem pruneOutOfRange_queryBind_sign (b : Fin (H + 1)) {n m : ℕ} {Y : QReg → Type} {C : QReg}
    (u : Fin n) (r : Req) (E : QReg) (ℓ : C ≃ U × E)
    (next : QuantumGame.Resp → QuantumComp LocalSig.instruments (spec (Rpm m) n) Y (QReg.of (U × E))) :
    pruneOutOfRange b (QuantumComp.queryBind (Port.sign u r) E ℓ next) =
      if 2 ^ b.val ≤ r.1.val then
        QuantumComp.primBind (L := LocalSig.instruments) (spec := spec (Rpm m) n) (X := Y)
          ⟨Unit, fun _ ↦ QReg.of (U × E), SubInstrument.relabel ℓ⟩
          fun _ ↦ pruneOutOfRange b (next none)
      else
        QuantumComp.queryBind (Port.sign u r) E ℓ fun ω ↦ pruneOutOfRange b (next ω) := by
  rw [pruneOutOfRange.eq_def]
  change (if 2 ^ b.val ≤ r.1.val then
      QuantumComp.primBind (L := LocalSig.instruments) (spec := spec (Rpm m) n) (X := Y)
        ⟨Unit, fun _ ↦ QReg.of (U × E), SubInstrument.relabel ℓ⟩
        fun _ ↦ pruneOutOfRange b (next none)
    else
      QuantumComp.queryBind (Port.sign u r) E ℓ fun ω ↦ pruneOutOfRange b (next ω)) = _
  rfl

private theorem logSigns_pure_wc {n m : ℕ} {C : QReg}
    (l : QuantumComp₂.Leaf U (Forgery n) C) (log : Log n) :
    logSigns (R := Rpm m) (n := n) logLeaf (QuantumComp.pure l) log =
      (QuantumComp.pure (logLeaf C l log) : QuantumComp LocalSig.instruments (spec (Rpm m) n) _ C) := rfl

private theorem logSigns_primBind_wc {n m : ℕ} {C : QReg}
    (o : LocalSig.instruments.Op C)
    (next : (ω : LocalSig.instruments.Outcome o) →
      QuantumComp LocalSig.instruments (spec (Rpm m) n) (QuantumComp₂.Leaf U (Forgery n)) (LocalSig.instruments.next o ω))
    (log : Log n) :
    logSigns (R := Rpm m) (n := n) logLeaf (QuantumComp.primBind o next) log =
      QuantumComp.primBind (L := LocalSig.instruments) (spec := spec (Rpm m) n) o
        (fun ω ↦ (logSigns (R := Rpm m) (n := n) logLeaf (next ω) log :
          QuantumComp LocalSig.instruments (spec (Rpm m) n) _ _)) := rfl

private theorem logSigns_queryBind_direct_wc {n m : ℕ} {C : QReg}
    (d : Fin m → Bool) (E : QReg) (ℓ : C ≃ (spec (Rpm m) n).In (Port.direct d) × E)
    (next : (spec (Rpm m) n).Result (Port.direct d) →
      QuantumComp LocalSig.instruments (spec (Rpm m) n) (QuantumComp₂.Leaf U (Forgery n))
        (QReg.of ((spec (Rpm m) n).Out (Port.direct d) × E)))
    (log : Log n) :
    logSigns (R := Rpm m) (n := n) logLeaf (QuantumComp.queryBind (Port.direct d) E ℓ next) log =
      QuantumComp.queryBind (L := LocalSig.instruments) (spec := spec (Rpm m) n) (Port.direct d) E ℓ
        (fun ω ↦ (logSigns (R := Rpm m) (n := n) logLeaf (next ω) log :
          QuantumComp LocalSig.instruments (spec (Rpm m) n) _ _)) := rfl

private theorem logSigns_queryBind_sign_wc {n m : ℕ} {C : QReg}
    (u : Fin n) (r : Req) (E : QReg) (ℓ : C ≃ U × E)
    (next : QuantumGame.Resp →
      QuantumComp LocalSig.instruments (spec (Rpm m) n) (QuantumComp₂.Leaf U (Forgery n)) (QReg.of (U × E)))
    (log : Log n) :
    logSigns (R := Rpm m) (n := n) logLeaf (QuantumComp.queryBind (Port.sign u r) E ℓ next) log =
      QuantumComp.queryBind (L := LocalSig.instruments) (spec := spec (Rpm m) n) (Port.sign u r) E ℓ
        (fun ω ↦ (logSigns (R := Rpm m) (n := n) logLeaf (next ω) (log ++ [((u, r), ω)]) :
          QuantumComp LocalSig.instruments (spec (Rpm m) n) _ _)) := rfl

theorem onlyValidSign_pruneOutOfRange (b : Fin (H + 1)) {n m : ℕ} {Y : QReg → Type} :
    ∀ {C : QReg} (x : QuantumComp LocalSig.instruments (spec (Rpm m) n) Y C),
      OnlyValidSign b (pruneOutOfRange b x) := by
  intro C x
  induction x using QuantumComp.inductionOn with
  | pure _ _ => trivial
  | primBind _ _ _ ih => exact fun ω ↦ ih ω.down
  | queryBind _ p E ℓ next ih =>
      cases p with
      | direct _ => exact fun ω ↦ ih ω.down
      | sign u r =>
          rw [pruneOutOfRange_queryBind_sign]
          by_cases hge : 2 ^ b.val ≤ r.1.val
          · rw [ite_eq_left hge]
            exact fun _ ↦ ih none
          · rw [ite_eq_right hge]
            exact ⟨Nat.lt_of_not_ge hge, fun ω ↦ ih ω.down⟩

theorem onlyValidSign_logSigns (b : Fin (H + 1)) {n m : ℕ} :
    ∀ {C : QReg} (x : QuantumComp LocalSig.instruments (spec (Rpm m) n) (QuantumComp₂.Leaf U (Forgery n)) C)
      (log : Log n),
      OnlyValidSign b x → OnlyValidSign b (logSigns logLeaf x log)
  | _, .pure _, _, _ => trivial
  | _, .liftBind (.prim _) next, log, hv => fun ω ↦ onlyValidSign_logSigns b (next ω) log (hv ω)
  | _, .liftBind (.query (.direct _) _ _) next, log, hv =>
      fun ω ↦ onlyValidSign_logSigns b (next ω) log (hv ω)
  | _, .liftBind (.query (.sign u r) _ _) next, log, hv =>
      ⟨hv.1, fun ω ↦ onlyValidSign_logSigns b (next ω) (log ++ [((u, r), ω.down)]) (hv.2 ω)⟩

theorem isChargeBound_pruneOutOfRange_direct (b : Fin (H + 1)) {n m : ℕ} {Y : QReg → Type} :
    ∀ {C : QReg} (x : QuantumComp LocalSig.instruments (spec (Rpm m) n) Y C) (q : ℕ),
      IFreeM.IsChargeBound x (charge directPort) q →
      IFreeM.IsChargeBound (pruneOutOfRange b x) (charge directPort) q := by
  intro C x
  induction x using QuantumComp.inductionOn with
  | pure _ _ => intro _ _; trivial
  | primBind _ _ _ ih =>
      intro q h
      have h' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 h
      exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h'.1, fun ω ↦ ih ω.down _ (h'.2 ω)⟩
  | queryBind _ p E ℓ next ih =>
      intro q h
      have h' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 h
      cases p with
      | direct _ =>
          exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h'.1, fun ω ↦ ih ω.down _ (h'.2 ω)⟩
      | sign u r =>
          rw [pruneOutOfRange_queryBind_sign]
          by_cases hge : 2 ^ b.val ≤ r.1.val
          · rw [ite_eq_left hge]
            refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun _ ↦ ?_⟩
            exact ih none _ (h'.2 ⟨none⟩)
          · rw [ite_eq_right hge]
            exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h'.1, fun ω ↦ ih ω.down _ (h'.2 ω)⟩

theorem isChargeBound_pruneOutOfRange_sign (b : Fin (H + 1)) {n m : ℕ} {Y : QReg → Type} :
    ∀ {C : QReg} (x : QuantumComp LocalSig.instruments (spec (Rpm m) n) Y C) (s : ℕ),
      IFreeM.IsChargeBound x (charge signPort) s →
      IFreeM.IsChargeBound (pruneOutOfRange b x) (charge signPort) s := by
  intro C x
  induction x using QuantumComp.inductionOn with
  | pure _ _ => intro _ _; trivial
  | primBind _ _ _ ih =>
      intro s h
      have h' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 h
      exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h'.1, fun ω ↦ ih ω.down _ (h'.2 ω)⟩
  | queryBind _ p E ℓ next ih =>
      intro s h
      have h' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 h
      cases p with
      | direct _ =>
          exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h'.1, fun ω ↦ ih ω.down _ (h'.2 ω)⟩
      | sign u r =>
          rw [pruneOutOfRange_queryBind_sign]
          by_cases hge : 2 ^ b.val ≤ r.1.val
          · rw [ite_eq_left hge]
            refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun ω ↦ ?_⟩
            rcases ω with ⟨⟨⟩⟩
            change IFreeM.IsChargeBound (pruneOutOfRange b (next none)) (charge signPort) _
            have hle : s - charge signPort _ (.query (.sign u r) E ℓ) ≤ s := Nat.sub_le _ _
            simpa [charge, signPort] using (ih none _ (h'.2 ⟨none⟩)).mono hle
          · rw [ite_eq_right hge]
            exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h'.1, fun ω ↦ ih ω.down _ (h'.2 ω)⟩

/-- Strip out-of-range entries (`2 ^ b ≤ e`) from a signing log. -/
def stripOutOfRangeLog (b : Fin (H + 1)) {n : ℕ} (log : Log n) : Log n :=
  log.filter fun entry ↦ decide (entry.1.2.1.val < 2 ^ b.val)

/-- `randomizer` monotonicity in `attempts`: if `a₁ ≤ a₂` and `a₁` tries succeed with `some p`,
then `a₂` tries return the exact same `some p`. -/
theorem randomizer_mono_some (σ : Equiv.Perm KeccakState) (P root : Bytes) (e : ℕ) (msg : Bytes)
    (R0 : ℕ) :
    ∀ {a₁ a₂ c : ℕ} {p : Bytes × List ℕ}, a₁ ≤ a₂ →
      Spec.runFixed σ (Spec.randomizer P root e msg R0 a₁ c) = some p →
      Spec.runFixed σ (Spec.randomizer P root e msg R0 a₂ c) = some p
  | 0, _, _, _, _, h => by simp [Spec.randomizer, Spec.runFixed_pure] at h
  | a₁ + 1, 0, _, _, hle, _ => by omega
  | a₁ + 1, a₂ + 1, c, p, hle, h => by
      dsimp only [Spec.randomizer] at h ⊢
      rw [Spec.runFixed_bind] at h ⊢
      split_ifs at h ⊢ with hsum
      · exact h
      · exact randomizer_mono_some σ P root e msg R0 (Nat.le_of_succ_le_succ hle) h

/-- Memo map for already-answered `(u, e, msg)` signing requests. -/
abbrev SigMemo (n : ℕ) := Fin n × Idx × Msg → Option Bytes

/-- Trace-preserving projective measurement of register `A` returning register `U`. -/
noncomputable def measToU (A : QReg) : SubInstrument A U A :=
  SubInstrument.ofKraus (fun a : A ↦ Matrix.single () a (1 : ℂ)) (by
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
      Matrix.one_apply, Fintype.sum_unique]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [ha]) (by simp)]
      simp
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hia : a = i
      · subst hia; simp [hij]
      · simp [hia])

private theorem tsum_trace_re_measToU (A D : QReg) (ρ : SubState (A × D)) :
    ∑' a : A, ENNReal.ofReal (((measToU A).frame D).post ρ a).matrix.trace.re =
      ENNReal.ofReal ρ.matrix.trace.re := by
  have htr : ∀ a : A, (((measToU A).frame D).post ρ a).matrix.trace.re =
      ∑ d : D, (ρ.matrix (a, d) (a, d)).re := by
    intro a
    simp only [DSubInstrument.matrix_post, Matrix.trace, Matrix.diag, Complex.re_sum,
      Fintype.sum_prod_type, Fintype.sum_unique, DSubInstrument.branch_frame_apply, measToU,
      DSubInstrument.branch_ofKraus_apply, MatrixMap.amplify_apply, MatrixMap.conj_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, submatrix_apply]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [Ne.symm hx]) (by simp)]
    rw [Finset.sum_eq_single a (fun y _ hy ↦ by simp [Ne.symm hy]) (by simp)]
    simp
  have hnonneg : ∀ a : A, 0 ≤ (((measToU A).frame D).post ρ a).matrix.trace.re := fun a ↦
    (((measToU A).frame D).post ρ a).posSemidef.trace_re_nonneg
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hnonneg a)]
  congr 1
  simp_rw [htr]
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Fintype.sum_prod_type]

/-- Source-level memoizing & aborting wrapper on `QComp (spec (Rpm m) n)`:
- Repeat `(u, e, msg)` returns the memoized `some sig` with ZERO signing queries.
- First `(u, e, msg)` queries `.sign u r`: on `none` it immediately aborts with `none`;
  on `some sig` it records `sig` in `memo` and continues. -/
noncomputable def memoAbort {n m : ℕ} {α : Type} :
    ∀ {C : QReg}, QuantumComp LocalSig.instruments (spec (Rpm m) n) (QuantumComp₂.Leaf U α) C →
      SigMemo n → QuantumComp LocalSig.instruments (spec (Rpm m) n) (QuantumComp₂.Leaf U (Option α)) C
  | _, IFreeM.pure l, _ =>
      IFreeM.pure ⟨l.1, some l.2⟩
  | _, IFreeM.liftBind (.prim o) next, memo =>
      IFreeM.liftBind (.prim o) fun b ↦ memoAbort (next b) memo
  | _, IFreeM.liftBind (.query (.direct d) E ℓ) next, memo =>
      IFreeM.liftBind (.query (.direct d) E ℓ) fun b ↦ memoAbort (next b) memo
  | _, IFreeM.liftBind (.query (.sign u r) E ℓ) next, memo =>
      match memo (u, r.1, r.2) with
      | some sig =>
          QuantumComp.primBind ⟨Unit, fun _ ↦ QReg.of (U × E), SubInstrument.relabel ℓ⟩
            fun _ ↦ memoAbort (next ⟨some sig⟩) memo
      | none =>
          QuantumComp.queryBind (Port.sign u r) E ℓ fun ans ↦
            match ans with
            | none =>
                QuantumComp.primBind ⟨QReg.of (U × E), fun _ ↦ U, measToU (QReg.of (U × E))⟩
                  fun _ ↦ QuantumComp.pure ⟨rfl, none⟩
            | some sig =>
                memoAbort (next ⟨some sig⟩) (Function.update memo (u, r.1, r.2) (some sig))

@[simp] private theorem memoAbort_pure {n m : ℕ} {α : Type} {C : QReg}
    (l : QuantumComp₂.Leaf U α C) (memo : SigMemo n) :
    memoAbort (m := m) (QuantumComp.pure l) memo = QuantumComp.pure ⟨l.1, some l.2⟩ := rfl

@[simp] private theorem memoAbort_primBind {n m : ℕ} {α : Type} {C : QReg}
    (o : LocalSig.instruments.Op C)
    (next : (b : LocalSig.instruments.Outcome o) →
      QuantumComp LocalSig.instruments (spec (Rpm m) n) (QuantumComp₂.Leaf U α) (LocalSig.instruments.next o b))
    (memo : SigMemo n) :
    memoAbort (QuantumComp.primBind o next) memo =
      QuantumComp.primBind o fun b ↦ memoAbort (next b) memo := rfl

@[simp] private theorem memoAbort_queryBind_direct {n m : ℕ} {α : Type} {C : QReg}
    (d : Fin m → Bool) (E : QReg) (ℓ : C ≃ (spec (Rpm m) n).In (Port.direct d) × E)
    (next : (spec (Rpm m) n).Result (Port.direct d) →
      QuantumComp LocalSig.instruments (spec (Rpm m) n) (QuantumComp₂.Leaf U α)
        (QReg.of ((spec (Rpm m) n).Out (Port.direct d) × E)))
    (memo : SigMemo n) :
    memoAbort (QuantumComp.queryBind (Port.direct d) E ℓ next) memo =
      QuantumComp.queryBind (Port.direct d) E ℓ fun b ↦ memoAbort (next b) memo := rfl

private theorem memoAbort_queryBind_sign {n m : ℕ} {α : Type} {C : QReg}
    (u : Fin n) (r : Req) (E : QReg) (ℓ : C ≃ U × E)
    (next : QuantumGame.Resp →
      QuantumComp LocalSig.instruments (spec (Rpm m) n) (QuantumComp₂.Leaf U α) (QReg.of (U × E)))
    (memo : SigMemo n) :
    memoAbort (QuantumComp.queryBind (Port.sign u r) E ℓ next) memo =
      match memo (u, r.1, r.2) with
      | some sig =>
          QuantumComp.primBind ⟨Unit, fun _ ↦ QReg.of (U × E), SubInstrument.relabel ℓ⟩
            fun _ ↦ memoAbort (next (some sig)) memo
      | none =>
          QuantumComp.queryBind (Port.sign u r) E ℓ fun ans ↦
            match ans with
            | none =>
                QuantumComp.primBind ⟨QReg.of (U × E), fun _ ↦ U, measToU (QReg.of (U × E))⟩
                  fun _ ↦ QuantumComp.pure ⟨rfl, none⟩
            | some sig =>
                memoAbort (next (some sig)) (Function.update memo (u, r.1, r.2) (some sig)) := by
  rw [memoAbort.eq_def]
  change (match memo (u, r.1, r.2) with
      | some sig =>
          QuantumComp.primBind (L := LocalSig.instruments) (spec := spec (Rpm m) n)
            (X := QuantumComp₂.Leaf U (Option α))
            ⟨Unit, fun _ ↦ QReg.of (U × E), SubInstrument.relabel ℓ⟩
            fun _ ↦ memoAbort (next (some sig)) memo
      | none =>
          QuantumComp.queryBind (L := LocalSig.instruments) (spec := spec (Rpm m) n)
            (X := QuantumComp₂.Leaf U (Option α)) (Port.sign u r) E ℓ fun ans ↦
            match ans with
            | none =>
                QuantumComp.primBind (L := LocalSig.instruments) (spec := spec (Rpm m) n)
                  (X := QuantumComp₂.Leaf U (Option α))
                  ⟨QReg.of (U × E), fun _ ↦ U, measToU (QReg.of (U × E))⟩
                  fun _ ↦ QuantumComp.pure ⟨rfl, none⟩
            | some sig =>
                memoAbort (next (some sig)) (Function.update memo (u, r.1, r.2) (some sig))) = _
  rfl

/-- Predicate asserting that no signing query in `x` asks for a `(u, e, msg)` already in `seen`,
and no `(u, e, msg)` is ever queried twice along any execution path. -/
def FreshSigns {n m : ℕ} {α : Type} :
    ∀ {C : QReg}, QuantumComp LocalSig.instruments (spec (Rpm m) n) (QuantumComp₂.Leaf U α) C →
      Set (Fin n × Idx × Msg) → Prop
  | _, IFreeM.pure _, _ => True
  | _, IFreeM.liftBind (.prim _) next, seen => ∀ b, FreshSigns (next b) seen
  | _, IFreeM.liftBind (.query (.direct _) _ _) next, seen => ∀ b, FreshSigns (next b) seen
  | _, IFreeM.liftBind (.query (.sign u r) _ _) next, seen =>
      (u, r.1, r.2) ∉ seen ∧ ∀ b, FreshSigns (next b) (insert (u, r.1, r.2) seen)

theorem freshSigns_mono {n m : ℕ} {α : Type} :
    ∀ {C : QReg} {x : QuantumComp LocalSig.instruments (spec (Rpm m) n) (QuantumComp₂.Leaf U α) C}
      {s₁ s₂ : Set (Fin n × Idx × Msg)},
      s₂ ⊆ s₁ → FreshSigns x s₁ → FreshSigns x s₂ := by
  intro C x
  induction x using QuantumComp.inductionOn with
  | pure _ _ => intro _ _ _ _; trivial
  | primBind _ _ _ ih => intro _ _ hsub h b; exact ih b.down hsub (h b)
  | queryBind _ p _ _ _ ih =>
      cases p with
      | direct _ => intro _ _ hsub h b; exact ih b.down hsub (h b)
      | sign u r =>
          intro _ _ hsub h
          exact ⟨fun hm ↦ h.1 (hsub hm), fun b ↦ ih b.down (Set.insert_subset_insert hsub) (h.2 b)⟩

theorem freshSigns_memoAbort {n m : ℕ} {α : Type} :
    ∀ {C : QReg} (x : QuantumComp LocalSig.instruments (spec (Rpm m) n) (QuantumComp₂.Leaf U α) C)
      (memo : SigMemo n),
      FreshSigns (memoAbort x memo) {k | memo k ≠ none} := by
  intro C x
  induction x using QuantumComp.inductionOn with
  | pure _ _ => intro _; trivial
  | primBind _ _ _ ih => intro memo b; exact ih b.down memo
  | queryBind _ p E ℓ next ih =>
      cases p with
      | direct _ => intro memo b; exact ih b.down memo
      | sign u r =>
          intro memo
          rw [memoAbort_queryBind_sign]
          cases hm : memo (u, r.1, r.2) with
          | some sig =>
              intro _
              exact ih (some sig) memo
          | none =>
              refine ⟨by simp [hm], fun b ↦ ?_⟩
              rcases b with ⟨ans⟩
              cases ans with
              | none =>
                  change FreshSigns (QuantumComp.primBind _ _) _
                  intro _; trivial
              | some sig =>
                  change FreshSigns (memoAbort (next (some sig)) _) _
                  have hsub : insert (u, r.1, r.2) {k | memo k ≠ none} ⊆
                      {k | Function.update memo (u, r.1, r.2) (some sig) k ≠ none} := by
                    intro k hk
                    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq] at hk ⊢
                    rcases hk with rfl | hk
                    · simp
                    · by_cases heq : k = (u, r.1, r.2)
                      · subst heq; simp
                      · simpa [Function.update_of_ne heq] using hk
                  exact freshSigns_mono hsub (ih (some sig) _)

theorem isChargeBound_memoAbort_direct {n m : ℕ} {α : Type} :
    ∀ {C : QReg} (x : QuantumComp LocalSig.instruments (spec (Rpm m) n) (QuantumComp₂.Leaf U α) C)
      (memo : SigMemo n) (q : ℕ),
      IFreeM.IsChargeBound x (charge directPort) q →
      IFreeM.IsChargeBound (memoAbort x memo) (charge directPort) q := by
  intro C x
  induction x using QuantumComp.inductionOn with
  | pure _ _ => intro _ _ _; trivial
  | primBind _ _ _ ih =>
      intro memo q h
      have h' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 h
      exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2
        ⟨h'.1, fun b ↦ ih b.down memo _ (h'.2 b)⟩
  | queryBind _ p E ℓ next ih =>
      cases p with
      | direct _ =>
          intro memo q h
          have h' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 h
          exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2
            ⟨h'.1, fun b ↦ ih b.down memo _ (h'.2 b)⟩
      | sign u r =>
          intro memo q h
          have h' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 h
          rw [memoAbort_queryBind_sign]
          cases memo (u, r.1, r.2) with
          | some sig =>
              refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun b ↦ ?_⟩
              rcases b with ⟨⟨⟩⟩
              change IFreeM.IsChargeBound (memoAbort (next (some sig)) memo) (charge directPort) _
              have hq' := h'.2 ⟨some sig⟩
              simpa [charge, directPort] using ih (some sig) memo q hq'
          | none =>
              refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h'.1, fun b ↦ ?_⟩
              rcases b with ⟨ans⟩
              cases ans with
              | none =>
                  change IFreeM.IsChargeBound (QuantumComp.primBind _ _) _ _
                  exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun _ ↦ trivial⟩
              | some sig =>
                  change IFreeM.IsChargeBound (memoAbort (next (some sig)) _) _ _
                  exact ih (some sig) _ _ (h'.2 ⟨some sig⟩)

theorem isChargeBound_memoAbort_sign {n m : ℕ} {α : Type} :
    ∀ {C : QReg} (x : QuantumComp LocalSig.instruments (spec (Rpm m) n) (QuantumComp₂.Leaf U α) C)
      (memo : SigMemo n) (s : ℕ),
      IFreeM.IsChargeBound x (charge signPort) s →
      IFreeM.IsChargeBound (memoAbort x memo) (charge signPort) s := by
  intro C x
  induction x using QuantumComp.inductionOn with
  | pure _ _ => intro _ _ _; trivial
  | primBind _ _ _ ih =>
      intro memo s h
      have h' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 h
      exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2
        ⟨h'.1, fun b ↦ ih b.down memo _ (h'.2 b)⟩
  | queryBind _ p E ℓ next ih =>
      cases p with
      | direct _ =>
          intro memo s h
          have h' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 h
          exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2
            ⟨h'.1, fun b ↦ ih b.down memo _ (h'.2 b)⟩
      | sign u r =>
          intro memo s h
          have h' := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 h
          rw [memoAbort_queryBind_sign]
          cases memo (u, r.1, r.2) with
          | some sig =>
              refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun b ↦ ?_⟩
              rcases b with ⟨⟨⟩⟩
              change IFreeM.IsChargeBound (memoAbort (next (some sig)) memo) (charge signPort) _
              have hs' : s - charge signPort _ (QuantumComp.Cmd.query (Port.sign u r) E ℓ) ≤ s :=
                Nat.sub_le _ _
              simpa [charge, signPort] using (ih (some sig) memo _ (h'.2 ⟨some sig⟩)).mono hs'
          | none =>
              refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h'.1, fun b ↦ ?_⟩
              rcases b with ⟨ans⟩
              cases ans with
              | none =>
                  change IFreeM.IsChargeBound (QuantumComp.primBind _ _) _ _
                  exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun _ ↦ trivial⟩
              | some sig =>
                  change IFreeM.IsChargeBound (memoAbort (next (some sig)) _) _ _
                  exact ih (some sig) _ _ (h'.2 ⟨some sig⟩)

private theorem outcomeMeasure_ret_eq {Ω : Type*} {B : Ω → QReg}
    (ω₀ : Ω) (ρ : SubState (B ω₀)) (S : Set Ω) :
    let _ : MeasurableSpace Ω := ⊤
    (DSubInstrument.ret (fun ω ↦ (B ω).carrier) ω₀).outcomeMeasure ρ S =
      if ω₀ ∈ S then ENNReal.ofReal ρ.matrix.trace.re else 0 := by
  dsimp only
  let _ : MeasurableSpace Ω := ⊤
  rw [DSubInstrument.outcomeMeasure_apply _ _ MeasurableSpace.measurableSet_top,
    tsum_eq_single ω₀]
  · by_cases h : ω₀ ∈ S
    · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one, ite_eq_left h]
      simp [DSubInstrument.branch_ret_self]
    · rw [Set.indicator_of_notMem h, mul_zero, ite_eq_right h]
  · intro ω hω
    simp [DSubInstrument.branch_ret_of_ne _ hω]

private theorem branch_queryStep_apply {sp : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime sp)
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

/-- Under any signing oracle returning `none` for `2 ^ b ≤ r.1.val`, running `logSigns` on `x`
and stripping out-of-range log entries produces the exact same outcome distribution as running
`logSigns` on `pruneOutOfRange b x`. -/
theorem evalDistMap_logSigns_strip_eq_pruneOutOfRange (b : Fin (H + 1)) {n m : ℕ}
    (O : QuantumRuntime (directSpec (Rpm m))) (sign : Fin n → Req → QuantumGame.Resp)
    (hnone : ∀ u r, 2 ^ b.val ≤ r.1.val → sign u r = none)
    (E : Set (Output n)) :
    ∀ {C : QReg} (x : QuantumComp LocalSig.instruments (spec (Rpm m) n) (QuantumComp₂.Leaf U (Forgery n)) C)
      (log : Log n) (ρ : SubState (C × O.D)),
      let _ : MeasurableSpace (Σ u, QuantumComp₂.Leaf U (Output n) u) := ⊤
      ((runtimeOf O sign).run .instruments (logSigns logLeaf x log)).outcomeMeasure ρ
          {p | (p.2.2.1, stripOutOfRangeLog b p.2.2.2) ∈ E} =
        ((runtimeOf O sign).run .instruments
          (logSigns logLeaf (pruneOutOfRange b x) (stripOutOfRangeLog b log))).outcomeMeasure ρ
          {p | p.2.2 ∈ E} := by
  intro C x
  induction x using QuantumComp.inductionOn with
  | pure C l =>
      rcases l with ⟨hEq, f⟩
      subst hEq
      intro log ρ
      dsimp only
      let _ : MeasurableSpace (Σ u, QuantumComp₂.Leaf U (Output n) u) := ⊤
      rw [pruneOutOfRange_pure, logSigns_pure_wc, logSigns_pure_wc,
        QuantumRuntime.run_pure, QuantumRuntime.run_pure]
      have h1 := outcomeMeasure_ret_eq
        (B := fun p : Σ u, QuantumComp₂.Leaf U (Output n) u ↦ QReg.of (p.1 × (runtimeOf O sign).D))
        ⟨U, logLeaf U ⟨rfl, f⟩ log⟩ ρ {p | (p.2.2.1, stripOutOfRangeLog b p.2.2.2) ∈ E}
      have h2 := outcomeMeasure_ret_eq
        (B := fun p : Σ u, QuantumComp₂.Leaf U (Output n) u ↦ QReg.of (p.1 × (runtimeOf O sign).D))
        ⟨U, logLeaf U ⟨rfl, f⟩ (stripOutOfRangeLog b log)⟩ ρ {p | p.2.2 ∈ E}
      dsimp only at h1 h2
      rw [h1, h2]
      rfl
  | primBind C o next ih =>
      intro log ρ
      dsimp only
      let _ : MeasurableSpace (Σ u, QuantumComp₂.Leaf U (Output n) u) := ⊤
      rw [pruneOutOfRange_primBind, logSigns_primBind_wc, logSigns_primBind_wc]
      erw [QuantumRuntime.run_primBind, QuantumRuntime.run_primBind]
      have h1 := DSubInstrument.outcomeMeasure_bind ((LocalSig.Interp.instruments o).frame (runtimeOf O sign).D)
        (fun ω ↦ (runtimeOf O sign).run .instruments (logSigns logLeaf (next ω) log)) ρ
      have h2 := DSubInstrument.outcomeMeasure_bind ((LocalSig.Interp.instruments o).frame (runtimeOf O sign).D)
        (fun ω ↦ (runtimeOf O sign).run .instruments (logSigns logLeaf (pruneOutOfRange b (next ω)) (stripOutOfRangeLog b log))) ρ
      rw [h1, h2, Measure.sum_apply _ MeasurableSpace.measurableSet_top,
        Measure.sum_apply _ MeasurableSpace.measurableSet_top]
      exact tsum_congr fun ω ↦ ih ω log _
  | queryBind C p E' ℓ next ih =>
      intro log ρ
      dsimp only
      let _ : MeasurableSpace (Σ u, QuantumComp₂.Leaf U (Output n) u) := ⊤
      cases p with
      | direct d =>
          rw [pruneOutOfRange_queryBind_direct, logSigns_queryBind_direct_wc, logSigns_queryBind_direct_wc]
          erw [QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind]
          have h1 := DSubInstrument.outcomeMeasure_bind ((runtimeOf O sign).queryStep (Port.direct d) E' ℓ)
            (fun ω ↦ (runtimeOf O sign).run .instruments (logSigns logLeaf (next ω) log)) ρ
          have h2 := DSubInstrument.outcomeMeasure_bind ((runtimeOf O sign).queryStep (Port.direct d) E' ℓ)
            (fun ω ↦ (runtimeOf O sign).run .instruments (logSigns logLeaf (pruneOutOfRange b (next ω)) (stripOutOfRangeLog b log))) ρ
          rw [h1, h2, Measure.sum_apply _ MeasurableSpace.measurableSet_top,
            Measure.sum_apply _ MeasurableSpace.measurableSet_top]
          exact tsum_congr fun ω ↦ ih ω log _
      | sign u r =>
          rw [pruneOutOfRange_queryBind_sign]
          by_cases hge : 2 ^ b.val ≤ r.1.val
          · rw [ite_eq_left hge]
            have hlt_false : decide (r.1.val < 2 ^ b.val) = false := decide_eq_false (Nat.not_lt.mpr hge)
            have hstrip_eq : stripOutOfRangeLog b (log ++ [((u, r), none)]) = stripOutOfRangeLog b log := by
              simp [stripOutOfRangeLog, List.filter_append, hlt_false]
            have hstep_lhs :
                ((runtimeOf O sign).run .instruments
                  (logSigns logLeaf (QuantumComp.queryBind (Port.sign u r) E' ℓ next) log)).outcomeMeasure ρ =
                ((runtimeOf O sign).run .instruments
                  (logSigns logLeaf (next none) (log ++ [((u, r), none)]))).outcomeMeasure
                  (((SubInstrument.relabel ℓ).frame O.D).post ρ ()) := by
              ext S hS
              rw [logSigns_queryBind_sign_wc]
              erw [QuantumRuntime.run_queryBind]
              have hbind := DSubInstrument.outcomeMeasure_bind ((runtimeOf O sign).queryStep (Port.sign u r) E' ℓ)
                (fun ω ↦ (runtimeOf O sign).run .instruments (logSigns logLeaf (next ω) (log ++ [((u, r), ω)]))) ρ
              rw [hbind, Measure.sum_apply _ hS, tsum_eq_single (none : QuantumGame.Resp)]
              · congr 2
                apply SubState.ext
                ext ⟨⟨⟨⟩, e₁⟩, d₁⟩ ⟨⟨⟨⟩, e₂⟩, d₂⟩
                have hqs := branch_queryStep_apply (runtimeOf O sign) (Port.sign u r) E' ℓ none
                  ρ.matrix () () e₁ e₂ d₁ d₂
                change (((runtimeOf O sign).queryStep (Port.sign u r) E' ℓ).branch none ρ.matrix)
                  (((), e₁), d₁) (((), e₂), d₂) =
                  (((SubInstrument.relabel ℓ).frame O.D).branch () ρ.matrix) (((), e₁), d₁) (((), e₂), d₂)
                refine hqs.trans ?_
                simp only [runtimeOf, hnone u r hge, DSubInstrument.branch_frame_apply,
                  SubInstrument.relabel_branch_apply, MatrixMap.amplify_apply, submatrix_apply,
                  SubInstrument.branch_pure_self]
                rfl
              · intro ans hans
                have hzero : (((runtimeOf O sign).queryStep (Port.sign u r) E' ℓ).post ρ ans).matrix = 0 := by
                  ext ⟨⟨⟨⟩, e₁⟩, d₁⟩ ⟨⟨⟨⟩, e₂⟩, d₂⟩
                  have hqs := branch_queryStep_apply (runtimeOf O sign) (Port.sign u r) E' ℓ ans
                    ρ.matrix () () e₁ e₂ d₁ d₂
                  change (((runtimeOf O sign).queryStep (Port.sign u r) E' ℓ).branch ans ρ.matrix)
                    (((), e₁), d₁) (((), e₂), d₂) = 0
                  refine hqs.trans ?_
                  simp only [runtimeOf, hnone u r hge, DSubInstrument.branch_frame_apply,
                    SubInstrument.branch_pure_of_ne hans]
                  rfl
                rw [DSubInstrument.outcomeMeasure_apply _ _ hS]
                refine tsum_eq_zero_iff.mpr fun p ↦ ?_
                simp only [hzero, map_zero, Matrix.trace_zero,
                  Complex.zero_re, ENNReal.ofReal_zero, zero_mul]
            have hstep_rhs :
                ((runtimeOf O sign).run .instruments
                  (logSigns logLeaf (QuantumComp.primBind
                    ⟨Unit, fun _ ↦ QReg.of (U × E'), SubInstrument.relabel ℓ⟩
                    fun _ ↦ pruneOutOfRange b (next none)) (stripOutOfRangeLog b log))).outcomeMeasure ρ
                  {p | p.2.2 ∈ E} =
                ((runtimeOf O sign).run .instruments
                  (logSigns logLeaf (pruneOutOfRange b (next none)) (stripOutOfRangeLog b log))).outcomeMeasure
                  (((SubInstrument.relabel ℓ).frame O.D).post ρ ()) {p | p.2.2 ∈ E} := by
              rw [logSigns_primBind_wc]
              erw [QuantumRuntime.run_primBind]
              have hbind := DSubInstrument.outcomeMeasure_bind
                ((SubInstrument.relabel ℓ).frame (runtimeOf O sign).D)
                (fun _ : Unit ↦ (runtimeOf O sign).run .instruments
                  (logSigns logLeaf (pruneOutOfRange b (next none)) (stripOutOfRangeLog b log))) ρ
              change ((DSubInstrument.bind ((SubInstrument.relabel ℓ).frame (runtimeOf O sign).D)
                (fun _ : Unit ↦ (runtimeOf O sign).run .instruments
                  (logSigns logLeaf (pruneOutOfRange b (next none)) (stripOutOfRangeLog b log)))).outcomeMeasure ρ _) = _
              rw [hbind, Measure.sum_apply _ MeasurableSpace.measurableSet_top, tsum_fintype, Fintype.sum_unique]
              rfl
            rw [hstep_lhs, hstep_rhs, ← hstrip_eq]
            exact ih none (log ++ [((u, r), none)]) _
          · rw [ite_eq_right hge]
            have hlt_true : decide (r.1.val < 2 ^ b.val) = true := decide_eq_true (Nat.lt_of_not_ge hge)
            rw [logSigns_queryBind_sign_wc, logSigns_queryBind_sign_wc]
            erw [QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind]
            have h1 := DSubInstrument.outcomeMeasure_bind ((runtimeOf O sign).queryStep (Port.sign u r) E' ℓ)
              (fun ω ↦ (runtimeOf O sign).run .instruments (logSigns logLeaf (next ω) (log ++ [((u, r), ω)]))) ρ
            have h2 := DSubInstrument.outcomeMeasure_bind ((runtimeOf O sign).queryStep (Port.sign u r) E' ℓ)
              (fun ω ↦ (runtimeOf O sign).run .instruments
                (logSigns logLeaf (pruneOutOfRange b (next ω)) (stripOutOfRangeLog b log ++ [((u, r), ω)]))) ρ
            rw [h1, h2, Measure.sum_apply _ MeasurableSpace.measurableSet_top,
              Measure.sum_apply _ MeasurableSpace.measurableSet_top]
            refine tsum_congr fun ω ↦ ?_
            have hstrip_eq : stripOutOfRangeLog b (log ++ [((u, r), ω)]) =
                stripOutOfRangeLog b log ++ [((u, r), ω)] := by
              simp [stripOutOfRangeLog, List.filter_append, hlt_true]
            rw [← hstrip_eq]
            exact ih ω (log ++ [((u, r), ω)]) _

/-- **Source-level memoization & truncation coupling**:
for any oracle `O` and deterministic signing functions `realSign`, `truncSign` satisfying
`truncSign u r = some sig → realSign u r = some sig`, the real event probability is bounded by
the `memoAbort` truncated probability of `none ∨ some a with E a`. -/
theorem memoAbort_coupling {n m : ℕ} (O : QuantumRuntime (directSpec (Rpm m)))
    (realSign truncSign : Fin n → Req → QuantumGame.Resp)
    (hmono : ∀ u r sig, truncSign u r = some sig → realSign u r = some sig)
    {α : Type} (E : α → Prop) :
    ∀ {C : QReg} (x : QuantumComp LocalSig.instruments (spec (Rpm m) n) (QuantumComp₂.Leaf U α) C)
      (memo : SigMemo n)
      (_ : ∀ u r sig, memo (u, r.1, r.2) = some sig → realSign u r = some sig)
      (ρ : SubState (C × O.D)),
      let _ : MeasurableSpace (Σ u, QuantumComp₂.Leaf U α u) := ⊤
      let _ : MeasurableSpace (Σ u, QuantumComp₂.Leaf U (Option α) u) := ⊤
      ((runtimeOf O realSign).run .instruments x).outcomeMeasure ρ {p | E p.2.2} ≤
      ((runtimeOf O truncSign).run .instruments (memoAbort x memo)).outcomeMeasure ρ
        {p | p.2.2 = none ∨ ∃ a, p.2.2 = some a ∧ E a} := by
  intro C x
  induction x using QuantumComp.inductionOn with
  | pure C l =>
      rcases l with ⟨hEq, a⟩
      subst hEq
      intro memo _ ρ
      dsimp only
      let _ : MeasurableSpace (Σ u, QuantumComp₂.Leaf U α u) := ⊤
      let _ : MeasurableSpace (Σ u, QuantumComp₂.Leaf U (Option α) u) := ⊤
      rw [memoAbort_pure, QuantumRuntime.run_pure, QuantumRuntime.run_pure]
      have h1 := outcomeMeasure_ret_eq
        (B := fun p : Σ u, QuantumComp₂.Leaf U α u ↦ QReg.of (p.1 × (runtimeOf O realSign).D))
        ⟨U, ⟨rfl, a⟩⟩ ρ {p | E p.2.2}
      have h2 := outcomeMeasure_ret_eq
        (B := fun p : Σ u, QuantumComp₂.Leaf U (Option α) u ↦ QReg.of (p.1 × (runtimeOf O truncSign).D))
        ⟨U, ⟨rfl, some a⟩⟩ ρ {p | p.2.2 = none ∨ ∃ a, p.2.2 = some a ∧ E a}
      dsimp only at h1 h2
      rw [h1, h2]
      by_cases ha : E a <;> simp [ha]
      exact le_rfl
  | primBind C o next ih =>
      intro memo hmemo ρ
      dsimp only
      let _ : MeasurableSpace (Σ u, QuantumComp₂.Leaf U α u) := ⊤
      let _ : MeasurableSpace (Σ u, QuantumComp₂.Leaf U (Option α) u) := ⊤
      rw [memoAbort_primBind, QuantumRuntime.run_primBind, QuantumRuntime.run_primBind]
      have h1 := DSubInstrument.outcomeMeasure_bind ((LocalSig.Interp.instruments o).frame (runtimeOf O realSign).D)
        (fun b ↦ (runtimeOf O realSign).run .instruments (next b)) ρ
      have h2 := DSubInstrument.outcomeMeasure_bind ((LocalSig.Interp.instruments o).frame (runtimeOf O truncSign).D)
        (fun b ↦ (runtimeOf O truncSign).run .instruments (memoAbort (next b) memo)) ρ
      rw [h1, h2, Measure.sum_apply _ MeasurableSpace.measurableSet_top,
        Measure.sum_apply _ MeasurableSpace.measurableSet_top]
      exact tsum_le_tsum fun b ↦ ih b memo hmemo _
  | queryBind C p E' ℓ next ih =>
      intro memo hmemo ρ
      dsimp only
      let _ : MeasurableSpace (Σ u, QuantumComp₂.Leaf U α u) := ⊤
      let _ : MeasurableSpace (Σ u, QuantumComp₂.Leaf U (Option α) u) := ⊤
      cases p with
      | direct d =>
          rw [memoAbort_queryBind_direct, QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind]
          have h1 := DSubInstrument.outcomeMeasure_bind ((runtimeOf O realSign).queryStep (Port.direct d) E' ℓ)
            (fun b ↦ (runtimeOf O realSign).run .instruments (next b)) ρ
          have h2 := DSubInstrument.outcomeMeasure_bind ((runtimeOf O truncSign).queryStep (Port.direct d) E' ℓ)
            (fun b ↦ (runtimeOf O truncSign).run .instruments (memoAbort (next b) memo)) ρ
          rw [h1, h2, Measure.sum_apply _ MeasurableSpace.measurableSet_top,
            Measure.sum_apply _ MeasurableSpace.measurableSet_top]
          exact tsum_le_tsum fun b ↦ ih b memo hmemo _
      | sign u r =>
          have hstep_sign (sg : Fin n → Req → QuantumGame.Resp) {β : Type}
              (k : QuantumGame.Resp →
                QuantumComp LocalSig.instruments (spec (Rpm m) n) (QuantumComp₂.Leaf U β) (QReg.of (U × E'))) :
              let _ : MeasurableSpace (Σ u, QuantumComp₂.Leaf U β u) := ⊤
              ((runtimeOf O sg).run .instruments (QuantumComp.queryBind (Port.sign u r) E' ℓ k)).outcomeMeasure ρ =
              ((runtimeOf O sg).run .instruments (k (sg u r))).outcomeMeasure
                (((SubInstrument.relabel ℓ).frame O.D).post ρ ()) := by
            dsimp only
            let _ : MeasurableSpace (Σ u, QuantumComp₂.Leaf U β u) := ⊤
            ext S hS
            rw [QuantumRuntime.run_queryBind]
            have hbind := DSubInstrument.outcomeMeasure_bind ((runtimeOf O sg).queryStep (Port.sign u r) E' ℓ)
              (fun b ↦ (runtimeOf O sg).run .instruments (k b)) ρ
            rw [hbind, Measure.sum_apply _ hS, tsum_eq_single (sg u r)]
            · congr 2
              apply SubState.ext
              ext ⟨⟨⟨⟩, e₁⟩, d₁⟩ ⟨⟨⟨⟩, e₂⟩, d₂⟩
              have hqs := branch_queryStep_apply (runtimeOf O sg) (Port.sign u r) E' ℓ (sg u r)
                ρ.matrix () () e₁ e₂ d₁ d₂
              change (((runtimeOf O sg).queryStep (Port.sign u r) E' ℓ).branch (sg u r) ρ.matrix)
                (((), e₁), d₁) (((), e₂), d₂) =
                (((SubInstrument.relabel ℓ).frame O.D).branch () ρ.matrix) (((), e₁), d₁) (((), e₂), d₂)
              refine hqs.trans ?_
              simp only [runtimeOf, DSubInstrument.branch_frame_apply,
                SubInstrument.relabel_branch_apply, MatrixMap.amplify_apply, submatrix_apply,
                SubInstrument.branch_pure_self]
              rfl
            · intro b hb
              have hzero : (((runtimeOf O sg).queryStep (Port.sign u r) E' ℓ).post ρ b).matrix = 0 := by
                ext ⟨⟨⟨⟩, e₁⟩, d₁⟩ ⟨⟨⟨⟩, e₂⟩, d₂⟩
                have hqs := branch_queryStep_apply (runtimeOf O sg) (Port.sign u r) E' ℓ b
                  ρ.matrix () () e₁ e₂ d₁ d₂
                change (((runtimeOf O sg).queryStep (Port.sign u r) E' ℓ).branch b ρ.matrix)
                  (((), e₁), d₁) (((), e₂), d₂) = 0
                refine hqs.trans ?_
                simp only [runtimeOf, DSubInstrument.branch_frame_apply,
                  SubInstrument.branch_pure_of_ne hb]
                rfl
              rw [DSubInstrument.outcomeMeasure_apply _ _ hS]
              refine tsum_eq_zero_iff.mpr fun p ↦ ?_
              simp only [hzero, map_zero, Matrix.trace_zero,
                Complex.zero_re, ENNReal.ofReal_zero, zero_mul]
          rw [hstep_sign realSign next, memoAbort_queryBind_sign]
          cases hm : memo (u, r.1, r.2) with
          | some sig =>
              have hreal : realSign u r = some sig := hmemo u r sig hm
              rw [hreal, QuantumRuntime.run_primBind]
              have hbind := DSubInstrument.outcomeMeasure_bind
                ((SubInstrument.relabel ℓ).frame (runtimeOf O truncSign).D)
                (fun _ : Unit ↦ (runtimeOf O truncSign).run .instruments (memoAbort (next (some sig)) memo)) ρ
              change _ ≤ ((DSubInstrument.bind
                ((SubInstrument.relabel ℓ).frame (runtimeOf O truncSign).D)
                (fun _ : Unit ↦ (runtimeOf O truncSign).run .instruments (memoAbort (next (some sig)) memo))).outcomeMeasure ρ _)
              rw [hbind, Measure.sum_apply _ MeasurableSpace.measurableSet_top, tsum_fintype,
                Fintype.sum_unique]
              exact ih (some sig) memo hmemo _
          | none =>
              rw [hstep_sign truncSign]
              cases ht : truncSign u r with
              | none =>
                  have hrhs :
                      (((runtimeOf O truncSign).run .instruments
                        (QuantumComp.primBind (spec := spec (Rpm m) n)
                          (X := QuantumComp₂.Leaf U (Option α))
                          ⟨QReg.of (U × E'), fun _ ↦ U, measToU (QReg.of (U × E'))⟩
                          fun _ ↦ QuantumComp.pure (⟨rfl, none⟩ : QuantumComp₂.Leaf U (Option α) U))).outcomeMeasure
                          (((SubInstrument.relabel ℓ).frame O.D).post ρ ())
                          {p : Σ u, QuantumComp₂.Leaf U (Option α) u | p.2.2 = none ∨ ∃ a, p.2.2 = some a ∧ E a}) =
                      ENNReal.ofReal (((SubInstrument.relabel ℓ).frame O.D).post ρ ()).matrix.trace.re := by
                    rw [QuantumRuntime.run_primBind]
                    have hbind := DSubInstrument.outcomeMeasure_bind
                      ((measToU (QReg.of (U × E'))).frame (runtimeOf O truncSign).D)
                      (fun _ : QReg.of (U × E') ↦ (runtimeOf O truncSign).run .instruments
                        (QuantumComp.pure (spec := spec (Rpm m) n) (X := QuantumComp₂.Leaf U (Option α))
                          ⟨rfl, none⟩))
                      (((SubInstrument.relabel ℓ).frame O.D).post ρ ())
                    change ((DSubInstrument.bind
                      ((measToU (QReg.of (U × E'))).frame (runtimeOf O truncSign).D)
                      (fun _ : QReg.of (U × E') ↦ (runtimeOf O truncSign).run .instruments
                        (QuantumComp.pure (spec := spec (Rpm m) n) (X := QuantumComp₂.Leaf U (Option α))
                          ⟨rfl, none⟩))).outcomeMeasure _ _) = _
                    rw [hbind, Measure.sum_apply _ MeasurableSpace.measurableSet_top]
                    have hret (a : QReg.of (U × E')) :=
                      outcomeMeasure_ret_eq
                        (B := fun p : Σ u, QuantumComp₂.Leaf U (Option α) u ↦ QReg.of (p.1 × (runtimeOf O truncSign).D))
                        ⟨U, ⟨rfl, none⟩⟩
                        (((measToU (QReg.of (U × E'))).frame (runtimeOf O truncSign).D).post
                          (((SubInstrument.relabel ℓ).frame O.D).post ρ ()) a)
                        {p | p.2.2 = none ∨ ∃ a, p.2.2 = some a ∧ E a}
                    simp only [QuantumRuntime.run_pure]
                    refine (tsum_congr fun a ↦ ?_).trans (tsum_trace_re_measToU (QReg.of (U × E')) O.D _)
                    have ha := hret a
                    simp only [Set.mem_ofPred_eq, true_or, ↓reduceIte] at ha
                    exact ha
                  rw [hrhs]
                  let ρ' : SubState ((QReg.of (U × E')) × (runtimeOf O realSign).D) :=
                    ((SubInstrument.relabel ℓ).frame O.D).post ρ ()
                  have hmeas := DSubInstrument.outcomeMeasure_apply
                    ((runtimeOf O realSign).run .instruments (next (realSign u r))) ρ'
                    MeasurableSpace.measurableSet_top (s := {p | E p.2.2})
                  change (((runtimeOf O realSign).run .instruments (next (realSign u r))).outcomeMeasure ρ'
                    {p | E p.2.2}) ≤ ENNReal.ofReal ρ'.matrix.trace.re
                  rw [hmeas]
                  refine (tsum_le_tsum fun p ↦ ?_).trans
                    ((((runtimeOf O realSign).run .instruments (next (realSign u r))).isCPTNIFamily).tsum_ofReal_trace_re_le
                      ρ'.posSemidef)
                  by_cases hp : p ∈ {p | E p.2.2}
                  · rw [Set.indicator_of_mem hp, Pi.one_apply, mul_one, DSubInstrument.matrix_post]
                  · rw [Set.indicator_of_notMem hp, mul_zero]; exact zero_le
              | some sig =>
                  have hreal : realSign u r = some sig := hmono u r sig ht
                  rw [hreal]
                  refine ih (some sig) (Function.update memo (u, r.1, r.2) (some sig)) ?_ _
                  intro u' r' sig' hupd
                  by_cases heq : (u', r'.1, r'.2) = (u, r.1, r.2)
                  · have hu : u' = u := congrArg Prod.fst heq
                    have hr1 : r'.1 = r.1 := congrArg (fun x ↦ x.2.1) heq
                    have hr2 : r'.2 = r.2 := congrArg (fun x ↦ x.2.2) heq
                    have hreq : r' = r := Prod.ext hr1 hr2
                    rw [hu, hreq] at hupd ⊢
                    simp only [Function.update_self, Option.some.injEq] at hupd
                    rw [← hupd, hreal]
                  · rw [Function.update_of_ne heq] at hupd
                    exact hmemo u' r' sig' hupd

end MemoAbort

/-! ## Section 2: Polymorphic `fnMixR → mix1R → mixR` bridge -/

section MixRBridge

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Nonempty X]
  [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z]

/-- Non-programming ports of `mixSpec` (everything except `programH/K/K'`). -/
def NoProgPort {m : ℕ} : (mixSpec X Z Unit Unit m).Port → Prop
  | .inl (.inl (.inr _)) => False
  | _ => True

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem onlyPorts_allowed_of_noProg {m : ℕ} (L : Hw X Z) {Y : QReg → Type} {C : QReg}
    {x : QuantumComp LocalSig.instruments (mixSpec X Z Unit Unit m) Y C}
    (hx : OnlyPorts (NoProgPort (X := X) (Z := Z) (m := m)) x) :
    OnlyPorts (AllowedPort (S := Unit) (M' := Unit) (m := m) L) x :=
  onlyPorts_mono (fun i hi ↦ by
    rcases i with (((_ | _) | _) | _) | _ <;> first | exact trivial | exact hi.elim) hx

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
private theorem hwPort_eq_of_read_eq {A Y M : Type} [Fintype A] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype M] [DecidableEq M]
    (W : Hw X Z) (r₁ r₂ : HwReg X Z M → A → Y)
    (heq : ∀ d : HwReg X Z M, d.2.1 = W → r₁ d = r₂ d)
    {o j : A × Y} {d' d : HwReg X Z M} (hd : d.2.1 = W) :
    hwPort r₁ (o, d') (j, d) = hwPort r₂ (o, d') (j, d) := by
  simp only [hwPort, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hpW : p.2.2.1 = W
  · refine congrArg (· * _) (Finset.sum_congr rfl fun q _ ↦ ?_)
    have htab : tableOracle r₁ q p = tableOracle r₂ q p := by
      simp only [tableOracle, basisMatrix_apply, tableOracleEquiv, Equiv.coe_fn_mk, heq p.2 hpW]
    rw [htab]
  · have hcomp0 : compressReg X Z M p.2 d = 0 := by
      simp only [compressReg, kroneckerMap_apply, Matrix.one_apply]
      have hne : p.2.2 ≠ d.2 := fun h ↦ hpW (by rw [congrArg Prod.fst h, hd])
      simp [hne]
    simp [hcomp0]

omit [Fintype X] [DecidableEq X] [AddCommGroup X] [Nonempty X]
  [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z] in
private theorem hwView_self (W : Hw X Z) : hwView W W = W := by
  refine Prod.ext (funext fun z ↦ ?_) (Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_))
  · cases h : W.1 z <;> simp [hwView, h]
  · cases h : W.2.1 x <;> simp [hwView, h]
  · cases h : W.2.2 x <;> simp [hwView, h]

private theorem readKraus1H_apply_eq_self {X Z M : Type}
    [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype M] [DecidableEq M]
    (W : Hw X Z) (z : Z) (upd : M → Option X → M) (r : Option X × M)
    (o' j' : Unit) (d' d : HwReg X Z M) (hd : d.2.1 = W) :
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKraus1H W z upd r) (o', d') (j', d) =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausH z upd r) (o', d') (j', d) := by
  simp only [kroneckerMap_apply, readKraus1H, readKrausH, clsKraus_apply]
  rw [hd, hwView_self]

private theorem readKraus1K_apply_eq_self {X Z M : Type}
    [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype M] [DecidableEq M]
    (W : Hw X Z) (x : X) (upd : M → Option Z → M) (r : Option Z × M)
    (o' j' : Unit) (d' d : HwReg X Z M) (hd : d.2.1 = W) :
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKraus1K W x upd r) (o', d') (j', d) =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausK x upd r) (o', d') (j', d) := by
  simp only [kroneckerMap_apply, readKraus1K, readKrausK, clsKraus_apply]
  rw [hd, hwView_self]

private theorem readKraus1K'_apply_eq_self {X Z M : Type}
    [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype M] [DecidableEq M]
    (W : Hw X Z) (x : X) (upd : M → Option Z → M) (r : Option Z × M)
    (o' j' : Unit) (d' d : HwReg X Z M) (hd : d.2.1 = W) :
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKraus1K' W x upd r) (o', d') (j', d) =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausK' x upd r) (o', d') (j', d) := by
  simp only [kroneckerMap_apply, readKraus1K', readKrausK', clsKraus_apply]
  rw [hd, hwView_self]

/-- On states whose hardwired label equals `W`, `mix1R W m0` and `mixR m0` have identical Kraus
operators at every non-programming port, and preserve `hwLab = W`. -/
theorem mix1R_eq_mixR_of_hwLab {m : ℕ} (W : Hw X Z) :
    ∀ {Y : QReg → Type} {C : QReg}
      (x : QuantumComp LocalSig.instruments (mixSpec X Z Unit Unit m) Y C)
      (_ : OnlyPorts (NoProgPort (X := X) (Z := Z) (m := m)) x)
      (ρ : Matrix (C × HwReg X Z M0) (C × HwReg X Z M0) ℂ)
      (_ : QuerySupportedOn (fun p : C × HwReg X Z M0 ↦ p.2.2.1) {W} ρ)
      (q : Σ u, Y u),
      (((mix1R X Z m W m0).run .instruments x).branch q ρ =
        ((mixR X Z m m0).run .instruments x).branch q ρ) ∧
      QuerySupportedOn (fun p : q.1 × HwReg X Z M0 ↦ p.2.2.1) {W}
        (((mixR X Z m m0).run .instruments x).branch q ρ) := by
  intro Y C x
  induction x using QuantumComp.inductionOn with
  | pure C a =>
      intro _ ρ hρ q
      simp only [QuantumRuntime.run_pure]
      by_cases hq : q = ⟨C, a⟩
      · subst hq
        rw [DSubInstrument.branch_ret_self, DSubInstrument.branch_ret_self]
        exact ⟨rfl, hρ⟩
      · rw [DSubInstrument.branch_ret_of_ne _ hq, DSubInstrument.branch_ret_of_ne _ hq]
        exact ⟨rfl, fun _ _ h ↦ absurd rfl h⟩
  | primBind C o next ih =>
      intro hx ρ hρ q
      have h1 := DSubInstrument.branch_bind_apply
        ((LocalSig.Interp.instruments o).frame (mix1R X Z m W m0).D)
        (fun b ↦ (mix1R X Z m W m0).run .instruments (next b)) q ρ
      have h2 := DSubInstrument.branch_bind_apply
        ((LocalSig.Interp.instruments o).frame (mixR X Z m m0).D)
        (fun b ↦ (mixR X Z m m0).run .instruments (next b)) q ρ
      rw [QuantumRuntime.run_primBind, QuantumRuntime.run_primBind, h1, h2]
      have hloc (b : _) : QuerySupportedOn (fun p : _ × HwReg X Z M0 ↦ p.2.2.1) {W}
          (((LocalSig.Interp.instruments o).frame (QReg.of (HwReg X Z M0))).branch b ρ) := by
        rw [DSubInstrument.branch_frame_apply]
        exact QuerySupportedOn.amplify_snd (q := fun r : HwReg X Z M0 ↦ r.2.1) hρ
          ((LocalSig.Interp.instruments o).branch b)
      refine ⟨tsum_congr fun b ↦ (ih b (hx ⟨b⟩) _ (hloc b) q).1, ?_⟩
      exact QuerySupportedOn.tsum fun b ↦ (ih b (hx ⟨b⟩) _ (hloc b) q).2
  | queryBind C i E' ℓ next ih =>
      intro hx ρ hρ q
      obtain ⟨hi, hnext⟩ := hx
      have h1 := DSubInstrument.branch_bind_apply
        ((mix1R X Z m W m0).queryStep i E' ℓ)
        (fun r ↦ (mix1R X Z m W m0).run .instruments (next r)) q ρ
      have h2 := DSubInstrument.branch_bind_apply
        ((mixR X Z m m0).queryStep i E' ℓ)
        (fun r ↦ (mixR X Z m m0).run .instruments (next r)) q ρ
      rw [QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind, h1, h2]
      have hstep (r : (mixSpec X Z Unit Unit m).Result i) :
          (((mix1R X Z m W m0).queryStep i E' ℓ).branch r ρ =
            ((mixR X Z m m0).queryStep i E' ℓ).branch r ρ) ∧
          QuerySupportedOn (fun p : _ × HwReg X Z M0 ↦ p.2.2.1) {W}
            (((mixR X Z m m0).queryStep i E' ℓ).branch r ρ) := by
          have hkraus : ∀ (o' : (mixSpec X Z Unit Unit m).Out i) (d' : HwReg X Z M0)
              (j' : (mixSpec X Z Unit Unit m).In i) (d : HwReg X Z M0),
              d.2.1 = W →
              mixKraus1 X Z Unit Unit m W m0 i r (o', d') (j', d) =
              mixKraus2 X Z Unit Unit m m0 i r (o', d') (j', d) := by
            intro o' d' j' d hd
            have hview : ∀ (p : SpongePort) (d₁ : HwReg X Z M0), d₁.2.1 = W →
                read1 (X := X) (Z := Z) (M := M0) W p d₁ = read2 (X := X) (Z := Z) (M := M0) p d₁ := by
              intro p d₁ hd₁
              cases p <;> dsimp only [read1, read2] <;> rw [hd₁, hwView_self]
            rcases i with (((sp | rd) | pg) | T) | c
            · cases sp with
              | h => exact hwPort_eq_of_read_eq W _ _ (fun d₁ hd₁ ↦ hview .h d₁ hd₁) hd
              | k => exact hwPort_eq_of_read_eq W _ _ (fun d₁ hd₁ ↦ hview .k d₁ hd₁) hd
              | k' => exact hwPort_eq_of_read_eq W _ _ (fun d₁ hd₁ ↦ hview .k' d₁ hd₁) hd
            · cases rd with
              | readH z upd =>
                  simp only [mixKraus1, mixKraus2, sumKraus, kraus1, kraus2, hwReadKraus1, hwReadKraus]
                  exact readKraus1H_apply_eq_self W z upd r o' j' d' d hd
              | readK x upd =>
                  simp only [mixKraus1, mixKraus2, sumKraus, kraus1, kraus2, hwReadKraus1, hwReadKraus]
                  exact readKraus1K_apply_eq_self W x upd r o' j' d' d hd
              | readK' x upd =>
                  simp only [mixKraus1, mixKraus2, sumKraus, kraus1, kraus2, hwReadKraus1, hwReadKraus]
                  exact readKraus1K'_apply_eq_self W x upd r o' j' d' d hd
            · exact hi.elim
            · simp only [mixKraus1, mixKraus2, sumKraus]
            · exact hwPort_eq_of_read_eq W _ _ (fun d₁ hd₁ ↦ by
                funext f j; exact congrFun (hview (c j) d₁ hd₁) (f j)) hd
          have hkeeps : ∀ (o' : (mixSpec X Z Unit Unit m).Out i) (d' : HwReg X Z M0)
              (j' : (mixSpec X Z Unit Unit m).In i) (d : HwReg X Z M0),
              mixKraus2 X Z Unit Unit m m0 i r (o', d') (j', d) ≠ 0 → d'.2.1 = d.2.1 := by
            intro o' d' j' d hne
            have hlab := hwLab_mixKraus2 (X := X) (Z := Z) (S := Unit) (M' := Unit) m m0 i r o' d' j' d hne
            have hmap : mixLabMap (X := X) (Z := Z) Unit Unit m i r d.2.1 = d.2.1 := by
              rcases i with (((sp | rd) | pg) | T) | c
              · rfl
              · cases rd <;> rfl
              · exact hi.elim
              · rfl
              · rfl
            simpa [hwLab, hmap] using hlab
          constructor
          · ext ⟨⟨b₁, e₁⟩, d₁⟩ ⟨⟨b₂, e₂⟩, d₂⟩
            have h1 := branch_queryStep_apply (mix1R X Z m W m0) i E' ℓ r ρ b₁ b₂ e₁ e₂ d₁ d₂
            have h2 := branch_queryStep_apply (mixR X Z m m0) i E' ℓ r ρ b₁ b₂ e₁ e₂ d₁ d₂
            refine h1.trans (Eq.trans ?_ h2.symm)
            rw [mix1R_branch (X := X) (Z := Z) (S := Unit) (M' := Unit) m W m0 i r,
              mixR_branch (X := X) (Z := Z) (S := Unit) (M' := Unit) m m0 i r]
            let ρs : Matrix ((mixSpec X Z Unit Unit m).In i × HwReg X Z M0)
                ((mixSpec X Z Unit Unit m).In i × HwReg X Z M0) ℂ :=
              ρ.submatrix (fun p ↦ (ℓ.symm (p.1, e₁), p.2)) (fun p ↦ (ℓ.symm (p.1, e₂), p.2))
            change (mixKraus1 X Z Unit Unit m W m0 i r * ρs *
                (mixKraus1 X Z Unit Unit m W m0 i r)ᴴ) (b₁, d₁) (b₂, d₂) =
              (mixKraus2 X Z Unit Unit m m0 i r * ρs *
                (mixKraus2 X Z Unit Unit m m0 i r)ᴴ) (b₁, d₁) (b₂, d₂)
            simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q₂ _ ↦ Finset.sum_congr rfl fun q₁ _ ↦ ?_
            by_cases hρ0 : ρs q₁ q₂ = 0
            · simp [hρ0]
            · obtain ⟨h1W, h2W⟩ := hρ _ _ hρ0
              simp only [Set.mem_singleton_iff] at h1W h2W
              rw [hkraus b₁ d₁ q₁.1 q₁.2 h1W, hkraus b₂ d₂ q₂.1 q₂.2 h2W]
          · intro ⟨⟨b₁, e₁⟩, d₁⟩ ⟨⟨b₂, e₂⟩, d₂⟩ hne
            have h2 := branch_queryStep_apply (mixR X Z m m0) i E' ℓ r ρ b₁ b₂ e₁ e₂ d₁ d₂
            have hm := mixR_branch (X := X) (Z := Z) (S := Unit) (M' := Unit) m m0 i r
            let ρs : Matrix ((mixSpec X Z Unit Unit m).In i × HwReg X Z M0)
                ((mixSpec X Z Unit Unit m).In i × HwReg X Z M0) ℂ :=
              ρ.submatrix (fun p ↦ (ℓ.symm (p.1, e₁), p.2)) (fun p ↦ (ℓ.symm (p.1, e₂), p.2))
            have hne' : (mixKraus2 X Z Unit Unit m m0 i r * ρs *
                (mixKraus2 X Z Unit Unit m m0 i r)ᴴ) (b₁, d₁) (b₂, d₂) ≠ 0 := by
              have hEq : (((mixR X Z m m0).queryStep i E' ℓ).branch r ρ) ((b₁, e₁), d₁) ((b₂, e₂), d₂) =
                  (mixKraus2 X Z Unit Unit m m0 i r * ρs *
                    (mixKraus2 X Z Unit Unit m m0 i r)ᴴ) (b₁, d₁) (b₂, d₂) := by
                rw [h2, hm]; rfl
              rw [← hEq]; exact hne
            simp only [Matrix.mul_apply, conjTranspose_apply] at hne'
            obtain ⟨q₂, _, hq₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
            obtain ⟨q₁, _, hq₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hq₂)
            have hρ0 : ρs q₁ q₂ ≠ 0 := right_ne_zero_of_mul hq₁
            obtain ⟨h1W, h2W⟩ := hρ _ _ hρ0
            simp only [Set.mem_singleton_iff] at h1W h2W
            exact ⟨(hkeeps b₁ d₁ q₁.1 q₁.2 (left_ne_zero_of_mul hq₁)).trans h1W,
              (hkeeps b₂ d₂ q₂.1 q₂.2 (star_ne_zero.mp (right_ne_zero_of_mul hq₂))).trans h2W⟩
      refine ⟨tsum_congr fun r ↦ ?_, QuerySupportedOn.tsum fun r ↦ ?_⟩
      · rw [(hstep r).1]
        exact (ih r (hnext ⟨r⟩) _ (hstep r).2 q).1
      · exact (ih r (hnext ⟨r⟩) _ (hstep r).2 q).2

/-- Apply a list of `HwEntry` updates to a hardwired table `W`. -/
def applyHwEntries (W : Hw X Z) : List (HwEntry X Z) → Hw X Z
  | [] => W
  | .h z v :: es => applyHwEntries (Function.update W.1 z (some v), W.2.1, W.2.2) es
  | .k x v :: es => applyHwEntries (W.1, Function.update W.2.1 x (some v), W.2.2) es
  | .k' x v :: es => applyHwEntries (W.1, W.2.1, Function.update W.2.2 x (some v)) es

private theorem applyHwEntries_entriesOfHw (W : Hw X Z) :
    applyHwEntries (hwEmpty X Z) (entriesOfHw W) = W := by
  have hgo : ∀ (W₀ : Hw X Z) (es : List (HwEntry X Z)),
      (∀ e ∈ es, match e with
        | .h z v => W.1 z = some v
        | .k x v => W.2.1 x = some v
        | .k' x v => W.2.2 x = some v) →
      (∀ z v, W₀.1 z = some v → W.1 z = some v) →
      (∀ x v, W₀.2.1 x = some v → W.2.1 x = some v) →
      (∀ x v, W₀.2.2 x = some v → W.2.2 x = some v) →
      (∀ z v, W.1 z = some v → W₀.1 z = some v ∨ HwEntry.h z v ∈ es) →
      (∀ x v, W.2.1 x = some v → W₀.2.1 x = some v ∨ HwEntry.k x v ∈ es) →
      (∀ x v, W.2.2 x = some v → W₀.2.2 x = some v ∨ HwEntry.k' x v ∈ es) →
      applyHwEntries W₀ es = W := by
    intro W₀ es
    induction es generalizing W₀ with
    | nil =>
        intro _ hh1 hk1 hk'1 hh2 hk2 hk'2
        dsimp only [applyHwEntries]
        refine Prod.ext (funext fun z ↦ ?_) (Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_))
        · cases h : W.1 z with
          | none =>
              cases h0 : W₀.1 z with
              | none => rfl
              | some v => exact absurd ((hh1 z v h0).symm.trans h) (Option.some_ne_none v)
          | some v =>
              rcases hh2 z v h with h0 | hmem
              · exact h0
              · exact nomatch hmem
        · cases h : W.2.1 x with
          | none =>
              cases h0 : W₀.2.1 x with
              | none => rfl
              | some v => exact absurd ((hk1 x v h0).symm.trans h) (Option.some_ne_none v)
          | some v =>
              rcases hk2 x v h with h0 | hmem
              · exact h0
              · exact nomatch hmem
        · cases h : W.2.2 x with
          | none =>
              cases h0 : W₀.2.2 x with
              | none => rfl
              | some v => exact absurd ((hk'1 x v h0).symm.trans h) (Option.some_ne_none v)
          | some v =>
              rcases hk'2 x v h with h0 | hmem
              · exact h0
              · exact nomatch hmem
    | cons e es ih =>
        intro hes hh1 hk1 hk'1 hh2 hk2 hk'2
        cases e with
        | h z₀ v₀ =>
            have hv₀ : W.1 z₀ = some v₀ := hes _ List.mem_cons_self
            refine ih _ (fun e' hm ↦ hes e' (List.mem_cons_of_mem _ hm))
              (fun z v hz ↦ by
                dsimp only at hz
                by_cases hzz : z = z₀
                · subst hzz; simp only [Function.update_self, Option.some.injEq] at hz; rw [← hz, hv₀]
                · rw [Function.update_of_ne hzz] at hz; exact hh1 z v hz)
              hk1 hk'1
              (fun z v hz ↦ by
                dsimp only
                by_cases hzz : z = z₀
                · subst hzz
                  have hvv : v = v₀ := Option.some.inj (hz.symm.trans hv₀)
                  left; simp [hvv]
                · rcases hh2 z v hz with h0 | hmem
                  · left; simp [Function.update_of_ne hzz, h0]
                  · rcases List.mem_cons.mp hmem with hEq | htail
                    · exact absurd (by injection hEq) hzz
                    · right; exact htail)
              (fun x v hx ↦ by
                rcases hk2 x v hx with h0 | hmem
                · left; exact h0
                · rcases List.mem_cons.mp hmem with hEq | htail
                  · exact nomatch hEq
                  · right; exact htail)
              (fun x v hx ↦ by
                rcases hk'2 x v hx with h0 | hmem
                · left; exact h0
                · rcases List.mem_cons.mp hmem with hEq | htail
                  · exact nomatch hEq
                  · right; exact htail)
        | k x₀ v₀ =>
            have hv₀ : W.2.1 x₀ = some v₀ := hes _ List.mem_cons_self
            refine ih _ (fun e' hm ↦ hes e' (List.mem_cons_of_mem _ hm))
              hh1
              (fun x v hx ↦ by
                dsimp only at hx
                by_cases hxx : x = x₀
                · subst hxx; simp only [Function.update_self, Option.some.injEq] at hx; rw [← hx, hv₀]
                · rw [Function.update_of_ne hxx] at hx; exact hk1 x v hx)
              hk'1
              (fun z v hz ↦ by
                rcases hh2 z v hz with h0 | hmem
                · left; exact h0
                · rcases List.mem_cons.mp hmem with hEq | htail
                  · exact nomatch hEq
                  · right; exact htail)
              (fun x v hx ↦ by
                dsimp only
                by_cases hxx : x = x₀
                · subst hxx
                  have hvv : v = v₀ := Option.some.inj (hx.symm.trans hv₀)
                  left; simp [hvv]
                · rcases hk2 x v hx with h0 | hmem
                  · left; simp [Function.update_of_ne hxx, h0]
                  · rcases List.mem_cons.mp hmem with hEq | htail
                    · exact absurd (by injection hEq) hxx
                    · right; exact htail)
              (fun x v hx ↦ by
                rcases hk'2 x v hx with h0 | hmem
                · left; exact h0
                · rcases List.mem_cons.mp hmem with hEq | htail
                  · exact nomatch hEq
                  · right; exact htail)
        | k' x₀ v₀ =>
            have hv₀ : W.2.2 x₀ = some v₀ := hes _ List.mem_cons_self
            refine ih _ (fun e' hm ↦ hes e' (List.mem_cons_of_mem _ hm))
              hh1 hk1
              (fun x v hx ↦ by
                dsimp only at hx
                by_cases hxx : x = x₀
                · subst hxx; simp only [Function.update_self, Option.some.injEq] at hx; rw [← hx, hv₀]
                · rw [Function.update_of_ne hxx] at hx; exact hk'1 x v hx)
              (fun z v hz ↦ by
                rcases hh2 z v hz with h0 | hmem
                · left; exact h0
                · rcases List.mem_cons.mp hmem with hEq | htail
                  · exact nomatch hEq
                  · right; exact htail)
              (fun x v hx ↦ by
                rcases hk2 x v hx with h0 | hmem
                · left; exact h0
                · rcases List.mem_cons.mp hmem with hEq | htail
                  · exact nomatch hEq
                  · right; exact htail)
              (fun x v hx ↦ by
                dsimp only
                by_cases hxx : x = x₀
                · subst hxx
                  have hvv : v = v₀ := Option.some.inj (hx.symm.trans hv₀)
                  left; simp [hvv]
                · rcases hk'2 x v hx with h0 | hmem
                  · left; simp [Function.update_of_ne hxx, h0]
                  · rcases List.mem_cons.mp hmem with hEq | htail
                    · exact absurd (by injection hEq) hxx
                    · right; exact htail)
  refine hgo (hwEmpty X Z) (entriesOfHw W) ?_
    (fun _ _ h ↦ by simp [hwEmpty] at h) (fun _ _ h ↦ by simp [hwEmpty] at h)
    (fun _ _ h ↦ by simp [hwEmpty] at h)
    (fun z v h ↦ Or.inr (mem_entriesOfHw_h h))
    (fun x v h ↦ Or.inr (mem_entriesOfHw_k h))
    (fun x v h ↦ Or.inr (mem_entriesOfHw_k' h))
  intro e he
  simp only [entriesOfHw, List.mem_append, List.mem_filterMap, Finset.mem_toList,
    Finset.mem_univ, true_and] at he
  rcases he with (⟨z, hz⟩ | ⟨x, hx⟩) | ⟨x, hx⟩
  · cases h : W.1 z with
    | none => simp [h] at hz
    | some v => simp [h] at hz; subst hz; exact h
  · cases h : W.2.1 x with
    | none => simp [h] at hx
    | some v => simp [h] at hx; subst hx; exact h
  · cases h : W.2.2 x with
    | none => simp [h] at hx
    | some v => simp [h] at hx; subst hx; exact h

private theorem branch_relabel_pure_unit {m : ℕ} (W : Hw X Z)
    (ρ : Matrix ((Unit × Unit) × HwReg X Z M0) ((Unit × Unit) × HwReg X Z M0) ℂ) :
    (((mix1R X Z m W m0).run .instruments
      (QuantumComp.primBind (L := LocalSig.instruments) (A := QReg.of (U × U))
        (spec := mixSpec X Z Unit Unit m) (X := QuantumComp₂.Leaf U Unit)
        ⟨Unit, fun _ ↦ U, SubInstrument.relabel (Equiv.prodPUnit Unit)⟩
        fun _ ↦ QuantumComp.pure (⟨rfl, ()⟩ : QuantumComp₂.Leaf U Unit U))).branch ⟨U, ⟨rfl, ()⟩⟩ ρ) =
    ρ.submatrix (fun p : U × (mix1R X Z m W m0).D ↦ (((), ()), p.2))
      (fun p : U × (mix1R X Z m W m0).D ↦ (((), ()), p.2)) := by
  have h1 := QuantumRuntime.run_primBind (mix1R X Z m W m0) .instruments
    (A := QReg.of (U × U)) (X := QuantumComp₂.Leaf U Unit)
    ⟨Unit, fun _ ↦ U, SubInstrument.relabel (Equiv.prodPUnit Unit)⟩
    (fun _ ↦ QuantumComp.pure (⟨rfl, ()⟩ : QuantumComp₂.Leaf U Unit U))
  have hb := DSubInstrument.branch_bind_apply
    ((SubInstrument.relabel (Equiv.prodPUnit Unit)).frame (mix1R X Z m W m0).D)
    (fun _ : Unit ↦ (mix1R X Z m W m0).run .instruments
      (QuantumComp.pure (spec := mixSpec X Z Unit Unit m) (X := QuantumComp₂.Leaf U Unit)
        (⟨rfl, ()⟩ : QuantumComp₂.Leaf U Unit U)))
    ⟨U, ⟨rfl, ()⟩⟩ ρ
  rw [h1]
  refine hb.trans ?_
  rw [tsum_fintype, Fintype.sum_unique, QuantumRuntime.run_pure, DSubInstrument.branch_ret_self,
    LinearMap.id_apply]
  ext ⟨⟨⟩, r₁⟩ ⟨⟨⟩, r₂⟩
  rw [DSubInstrument.branch_frame_apply]
  refine (MatrixMap.amplify_apply ((SubInstrument.relabel (Equiv.prodPUnit Unit)).branch ())
    (R := (mix1R X Z m W m0).D) ρ ((), r₁) ((), r₂)).trans ?_
  rw [SubInstrument.relabel_branch_apply]
  rfl

private theorem conj_kronecker_one_single {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℂ) (a₀ a₁ : α) (hcol : ∀ a, P a a₀ = if a = a₁ then 1 else 0) :
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ P) * ((SubState.basis ()).matrix ⊗ₖ Matrix.single a₀ a₀ (1 : ℂ)) *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ P)ᴴ =
    (SubState.basis ()).matrix ⊗ₖ Matrix.single a₁ a₁ (1 : ℂ) := by
  ext ⟨⟨⟩, r₁⟩ ⟨⟨⟩, r₂⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, SubState.matrix_basis, kroneckerMap_apply,
    Matrix.one_apply, Matrix.single_apply, ↓reduceIte, one_mul]
  rw [Finset.sum_eq_single ((), a₀)
    (fun p _ hp ↦ by
      have hne : a₀ ≠ p.2 := fun h ↦ hp (Prod.ext rfl h.symm)
      exact mul_eq_zero_of_left (Finset.sum_eq_zero fun q _ ↦ by simp [hne]) _) (by simp)]
  rw [Finset.sum_eq_single ((), a₀)
    (fun q _ hq ↦ by
      have hne : a₀ ≠ q.2 := fun h ↦ hq (Prod.ext rfl h.symm)
      simp [hne]) (by simp)]
  simp only [hcol r₁, hcol r₂]
  by_cases h1 : r₁ = a₁ <;> by_cases h2 : r₂ = a₁
  · subst h1; subst h2; simp
  · subst h1; simp [h2, Ne.symm h2]
  · subst h2; simp [h1, Ne.symm h1]
  · simp [h1, h2, Ne.symm h1, Ne.symm h2]

private theorem conj_kronecker_one_single_zero {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℂ) (a₀ : α) (hcol : ∀ a, P a a₀ = 0) :
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ P) * ((SubState.basis ()).matrix ⊗ₖ Matrix.single a₀ a₀ (1 : ℂ)) *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ P)ᴴ = 0 := by
  ext ⟨⟨⟩, r₁⟩ ⟨⟨⟩, r₂⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, SubState.matrix_basis, kroneckerMap_apply,
    Matrix.one_apply, Matrix.single_apply, ↓reduceIte, one_mul, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun p _ ↦ mul_eq_zero_of_left (Finset.sum_eq_zero fun q _ ↦ ?_) _
  by_cases hq : q.2 = a₀
  · rw [hq, hcol r₁, zero_mul]
  · simp [Ne.symm hq]

private theorem branch_mixProgEntry_initAt {m : ℕ} (W : Hw X Z) (e : HwEntry X Z) (W₁ : Hw X Z) :
    (((mix1R X Z m W m0).run .instruments (mixProgEntry (S := Unit) (M' := Unit) e)).branch
      ⟨U, ⟨rfl, ()⟩⟩ ((SubState.basis ()).matrix ⊗ₖ (initAt W₁).matrix)) =
    (SubState.basis ()).matrix ⊗ₖ (initAt (applyHwEntries W₁ [e])).matrix := by
  let a₀ : HwReg X Z M0 := ((Database.empty, Database.empty, Database.empty), W₁, m0)
  cases e with
  | h z v =>
      simp only [mixProgEntry, applyHwEntries]
      have hprog_eq : mixProgH (X := X) (Z := Z) (S := Unit) (M' := Unit) (m := m) z v =
          QuantumComp.queryBind (A := U) (spec := mixSpec X Z Unit Unit m)
            (X := QuantumComp₂.Leaf U Unit)
            (Sum.inl (Sum.inl (Sum.inr (.programH z v)))) U (Equiv.prodPUnit Unit).symm
            (fun _ ↦ QuantumComp.primBind (L := LocalSig.instruments) (A := QReg.of (U × U))
              (spec := mixSpec X Z Unit Unit m) (X := QuantumComp₂.Leaf U Unit)
              ⟨Unit, fun _ ↦ U, SubInstrument.relabel (Equiv.prodPUnit Unit)⟩
              fun _ ↦ QuantumComp.pure (⟨rfl, ()⟩ : QuantumComp₂.Leaf U Unit U)) := rfl
      have hrun_q := QuantumRuntime.run_queryBind (mix1R X Z m W m0) .instruments
        (A := U) (X := QuantumComp₂.Leaf U Unit)
        (i := Sum.inl (Sum.inl (Sum.inr (.programH z v)))) (E := U)
        (ℓ := (Equiv.prodPUnit Unit).symm)
        (k := fun _ ↦ QuantumComp.primBind (L := LocalSig.instruments) (A := QReg.of (U × U))
          (spec := mixSpec X Z Unit Unit m) (X := QuantumComp₂.Leaf U Unit)
          ⟨Unit, fun _ ↦ U, SubInstrument.relabel (Equiv.prodPUnit Unit)⟩
          fun _ ↦ QuantumComp.pure (⟨rfl, ()⟩ : QuantumComp₂.Leaf U Unit U))
      rw [hprog_eq, hrun_q, DSubInstrument.branch_bind_apply]
      let a₁ : HwReg X Z M0 :=
        ((Database.empty, Database.empty, Database.empty),
          (Function.update W₁.1 z (some v), W₁.2.1, W₁.2.2), m0)
      have hupd_empty : Function.update (Database.empty : Database Z X) z none = Database.empty := by
        funext z'; by_cases hz' : z' = z <;> simp [hz', Database.empty]
      have hbr (r : Option X × Option X) :
          (((mix1R X Z m W m0).queryStep (A := U) (.inl (.inl (.inr (.programH z v)))) U
            (Equiv.prodPUnit Unit).symm).branch r
            ((SubState.basis ()).matrix ⊗ₖ (initAt W₁).matrix)) =
          if r = (none, W₁.1 z) then (SubState.basis ((), ())).matrix ⊗ₖ (initAt a₁.2.1).matrix else 0 := by
        ext ⟨⟨⟨⟩, ⟨⟩⟩, r₁⟩ ⟨⟨⟨⟩, ⟨⟩⟩, r₂⟩
        have hqs := branch_queryStep_apply (mix1R X Z m W m0)
          (Sum.inl (Sum.inl (Sum.inr (.programH z v)))) U (A := U) (Equiv.prodPUnit Unit).symm r
          ((SubState.basis ()).matrix ⊗ₖ (initAt W₁).matrix) () () () () r₁ r₂
        have hm := mix1R_branch (X := X) (Z := Z) (S := Unit) (M' := Unit) m W m0
          (Sum.inl (Sum.inl (Sum.inr (.programH z v)))) r
        refine hqs.trans ?_
        rw [show (((mix1R X Z m W m0).step (Sum.inl (Sum.inl (Sum.inr (.programH z v))))).branch r) =
          MatrixMap.conj (mixKraus1 X Z Unit Unit m W m0
            (Sum.inl (Sum.inl (Sum.inr (.programH z v)))) r) from hm]
        change (((1 : Matrix Unit Unit ℂ) ⊗ₖ programKrausH (M := M0) z v r) *
          ((SubState.basis ()).matrix ⊗ₖ Matrix.single a₀ a₀ (1 : ℂ)) *
          ((1 : Matrix Unit Unit ℂ) ⊗ₖ programKrausH (M := M0) z v r)ᴴ) ((), r₁) ((), r₂) = _
        by_cases hr : r = (none, W₁.1 z)
        · subst hr
          rw [ite_eq_left rfl, conj_kronecker_one_single (programKrausH (M := M0) z v (none, W₁.1 z)) a₀ a₁]
          · simp only [initAt, SubState.matrix_basis, a₁]
            dsimp only [Matrix.kroneckerMap]
            simp
            rfl
          · intro a
            simp only [programKrausH, clsKraus, cellDiscard, of_apply, kroneckerMap_apply,
              Matrix.one_apply, a₀, a₁, hupd_empty]
            by_cases ha : a = ((Database.empty, Database.empty, Database.empty),
                (Function.update W₁.1 z (some v), W₁.2.1, W₁.2.2), m0)
            · subst ha; simp [Database.empty]
            · rw [ite_eq_right ha]
              by_cases h2 : a.2 = ((Function.update W₁.1 z (some v), W₁.2.1, W₁.2.2), m0)
              · by_cases h12 : a.1.2 = (Database.empty, Database.empty)
                · have h11 : a.1.1 ≠ Database.empty := fun h11 ↦
                    ha (Prod.ext (Prod.ext h11 h12) h2)
                  simp [h2, h12, h11]
                · simp [h2, h12]
              · simp [h2]
        · rw [ite_eq_right hr, conj_kronecker_one_single_zero (programKrausH (M := M0) z v r) a₀]
          · rfl
          · intro a
            simp only [programKrausH, clsKraus, cellDiscard, of_apply, kroneckerMap_apply,
              Matrix.one_apply, a₀, Database.empty]
            by_cases h2 : W₁.1 z = r.2
            · have h1 : (none : Option X) ≠ r.1 := fun h1 ↦ hr (Prod.ext h1.symm h2.symm)
              simp [h1]
            · simp [h2]
      change (∑' (r : Option X × Option X),
        (((mix1R X Z m W m0).run .instruments
          (QuantumComp.primBind (L := LocalSig.instruments) (A := QReg.of (U × U))
            (spec := mixSpec X Z Unit Unit m) (X := QuantumComp₂.Leaf U Unit)
            ⟨Unit, fun _ ↦ U, SubInstrument.relabel (Equiv.prodPUnit Unit)⟩
            fun _ ↦ QuantumComp.pure (⟨rfl, ()⟩ : QuantumComp₂.Leaf U Unit U))).branch ⟨U, ⟨rfl, ()⟩⟩)
          ((((mix1R X Z m W m0).queryStep (A := U) (.inl (.inl (.inr (.programH z v)))) U
            (Equiv.prodPUnit Unit).symm).branch r)
            ((SubState.basis ()).matrix ⊗ₖ (initAt W₁).matrix))) = _
      rw [tsum_fintype, Finset.sum_eq_single ((none, W₁.1 z) : Option X × Option X)]
      · rw [hbr (none, W₁.1 z), ite_eq_left rfl, branch_relabel_pure_unit]
        ext ⟨⟨⟩, r₁⟩ ⟨⟨⟩, r₂⟩
        simp only [initAt, SubState.matrix_basis, submatrix_apply, a₁]
        dsimp only [Matrix.kroneckerMap]
        simp
        rfl
      · intro r _ hr
        rw [hbr r, ite_eq_right hr, branch_relabel_pure_unit]; rfl
      · intro h; exact absurd (Finset.mem_univ _) h
  | k x v =>
      simp only [mixProgEntry, applyHwEntries]
      have hprog_eq : mixProgK (X := X) (Z := Z) (S := Unit) (M' := Unit) (m := m) x v =
          QuantumComp.queryBind (A := U) (spec := mixSpec X Z Unit Unit m)
            (X := QuantumComp₂.Leaf U Unit)
            (Sum.inl (Sum.inl (Sum.inr (.programK x v)))) U (Equiv.prodPUnit Unit).symm
            (fun _ ↦ QuantumComp.primBind (L := LocalSig.instruments) (A := QReg.of (U × U))
              (spec := mixSpec X Z Unit Unit m) (X := QuantumComp₂.Leaf U Unit)
              ⟨Unit, fun _ ↦ U, SubInstrument.relabel (Equiv.prodPUnit Unit)⟩
              fun _ ↦ QuantumComp.pure (⟨rfl, ()⟩ : QuantumComp₂.Leaf U Unit U)) := rfl
      have hrun_q := QuantumRuntime.run_queryBind (mix1R X Z m W m0) .instruments
        (A := U) (X := QuantumComp₂.Leaf U Unit)
        (i := Sum.inl (Sum.inl (Sum.inr (.programK x v)))) (E := U)
        (ℓ := (Equiv.prodPUnit Unit).symm)
        (k := fun _ ↦ QuantumComp.primBind (L := LocalSig.instruments) (A := QReg.of (U × U))
          (spec := mixSpec X Z Unit Unit m) (X := QuantumComp₂.Leaf U Unit)
          ⟨Unit, fun _ ↦ U, SubInstrument.relabel (Equiv.prodPUnit Unit)⟩
          fun _ ↦ QuantumComp.pure (⟨rfl, ()⟩ : QuantumComp₂.Leaf U Unit U))
      rw [hprog_eq, hrun_q, DSubInstrument.branch_bind_apply]
      let a₁ : HwReg X Z M0 :=
        ((Database.empty, Database.empty, Database.empty),
          (W₁.1, Function.update W₁.2.1 x (some v), W₁.2.2), m0)
      have hupd_empty : Function.update (Database.empty : Database X Z) x none = Database.empty := by
        funext x'; by_cases hx' : x' = x <;> simp [hx', Database.empty]
      have hbr (r : Option Z × Option Z) :
          (((mix1R X Z m W m0).queryStep (A := U) (.inl (.inl (.inr (.programK x v)))) U
            (Equiv.prodPUnit Unit).symm).branch r
            ((SubState.basis ()).matrix ⊗ₖ (initAt W₁).matrix)) =
          if r = (none, W₁.2.1 x) then (SubState.basis ((), ())).matrix ⊗ₖ (initAt a₁.2.1).matrix else 0 := by
        ext ⟨⟨⟨⟩, ⟨⟩⟩, r₁⟩ ⟨⟨⟨⟩, ⟨⟩⟩, r₂⟩
        have hqs := branch_queryStep_apply (mix1R X Z m W m0)
          (Sum.inl (Sum.inl (Sum.inr (.programK x v)))) U (A := U) (Equiv.prodPUnit Unit).symm r
          ((SubState.basis ()).matrix ⊗ₖ (initAt W₁).matrix) () () () () r₁ r₂
        have hm := mix1R_branch (X := X) (Z := Z) (S := Unit) (M' := Unit) m W m0
          (Sum.inl (Sum.inl (Sum.inr (.programK x v)))) r
        refine hqs.trans ?_
        rw [show (((mix1R X Z m W m0).step (Sum.inl (Sum.inl (Sum.inr (.programK x v))))).branch r) =
          MatrixMap.conj (mixKraus1 X Z Unit Unit m W m0
            (Sum.inl (Sum.inl (Sum.inr (.programK x v)))) r) from hm]
        change (((1 : Matrix Unit Unit ℂ) ⊗ₖ programKrausK (M := M0) x v r) *
          ((SubState.basis ()).matrix ⊗ₖ Matrix.single a₀ a₀ (1 : ℂ)) *
          ((1 : Matrix Unit Unit ℂ) ⊗ₖ programKrausK (M := M0) x v r)ᴴ) ((), r₁) ((), r₂) = _
        by_cases hr : r = (none, W₁.2.1 x)
        · subst hr
          rw [ite_eq_left rfl, conj_kronecker_one_single (programKrausK (M := M0) x v (none, W₁.2.1 x)) a₀ a₁]
          · simp only [initAt, SubState.matrix_basis, a₁]
            dsimp only [Matrix.kroneckerMap]
            simp
            rfl
          · intro a
            simp only [programKrausK, clsKraus, cellDiscard, of_apply, kroneckerMap_apply,
              Matrix.one_apply, a₀, a₁, hupd_empty]
            by_cases ha : a = ((Database.empty, Database.empty, Database.empty),
                (W₁.1, Function.update W₁.2.1 x (some v), W₁.2.2), m0)
            · subst ha; simp [Database.empty]
            · rw [ite_eq_right ha]
              by_cases h2 : a.2 = ((W₁.1, Function.update W₁.2.1 x (some v), W₁.2.2), m0)
              · by_cases h11 : a.1.1 = Database.empty
                · by_cases h122 : a.1.2.2 = Database.empty
                  · have h121 : a.1.2.1 ≠ Database.empty := fun h121 ↦
                      ha (Prod.ext (Prod.ext h11 (Prod.ext h121 h122)) h2)
                    simp [h2, h11, h122, h121]
                  · simp [h2, h11, h122]
                · simp [h2, h11]
              · simp [h2]
        · rw [ite_eq_right hr, conj_kronecker_one_single_zero (programKrausK (M := M0) x v r) a₀]
          · rfl
          · intro a
            simp only [programKrausK, clsKraus, cellDiscard, of_apply, kroneckerMap_apply,
              Matrix.one_apply, a₀, Database.empty]
            by_cases h2 : W₁.2.1 x = r.2
            · have h1 : (none : Option Z) ≠ r.1 := fun h1 ↦ hr (Prod.ext h1.symm h2.symm)
              simp [h1]
            · simp [h2]
      change (∑' (r : Option Z × Option Z),
        (((mix1R X Z m W m0).run .instruments
          (QuantumComp.primBind (L := LocalSig.instruments) (A := QReg.of (U × U))
            (spec := mixSpec X Z Unit Unit m) (X := QuantumComp₂.Leaf U Unit)
            ⟨Unit, fun _ ↦ U, SubInstrument.relabel (Equiv.prodPUnit Unit)⟩
            fun _ ↦ QuantumComp.pure (⟨rfl, ()⟩ : QuantumComp₂.Leaf U Unit U))).branch ⟨U, ⟨rfl, ()⟩⟩)
          ((((mix1R X Z m W m0).queryStep (A := U) (.inl (.inl (.inr (.programK x v)))) U
            (Equiv.prodPUnit Unit).symm).branch r)
            ((SubState.basis ()).matrix ⊗ₖ (initAt W₁).matrix))) = _
      rw [tsum_fintype, Finset.sum_eq_single ((none, W₁.2.1 x) : Option Z × Option Z)]
      · rw [hbr (none, W₁.2.1 x), ite_eq_left rfl, branch_relabel_pure_unit]
        ext ⟨⟨⟩, r₁⟩ ⟨⟨⟩, r₂⟩
        simp only [initAt, SubState.matrix_basis, submatrix_apply, a₁]
        dsimp only [Matrix.kroneckerMap]
        simp
        rfl
      · intro r _ hr
        rw [hbr r, ite_eq_right hr, branch_relabel_pure_unit]; rfl
      · intro h; exact absurd (Finset.mem_univ _) h
  | k' x v =>
      simp only [mixProgEntry, applyHwEntries]
      have hprog_eq : mixProgK' (X := X) (Z := Z) (S := Unit) (M' := Unit) (m := m) x v =
          QuantumComp.queryBind (A := U) (spec := mixSpec X Z Unit Unit m)
            (X := QuantumComp₂.Leaf U Unit)
            (Sum.inl (Sum.inl (Sum.inr (.programK' x v)))) U (Equiv.prodPUnit Unit).symm
            (fun _ ↦ QuantumComp.primBind (L := LocalSig.instruments) (A := QReg.of (U × U))
              (spec := mixSpec X Z Unit Unit m) (X := QuantumComp₂.Leaf U Unit)
              ⟨Unit, fun _ ↦ U, SubInstrument.relabel (Equiv.prodPUnit Unit)⟩
              fun _ ↦ QuantumComp.pure (⟨rfl, ()⟩ : QuantumComp₂.Leaf U Unit U)) := rfl
      have hrun_q := QuantumRuntime.run_queryBind (mix1R X Z m W m0) .instruments
        (A := U) (X := QuantumComp₂.Leaf U Unit)
        (i := Sum.inl (Sum.inl (Sum.inr (.programK' x v)))) (E := U)
        (ℓ := (Equiv.prodPUnit Unit).symm)
        (k := fun _ ↦ QuantumComp.primBind (L := LocalSig.instruments) (A := QReg.of (U × U))
          (spec := mixSpec X Z Unit Unit m) (X := QuantumComp₂.Leaf U Unit)
          ⟨Unit, fun _ ↦ U, SubInstrument.relabel (Equiv.prodPUnit Unit)⟩
          fun _ ↦ QuantumComp.pure (⟨rfl, ()⟩ : QuantumComp₂.Leaf U Unit U))
      rw [hprog_eq, hrun_q, DSubInstrument.branch_bind_apply]
      let a₁ : HwReg X Z M0 :=
        ((Database.empty, Database.empty, Database.empty),
          (W₁.1, W₁.2.1, Function.update W₁.2.2 x (some v)), m0)
      have hupd_empty : Function.update (Database.empty : Database X Z) x none = Database.empty := by
        funext x'; by_cases hx' : x' = x <;> simp [hx', Database.empty]
      have hbr (r : Option Z × Option Z) :
          (((mix1R X Z m W m0).queryStep (A := U) (.inl (.inl (.inr (.programK' x v)))) U
            (Equiv.prodPUnit Unit).symm).branch r
            ((SubState.basis ()).matrix ⊗ₖ (initAt W₁).matrix)) =
          if r = (none, W₁.2.2 x) then (SubState.basis ((), ())).matrix ⊗ₖ (initAt a₁.2.1).matrix else 0 := by
        ext ⟨⟨⟨⟩, ⟨⟩⟩, r₁⟩ ⟨⟨⟨⟩, ⟨⟩⟩, r₂⟩
        have hqs := branch_queryStep_apply (mix1R X Z m W m0)
          (Sum.inl (Sum.inl (Sum.inr (.programK' x v)))) U (A := U) (Equiv.prodPUnit Unit).symm r
          ((SubState.basis ()).matrix ⊗ₖ (initAt W₁).matrix) () () () () r₁ r₂
        have hm := mix1R_branch (X := X) (Z := Z) (S := Unit) (M' := Unit) m W m0
          (Sum.inl (Sum.inl (Sum.inr (.programK' x v)))) r
        refine hqs.trans ?_
        rw [show (((mix1R X Z m W m0).step (Sum.inl (Sum.inl (Sum.inr (.programK' x v))))).branch r) =
          MatrixMap.conj (mixKraus1 X Z Unit Unit m W m0
            (Sum.inl (Sum.inl (Sum.inr (.programK' x v)))) r) from hm]
        change (((1 : Matrix Unit Unit ℂ) ⊗ₖ programKrausK' (M := M0) x v r) *
          ((SubState.basis ()).matrix ⊗ₖ Matrix.single a₀ a₀ (1 : ℂ)) *
          ((1 : Matrix Unit Unit ℂ) ⊗ₖ programKrausK' (M := M0) x v r)ᴴ) ((), r₁) ((), r₂) = _
        by_cases hr : r = (none, W₁.2.2 x)
        · subst hr
          rw [ite_eq_left rfl, conj_kronecker_one_single (programKrausK' (M := M0) x v (none, W₁.2.2 x)) a₀ a₁]
          · simp only [initAt, SubState.matrix_basis, a₁]
            dsimp only [Matrix.kroneckerMap]
            simp
            rfl
          · intro a
            simp only [programKrausK', clsKraus, cellDiscard, of_apply, kroneckerMap_apply,
              Matrix.one_apply, a₀, a₁, hupd_empty]
            by_cases ha : a = ((Database.empty, Database.empty, Database.empty),
                (W₁.1, W₁.2.1, Function.update W₁.2.2 x (some v)), m0)
            · subst ha; simp [Database.empty]
            · rw [ite_eq_right ha]
              by_cases h2 : a.2 = ((W₁.1, W₁.2.1, Function.update W₁.2.2 x (some v)), m0)
              · by_cases h11 : a.1.1 = Database.empty
                · by_cases h121 : a.1.2.1 = Database.empty
                  · have h122 : a.1.2.2 ≠ Database.empty := fun h122 ↦
                      ha (Prod.ext (Prod.ext h11 (Prod.ext h121 h122)) h2)
                    simp [h2, h11, h121, h122]
                  · simp [h2, h11, h121]
                · simp [h2, h11]
              · simp [h2]
        · rw [ite_eq_right hr, conj_kronecker_one_single_zero (programKrausK' (M := M0) x v r) a₀]
          · rfl
          · intro a
            simp only [programKrausK', clsKraus, cellDiscard, of_apply, kroneckerMap_apply,
              Matrix.one_apply, a₀, Database.empty]
            by_cases h2 : W₁.2.2 x = r.2
            · have h1 : (none : Option Z) ≠ r.1 := fun h1 ↦ hr (Prod.ext h1.symm h2.symm)
              simp [h1]
            · simp [h2]
      change (∑' (r : Option Z × Option Z),
        (((mix1R X Z m W m0).run .instruments
          (QuantumComp.primBind (L := LocalSig.instruments) (A := QReg.of (U × U))
            (spec := mixSpec X Z Unit Unit m) (X := QuantumComp₂.Leaf U Unit)
            ⟨Unit, fun _ ↦ U, SubInstrument.relabel (Equiv.prodPUnit Unit)⟩
            fun _ ↦ QuantumComp.pure (⟨rfl, ()⟩ : QuantumComp₂.Leaf U Unit U))).branch ⟨U, ⟨rfl, ()⟩⟩)
          ((((mix1R X Z m W m0).queryStep (A := U) (.inl (.inl (.inr (.programK' x v)))) U
            (Equiv.prodPUnit Unit).symm).branch r)
            ((SubState.basis ()).matrix ⊗ₖ (initAt W₁).matrix))) = _
      rw [tsum_fintype, Finset.sum_eq_single ((none, W₁.2.2 x) : Option Z × Option Z)]
      · rw [hbr (none, W₁.2.2 x), ite_eq_left rfl, branch_relabel_pure_unit]
        ext ⟨⟨⟩, r₁⟩ ⟨⟨⟩, r₂⟩
        simp only [initAt, SubState.matrix_basis, submatrix_apply, a₁]
        dsimp only [Matrix.kroneckerMap]
        simp
        rfl
      · intro r _ hr
        rw [hbr r, ite_eq_right hr, branch_relabel_pure_unit]; rfl
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Running `mixProgList es` on `mix1R W m0` starting from `basis () ⊗ initAt W₀` deterministically
yields `basis () ⊗ initAt (applyHwEntries W₀ es)`. -/
theorem branch_mixProgList_initAt {m : ℕ} (W : Hw X Z) :
    ∀ (es : List (HwEntry X Z)) (W₀ : Hw X Z),
      (((mix1R X Z m W m0).run .instruments (mixProgList (S := Unit) (M' := Unit) es)).branch
        ⟨U, ⟨rfl, ()⟩⟩ ((SubState.basis ()).matrix ⊗ₖ (initAt W₀).matrix)) =
      (SubState.basis ()).matrix ⊗ₖ (initAt (applyHwEntries W₀ es)).matrix
  | [], W₀ => by
      change (((mix1R X Z m W m0).run .instruments
        (QuantumComp.pure (L := LocalSig.instruments.{0}) (spec := mixSpec X Z Unit Unit m)
          (X := QuantumComp₂.Leaf U Unit) (⟨rfl, ()⟩ : QuantumComp₂.Leaf U Unit U))).branch
        ⟨U, ⟨rfl, ()⟩⟩ ((SubState.basis ()).matrix ⊗ₖ (initAt W₀).matrix)) = _
      rw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_self]
      rfl
  | e :: es, W₀ => by
      dsimp only [mixProgList]
      rw [run_qcomp_bind, DSubInstrument.branch_bind_apply]
      rw [tsum_eq_single (⟨U, ⟨rfl, ()⟩⟩ : Σ u, QuantumComp₂.Leaf U Unit u)]
      · rw [branch_mixProgEntry_initAt W e W₀]
        have happ : applyHwEntries (applyHwEntries W₀ [e]) es = applyHwEntries W₀ (e :: es) := by
          cases e <;> rfl
        rw [← happ]
        exact branch_mixProgList_initAt (m := m) W es (applyHwEntries W₀ [e])
      · rintro ⟨_, ⟨hEq, _⟩⟩ hne
        subst hEq; exact absurd rfl hne

private theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (E : Set α) : (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem evalDistMap_mix1R_apply_eq_avg {m : ℕ} (L : Hw X Z)
    {Y : QReg → Type} {A : QReg} (x : QuantumComp LocalSig.instruments (mixSpec X Z Unit Unit m) Y A)
    (hx : OnlyPorts (AllowedPort (S := Unit) (M' := Unit) (m := m) L) x) (ρ : SubState A)
    {γ : Type*} [MeasurableSpace γ] (f : (Σ u, Y u) → γ) (S : Set γ) :
    (mix1R X Z m L m0).evalDistMap .instruments x ρ f S =
      avg (fun t : ConsistentT X Z L ↦ (fnMixR (m := m) t.val m0).evalDistMap .instruments x ρ f S) := by
  rw [evalDistMap_mix1R_eq_avg_consistent L m0 x hx ρ f, measure_finset_sum_apply]
  unfold avg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [smul_apply, smul_eq_mul]

/-- **Exact `fnMixR → mix1R → mixR` bridge**: for any non-programming `mixSpec` program `y`,
averaging `mixProgList (entriesOfHw W) ;; y` over `t : ConsistentT X Z W` on `fnMixR t m0`
equals running `y` directly on `mixR m0` starting from `basis () ⊗ initAt W`! -/
theorem avg_consistent_fnMixR_eq_mixR_initAt {m : ℕ} (W : Hw X Z) {α : Type}
    (y : QComp (mixSpec X Z Unit Unit m) U U α)
    (hy : OnlyPorts (NoProgPort (X := X) (Z := Z) (m := m)) y) (E : Set α) :
    let _ : MeasurableSpace α := ⊤
    let _ : MeasurableSpace (Σ u, QuantumComp₂.Leaf U α u) := ⊤
    avg (fun t : ConsistentT X Z W ↦
      (fnMixR (m := m) t.val m0).evalDistMap .instruments
        ((mixProgList (S := Unit) (M' := Unit) (entriesOfHw W)).bind fun _ ↦ y)
        (SubState.basis ()) (fun p ↦ p.2.2) E) =
    ((mixR X Z m m0).run .instruments y).outcomeMeasure
      ((SubState.basis ()).prod (initAt W)) {p | p.2.2 ∈ E} := by
  dsimp only
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace (Σ u, QuantumComp₂.Leaf U α u) := ⊤
  have hsubW : SubHw W W := ⟨fun _ _ h ↦ h, fun _ _ h ↦ h, fun _ _ h ↦ h⟩
  let prog : QuantumComp LocalSig.instruments (mixSpec X Z Unit Unit m) (QuantumComp₂.Leaf U α) U :=
    (mixProgList (S := Unit) (M' := Unit) (entriesOfHw W)).bind fun _ ↦ y
  have hall : OnlyPorts (AllowedPort (S := Unit) (M' := Unit) (m := m) W) prog :=
    onlyPorts_qcomp_bind (onlyPorts_mixProgList W (entriesOfHw W) fun e he ↦
      mem_entriesOfHw_inDom hsubW e he) fun _ ↦ onlyPorts_allowed_of_noProg W hy
  have havg : (mix1R X Z m W m0).evalDistMap .instruments prog (SubState.basis ())
      (fun p : Σ u, QuantumComp₂.Leaf U α u ↦ p.2.2) E =
      avg (fun t : ConsistentT X Z W ↦
        (fnMixR (m := m) t.val m0).evalDistMap .instruments prog (SubState.basis ())
          (fun p : Σ u, QuantumComp₂.Leaf U α u ↦ p.2.2) E) :=
    evalDistMap_mix1R_apply_eq_avg W prog hall (SubState.basis ()) _ E
  trans (mix1R X Z m W m0).evalDistMap .instruments prog (SubState.basis ())
    (fun p : Σ u, QuantumComp₂.Leaf U α u ↦ p.2.2) E
  · exact havg.symm
  rw [QuantumRuntime.evalDistMap_apply _ _ _ _ _ MeasurableSpace.measurableSet_top,
    DSubInstrument.outcomeMeasure_apply _ _ MeasurableSpace.measurableSet_top]
  refine tsum_congr fun q ↦ ?_
  have hjp : ((mix1R X Z m W m0).jointPost .instruments prog (SubState.basis ()) q).matrix =
      (((mixR X Z m m0).run .instruments y).branch q ((SubState.basis ()).prod (initAt W)).matrix) := by
    rw [QuantumRuntime.matrix_jointPost]
    dsimp only [prog]
    rw [run_qcomp_bind, DSubInstrument.branch_bind_apply]
    rw [tsum_eq_single ⟨U, ⟨rfl, ()⟩⟩]
    · have hinit : (mix1R X Z m W m0).init = initAt (hwEmpty X Z) := rfl
      rw [hinit, branch_mixProgList_initAt W (entriesOfHw W) (hwEmpty X Z),
        applyHwEntries_entriesOfHw W]
      have hsupp : QuerySupportedOn (fun p : U × HwReg X Z M0 ↦ p.2.2.1) {W}
          ((SubState.basis ()).matrix ⊗ₖ (initAt W).matrix) := by
        intro p₁ p₂ hne
        simp only [initAt, SubState.matrix_basis, kroneckerMap_apply, Matrix.single_apply] at hne
        split_ifs at hne with h1 h2
        · exact ⟨by dsimp only; rw [← h2.1]; rfl, by dsimp only; rw [← h2.2]; rfl⟩
        all_goals simp at hne
      simpa [SubState.matrix_prod] using (mix1R_eq_mixR_of_hwLab W y hy _ hsupp q).1
    · rintro ⟨_, ⟨hEq, _⟩⟩ hne
      subst hEq; exact absurd rfl hne
  by_cases hq : q.2.2 ∈ E
  · simp only [Set.indicator_of_mem hq, Set.indicator_of_mem (show q ∈ {p | p.2.2 ∈ E} from hq),
      Pi.one_apply, mul_one, hjp]
    rfl
  · simp [hq]

end MixRBridge

section ConcreteSignBlock

/-- Signing block on `mixSpec` running `attempts` tries of `mixRandomizerAux` and assembling the
signature from `t₀` at pruning `b`. -/
noncomputable def signBlockOf (b : Fin (H + 1)) {n m : ℕ}
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (attempts : ℕ) (u : Fin n) (r : Req) (w : Word) :
    QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U QuantumGame.Resp :=
  (mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π (P u)
      (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)) r.1.val r.2
      (Spec.toNat w.toList) attempts 0).bind
    fun res ↦
      IFreeM.pure ⟨rfl, res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2⟩

theorem onlyPorts_noProg_signBlockOf (b : Fin (H + 1)) {n m : ℕ}
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (attempts : ℕ) (u : Fin n) (r : Req) (w : Word) :
    OnlyPorts (NoProgPort (X := QuantumBridge.X) (Z := QuantumBridge.Z) (m := m))
      (signBlockOf (m := m) b t₀ π P starts surr attempts u r w) := by
  unfold signBlockOf
  refine onlyPorts_qcomp_bind (onlyPorts_mono ?_
    (onlyPorts_preservesHwLab_mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π _ _ _ _ _ _ _))
    fun _ ↦ trivial
  intro i hi
  rcases i with (((_ | _) | _) | _) | _ <;> first | exact trivial | exact hi.elim

theorem onlyPorts_noProg_compileMixAux {n m : ℕ}
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (signBlock : Fin n → Req → QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U QuantumGame.Resp)
    (hsign : ∀ u r, OnlyPorts (NoProgPort (X := QuantumBridge.X) (Z := QuantumBridge.Z) (m := m)) (signBlock u r))
    {Y : QReg → Type} :
    ∀ {C : QReg} (x : IFreeM (Cmds (spec (Rpm m) n)) Y C),
      OnlyPorts (NoProgPort (X := QuantumBridge.X) (Z := QuantumBridge.Z) (m := m))
        (compileMixAux (S := Unit) (M' := Unit) π signBlock x)
  | _, .pure _ => trivial
  | _, .liftBind (.prim _) next =>
      fun b ↦ onlyPorts_noProg_compileMixAux π signBlock hsign (next b)
  | _, .liftBind (.query (.direct d) E ℓ) next => by
      dsimp only [compileMixAux]
      refine onlyPorts_bind ?_ fun _ ⟨hEq, _⟩ ↦ by
        subst hEq; exact onlyPorts_noProg_compileMixAux π signBlock hsign (next ⟨()⟩)
      exact onlyPorts_mono (fun i hi ↦ by
        rcases i with (((_ | _) | _) | _) | _ <;> first | exact trivial | exact hi.elim)
        (onlyPorts_isLayerPort_layerBlock (S := Unit) (M' := Unit) π d E ℓ)
  | _, .liftBind (.query (.sign u r) E ℓ) next => by
      dsimp only [compileMixAux]
      exact onlyPorts_bind (onlyPorts_frameBlock (hsign u r) E ℓ) fun _ ⟨hEq, ans⟩ ↦ by
        subst hEq; exact onlyPorts_noProg_compileMixAux π signBlock hsign (next ⟨ans⟩)

end ConcreteSignBlock

/-! ## Section 3: Classical read subinstruments, `layerBlock` bounds, `evalRun`, and lazy `R0` -/

section ReadInstAndLayer

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Nonempty X]
  [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z]

/-- The `HwReg`-only Kraus matrix of a classical read command `c : HwRead X Z M0`. -/
noncomputable def hwReadMat (c : HwRead X Z M0) (r : c.Result) :
    Matrix (HwReg X Z M0) (HwReg X Z M0) ℂ :=
  match c with
  | .readH z upd => readKrausH z upd r
  | .readK x upd => readKrausK x upd r
  | .readK' x upd => readKrausK' x upd r

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
private theorem kronecker_one_sum {A B ι : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype ι] (M : ι → Matrix B B ℂ) :
    ∑ i : ι, ((1 : Matrix A A ℂ) ⊗ₖ M i) = (1 : Matrix A A ℂ) ⊗ₖ ∑ i : ι, M i := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.one_apply]
  by_cases ha : a₁ = a₂ <;> simp [ha]

omit [AddCommGroup X] [AddCommGroup Z] in
theorem sum_conjTranspose_hwReadMat (c : HwRead X Z M0) :
    ∑ r : c.Result, (hwReadMat c r)ᴴ * hwReadMat c r = 1 := by
  have h1 : ∑ r : c.Result, ((1 : Matrix Unit Unit ℂ) ⊗ₖ hwReadMat c r)ᴴ *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ hwReadMat c r) = 1 := by
    cases c with
    | readH z upd => exact sum_readKrausH z upd
    | readK x upd => exact sum_readKrausK x upd
    | readK' x upd => exact sum_readKrausK' x upd
  ext s₁ s₂
  have h := congrFun (congrFun h1 ((), s₁)) ((), s₂)
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    kronecker_one_sum, kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, one_mul] at h
  simpa [Matrix.one_apply] using h

/-- Classical read `c` acting on the `HwReg` factor of `A × HwReg X Z M0`, leaving `A` untouched. -/
noncomputable def readInst (A : QReg) (c : HwRead X Z M0) :
    SubInstrument (QReg.of (A × QReg.of (HwReg X Z M0)))
      (QReg.of (A × QReg.of (HwReg X Z M0))) c.Result :=
  SubInstrument.ofKraus (fun r ↦ (1 : Matrix A A ℂ) ⊗ₖ hwReadMat c r) (by
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      kronecker_one_sum, sum_conjTranspose_hwReadMat, one_kronecker_one])

omit [AddCommGroup X] [AddCommGroup Z] in
theorem matrix_post_readInst (A : QReg) (c : HwRead X Z M0)
    (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))) (r : c.Result) :
    ((readInst A c).post ρ r).matrix =
      MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ hwReadMat c r) ρ.matrix := by
  simp [DSubInstrument.matrix_post, readInst, DSubInstrument.branch_ofKraus_apply]

/-- Marginal outcome type of a classical read `c : HwRead X Z M0` (dropping metadata). -/
abbrev hwReadOptResult (c : HwRead X Z M0) : Type :=
  match c with
  | .readH _ _ => Option X
  | .readK _ _ => Option Z
  | .readK' _ _ => Option Z

/-- Project a full `HwRead` outcome `(opt, m)` to its optional value. -/
def hwReadOptOf : (c : HwRead X Z M0) → c.Result → hwReadOptResult c
  | .readH _ _, r => r.1
  | .readK _ _, r => r.1
  | .readK' _ _, r => r.1

/-- Project a full `HwRead` outcome `(opt, m)` to its metadata. -/
def hwReadMetaOf : (c : HwRead X Z M0) → c.Result → M0
  | .readH _ _, r => r.2
  | .readK _ _, r => r.2
  | .readK' _ _, r => r.2

/-- Pair an optional value and metadata into `c.Result`. -/
def hwReadPair : (c : HwRead X Z M0) → hwReadOptResult c → M0 → c.Result
  | .readH _ _, o, m => (o, m)
  | .readK _ _, o, m => (o, m)
  | .readK' _ _, o, m => (o, m)

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem hwReadMat_keeps_hwLab_m0 (c : HwRead X Z M0)
    (hupd : match c with
      | .readH _ upd => upd = fun m _ ↦ m
      | .readK _ upd => upd = fun m _ ↦ m
      | .readK' _ upd => upd = fun m _ ↦ m)
    (r : c.Result) {s' s : HwReg X Z M0} (h : hwReadMat c r s' s ≠ 0) :
    s'.2.1 = s.2.1 ∧ s'.2.2 = s.2.2 ∧ hwReadMetaOf c r = s.2.2 := by
  cases c with
  | readH z upd =>
      subst hupd
      simp only [hwReadMat, readKrausH, clsKraus, of_apply] at h
      split_ifs at h with hc
      · exact ⟨by rw [hc.2], by rw [hc.2]; exact hc.1.symm, hc.1.symm⟩
      · exact absurd rfl h
  | readK x upd =>
      subst hupd
      simp only [hwReadMat, readKrausK, clsKraus, of_apply] at h
      split_ifs at h with hc
      · exact ⟨by rw [hc.2], by rw [hc.2]; exact hc.1.symm, hc.1.symm⟩
      · exact absurd rfl h
  | readK' x upd =>
      subst hupd
      simp only [hwReadMat, readKrausK', clsKraus, of_apply] at h
      split_ifs at h with hc
      · exact ⟨by rw [hc.2], by rw [hc.2]; exact hc.1.symm, hc.1.symm⟩
      · exact absurd rfl h

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem hwReadMat_dbGrade_le (c : HwRead X Z M0) (r : c.Result) {s' s : HwReg X Z M0}
    (h : hwReadMat c r s' s ≠ 0) :
    dbGrade s'.1 ≤ dbGrade s.1 + 1 := by
  have h' : hwReadKraus c r ((), s') ((), s) ≠ 0 := by
    cases c <;> simpa [hwReadKraus, hwReadMat, kroneckerMap_apply] using h
  exact dbGrade_le_of_hwReadKraus_ne_zero c r () () s s' h'

omit [AddCommGroup X] [AddCommGroup Z] in
theorem readInst_preserves_hwLab_m0 (A : QReg) (c : HwRead X Z M0)
    (hupd : match c with
      | .readH _ upd => upd = fun m _ ↦ m
      | .readK _ upd => upd = fun m _ ↦ m
      | .readK' _ upd => upd = fun m _ ↦ m)
    {W : Hw X Z} {G : ℕ} {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (hρ : QuerySupportedOn (fun p : A × HwReg X Z M0 ↦ p.2)
      {s | s.2.1 = W ∧ s.2.2 = m0 ∧ dbGrade s.1 ≤ G} ρ.matrix)
    (r : c.Result) :
    QuerySupportedOn (fun p : A × HwReg X Z M0 ↦ p.2)
      {s | s.2.1 = W ∧ s.2.2 = m0 ∧ dbGrade s.1 ≤ G + 1} ((readInst A c).post ρ r).matrix := by
  intro p₁ p₂ hne
  rw [matrix_post_readInst] at hne
  simp only [MatrixMap.conj_apply, Matrix.mul_apply, conjTranspose_apply] at hne
  obtain ⟨q₂, _, hq₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨q₁, _, hq₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hq₂)
  obtain ⟨h1, h2⟩ := hρ q₁ q₂ (right_ne_zero_of_mul hq₁)
  have hk1 : hwReadMat c r p₁.2 q₁.2 ≠ 0 := by
    have h := left_ne_zero_of_mul hq₁
    simp only [kroneckerMap_apply, mul_ne_zero_iff] at h
    exact h.2
  have hk2 : hwReadMat c r p₂.2 q₂.2 ≠ 0 := by
    have h := star_ne_zero.mp (right_ne_zero_of_mul hq₂)
    simp only [kroneckerMap_apply, mul_ne_zero_iff] at h
    exact h.2
  obtain ⟨hW1, hm1, _⟩ := hwReadMat_keeps_hwLab_m0 c hupd r hk1
  obtain ⟨hW2, hm2, _⟩ := hwReadMat_keeps_hwLab_m0 c hupd r hk2
  exact ⟨⟨hW1.trans h1.1, hm1.trans h1.2.1, (hwReadMat_dbGrade_le c r hk1).trans (Nat.add_le_add_right h1.2.2 1)⟩,
    ⟨hW2.trans h2.1, hm2.trans h2.2.1, (hwReadMat_dbGrade_le c r hk2).trans (Nat.add_le_add_right h2.2.2 1)⟩⟩

omit [AddCommGroup X] [AddCommGroup Z] in
theorem readInst_eq_zero_of_meta_ne (A : QReg) (c : HwRead X Z M0)
    (hupd : match c with
      | .readH _ upd => upd = fun m _ ↦ m
      | .readK _ upd => upd = fun m _ ↦ m
      | .readK' _ upd => upd = fun m _ ↦ m)
    {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (hρ : QuerySupportedOn (fun p : A × HwReg X Z M0 ↦ p.2.2.2) {m0} ρ.matrix)
    {r : c.Result} (hr : hwReadMetaOf c r ≠ m0) :
    ((readInst A c).post ρ r).matrix = 0 := by
  ext p₁ p₂
  rw [matrix_post_readInst]
  simp only [MatrixMap.conj_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun q₂ _ ↦ mul_eq_zero_of_left (Finset.sum_eq_zero fun q₁ _ ↦ ?_) _
  by_cases hρ0 : ρ.matrix q₁ q₂ = 0
  · simp [hρ0]
  · obtain ⟨h1m, _⟩ := hρ q₁ q₂ hρ0
    simp only [Set.mem_singleton_iff] at h1m
    have hk0 : hwReadMat c r p₁.2 q₁.2 = 0 := by
      by_contra hne
      have hr2 := (hwReadMat_keeps_hwLab_m0 c hupd r hne).2.2
      exact hr (hr2.trans h1m)
    simp [kroneckerMap_apply, hk0]

omit [AddCommGroup X] [AddCommGroup Z] in
theorem sum_countPot_readInst_eq (A : QReg) (sel : X → Prop) (c : HwRead X Z M0)
    (hc : match c with | .readK x _ => ¬sel x | _ => True)
    (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))) :
    ∑ r : c.Result, countPot sel ((readInst A c).post ρ r).matrix = countPot sel ρ.matrix := by
  have hsum : ∑ r : c.Result, ((1 : Matrix A A ℂ) ⊗ₖ hwReadMat c r)ᴴ *
      ((1 : Matrix A A ℂ) ⊗ₖ hwReadMat c r) = 1 := by
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      kronecker_one_sum, sum_conjTranspose_hwReadMat, one_kronecker_one]
  have hpost (r : c.Result) : ((readInst A c).post ρ r).matrix =
      MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ hwReadMat c r) ρ.matrix :=
    matrix_post_readInst A c ρ r
  simp_rw [hpost]
  refine sum_countPot_conj_eq_of_keeps sel (fun r ↦ (1 : Matrix A A ℂ) ⊗ₖ hwReadMat c r) hsum ?_
    ρ.posSemidef
  intro r p' p hne
  have hm : hwReadMat c r p'.2 p.2 ≠ 0 := by
    simp only [kroneckerMap_apply, mul_ne_zero_iff] at hne
    exact hne.2
  cases c with
  | readH z upd =>
      have hk : p'.2.1.2.1 = p.2.1.2.1 := by
        simp only [hwReadMat, readKrausH, clsKraus, of_apply, kroneckerMap_apply, Matrix.one_apply] at hm
        split_ifs at hm <;> simp_all
      exact congrArg (countK sel) hk
  | readK' x upd =>
      have hk : p'.2.1.2.1 = p.2.1.2.1 := by
        simp only [hwReadMat, readKrausK', clsKraus, of_apply, kroneckerMap_apply, Matrix.one_apply] at hm
        split_ifs at hm <;> simp_all
      exact congrArg (countK sel) hk
  | readK x upd =>
      simp only [hwReadMat, readKrausK, clsKraus, of_apply, kroneckerMap_apply, Matrix.one_apply] at hm
      have hcell : cellRead p.2.2.1.2.1 x r.1 p'.2.1.2.1 p.2.1.2.1 ≠ 0 := by
        split_ifs at hm <;> simp_all
      unfold countK
      congr 1; ext a
      by_cases hax : a = x
      · subst hax; simp [hc]
      · simp [cellRead_apply_ne_zero hcell a hax]

omit [AddCommGroup X] [AddCommGroup Z] in
theorem sum_countPot_readInst_k_le (A : QReg) (sel : X → Prop) (x : X)
    (upd : M0 → Option Z → M0) (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))) :
    ∑ r : Option Z × M0, countPot sel ((readInst A (.readK x upd)).post ρ r).matrix ≤
      countPot sel ρ.matrix + wt ρ := by
  classical
  let sel₁ : X → Prop := fun a ↦ sel a ∧ a ≠ x
  let sel₂ : X → Prop := fun a ↦ sel a ∧ a = x
  have hdisj : ∀ a, ¬(sel₁ a ∧ sel₂ a) := fun a ⟨h1, h2⟩ ↦ h1.2 h2.2
  have hunion : (fun a ↦ sel₁ a ∨ sel₂ a) = sel := funext fun a ↦ propext ⟨
    fun h ↦ h.elim And.left And.left,
    fun h ↦ if hax : a = x then Or.inr ⟨h, hax⟩ else Or.inl ⟨h, hax⟩⟩
  have hsplit (σ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))) :
      countPot sel σ.matrix = countPot sel₁ σ.matrix + countPot sel₂ σ.matrix := by
    rw [← hunion]
    exact countPot_disjoint_union sel₁ sel₂ hdisj σ.posSemidef
  have hle1 : ∀ σ : SubState (QReg.of (A × QReg.of (HwReg X Z M0))),
      countPot sel₂ σ.matrix ≤ wt σ := fun σ ↦ by
    unfold countPot wt
    refine ENNReal.ofReal_le_ofReal ?_
    rw [trace_countDiag_eq_sum]
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hcard : countK sel₂ p.2.1.2.1 ≤ 1 := by
      unfold countK
      have hsub : (Finset.univ.filter fun a : X ↦ sel₂ a ∧ p.2.1.2.1 a ≠ none) ⊆ {x} := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, sel₂] at ha ⊢
        exact ha.1.2
      have hEq : (@Finset.filter _ (fun a : X ↦ sel₂ a ∧ p.2.1.2.1 a ≠ none) (Classical.decPred _) Finset.univ) =
          (Finset.univ.filter fun a : X ↦ sel₂ a ∧ p.2.1.2.1 a ≠ none) := by ext a; simp
      rw [hEq]
      exact (Finset.card_le_card hsub).trans (by simp : ({x} : Finset X).card ≤ 1)
    have hdiag : 0 ≤ (σ.matrix p p).re := (Complex.nonneg_iff.mp σ.posSemidef.diag_nonneg).1
    calc (countK sel₂ p.2.1.2.1 : ℝ) * (σ.matrix p p).re
        ≤ (1 : ℝ) * (σ.matrix p p).re := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hdiag
      _ = (σ.matrix p p).re := one_mul _
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [sum_countPot_readInst_eq A sel₁ (.readK x upd) (fun h ↦ h.2 rfl) ρ]
    exact le_self_add
  · refine (Finset.sum_le_sum fun r _ ↦ hle1 _).trans ?_
    have htw := tsum_wt_post_le (readInst A (.readK x upd)) ρ
    simpa only [tsum_fintype] using htw

/-- Marginal classical read subinstrument returning only the optional cell value. -/
noncomputable def readOptInst (A : QReg) (c : HwRead X Z M0) :
    SubInstrument (QReg.of (A × QReg.of (HwReg X Z M0)))
      (QReg.of (A × QReg.of (HwReg X Z M0))) (hwReadOptResult c) :=
  (readInst A c).bind fun r ↦
    DSubInstrument.ret (fun _ ↦ QReg.of (A × QReg.of (HwReg X Z M0))) (hwReadOptOf c r)

omit [AddCommGroup X] [AddCommGroup Z] in
theorem matrix_post_readOptInst (A : QReg) (c : HwRead X Z M0)
    (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))) (o : hwReadOptResult c) :
    ((readOptInst A c).post ρ o).matrix =
      ∑ m' : M0, ((readInst A c).post ρ (hwReadPair c o m')).matrix := by
  rw [DSubInstrument.matrix_post, readOptInst, DSubInstrument.branch_bind_apply]
  cases c with
  | readH z upd =>
      rw [tsum_fintype, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single o]
      · refine Finset.sum_congr rfl fun m' _ ↦ ?_
        simp [hwReadOptOf, hwReadPair, DSubInstrument.branch_ret_self, DSubInstrument.matrix_post]
      · intro o' _ hne
        refine Finset.sum_eq_zero fun m' _ ↦ ?_
        have hne' : o ≠ o' := Ne.symm hne
        simp [hwReadOptOf, DSubInstrument.branch_ret_of_ne _ hne']
      · intro h; exact absurd (Finset.mem_univ o) h
  | readK x upd =>
      rw [tsum_fintype, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single o]
      · refine Finset.sum_congr rfl fun m' _ ↦ ?_
        simp [hwReadOptOf, hwReadPair, DSubInstrument.branch_ret_self, DSubInstrument.matrix_post]
      · intro o' _ hne
        refine Finset.sum_eq_zero fun m' _ ↦ ?_
        have hne' : o ≠ o' := Ne.symm hne
        simp [hwReadOptOf, DSubInstrument.branch_ret_of_ne _ hne']
      · intro h; exact absurd (Finset.mem_univ o) h
  | readK' x upd =>
      rw [tsum_fintype, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single o]
      · refine Finset.sum_congr rfl fun m' _ ↦ ?_
        simp [hwReadOptOf, hwReadPair, DSubInstrument.branch_ret_self, DSubInstrument.matrix_post]
      · intro o' _ hne
        refine Finset.sum_eq_zero fun m' _ ↦ ?_
        have hne' : o ≠ o' := Ne.symm hne
        simp [hwReadOptOf, DSubInstrument.branch_ret_of_ne _ hne']
      · intro h; exact absurd (Finset.mem_univ o) h

omit [AddCommGroup X] [AddCommGroup Z] in
theorem matrix_post_readOptInst_of_m0 (A : QReg) (c : HwRead X Z M0)
    (hupd : match c with
      | .readH _ upd => upd = fun m _ ↦ m
      | .readK _ upd => upd = fun m _ ↦ m
      | .readK' _ upd => upd = fun m _ ↦ m)
    {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (hρ : QuerySupportedOn (fun p : A × HwReg X Z M0 ↦ p.2.2.2) {m0} ρ.matrix)
    (o : hwReadOptResult c) :
    ((readOptInst A c).post ρ o).matrix =
      ((readInst A c).post ρ (hwReadPair c o m0)).matrix := by
  rw [matrix_post_readOptInst]
  rw [Finset.sum_eq_single m0]
  · intro m' _ hne
    cases c with
    | readH z upd => exact readInst_eq_zero_of_meta_ne A (.readH z upd) hupd hρ hne
    | readK x upd => exact readInst_eq_zero_of_meta_ne A (.readK x upd) hupd hρ hne
    | readK' x upd => exact readInst_eq_zero_of_meta_ne A (.readK' x upd) hupd hρ hne
  · intro h; exact absurd (Finset.mem_univ m0) h

omit [AddCommGroup X] [AddCommGroup Z] in
theorem readOptInst_preserves_hwLab_m0 (A : QReg) (c : HwRead X Z M0)
    (hupd : match c with
      | .readH _ upd => upd = fun m _ ↦ m
      | .readK _ upd => upd = fun m _ ↦ m
      | .readK' _ upd => upd = fun m _ ↦ m)
    {W : Hw X Z} {G : ℕ} {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (hρ : QuerySupportedOn (fun p : A × HwReg X Z M0 ↦ p.2)
      {s | s.2.1 = W ∧ s.2.2 = m0 ∧ dbGrade s.1 ≤ G} ρ.matrix)
    (o : hwReadOptResult c) :
    QuerySupportedOn (fun p : A × HwReg X Z M0 ↦ p.2)
      {s | s.2.1 = W ∧ s.2.2 = m0 ∧ dbGrade s.1 ≤ G + 1} ((readOptInst A c).post ρ o).matrix := by
  have hm0 : QuerySupportedOn (fun p : A × HwReg X Z M0 ↦ p.2.2.2) {m0} ρ.matrix :=
    fun p₁ p₂ h ↦ let ⟨h1, h2⟩ := hρ p₁ p₂ h; ⟨h1.2.1, h2.2.1⟩
  rw [matrix_post_readOptInst_of_m0 A c hupd hm0 o]
  exact readInst_preserves_hwLab_m0 A c hupd hρ _

omit [AddCommGroup X] [AddCommGroup Z] in
theorem sum_countPot_readOptInst_h_eq (A : QReg) (sel : X → Prop) (z : Z)
    (upd : M0 → Option X → M0) (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))) :
    ∑ o : Option X, countPot sel ((readOptInst A (.readH z upd)).post ρ o).matrix =
      countPot sel ρ.matrix := by
  have hsum (o : Option X) : countPot sel ((readOptInst A (.readH z upd)).post ρ o).matrix =
      ∑ m' : M0, countPot sel ((readInst A (.readH z upd)).post ρ (o, m')).matrix := by
    rw [matrix_post_readOptInst]
    exact countPot_tsum sel _ fun m' ↦ ((readInst A (.readH z upd)).post ρ (o, m')).posSemidef
  simp_rw [hsum]
  exact (Fintype.sum_prod_type fun r : Option X × M0 ↦
    countPot sel ((readInst A (.readH z upd)).post ρ r).matrix).symm.trans
    (sum_countPot_readInst_eq A sel (.readH z upd) trivial ρ)

omit [AddCommGroup X] [AddCommGroup Z] in
theorem sum_countPot_readOptInst_k'_eq (A : QReg) (sel : X → Prop) (x : X)
    (upd : M0 → Option Z → M0) (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))) :
    ∑ o : Option Z, countPot sel ((readOptInst A (.readK' x upd)).post ρ o).matrix =
      countPot sel ρ.matrix := by
  have hsum (o : Option Z) : countPot sel ((readOptInst A (.readK' x upd)).post ρ o).matrix =
      ∑ m' : M0, countPot sel ((readInst A (.readK' x upd)).post ρ (o, m')).matrix := by
    rw [matrix_post_readOptInst]
    exact countPot_tsum sel _ fun m' ↦ ((readInst A (.readK' x upd)).post ρ (o, m')).posSemidef
  simp_rw [hsum]
  exact (Fintype.sum_prod_type fun r : Option Z × M0 ↦
    countPot sel ((readInst A (.readK' x upd)).post ρ r).matrix).symm.trans
    (sum_countPot_readInst_eq A sel (.readK' x upd) trivial ρ)

omit [AddCommGroup X] [AddCommGroup Z] in
theorem sum_countPot_readOptInst_k_eq (A : QReg) (sel : X → Prop) (x : X) (hx : ¬sel x)
    (upd : M0 → Option Z → M0) (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))) :
    ∑ o : Option Z, countPot sel ((readOptInst A (.readK x upd)).post ρ o).matrix =
      countPot sel ρ.matrix := by
  have hsum (o : Option Z) : countPot sel ((readOptInst A (.readK x upd)).post ρ o).matrix =
      ∑ m' : M0, countPot sel ((readInst A (.readK x upd)).post ρ (o, m')).matrix := by
    rw [matrix_post_readOptInst]
    exact countPot_tsum sel _ fun m' ↦ ((readInst A (.readK x upd)).post ρ (o, m')).posSemidef
  simp_rw [hsum]
  exact (Fintype.sum_prod_type fun r : Option Z × M0 ↦
    countPot sel ((readInst A (.readK x upd)).post ρ r).matrix).symm.trans
    (sum_countPot_readInst_eq A sel (.readK x upd) hx ρ)

omit [AddCommGroup X] [AddCommGroup Z] in
theorem sum_countPot_readOptInst_k_le (A : QReg) (sel : X → Prop) (x : X)
    (upd : M0 → Option Z → M0) (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))) :
    ∑ o : Option Z, countPot sel ((readOptInst A (.readK x upd)).post ρ o).matrix ≤
      countPot sel ρ.matrix + wt ρ := by
  have hsum (o : Option Z) : countPot sel ((readOptInst A (.readK x upd)).post ρ o).matrix =
      ∑ m' : M0, countPot sel ((readInst A (.readK x upd)).post ρ (o, m')).matrix := by
    rw [matrix_post_readOptInst]
    exact countPot_tsum sel _ fun m' ↦ ((readInst A (.readK x upd)).post ρ (o, m')).posSemidef
  simp_rw [hsum]
  exact (Fintype.sum_prod_type fun r : Option Z × M0 ↦
    countPot sel ((readInst A (.readK x upd)).post ρ r).matrix).symm.le.trans
    (sum_countPot_readInst_k_le A sel x upd ρ)

private theorem tsum_finset_sum_ennreal {ι α : Type} (s : Finset α) (f : α → ι → ℝ≥0∞) :
    ∑' i : ι, ∑ a ∈ s, f a i = ∑ a ∈ s, ∑' i : ι, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha, tsum_add, ih]

private theorem conj_kronecker_one_submatrix {E H : Type} [Fintype E] [DecidableEq E]
    [Fintype H] [DecidableEq H] (K : Matrix H H ℂ)
    (M : Matrix ((Unit × E) × H) ((Unit × E) × H) ℂ) (e₁ e₂ : E) (s₁ s₂ : H) :
    (MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ K)
      (M.submatrix (fun p : Unit × H ↦ ((p.1, e₁), p.2)) (fun p : Unit × H ↦ ((p.1, e₂), p.2))))
      ((), s₁) ((), s₂) =
    (MatrixMap.conj ((1 : Matrix (Unit × E) (Unit × E) ℂ) ⊗ₖ K) M) (((), e₁), s₁) (((), e₂), s₂) := by
  simp only [MatrixMap.conj_apply, Matrix.mul_apply, conjTranspose_apply, submatrix_apply,
    kroneckerMap_apply, Matrix.one_apply]
  conv_lhs =>
    rw [Fintype.sum_prod_type, Fintype.sum_unique]
    arg 2; ext t₂
    arg 1; rw [Fintype.sum_prod_type, Fintype.sum_unique]
  conv_rhs =>
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_unique]
  rw [Finset.sum_eq_single e₂ (fun e _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne.symm]) (by simp)]
  refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
  simp only [↓reduceIte, one_mul]
  congr 1
  conv_rhs =>
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_unique]
  rw [Finset.sum_eq_single e₁ (fun e _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne.symm]) (by simp)]
  refine Finset.sum_congr rfl fun t₁ _ ↦ by simp

private theorem branch_mixRead_eq_readOptInst {m : ℕ} (c : HwRead X Z M0) (E : QReg)
    (ρ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg X Z M0)))) (o : hwReadOptResult c) :
    (((mixR X Z m m0).run .instruments (frameComp E
      (QuantumComp.queryBind (L := LocalSig.instruments.{0}) (spec := mixSpec X Z Unit Unit m)
        (.inl (.inl (.inl (.inr c)))) U (Equiv.prodPUnit Unit).symm
        fun r ↦ QuantumComp.bind
          (QComp.act (B := U) (SubInstrument.relabel (Equiv.prodPUnit Unit)))
          fun _ l ↦ by
            obtain ⟨hEq, _⟩ := l; subst hEq
            exact IFreeM.pure (⟨rfl, hwReadOptOf c r⟩ : QuantumComp₂.Leaf U (hwReadOptResult c) U)))).branch
      ⟨QReg.of (U × E), ⟨rfl, o⟩⟩ ρ.matrix) =
    ((readOptInst (QReg.of (U × E)) c).post ρ o).matrix := by
  ext ⟨⟨u₁, e₁⟩, s₁⟩ ⟨⟨u₂, e₂⟩, s₂⟩
  have hu₁ : u₁ = () := Subsingleton.elim _ _; subst hu₁
  have hu₂ : u₂ = () := Subsingleton.elim _ _; subst hu₂
  let blk2 (r : c.Result) : QComp (mixSpec X Z Unit Unit m) (QReg.of (U × U)) U (hwReadOptResult c) :=
    QuantumComp.bind
      (QComp.act (B := U) (SubInstrument.relabel (Equiv.prodPUnit Unit)))
      fun _ l ↦ by
        obtain ⟨hEq, _⟩ := l; subst hEq
        exact IFreeM.pure (⟨rfl, hwReadOptOf c r⟩ : QuantumComp₂.Leaf U (hwReadOptResult c) U)
  let blk : QComp (mixSpec X Z Unit Unit m) U U (hwReadOptResult c) :=
    QuantumComp.queryBind (L := LocalSig.instruments.{0}) (spec := mixSpec X Z Unit Unit m)
      (.inl (.inl (.inl (.inr c)))) U (Equiv.prodPUnit Unit).symm blk2
  have hfc := run_frameComp_branch_apply (mixR X Z m m0) E blk o ρ.matrix () () e₁ e₂ s₁ s₂
  change (((mixR X Z m m0).run .instruments (frameComp E blk)).branch
    ⟨QReg.of (U × E), ⟨rfl, o⟩⟩ ρ.matrix) (((), e₁), s₁) (((), e₂), s₂) = _
  rw [hfc]
  dsimp only [blk]
  erw [QuantumRuntime.run_queryBind, DSubInstrument.branch_bind_apply]
  have hbranch (r : c.Result) :
      ((mixR X Z m m0).run .instruments (blk2 r)).branch
        (⟨U, ⟨rfl, o⟩⟩ : Σ u, QuantumComp₂.Leaf U (hwReadOptResult c) u)
        (((mixR X Z m m0).queryStep (.inl (.inl (.inl (.inr c)))) U
          (Equiv.prodPUnit Unit).symm).branch r
          (ρ.matrix.submatrix (fun p : U × (mixR X Z m m0).D ↦ ((p.1, e₁), p.2))
            (fun p : U × (mixR X Z m m0).D ↦ ((p.1, e₂), p.2)))) ((), s₁) ((), s₂) =
      if hwReadOptOf c r = o then
        (MatrixMap.conj ((1 : Matrix (U × E) (U × E) ℂ) ⊗ₖ hwReadMat c r) ρ.matrix)
          (((), e₁), s₁) (((), e₂), s₂)
      else 0 := by
    have hact := QuantumRuntime.run_bind (mixR X Z m m0) .instruments
      (QComp.act (spec := mixSpec X Z Unit Unit m) (A := QReg.of (U × U)) (B := U)
        (SubInstrument.relabel (Equiv.prodPUnit Unit)))
      (fun (_ : QReg) (l : QuantumComp₂.Leaf U Unit _) ↦ by
        obtain ⟨hEq, _⟩ := l; subst hEq
        exact (IFreeM.pure (⟨rfl, hwReadOptOf c r⟩ : QuantumComp₂.Leaf U (hwReadOptResult c) U) :
          QuantumComp LocalSig.instruments.{0} (mixSpec X Z Unit Unit m)
            (QuantumComp₂.Leaf U (hwReadOptResult c)) U))
    dsimp only [blk2]
    rw [hact]
    have hact0 : (mixR X Z m m0).run .instruments
        (QComp.act (spec := mixSpec X Z Unit Unit m) (A := QReg.of (U × U)) (B := U)
          (SubInstrument.relabel (Equiv.prodPUnit Unit))) =
        DSubInstrument.bind ((SubInstrument.relabel (Equiv.prodPUnit Unit)).frame (mixR X Z m m0).D)
          fun _ ↦ DSubInstrument.ret (fun p : Σ u, QuantumComp₂.Leaf U Unit u ↦ p.1 × (mixR X Z m m0).D)
            ⟨U, ⟨rfl, ()⟩⟩ :=
      (QuantumRuntime.run_primBind (mixR X Z m m0) .instruments
        (o := (⟨Unit, fun _ ↦ U, SubInstrument.relabel (Equiv.prodPUnit Unit)⟩ :
          LocalSig.instruments.{0}.Op (QReg.of (U × U))))
        (fun _ ↦ QuantumComp.pure (L := LocalSig.instruments.{0}) (spec := mixSpec X Z Unit Unit m)
          (X := QuantumComp₂.Leaf U Unit) ⟨rfl, ()⟩)).trans
        (congrArg _ (funext fun _ ↦ QuantumRuntime.run_pure (mixR X Z m m0) .instruments _))
    rw [hact0, DSubInstrument.bind_assoc]
    simp_rw [DSubInstrument.ret_bind]
    rw [DSubInstrument.branch_bind_unit]
    dsimp only [LinearMap.comp_apply]
    change (((mixR X Z m m0).run LocalSig.Interp.instruments.{0}
      (QuantumComp.pure (L := LocalSig.instruments.{0}) (spec := mixSpec X Z Unit Unit m)
        (X := QuantumComp₂.Leaf U (hwReadOptResult c)) ⟨rfl, hwReadOptOf c r⟩)).branch
      (⟨U, ⟨rfl, o⟩⟩ : Σ u, QuantumComp₂.Leaf U (hwReadOptResult c) u)
      (((SubInstrument.relabel (Equiv.prodPUnit Unit)).frame (mixR X Z m m0).D).branch ()
        (((mixR X Z m m0).queryStep (.inl (.inl (.inl (.inr c)))) U
          (Equiv.prodPUnit Unit).symm).branch r
          (ρ.matrix.submatrix (fun p : U × (mixR X Z m m0).D ↦ ((p.1, e₁), p.2))
            (fun p : U × (mixR X Z m m0).D ↦ ((p.1, e₂), p.2)))))) ((), s₁) ((), s₂) = _
    erw [QuantumRuntime.run_pure]
    by_cases ho : hwReadOptOf c r = o
    · subst ho
      rw [ite_eq_left rfl, DSubInstrument.branch_ret_self, LinearMap.id_apply,
        SubInstrument.frame_relabel]
      erw [SubInstrument.relabel_branch_apply, submatrix_apply]
      dsimp only [Equiv.prodCongr_symm, Equiv.symm_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.prodPUnit_symm_apply, Equiv.refl_apply]
      erw [branch_queryStep_apply (mixR X Z m m0) (.inl (.inl (.inl (.inr c)))) U
        (Equiv.prodPUnit Unit).symm r _ () () () () s₁ s₂]
      have hst : ((mixR X Z m m0).step (.inl (.inl (.inl (.inr c))))).branch r =
          MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ hwReadMat c r) := by
        erw [mixR_branch]
        cases c <;> rfl
      erw [hst]
      let s₁' : HwReg X Z M0 := s₁
      let s₂' : HwReg X Z M0 := s₂
      exact conj_kronecker_one_submatrix (hwReadMat c r) ρ.matrix e₁ e₂ s₁' s₂'
    · have hne : (⟨U, ⟨rfl, o⟩⟩ : Σ u, QuantumComp₂.Leaf U (hwReadOptResult c) u) ≠
          ⟨U, ⟨rfl, hwReadOptOf c r⟩⟩ :=
        fun h ↦ ho (by cases h; rfl : o = hwReadOptOf c r).symm
      rw [ite_eq_right ho, DSubInstrument.branch_ret_of_ne _ hne]
      rfl
  have htsum : (∑' r : c.Result, ((mixR X Z m m0).run .instruments (blk2 r)).branch
        (⟨U, ⟨rfl, o⟩⟩ : Σ u, QuantumComp₂.Leaf U (hwReadOptResult c) u)
        (((mixR X Z m m0).queryStep (.inl (.inl (.inl (.inr c)))) U
          (Equiv.prodPUnit Unit).symm).branch r
          (ρ.matrix.submatrix (fun p : U × (mixR X Z m m0).D ↦ ((p.1, e₁), p.2))
            (fun p : U × (mixR X Z m m0).D ↦ ((p.1, e₂), p.2))))) ((), s₁) ((), s₂) =
      ∑ r : c.Result, if hwReadOptOf c r = o then
        (MatrixMap.conj ((1 : Matrix (U × E) (U × E) ℂ) ⊗ₖ hwReadMat c r) ρ.matrix)
          (((), e₁), s₁) (((), e₂), s₂)
      else 0 := by
    rw [tsum_fintype, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun r _ ↦ hbranch r
  erw [htsum]
  let s₁' : HwReg X Z M0 := s₁
  let s₂' : HwReg X Z M0 := s₂
  have hgoal : (∑ r : c.Result, if hwReadOptOf c r = o then
        (MatrixMap.conj ((1 : Matrix (QReg.of (U × E)) (QReg.of (U × E)) ℂ) ⊗ₖ hwReadMat c r) ρ.matrix)
          (((), e₁), s₁') (((), e₂), s₂')
      else 0) =
      ((readOptInst (QReg.of (U × E)) c).post ρ o).matrix (((), e₁), s₁') (((), e₂), s₂') := by
    rw [matrix_post_readOptInst, Matrix.sum_apply]
    have hmi (m' : M0) :
        ((readInst (QReg.of (U × E)) c).post ρ (hwReadPair c o m')).matrix (((), e₁), s₁') (((), e₂), s₂') =
        (MatrixMap.conj ((1 : Matrix (QReg.of (U × E)) (QReg.of (U × E)) ℂ) ⊗ₖ hwReadMat c (hwReadPair c o m'))
          ρ.matrix) (((), e₁), s₁') (((), e₂), s₂') := by
      rw [matrix_post_readInst]
    simp_rw [hmi]
    cases c with
    | readH z upd =>
        rw [Fintype.sum_prod_type, Finset.sum_eq_single o]
        · exact Finset.sum_congr rfl fun m' _ ↦ ite_eq_left rfl
        · intro o' _ hne; exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right hne
        · intro h; exact absurd (Finset.mem_univ o) h
    | readK x upd =>
        rw [Fintype.sum_prod_type, Finset.sum_eq_single o]
        · exact Finset.sum_congr rfl fun m' _ ↦ ite_eq_left rfl
        · intro o' _ hne; exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right hne
        · intro h; exact absurd (Finset.mem_univ o) h
    | readK' x upd =>
        rw [Fintype.sum_prod_type, Finset.sum_eq_single o]
        · exact Finset.sum_congr rfl fun m' _ ↦ ite_eq_left rfl
        · intro o' _ hne; exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right hne
        · intro h; exact absurd (Finset.mem_univ o) h
  exact hgoal

theorem post_frameComp_mixReadH {m : ℕ} (z : Z) (upd : M0 → Option X → M0) (E : QReg)
    (ρ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg X Z M0)))) (o : Option X) :
    (((mixR X Z m m0).run .instruments (frameComp E (mixReadH (S := Unit) (M' := Unit) (m := m) z upd))).post
      ρ ⟨QReg.of (U × E), ⟨rfl, o⟩⟩) =
    (readOptInst (QReg.of (U × E)) (.readH z upd)).post ρ o :=
  SubState.ext (branch_mixRead_eq_readOptInst (.readH z upd) E ρ o)

theorem post_frameComp_mixReadK {m : ℕ} (x : X) (upd : M0 → Option Z → M0) (E : QReg)
    (ρ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg X Z M0)))) (o : Option Z) :
    (((mixR X Z m m0).run .instruments (frameComp E (mixReadK (S := Unit) (M' := Unit) (m := m) x upd))).post
      ρ ⟨QReg.of (U × E), ⟨rfl, o⟩⟩) =
    (readOptInst (QReg.of (U × E)) (.readK x upd)).post ρ o :=
  SubState.ext (branch_mixRead_eq_readOptInst (.readK x upd) E ρ o)

theorem post_frameComp_mixReadK' {m : ℕ} (x : X) (upd : M0 → Option Z → M0) (E : QReg)
    (ρ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg X Z M0)))) (o : Option Z) :
    (((mixR X Z m m0).run .instruments (frameComp E (mixReadK' (S := Unit) (M' := Unit) (m := m) x upd))).post
      ρ ⟨QReg.of (U × E), ⟨rfl, o⟩⟩) =
    (readOptInst (QReg.of (U × E)) (.readK' x upd)).post ρ o :=
  SubState.ext (branch_mixRead_eq_readOptInst (.readK' x upd) E ρ o)

/-- Polymorphic helper: expanding `frameComp E (x.bind k)` on `mixR` for an additive continuation `f`. -/
theorem tsum_post_frameComp_bind {m : ℕ} {α β : Type} [Fintype α] (E : QReg)
    (x : QComp (mixSpec X Z Unit Unit m) U U α)
    (k : α → QComp (mixSpec X Z Unit Unit m) U U β)
    (f : β → SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg X Z M0))) → ℝ≥0∞)
    (hfadd : ∀ b (σ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg X Z M0))))
      {ι : Type} [Fintype ι] (τ : ι → SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg X Z M0)))),
      σ.matrix = ∑ i, (τ i).matrix → f b σ = ∑ i, f b (τ i))
    (σ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg X Z M0)))) :
    (∑' b : β, f b (((mixR X Z m m0).run .instruments (frameComp E (x.bind k))).post
      σ ⟨QReg.of (U × E), ⟨rfl, b⟩⟩)) =
    ∑ a : α, ∑' b : β, f b (((mixR X Z m m0).run .instruments (frameComp E (k a))).post
      (((mixR X Z m m0).run .instruments (frameComp E x)).post σ ⟨QReg.of (U × E), ⟨rfl, a⟩⟩)
      ⟨QReg.of (U × E), ⟨rfl, b⟩⟩) := by
  let R := mixR X Z m m0
  have hbr (b : β) :
      ((R.run .instruments (frameComp E (x.bind k))).post σ ⟨QReg.of (U × E), ⟨rfl, b⟩⟩).matrix =
      ∑ a : α, ((R.run .instruments (frameComp E (k a))).post
        ((R.run .instruments (frameComp E x)).post σ ⟨QReg.of (U × E), ⟨rfl, a⟩⟩)
        ⟨QReg.of (U × E), ⟨rfl, b⟩⟩).matrix := by
    ext ⟨⟨u₁, e₁⟩, s₁⟩ ⟨⟨u₂, e₂⟩, s₂⟩
    have hu₁ : u₁ = () := Subsingleton.elim _ _; subst hu₁
    have hu₂ : u₂ = () := Subsingleton.elim _ _; subst hu₂
    change ((R.run .instruments (frameComp E (x.bind k))).branch ⟨QReg.of (U × E), ⟨rfl, b⟩⟩ σ.matrix)
      (((), e₁), s₁) (((), e₂), s₂) = _
    erw [run_frameComp_branch_apply R E (x.bind k) b σ.matrix () () e₁ e₂ s₁ s₂]
    let Kinst : (p : Σ u, QuantumComp₂.Leaf U α u) →
        DSubInstrument (p.1 × R.D) (Σ u, QuantumComp₂.Leaf U β u) (fun q ↦ q.1 × R.D) :=
      fun p ↦ match p with | ⟨_, ⟨hEq, a⟩⟩ => by subst hEq; exact R.run .instruments (k a)
    have hbind_eq : R.run .instruments (x.bind k) = (R.run .instruments x).bind Kinst :=
      (run_qcomp_bind R x k).trans
        (congrArg _ (funext fun ⟨_, ⟨hEq, a⟩⟩ ↦ by subst hEq; rfl))
    rw [hbind_eq, DSubInstrument.branch_bind_apply, Matrix.sum_apply]
    have hsum := ((R.run .instruments x).isCPTNIFamily.comp_eval
      (fun p ↦ (Kinst p).isCPTNIFamily)
      (⟨U, ⟨rfl, b⟩⟩ : Σ u, QuantumComp₂.Leaf U β u)).summable_apply
      (σ.matrix.submatrix (fun p ↦ ((p.1, e₁), p.2)) (fun p ↦ ((p.1, e₂), p.2)))
    erw [((Pi.hasSum.mp (Pi.hasSum.mp hsum.hasSum ((), s₁))) ((), s₂)).tsum_eq.symm]
    let eA : (Σ u, QuantumComp₂.Leaf U α u) ≃ α :=
      { toFun := fun p ↦ p.2.2
        invFun := fun a ↦ ⟨U, ⟨rfl, a⟩⟩
        left_inv := fun ⟨_, ⟨hEq, _⟩⟩ ↦ by subst hEq; rfl
        right_inv := fun _ ↦ rfl }
    rw [← eA.symm.tsum_eq, tsum_fintype]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [eA, Equiv.coe_fn_symm_mk, LinearMap.comp_apply]
    change _ = ((R.run .instruments (frameComp E (k a))).branch ⟨QReg.of (U × E), ⟨rfl, b⟩⟩
      ((R.run .instruments (frameComp E x)).branch ⟨QReg.of (U × E), ⟨rfl, a⟩⟩ σ.matrix))
        (((), e₁), s₁) (((), e₂), s₂)
    erw [run_frameComp_branch_apply R E (k a) b _ () () e₁ e₂ s₁ s₂]
    refine congrArg (fun M ↦ ((R.run .instruments (k a)).branch ⟨U, ⟨rfl, b⟩⟩ M) ((), s₁) ((), s₂)) ?_
    ext ⟨v₁, t₁⟩ ⟨v₂, t₂⟩
    have hv₁ : v₁ = () := Subsingleton.elim _ _; subst hv₁
    have hv₂ : v₂ = () := Subsingleton.elim _ _; subst hv₂
    rw [submatrix_apply]
    erw [run_frameComp_branch_apply R E x a σ.matrix () () e₁ e₂ t₁ t₂]
    rfl
  have hf_eq (b : β) := hfadd b _ _ (hbr b)
  exact (tsum_congr hf_eq).trans (tsum_finset_sum_ennreal Finset.univ _)

/-- Polymorphic helper: expanding `frameComp E (IFreeM.pure ⟨rfl, b₀⟩)` on `mixR`. -/
theorem tsum_post_frameComp_pure {m : ℕ} {β : Type} (E : QReg) (b₀ : β)
    (f : β → SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg X Z M0))) → ℝ≥0∞)
    (hf0 : ∀ b (σ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg X Z M0)))),
      σ.matrix = 0 → f b σ = 0)
    (σ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg X Z M0)))) :
    (∑' b : β, f b (((mixR X Z m m0).run .instruments
      (frameComp E (IFreeM.pure (⟨rfl, b₀⟩ : QuantumComp₂.Leaf U β U)))).post
      σ ⟨QReg.of (U × E), ⟨rfl, b⟩⟩)) = f b₀ σ := by
  let R := mixR X Z m m0
  let p0 : QComp (mixSpec X Z Unit Unit m) U U β := IFreeM.pure (⟨rfl, b₀⟩ : QuantumComp₂.Leaf U β U)
  rw [tsum_eq_single b₀]
  · congr 1
    apply SubState.ext
    ext ⟨⟨u₁, e₁⟩, s₁⟩ ⟨⟨u₂, e₂⟩, s₂⟩
    have hu₁ : u₁ = () := Subsingleton.elim _ _; subst hu₁
    have hu₂ : u₂ = () := Subsingleton.elim _ _; subst hu₂
    change ((R.run .instruments (frameComp E p0)).branch
      ⟨QReg.of (U × E), ⟨rfl, b₀⟩⟩ σ.matrix) (((), e₁), s₁) (((), e₂), s₂) = _
    rw [run_frameComp_branch_apply R E p0 b₀ σ.matrix () () e₁ e₂ s₁ s₂]
    dsimp only [p0]
    erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_self]
    rfl
  · intro b hb
    refine hf0 b _ ?_
    ext ⟨⟨u₁, e₁⟩, s₁⟩ ⟨⟨u₂, e₂⟩, s₂⟩
    have hu₁ : u₁ = () := Subsingleton.elim _ _; subst hu₁
    have hu₂ : u₂ = () := Subsingleton.elim _ _; subst hu₂
    change ((R.run .instruments (frameComp E p0)).branch
      ⟨QReg.of (U × E), ⟨rfl, b⟩⟩ σ.matrix) (((), e₁), s₁) (((), e₂), s₂) = 0
    rw [run_frameComp_branch_apply R E p0 b σ.matrix () () e₁ e₂ s₁ s₂]
    dsimp only [p0]
    erw [QuantumRuntime.run_pure]
    have hne : (⟨U, ⟨rfl, b⟩⟩ : Σ u, QuantumComp₂.Leaf U β u) ≠ ⟨U, ⟨rfl, b₀⟩⟩ :=
      fun h ↦ hb (by cases h; rfl)
    rw [DSubInstrument.branch_ret_of_ne _ hne]
    rfl

/-- Polymorphic helper: running `QuantumComp.bind blk k` on `mixR` for a `Unit`-returning block `blk`. -/
theorem post_run_qcomp_bind_unit {m : ℕ} {A B : QReg} {Y : QReg → Type}
    (blk : QComp (mixSpec X Z Unit Unit m) A B Unit)
    (k : QuantumComp LocalSig.instruments.{0} (mixSpec X Z Unit Unit m) Y B)
    (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))) (y : Σ u, Y u) :
    (((mixR X Z m m0).run .instruments (QuantumComp.bind blk fun _ l ↦ by
        obtain ⟨hEq, _⟩ := l; subst hEq; exact k)).post ρ y) =
    (((mixR X Z m m0).run .instruments k).post
      (((mixR X Z m m0).run .instruments blk).post ρ ⟨B, ⟨rfl, ()⟩⟩) y) := by
  apply SubState.ext
  change (((mixR X Z m m0).run .instruments (QuantumComp.bind blk fun _ l ↦ by
      obtain ⟨hEq, _⟩ := l; subst hEq; exact k)).branch y ρ.matrix) = _
  erw [QuantumRuntime.run_bind, DSubInstrument.branch_bind_apply]
  rw [tsum_eq_single ⟨B, ⟨rfl, ()⟩⟩]
  · rfl
  · rintro ⟨_, ⟨hEq, ⟨⟩⟩⟩ hne; subst hEq; exact absurd rfl hne

/-- Polymorphic helper: expanding `QuantumComp.bind (frameBlock blk E ℓ) k` entrywise on `mixR`. -/
theorem branch_run_frameBlock_bind {m : ℕ} {A E : QReg} {α : Type} {Y : QReg → Type}
    (ℓ : A ≃ U × E) (blk : QComp (mixSpec X Z Unit Unit m) U U α)
    (k : α → QuantumComp LocalSig.instruments.{0} (mixSpec X Z Unit Unit m) Y (QReg.of (U × E)))
    (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))) (y : Σ u, Y u)
    (p q : y.1 × HwReg X Z M0) :
    (((mixR X Z m m0).run .instruments (QuantumComp.bind (frameBlock blk E ℓ) fun _ l ↦ by
        obtain ⟨hEq, ans⟩ := l; subst hEq; exact k ans)).branch y ρ.matrix) p q =
    ∑' ans : α, (((mixR X Z m m0).run .instruments (k ans)).post
      (((mixR X Z m m0).run .instruments (frameComp E blk)).post
        (((SubInstrument.relabel ℓ).frame (mixR X Z m m0).D).post ρ ())
        ⟨QReg.of (U × E), ⟨rfl, ans⟩⟩) y).matrix p q := by
  let R := mixR X Z m m0
  let ρ0 := ((SubInstrument.relabel ℓ).frame R.D).post ρ ()
  have hfb : frameBlock blk E ℓ =
      QuantumComp.bind (QComp.act (SubInstrument.relabel ℓ)) fun _ l ↦ by
        obtain ⟨hEq, _⟩ := l; subst hEq; exact frameComp E blk := rfl
  change ((R.run .instruments (QuantumComp.bind (frameBlock blk E ℓ) fun _ l ↦ by
      obtain ⟨hEq, ans⟩ := l; subst hEq; exact k ans)).branch y ρ.matrix) p q = _
  rw [hfb]
  erw [QuantumComp.bind_assoc]
  have hact_bind := QuantumRuntime.run_bind R .instruments
    (QComp.act (spec := mixSpec X Z Unit Unit m) (SubInstrument.relabel ℓ))
    (fun _ l ↦ by
      obtain ⟨hEq, _⟩ := l; subst hEq
      exact QuantumComp.bind (frameComp E blk) fun _ l' ↦ by
        obtain ⟨hEq', ans⟩ := l'; subst hEq'; exact k ans)
  erw [hact_bind]
  have hact0 : R.run .instruments
      (QComp.act (spec := mixSpec X Z Unit Unit m) (SubInstrument.relabel ℓ)) =
      DSubInstrument.bind ((SubInstrument.relabel ℓ).frame R.D) fun _ ↦
        DSubInstrument.ret (fun p' : Σ u, QuantumComp₂.Leaf (QReg.of (U × E)) Unit u ↦ p'.1 × R.D)
          ⟨QReg.of (U × E), ⟨rfl, ()⟩⟩ :=
    (QuantumRuntime.run_primBind R .instruments
      (o := (⟨Unit, fun _ ↦ QReg.of (U × E), SubInstrument.relabel ℓ⟩ : LocalSig.instruments.Op A))
      (fun _ ↦ QuantumComp.pure (X := QuantumComp₂.Leaf (QReg.of (U × E)) Unit) ⟨rfl, ()⟩)).trans
      (congrArg _ (funext fun _ ↦ QuantumRuntime.run_pure R .instruments _))
  erw [hact0, DSubInstrument.bind_assoc]
  simp_rw [DSubInstrument.ret_bind]
  rw [DSubInstrument.branch_bind_unit]
  change ((R.run .instruments (QuantumComp.bind (frameComp E blk) fun _ l' ↦ by
      obtain ⟨hEq', ans⟩ := l'; subst hEq'; exact k ans)).branch y ρ0.matrix) p q = _
  let Knext : (p' : Σ u, QuantumComp₂.Leaf (QReg.of (U × E)) α u) →
      DSubInstrument (p'.1 × R.D) (Σ u, Y u) (fun q' ↦ q'.1 × R.D) :=
    fun p' ↦ match p' with | ⟨_, ⟨hEq', ans⟩⟩ => by subst hEq'; exact R.run .instruments (k ans)
  have hbind_eq : R.run .instruments (QuantumComp.bind (frameComp E blk) fun _ l' ↦ by
        obtain ⟨hEq', ans⟩ := l'; subst hEq'; exact k ans) =
      (R.run .instruments (frameComp E blk)).bind Knext :=
    (QuantumRuntime.run_bind R .instruments (frameComp E blk) _).trans
      (congrArg _ (funext fun ⟨_, ⟨hEq', ans⟩⟩ ↦ by subst hEq'; rfl))
  rw [hbind_eq, DSubInstrument.branch_bind_apply]
  have hsum := ((R.run .instruments (frameComp E blk)).isCPTNIFamily.comp_eval
    (fun p' ↦ (Knext p').isCPTNIFamily) y).summable_apply ρ0.matrix
  erw [((Pi.hasSum.mp (Pi.hasSum.mp hsum.hasSum p)) q).tsum_eq.symm]
  let eAns : (Σ u, QuantumComp₂.Leaf (QReg.of (U × E)) α u) ≃ α :=
    { toFun := fun p' ↦ p'.2.2
      invFun := fun ans ↦ ⟨QReg.of (U × E), ⟨rfl, ans⟩⟩
      left_inv := fun ⟨_, ⟨hEq', _⟩⟩ ↦ by subst hEq'; rfl
      right_inv := fun _ ↦ rfl }
  rw [← eAns.tsum_eq]
  exact tsum_congr fun ⟨_, ⟨hEq', ans⟩⟩ ↦ by subst hEq'; rfl

/-- Polymorphic helper: mapping the return value of `frameComp E blk` followed by `k` on `mixR`. -/
theorem branch_run_frameBlock_map_bind {m : ℕ} {A E : QReg} {α β : Type} {Y : QReg → Type}
    (ℓ : A ≃ U × E) (blk : QComp (mixSpec X Z Unit Unit m) U U α) (f : α → β)
    (k : β → QuantumComp LocalSig.instruments.{0} (mixSpec X Z Unit Unit m) Y (QReg.of (U × E)))
    (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))) (y : Σ u, Y u)
    (p q : y.1 × HwReg X Z M0) :
    (((mixR X Z m m0).run .instruments (QuantumComp.bind
        (frameBlock (blk.bind fun a ↦ (IFreeM.pure ⟨rfl, f a⟩ : QComp (mixSpec X Z Unit Unit m) U U β)) E ℓ)
        fun _ l ↦ by obtain ⟨hEq, ans⟩ := l; subst hEq; exact k ans)).branch y ρ.matrix) p q =
    ∑' a : α, (((mixR X Z m m0).run .instruments (k (f a))).post
      (((mixR X Z m m0).run .instruments (frameComp E blk)).post
        (((SubInstrument.relabel ℓ).frame (mixR X Z m m0).D).post ρ ())
        ⟨QReg.of (U × E), ⟨rfl, a⟩⟩) y).matrix p q := by
  let R := mixR X Z m m0
  let ρ0 := ((SubInstrument.relabel ℓ).frame R.D).post ρ ()
  rw [branch_run_frameBlock_bind ℓ _ k ρ y p q]
  have hsumB (b : β) :
      Summable fun a : α ↦
        if f a = b then ((R.run .instruments (frameComp E blk)).branch ⟨QReg.of (U × E), ⟨rfl, a⟩⟩ ρ0.matrix)
        else (0 : Matrix ((QReg.of (U × E)) × R.D) ((QReg.of (U × E)) × R.D) ℂ) := by
    let Kret : (p' : Σ u, QuantumComp₂.Leaf (QReg.of (U × E)) α u) →
        DSubInstrument (p'.1 × R.D) (Σ u, QuantumComp₂.Leaf (QReg.of (U × E)) β u) (fun q' ↦ q'.1 × R.D) :=
      fun p' ↦ match p' with
        | ⟨_, ⟨hEq', a⟩⟩ => by
            subst hEq'
            exact DSubInstrument.ret (fun q' : Σ u', QuantumComp₂.Leaf (QReg.of (U × E)) β u' ↦ q'.1 × R.D)
              ⟨QReg.of (U × E), ⟨rfl, f a⟩⟩
    have h1 := ((R.run .instruments (frameComp E blk)).isCPTNIFamily.comp_eval
      (fun p' ↦ (Kret p').isCPTNIFamily) ⟨QReg.of (U × E), ⟨rfl, b⟩⟩).summable_apply ρ0.matrix
    let eA : (Σ u, QuantumComp₂.Leaf (QReg.of (U × E)) α u) ≃ α :=
      { toFun := fun p' ↦ p'.2.2
        invFun := fun a ↦ ⟨QReg.of (U × E), ⟨rfl, a⟩⟩
        left_inv := fun ⟨_, ⟨hEq', _⟩⟩ ↦ by subst hEq'; rfl
        right_inv := fun _ ↦ rfl }
    refine (h1.comp_injective eA.symm.injective).congr fun a ↦ ?_
    dsimp only [Function.comp_apply, eA, Equiv.coe_fn_symm_mk, LinearMap.comp_apply, Kret]
    by_cases hEqA : f a = b
    · subst hEqA; simp [DSubInstrument.branch_ret_self]
    · have hne : (⟨QReg.of (U × E), ⟨rfl, b⟩⟩ : Σ u, QuantumComp₂.Leaf (QReg.of (U × E)) β u) ≠
          ⟨QReg.of (U × E), ⟨rfl, f a⟩⟩ := fun h ↦ hEqA (by cases h; rfl : b = f a).symm
      simp [DSubInstrument.branch_ret_of_ne _ hne, hEqA]
  have hsb (b : β) :
      ((R.run .instruments (frameComp E (blk.bind fun a ↦
          (IFreeM.pure ⟨rfl, f a⟩ : QComp (mixSpec X Z Unit Unit m) U U β)))).branch
        ⟨QReg.of (U × E), ⟨rfl, b⟩⟩ ρ0.matrix) =
      ∑' a : α, if f a = b then
          ((R.run .instruments (frameComp E blk)).branch ⟨QReg.of (U × E), ⟨rfl, a⟩⟩ ρ0.matrix)
        else 0 := by
    ext ⟨⟨u₁, e₁⟩, s₁⟩ ⟨⟨u₂, e₂⟩, s₂⟩
    have hu₁ : u₁ = () := Subsingleton.elim _ _; subst hu₁
    have hu₂ : u₂ = () := Subsingleton.elim _ _; subst hu₂
    let blk_map : QComp (mixSpec X Z Unit Unit m) U U β :=
      blk.bind fun a ↦ (IFreeM.pure ⟨rfl, f a⟩ : QComp (mixSpec X Z Unit Unit m) U U β)
    change ((R.run .instruments (frameComp E blk_map)).branch ⟨QReg.of (U × E), ⟨rfl, b⟩⟩ ρ0.matrix)
      (((), e₁), s₁) (((), e₂), s₂) = _
    rw [run_frameComp_branch_apply R E blk_map b ρ0.matrix () () e₁ e₂ s₁ s₂]
    dsimp only [blk_map]
    let KretU : (p' : Σ u, QuantumComp₂.Leaf U α u) →
        DSubInstrument (p'.1 × R.D) (Σ u, QuantumComp₂.Leaf U β u) (fun q' ↦ q'.1 × R.D) :=
      fun p' ↦ match p' with
        | ⟨_, ⟨hEq', a⟩⟩ => by
            subst hEq'
            exact R.run .instruments (IFreeM.pure (⟨rfl, f a⟩ : QuantumComp₂.Leaf U β U))
    have hbind_eq : R.run .instruments (blk.bind fun a ↦
          (IFreeM.pure ⟨rfl, f a⟩ : QComp (mixSpec X Z Unit Unit m) U U β)) =
        (R.run .instruments blk).bind KretU :=
      (run_qcomp_bind R blk _).trans
        (congrArg _ (funext fun ⟨_, ⟨hEq', a⟩⟩ ↦ by subst hEq'; rfl))
    rw [hbind_eq, DSubInstrument.branch_bind_apply]
    have hsumR := ((R.run .instruments blk).isCPTNIFamily.comp_eval
      (fun p' ↦ (KretU p').isCPTNIFamily) ⟨U, ⟨rfl, b⟩⟩).summable_apply
      (ρ0.matrix.submatrix (fun p' ↦ ((p'.1, e₁), p'.2)) (fun p' ↦ ((p'.1, e₂), p'.2)))
    erw [((Pi.hasSum.mp (Pi.hasSum.mp hsumR.hasSum ((), s₁))) ((), s₂)).tsum_eq.symm,
      ((Pi.hasSum.mp (Pi.hasSum.mp (hsumB b).hasSum (((), e₁), s₁))) (((), e₂), s₂)).tsum_eq.symm]
    let eAU : (Σ u, QuantumComp₂.Leaf U α u) ≃ α :=
      { toFun := fun p' ↦ p'.2.2
        invFun := fun a ↦ ⟨U, ⟨rfl, a⟩⟩
        left_inv := fun ⟨_, ⟨hEq', _⟩⟩ ↦ by subst hEq'; rfl
        right_inv := fun _ ↦ rfl }
    rw [← eAU.symm.tsum_eq]
    refine tsum_congr fun a ↦ ?_
    dsimp only [eAU, Equiv.coe_fn_symm_mk, LinearMap.comp_apply, KretU]
    erw [QuantumRuntime.run_pure]
    by_cases hEqA : f a = b
    · subst hEqA
      simp only [↓reduceIte, DSubInstrument.branch_ret_self, LinearMap.id_apply]
      erw [run_frameComp_branch_apply R E blk a ρ0.matrix () () e₁ e₂ s₁ s₂]
    · have hne : (⟨U, ⟨rfl, b⟩⟩ : Σ u, QuantumComp₂.Leaf U β u) ≠ ⟨U, ⟨rfl, f a⟩⟩ :=
        fun h ↦ hEqA (by cases h; rfl : b = f a).symm
      rw [ite_eq_right hEqA, DSubInstrument.branch_ret_of_ne _ hne]
      rfl
  have hterm (b : β) :
      ((R.run .instruments (k b)).post
        ((R.run .instruments (frameComp E (blk.bind fun a ↦
            (IFreeM.pure ⟨rfl, f a⟩ : QComp (mixSpec X Z Unit Unit m) U U β)))).post
          ρ0 ⟨QReg.of (U × E), ⟨rfl, b⟩⟩) y).matrix p q =
      ∑' a : α, if f a = b then
        ((R.run .instruments (k b)).branch y
          ((R.run .instruments (frameComp E blk)).branch ⟨QReg.of (U × E), ⟨rfl, a⟩⟩ ρ0.matrix)) p q
      else 0 := by
    change ((R.run .instruments (k b)).branch y _ ) p q = _
    rw [DSubInstrument.matrix_post, hsb b]
    let Lmap : Matrix ((QReg.of (U × E)) × R.D) ((QReg.of (U × E)) × R.D) ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ ((R.run .instruments (k b)).branch y M) p q
          map_add' := fun M₁ M₂ ↦ by rw [map_add]; rfl
          map_smul' := fun c M ↦ by rw [map_smul]; rfl }
    change Lmap _ = _
    rw [Lmap.map_tsum (hsumB b)]
    refine tsum_congr fun a ↦ ?_
    by_cases hfab : f a = b
    · rw [ite_eq_left hfab, ite_eq_left hfab]; rfl
    · rw [ite_eq_right hfab, ite_eq_right hfab]; exact map_zero Lmap
  have htsum_term : (∑' b : β, ((R.run .instruments (k b)).post
        ((R.run .instruments (frameComp E (blk.bind fun a ↦
            (IFreeM.pure ⟨rfl, f a⟩ : QComp (mixSpec X Z Unit Unit m) U U β)))).post
          ρ0 ⟨QReg.of (U × E), ⟨rfl, b⟩⟩) y).matrix p q) =
      ∑' b : β, ∑' a : α, if f a = b then
        ((R.run .instruments (k b)).branch y
          ((R.run .instruments (frameComp E blk)).branch ⟨QReg.of (U × E), ⟨rfl, a⟩⟩ ρ0.matrix)) p q
      else 0 := tsum_congr hterm
  rw [htsum_term]
  have hpair : Summable fun q' : β × α ↦
      if f q'.2 = q'.1 then
        ((R.run .instruments (k q'.1)).branch y
          ((R.run .instruments (frameComp E blk)).branch ⟨QReg.of (U × E), ⟨rfl, q'.2⟩⟩ ρ0.matrix)) p q
      else 0 := by
    let KnextA : (p' : Σ u, QuantumComp₂.Leaf (QReg.of (U × E)) α u) →
        DSubInstrument (p'.1 × R.D) (Σ u, Y u) (fun q' ↦ q'.1 × R.D) :=
      fun p' ↦ match p' with | ⟨_, ⟨hEq', a⟩⟩ => by subst hEq'; exact R.run .instruments (k (f a))
    have h0 := ((R.run .instruments (frameComp E blk)).isCPTNIFamily.comp_eval
      (fun p' ↦ (KnextA p').isCPTNIFamily) y).summable_apply ρ0.matrix
    let eA : (Σ u, QuantumComp₂.Leaf (QReg.of (U × E)) α u) ≃ α :=
      { toFun := fun p' ↦ p'.2.2
        invFun := fun a ↦ ⟨QReg.of (U × E), ⟨rfl, a⟩⟩
        left_inv := fun ⟨_, ⟨hEq', _⟩⟩ ↦ by subst hEq'; rfl
        right_inv := fun _ ↦ rfl }
    have h1 := ((Pi.hasSum.mp (Pi.hasSum.mp (h0.comp_injective eA.symm.injective).hasSum p)) q).summable
    let emb : α → β × α := fun a ↦ (f a, a)
    have hemb : Function.Injective emb := fun _ _ h ↦ (Prod.mk.inj h).2
    refine (Function.Injective.summable_iff hemb (fun q' hq' ↦ ?_)).mp ?_
    · have hne : f q'.2 ≠ q'.1 := fun h ↦ hq' ⟨q'.2, Prod.ext h rfl⟩
      simp [hne]
    · refine h1.congr fun a ↦ ?_
      simp [emb, eA, KnextA]
  refine (Summable.tsum_comm (f := fun (b : β) (a : α) ↦
    if f a = b then
      ((R.run .instruments (k b)).branch y
        ((R.run .instruments (frameComp E blk)).branch ⟨QReg.of (U × E), ⟨rfl, a⟩⟩ ρ0.matrix)) p q
    else 0) hpair).symm.trans ?_
  refine tsum_congr fun a ↦ ?_
  rw [tsum_eq_single (f a)]
  · simp only [↓reduceIte]; rfl
  · intro b hb; simp [Ne.symm hb]

/-- Port predicate selecting only parallel sublayer ports `.inr _` on `mixSpec`. -/
def LayerOnlyPort {m : ℕ} : (mixSpec X Z Unit Unit m).Port → Prop
  | .inr _ => True
  | .inl _ => False

/-- Clock charging `1` per parallel sublayer query `.inr _` on `mixSpec`. -/
def layerClock {m : ℕ} : (mixSpec X Z Unit Unit m).Port → ℕ
  | .inr _ => 1
  | .inl _ => 0

omit [Nonempty X] [Nonempty Z] in
theorem growsBy_dbGrade_hwPort_read2 (p : SpongePort) :
    GrowsBy (fun x : (Round.Addr X Z p × Round.Resp X Z p) × HwReg X Z M0 ↦ dbGrade x.2.1) 1
      (hwPort (read2 (X := X) (Z := Z) (M := M0) p)) := by
  cases p with
  | h =>
      intro ⟨a', r'⟩ ⟨a, r⟩ hne
      exact dbGrade_le_of_spongeHardwired_U_ne_zero r.2.1 r.2.2 .h a a' r r' hne
  | k =>
      intro ⟨a', r'⟩ ⟨a, r⟩ hne
      exact dbGrade_le_of_spongeHardwired_U_ne_zero r.2.1 r.2.2 .k a a' r r' hne
  | k' =>
      intro ⟨a', r'⟩ ⟨a, r⟩ hne
      exact dbGrade_le_of_spongeHardwired_U_ne_zero r.2.1 r.2.2 .k' a a' r r' hne

omit [Nonempty X] [Nonempty Z] in
theorem hwPort_layerRead_keeps_hwLab_meta {m : ℕ} (b : Fin m → SpongePort)
    {ω' ω : Round.Lane X Z b × HwReg X Z M0}
    (hne : hwPort (layerRead (read2 (X := X) (Z := Z) (M := M0)) b) ω' ω ≠ 0) :
    ω'.2.2 = ω.2.2 := by
  change portOp (compressReg X Z M0) (layerRead (read2 (X := X) (Z := Z) (M := M0)) b) ω' ω ≠ 0 at hne
  by_contra hne2
  apply hne
  unfold portOp
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, compressReg]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases h3 : x.2.2 = ω.2.2
  · refine mul_eq_zero_of_left (Finset.sum_eq_zero fun y _ ↦ ?_) _
    by_cases h1 : ω'.2.2 = y.2.2
    · have h2 : y.2.2 ≠ x.2.2 := by rw [← h1, h3]; exact hne2
      have hyx : tableOracle (layerRead (read2 (X := X) (Z := Z) (M := M0)) b) y x = 0 := by
        rw [tableOracle_apply]
        have hne_yx : y ≠ tableOracleEquiv (layerRead (read2 (X := X) (Z := Z) (M := M0)) b) x := by
          intro heq
          apply h2
          have h := congrArg (fun p ↦ p.2.2) heq
          rw [tableOracleEquiv_apply] at h
          exact h
        simp [hne_yx]
      simp [hyx]
    · simp [h1]
  · simp [h3]

theorem queryStep_layer_preserves_hwLab_m0 {m : ℕ} (b : Fin m → SpongePort)
    (E : QReg) {A : QReg} (ℓ : A ≃ Round.Lane X Z b × E)
    {W : Hw X Z} {G : ℕ} {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (hρ : QuerySupportedOn (fun p : A × HwReg X Z M0 ↦ p.2)
      {s | s.2.1 = W ∧ s.2.2 = m0 ∧ dbGrade s.1 ≤ G} ρ.matrix) :
    QuerySupportedOn (fun p : (Round.Lane X Z b × E) × HwReg X Z M0 ↦ p.2)
      {s | s.2.1 = W ∧ s.2.2 = m0 ∧ dbGrade s.1 ≤ G + m}
      (((mixR X Z m m0).queryStep (.inr b) E ℓ).post ρ ()).matrix := by
  intro ⟨⟨l₁, e₁⟩, s₁⟩ ⟨⟨l₂, e₂⟩, s₂⟩ hne
  change (((mixR X Z m m0).queryStep (.inr b) E ℓ).branch () ρ.matrix)
    ((l₁, e₁), s₁) ((l₂, e₂), s₂) ≠ 0 at hne
  erw [branch_queryStep_apply (mixR X Z m m0) (.inr b) E ℓ () ρ.matrix l₁ l₂ e₁ e₂ s₁ s₂] at hne
  erw [mixR_branch (X := X) (Z := Z) (S := Unit) (M' := Unit) m m0 (.inr b) ()] at hne
  let ρe : Matrix (Round.Lane X Z b × HwReg X Z M0) (Round.Lane X Z b × HwReg X Z M0) ℂ :=
    ρ.matrix.submatrix (fun p ↦ (ℓ.symm (p.1, e₁), p.2)) (fun p ↦ (ℓ.symm (p.1, e₂), p.2))
  have hρe_g : QuerySupportedOn (fun ω : Round.Lane X Z b × HwReg X Z M0 ↦ dbGrade ω.2.1)
      (Set.Iic G) ρe := fun p q hpq ↦ by
    obtain ⟨h1, h2⟩ := hρ _ _ hpq
    exact ⟨h1.2.2, h2.2.2⟩
  have hgr := querySupportedOn_hwPort_layerRead b (read2 (X := X) (Z := Z) (M := M0))
    (fun s : HwReg X Z M0 ↦ dbGrade s.1) growsBy_dbGrade_hwPort_read2 hρe_g (l₁, s₁) (l₂, s₂) hne
  change (hwPort (layerRead (read2 (X := X) (Z := Z) (M := M0)) b) * ρe *
    (hwPort (layerRead (read2 (X := X) (Z := Z) (M := M0)) b))ᴴ) (l₁, s₁) (l₂, s₂) ≠ 0 at hne
  simp only [Matrix.mul_apply, conjTranspose_apply] at hne
  obtain ⟨q₂, _, hq₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨q₁, _, hq₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hq₂)
  obtain ⟨h1, h2⟩ := hρ _ _ (right_ne_zero_of_mul hq₁)
  have hk1 := hwPort_layerRead_keeps_hwLab_meta b (left_ne_zero_of_mul hq₁)
  have hk2 := hwPort_layerRead_keeps_hwLab_meta b (star_ne_zero.mp (right_ne_zero_of_mul hq₂))
  exact ⟨⟨(congrArg Prod.fst hk1).trans h1.1, (congrArg Prod.snd hk1).trans h1.2.1, hgr.1⟩,
    ⟨(congrArg Prod.fst hk2).trans h2.1, (congrArg Prod.snd hk2).trans h2.2.1, hgr.2⟩⟩

theorem countPot_queryStep_layer_le {m : ℕ} (b : Fin m → SpongePort)
    (E : QReg) {A : QReg} (ℓ : A ≃ (mixSpec X Z Unit Unit m).In (.inr b) × E) (sel : X → Prop)
    (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))) :
    countPot sel (((mixR X Z m m0).queryStep (.inr b) E ℓ).post ρ ()).matrix ≤
      countPot sel ρ.matrix + (m : ℝ≥0∞) * wt ρ := by
  let slice (e : E) : Matrix (Round.Lane X Z b × HwReg X Z M0) (Round.Lane X Z b × HwReg X Z M0) ℂ :=
    ρ.matrix.submatrix (fun p ↦ (ℓ.symm (p.1, e), p.2)) (fun p ↦ (ℓ.symm (p.1, e), p.2))
  have hslice_psd (e : E) : (slice e).PosSemidef := ρ.posSemidef.submatrix _
  have hpost_eq :
      countPot sel (((mixR X Z m m0).queryStep (.inr b) E ℓ).post ρ ()).matrix =
        ∑ e : E, countPot sel (MatrixMap.conj (hwPort (layerRead (read2 (X := X) (Z := Z) (M := M0)) b)) (slice e)) := by
    unfold countPot
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ trace_countDiag_nonneg sel (posSemidef_conj _ (hslice_psd e))]
    congr 1
    let postM : Matrix ((Round.Lane X Z b × E) × HwReg X Z M0) ((Round.Lane X Z b × E) × HwReg X Z M0) ℂ :=
      (((mixR X Z m m0).queryStep (.inr b) E ℓ).post ρ ()).matrix
    change (((1 : Matrix _ _ ℂ) ⊗ₖ countDiag (M := M0) sel) * postM).trace.re = _
    rw [trace_countDiag_eq_sum]
    simp_rw [trace_countDiag_eq_sum]
    rw [Fintype.sum_prod_type (f := fun p : (Round.Lane X Z b × E) × HwReg X Z M0 ↦
      (countK sel p.2.1.2.1 : ℝ) * (postM p p).re)]
    rw [Fintype.sum_prod_type (f := fun q : Round.Lane X Z b × E ↦
      ∑ s : HwReg X Z M0, (countK sel s.1.2.1 : ℝ) * (postM (q, s) (q, s)).re)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    change (countK sel s.1.2.1 : ℝ) * ((((mixR X Z m m0).queryStep (.inr b) E ℓ).branch () ρ.matrix)
      ((l, e), s) ((l, e), s)).re = _
    have hqs := branch_queryStep_apply (mixR X Z m m0) (.inr b) E ℓ () ρ.matrix l l e e s s
    erw [hqs, mixR_branch (X := X) (Z := Z) (S := Unit) (M' := Unit) m m0 (.inr b) ()]
    rfl
  have hpre_eq : countPot sel ρ.matrix = ∑ e : E, countPot sel (slice e) := by
    unfold countPot
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ trace_countDiag_nonneg sel (hslice_psd e)]
    congr 1
    rw [trace_countDiag_eq_sum]
    simp_rw [trace_countDiag_eq_sum]
    let eEq : A × HwReg X Z M0 ≃ (Round.Lane X Z b × E) × HwReg X Z M0 :=
      ℓ.prodCongr (Equiv.refl _)
    rw [← Fintype.sum_equiv eEq.symm
      (fun p ↦ (countK sel p.2.1.2.1 : ℝ) * (ρ.matrix (eEq.symm p) (eEq.symm p)).re)
      (fun q ↦ (countK sel q.2.1.2.1 : ℝ) * (ρ.matrix q q).re) (fun _ ↦ rfl)]
    let eSwap : (Round.Lane X Z b × E) × HwReg X Z M0 ≃ E × (Round.Lane X Z b × HwReg X Z M0) :=
      { toFun := fun p ↦ (p.1.2, (p.1.1, p.2))
        invFun := fun q ↦ ((q.2.1, q.1), q.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [← Fintype.sum_equiv eSwap.symm
      (fun q ↦ (countK sel (eSwap.symm q).2.1.2.1 : ℝ) * (ρ.matrix (eEq.symm (eSwap.symm q)) (eEq.symm (eSwap.symm q))).re)
      (fun p ↦ (countK sel p.2.1.2.1 : ℝ) * (ρ.matrix (eEq.symm p) (eEq.symm p)).re) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    rfl
  have hwt_eq : wt ρ = ∑ e : E, ENNReal.ofReal (slice e).trace.re := by
    unfold wt
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ (hslice_psd e).trace_re_nonneg]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    let eEq : A × HwReg X Z M0 ≃ (Round.Lane X Z b × E) × HwReg X Z M0 :=
      ℓ.prodCongr (Equiv.refl _)
    rw [← Fintype.sum_equiv eEq.symm
      (fun p ↦ (ρ.matrix (eEq.symm p) (eEq.symm p)).re)
      (fun q ↦ (ρ.matrix q q).re) (fun _ ↦ rfl)]
    let eSwap : (Round.Lane X Z b × E) × HwReg X Z M0 ≃ E × (Round.Lane X Z b × HwReg X Z M0) :=
      { toFun := fun p ↦ (p.1.2, (p.1.1, p.2))
        invFun := fun q ↦ ((q.2.1, q.1), q.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [← Fintype.sum_equiv eSwap.symm
      (fun q ↦ (ρ.matrix (eEq.symm (eSwap.symm q)) (eEq.symm (eSwap.symm q))).re)
      (fun p ↦ (ρ.matrix (eEq.symm p) (eEq.symm p)).re) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    rfl
  rw [hpost_eq, hpre_eq, hwt_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ ↦ countPot_hwPort_layerRead_le b sel (hslice_psd e)

theorem supported_hwLab_m0_dbGrade_mixR_layer {m : ℕ} {Y : QReg → Type} :
    ∀ {A : QReg} (x : QuantumComp LocalSig.instruments.{0} (mixSpec X Z Unit Unit m) Y A)
      {k : ℕ} (_ : OnlyPorts (LayerOnlyPort (X := X) (Z := Z) (m := m)) x)
      (_ : IFreeM.IsChargeBound x (portCharge (layerClock (X := X) (Z := Z) (m := m))) k)
      {W : Hw X Z} {G : ℕ} {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
      (_ : QuerySupportedOn (fun p : A × HwReg X Z M0 ↦ p.2)
        {s | s.2.1 = W ∧ s.2.2 = m0 ∧ dbGrade s.1 ≤ G} ρ.matrix)
      (y : Σ u, Y u),
      QuerySupportedOn (fun p : y.1 × HwReg X Z M0 ↦ p.2)
        {s | s.2.1 = W ∧ s.2.2 = m0 ∧ dbGrade s.1 ≤ G + k * m}
        (((mixR X Z m m0).run .instruments x).post ρ y).matrix
  | A, x, k, hports, hchg, W, G, ρ, hρ, y => by
      induction x using QuantumComp.inductionOn generalizing k G with
      | pure A v =>
          change QuerySupportedOn _ _ (((mixR X Z m m0).run LocalSig.Interp.instruments.{0}
            (QuantumComp.pure (L := LocalSig.instruments.{0}) v)).branch y ρ.matrix)
          erw [QuantumRuntime.run_pure]
          by_cases hy : y = ⟨A, v⟩
          · subst hy
            intro p₁ p₂ hne
            erw [DSubInstrument.branch_ret_self, LinearMap.id_apply] at hne
            obtain ⟨h1, h2⟩ := hρ p₁ p₂ hne
            exact ⟨⟨h1.1, h1.2.1, h1.2.2.trans (Nat.le_add_right _ _)⟩,
              ⟨h2.1, h2.2.1, h2.2.2.trans (Nat.le_add_right _ _)⟩⟩
          · rw [DSubInstrument.branch_ret_of_ne _ hy]
            intro _ _ hne; exact absurd rfl hne
      | primBind A o next ih =>
          rcases o with ⟨Ω, nextO, ins⟩
          change QuerySupportedOn _ _ (((mixR X Z m m0).run LocalSig.Interp.instruments.{0}
            (QuantumComp.primBind (L := LocalSig.instruments.{0}) ⟨Ω, nextO, ins⟩ next)).branch y ρ.matrix)
          erw [QuantumRuntime.run_primBind, DSubInstrument.branch_bind_apply]
          have hchg' := (isChargeBound_portCharge_primBind_iff _ _ _ _).1 hchg
          intro p₁ p₂ hne
          have hsum := ((ins.frame (mixR X Z m m0).D).isCPTNIFamily.comp_eval
            (fun ω ↦ ((mixR X Z m m0).run .instruments (next ω)).isCPTNIFamily) y).summable_apply ρ.matrix
          have htsum_eq : (∑' ω : Ω, (((mixR X Z m m0).run .instruments (next ω)).branch y
              ((ins.frame (mixR X Z m m0).D).branch ω ρ.matrix))) p₁ p₂ =
              ∑' ω : Ω, (((mixR X Z m m0).run .instruments (next ω)).branch y
                ((ins.frame (mixR X Z m m0).D).branch ω ρ.matrix)) p₁ p₂ :=
            ((Pi.hasSum.mp (Pi.hasSum.mp hsum.hasSum p₁)) p₂).tsum_eq.symm
          have hne_tsum : (∑' ω : Ω, (((mixR X Z m m0).run .instruments (next ω)).branch y
              ((ins.frame (mixR X Z m m0).D).branch ω ρ.matrix)) p₁ p₂) ≠ 0 := by
            rwa [← htsum_eq]
          obtain ⟨ω, hω⟩ : ∃ ω : Ω, (((mixR X Z m m0).run .instruments (next ω)).branch y
              ((ins.frame (mixR X Z m m0).D).branch ω ρ.matrix)) p₁ p₂ ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hne_tsum (by simp only [hall, tsum_zero])
          have hframe : QuerySupportedOn (fun p : nextO ω × HwReg X Z M0 ↦ p.2)
              {s | s.2.1 = W ∧ s.2.2 = m0 ∧ dbGrade s.1 ≤ G}
              ((ins.frame (mixR X Z m m0).D).post ρ ω).matrix := by
            intro q₁ q₂ hq
            change ((ins.frame (mixR X Z m m0).D).branch ω ρ.matrix) q₁ q₂ ≠ 0 at hq
            have hamp : ((ins.frame (mixR X Z m m0).D).branch ω ρ.matrix) q₁ q₂ =
                (ins.branch ω (ρ.matrix.submatrix (fun a ↦ (a, q₁.2)) (fun a ↦ (a, q₂.2)))) q₁.1 q₂.1 := by
              rw [DSubInstrument.branch_frame_apply]
              exact MatrixMap.amplify_apply (ins.branch ω) ρ.matrix q₁ q₂
            rw [hamp] at hq
            by_cases hzero : ρ.matrix.submatrix (fun a ↦ (a, q₁.2)) (fun a ↦ (a, q₂.2)) = 0
            · rw [hzero, map_zero] at hq; exact absurd rfl hq
            · obtain ⟨a₁, a₂, ha⟩ : ∃ a₁ a₂, ρ.matrix (a₁, q₁.2) (a₂, q₂.2) ≠ 0 := by
                by_contra hall
                push Not at hall
                apply hzero; ext a₁ a₂; exact hall a₁ a₂
              exact hρ (a₁, q₁.2) (a₂, q₂.2) ha
          exact ih ω k (hports ⟨ω⟩) (hchg' ω) G ((ins.frame (mixR X Z m m0).D).post ρ ω) hframe p₁ p₂ hω
      | queryBind A i E ℓ next ih =>
          cases i with
          | inl i => exact hports.1.elim
          | inr b =>
              have hchg' := (isChargeBound_portCharge_queryBind_iff _ _ _ _ _ _).1 hchg
              have hk1 : 1 ≤ k := hchg'.1
              have hbind : (((mixR X Z m m0).run .instruments
                  (QuantumComp.queryBind (L := LocalSig.instruments) (.inr b) E ℓ next)).post ρ y).matrix =
                  (((mixR X Z m m0).run .instruments (next ())).post
                    (((mixR X Z m m0).queryStep (.inr b) E ℓ).post ρ ()) y).matrix := by
                change ((mixR X Z m m0).run .instruments
                  (QuantumComp.queryBind (L := LocalSig.instruments) (.inr b) E ℓ next)).branch y ρ.matrix = _
                erw [QuantumRuntime.run_queryBind, DSubInstrument.branch_bind_apply]
                change (∑' i : Unit, _) = _
                rw [tsum_eq_single ()]
                · rfl
                · intro r hr; exact absurd (Subsingleton.elim r ()) hr
              rw [hbind]
              have hstep := queryStep_layer_preserves_hwLab_m0 b E ℓ hρ
              have hres := ih () (k - 1) (hports.2 ⟨()⟩) (hchg'.2 ()) (G + m)
                (((mixR X Z m m0).queryStep (.inr b) E ℓ).post ρ ()) hstep
              have hEq : G + m + (k - 1) * m = G + k * m := by
                have hk : k = k - 1 + 1 := (Nat.sub_add_cancel hk1).symm
                conv_rhs => rw [hk]
                rw [Nat.add_mul, Nat.one_mul]; omega
              simpa only [hEq] using hres

theorem tsum_countPot_mixR_layer_le {m : ℕ} {Y : QReg → Type} (sel : X → Prop) :
    ∀ {A : QReg} (x : QuantumComp LocalSig.instruments.{0} (mixSpec X Z Unit Unit m) Y A)
      {k : ℕ} (_ : OnlyPorts (LayerOnlyPort (X := X) (Z := Z) (m := m)) x)
      (_ : IFreeM.IsChargeBound x (portCharge (layerClock (X := X) (Z := Z) (m := m))) k)
      (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))),
      ∑' y : Σ u, Y u, countPot sel (((mixR X Z m m0).run .instruments x).post ρ y).matrix ≤
        countPot sel ρ.matrix + (k * m : ℝ≥0∞) * wt ρ
  | A, x, k, hports, hchg, ρ => by
      induction x using QuantumComp.inductionOn generalizing k with
      | pure A v =>
          rw [tsum_eq_single ⟨A, v⟩]
          · change countPot sel (((mixR X Z m m0).run LocalSig.Interp.instruments.{0}
              (QuantumComp.pure (L := LocalSig.instruments.{0}) v)).branch ⟨A, v⟩ ρ.matrix) ≤ _
            erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_self, LinearMap.id_apply]
            exact le_self_add
          · intro y hy
            change countPot sel (((mixR X Z m m0).run LocalSig.Interp.instruments.{0}
              (QuantumComp.pure (L := LocalSig.instruments.{0}) v)).branch y ρ.matrix) = 0
            erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_of_ne _ hy]
            change countPot sel (0 : Matrix _ _ ℂ) = 0
            simp [countPot]
      | primBind A o next ih =>
          rcases o with ⟨Ω, nextO, ins⟩
          have hchg' := (isChargeBound_portCharge_primBind_iff _ _ _ _).1 hchg
          have hbranch (y : Σ u, Y u) :
              countPot sel (((mixR X Z m m0).run .instruments
                (QuantumComp.primBind (L := LocalSig.instruments) ⟨Ω, nextO, ins⟩ next)).post ρ y).matrix =
              ∑' ω : Ω, countPot sel (((mixR X Z m m0).run .instruments (next ω)).post
                ((ins.frame (mixR X Z m m0).D).post ρ ω) y).matrix := by
            let M (ω : Ω) : Matrix (y.1 × HwReg X Z M0) (y.1 × HwReg X Z M0) ℂ :=
              ((mixR X Z m m0).run .instruments (next ω)).branch y
                ((ins.frame (mixR X Z m m0).D).branch ω ρ.matrix)
            have hsum : Summable M :=
              ((ins.frame (mixR X Z m m0).D).isCPTNIFamily.comp_eval
                (fun ω ↦ ((mixR X Z m m0).run .instruments (next ω)).isCPTNIFamily) y).summable_apply ρ.matrix
            have hentry (p : y.1 × HwReg X Z M0) :
                ((∑' ω : Ω, M ω) p p).re = ∑' ω : Ω, (M ω p p).re := by
              have h1 := ((Pi.hasSum.mp (Pi.hasSum.mp hsum.hasSum p)) p)
              exact (Complex.reCLM.hasSum h1).tsum_eq.symm
            have hsumm_p (p : y.1 × HwReg X Z M0) :
                Summable fun ω : Ω ↦ (countK sel p.2.1.2.1 : ℝ) * (M ω p p).re :=
              (Complex.reCLM.hasSum ((Pi.hasSum.mp (Pi.hasSum.mp hsum.hasSum p)) p)).summable.mul_left _
            have hD : (((1 : Matrix y.1 y.1 ℂ) ⊗ₖ countDiag (M := M0) sel) * (∑' ω : Ω, M ω)).trace.re =
                ∑' ω : Ω, (((1 : Matrix y.1 y.1 ℂ) ⊗ₖ countDiag (M := M0) sel) * M ω).trace.re := by
              rw [trace_countDiag_eq_sum]
              simp_rw [trace_countDiag_eq_sum, hentry, ← tsum_mul_left]
              exact (Summable.tsum_finsetSum fun p _ ↦ hsumm_p p).symm
            have hnonneg (ω : Ω) : 0 ≤ (((1 : Matrix y.1 y.1 ℂ) ⊗ₖ countDiag (M := M0) sel) * M ω).trace.re :=
              trace_countDiag_nonneg sel (((mixR X Z m m0).run .instruments (next ω)).post
                ((ins.frame (mixR X Z m m0).D).post ρ ω) y).posSemidef
            have hs_re : Summable fun ω : Ω ↦
                (((1 : Matrix y.1 y.1 ℂ) ⊗ₖ countDiag (M := M0) sel) * M ω).trace.re := by
              simp_rw [trace_countDiag_eq_sum]
              exact summable_sum fun p _ ↦ hsumm_p p
            change countPot sel (((mixR X Z m m0).run .instruments
              (QuantumComp.primBind (L := LocalSig.instruments) ⟨Ω, nextO, ins⟩ next)).branch y ρ.matrix) = _
            erw [QuantumRuntime.run_primBind, DSubInstrument.branch_bind_apply]
            change countPot sel (∑' ω : Ω, M ω) = ∑' ω : Ω, countPot sel (M ω)
            unfold countPot
            rw [hD, ENNReal.ofReal_tsum_of_nonneg hnonneg hs_re]
          simp_rw [hbranch]
          rw [tsum_comm]
          refine (tsum_le_tsum fun ω ↦ ih ω k (hports ⟨ω⟩) (hchg' ω) _).trans ?_
          rw [tsum_add, ENNReal.tsum_mul_left]
          have hwt_frame : (∑' ω : Ω, wt (A := QReg.of (nextO ω × QReg.of (HwReg X Z M0)))
              ((ins.frame (mixR X Z m m0).D).post ρ ω)) ≤ wt ρ := by
            change (∑' ω : Ω, ENNReal.ofReal (((ins.frame (mixR X Z m m0).D).branch ω ρ.matrix)).trace.re) ≤
              ENNReal.ofReal ρ.matrix.trace.re
            exact (ins.frame (mixR X Z m m0).D).isCPTNIFamily.tsum_ofReal_trace_re_le ρ.posSemidef
          refine add_le_add ?_ (mul_le_mul_right hwt_frame _)
          simp_rw [countPot_eq_potential]
          exact tsum_potential_frame_le (countDiagSqrt (M := M0) sel) ins ρ.posSemidef
      | queryBind A i E ℓ next ih =>
          cases i with
          | inl i => exact hports.1.elim
          | inr b =>
              have hchg' := (isChargeBound_portCharge_queryBind_iff _ _ _ _ _ _).1 hchg
              have hk1 : 1 ≤ k := hchg'.1
              have hpost (y : Σ u, Y u) :
                  (((mixR X Z m m0).run .instruments
                    (QuantumComp.queryBind (L := LocalSig.instruments) (.inr b) E ℓ next)).post ρ y).matrix =
                  (((mixR X Z m m0).run .instruments (next ())).post
                    (((mixR X Z m m0).queryStep (.inr b) E ℓ).post ρ ()) y).matrix := by
                change ((mixR X Z m m0).run .instruments
                  (QuantumComp.queryBind (L := LocalSig.instruments) (.inr b) E ℓ next)).branch y ρ.matrix = _
                erw [QuantumRuntime.run_queryBind, DSubInstrument.branch_bind_apply]
                change (∑' i : Unit, _) = _
                rw [tsum_eq_single ()]
                · rfl
                · intro r hr; exact absurd (Subsingleton.elim r ()) hr
              simp_rw [hpost]
              refine (ih () (k - 1) (hports.2 ⟨()⟩) (hchg'.2 ()) _).trans ?_
              have hwt : wt (A := QReg.of (QReg.of (((mixSpec X Z Unit Unit m).Out (.inr b)) × E) × QReg.of (HwReg X Z M0)))
                  (((mixR X Z m m0).queryStep (.inr b) E ℓ).post ρ ()) ≤ wt ρ := by
                have htw := ((mixR X Z m m0).queryStep (.inr b) E ℓ).isCPTNIFamily.tsum_ofReal_trace_re_le ρ.posSemidef
                change (∑' r : Unit, ENNReal.ofReal ((((mixR X Z m m0).queryStep (.inr b) E ℓ).branch r ρ.matrix)).trace.re) ≤ _ at htw
                rw [tsum_eq_single () (fun r hr ↦ absurd (Subsingleton.elim r ()) hr)] at htw
                exact htw
              refine (add_le_add (countPot_queryStep_layer_le b E ℓ sel ρ)
                (mul_le_mul_right hwt _)).trans ?_
              have hk : (m : ℝ≥0∞) + ((k - 1 : ℕ) : ℝ≥0∞) * (m : ℝ≥0∞) = (k : ℝ≥0∞) * (m : ℝ≥0∞) := by
                conv_lhs => lhs; rw [← one_mul (m : ℝ≥0∞)]
                rw [← add_mul, ← Nat.cast_one, ← Nat.cast_add, add_comm 1 (k - 1), Nat.sub_add_cancel hk1]
              rw [add_assoc, ← add_mul, hk]

theorem avg_tsum {α ι : Type} [Fintype α] (f : α → ι → ℝ≥0∞) :
    avg (fun a ↦ ∑' i, f a i) = ∑' i, avg (fun a ↦ f a i) := by
  unfold avg
  rw [ENNReal.tsum_mul_left, tsum_finset_sum_ennreal Finset.univ]

end ReadInstAndLayer

/-! ## Section 3b: `evalRun` with configurable Twin cuts and lazy `R0` equivalence -/

section EvalRun

open _root_.Quantum.Parallel

/-- Per-slot signing history tracked along `evalRun`.
Once a slot `(u, e)` is first signed with `(msg, R, digs)`, subsequent signing queries on the
same `(u, e)` preserve `(msg, R, digs)` and set `reused := true` (so targets stay monotone). -/
inductive SlotState where
  | fresh
  | signed (msg : Msg) (R : Word) (digs : List ℕ) (reused : Bool)
  | aborted
  deriving DecidableEq

/-- Map from `(user, epoch)` slots to their signing state. -/
abbrev SlotMemo (n : ℕ) := Fin n × Idx → SlotState

/-- Initial memo: every `(u, e)` slot is fresh. -/
def initSlotMemo (n : ℕ) : SlotMemo n := fun _ ↦ .fresh

/-- Update `sm` after a signing query at `(u, e, msg)` returning `res`. -/
def updateSlotMemo {n : ℕ} (sm : SlotMemo n) (u : Fin n) (e : Idx) (msg : Msg)
    (res : Option (Bytes × List ℕ)) : SlotMemo n :=
  Function.update sm (u, e) (match sm (u, e), res with
    | .fresh, some (Rbs, digs) =>
        if hlen : Rbs.length = N then .signed msg ⟨Rbs.toArray, by simpa using hlen⟩ digs false
        else .aborted
    | .fresh, none => .aborted
    | .signed m₀ R₀ d₀ _, _ => .signed m₀ R₀ d₀ true
    | .aborted, _ => .aborted)

/-- Configuration selecting which of the four orthogonal-projection cuts are active in `evalRun`. -/
structure RunCfg where
  cutWin : Bool
  cutK' : Bool
  cutH : Bool
  cutPre : Bool
  dropTail : Bool

def cfgUncut : RunCfg := ⟨false, false, false, false, false⟩
def cfgWin : RunCfg := ⟨true, false, false, false, false⟩
def cfgFreshK' : RunCfg := ⟨true, true, false, false, false⟩
def cfgFreshH : RunCfg := ⟨true, true, true, false, false⟩
def cfgClean : RunCfg := ⟨true, true, true, true, true⟩

/-- Overlay a runtime database `D` on top of the static hardwired table `W` (`W` takes precedence). -/
def unionDbs {X Z : Type} (W : Hw X Z) (D : DbReg X Z) : DbReg X Z :=
  (fun z ↦ W.1 z <|> D.1 z, fun x ↦ W.2.1 x <|> D.2.1 x, fun x ↦ W.2.2 x <|> D.2.2 x)

/-- 1-block sponge hash evaluated on a partial database triple `D` (returns `some h` iff all
three cells are present). -/
def hashOf1Block (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (D : DbReg QuantumBridge.X QuantumBridge.Z) (x : QuantumBridge.X) : Option Word :=
  match D.2.1 x with
  | none => none
  | some kVal =>
      let p := π (x, kVal)
      match D.2.2 p.1 with
      | none => none
      | some k'Val =>
          match D.1 (p.2 + k'Val) with
          | none => none
          | some hVal => some (wordOf160 (truncate160 (p.1 + hVal)))

/-- **Cut 1 good set**: every key `x_c` (`c < L`) in the window of `w` is empty in both
`W_tree.2.1` and `D.k`. -/
def clearWindowSet {n : ℕ} (P roots : Fin n → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z) (u : Fin n) (e : Idx) (msg : Msg)
    (L : ℕ) (w : Word) :
    Set (HwReg QuantumBridge.X QuantumBridge.Z M0) :=
  {r | ∀ c < L,
    W_tree.2.1 (digitsBlock (P u) (roots u) e msg (shiftWord w c)) = none ∧
    r.1.2.1 (digitsBlock (P u) (roots u) e msg (shiftWord w c)) = none}

/-- **Cut 2 good set**: `p1` is empty in both `W_tree.2.2` and `D.k'`, AND no other occupied
`x' ≠ x_c` in `unionDbs W_tree D` maps under `π` to rate `p1`. -/
def emptyK'Set (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z) (x_c p1 : QuantumBridge.X) :
    Set (HwReg QuantumBridge.X QuantumBridge.Z M0) :=
  {r | W_tree.2.2 p1 = none ∧ r.1.2.2 p1 = none ∧
    ∀ x' k_o, x' ≠ x_c → (unionDbs W_tree r.1).2.1 x' = some k_o → (π (x', k_o)).1 ≠ p1}

/-- **Cut 3 good set**: `z_out` is empty in `W_tree.1 ∪ D.h`, AND no previously occupied
`(x', k_o, k'_o)` with `π(x', k_o).1 ≠ p1` lands on `z_out`. -/
def freshHSet (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z) (p1 : QuantumBridge.X) (z_out : QuantumBridge.Z) :
    Set (HwReg QuantumBridge.X QuantumBridge.Z M0) :=
  {r | (W_tree.1 z_out = none ∧ r.1.1 z_out = none) ∧
    ∀ x' k_o k'_o,
      (unionDbs W_tree r.1).2.1 x' = some k_o →
      (unionDbs W_tree r.1).2.2 (π (x', k_o)).1 = some k'_o →
      (π (x', k_o)).1 ≠ p1 →
      (π (x', k_o)).2 + k'_o ≠ z_out}

/-- **Cut 4 good set**: no other `DIGITS` block `x' ≠ x_c` for `(u, e)` already hashes to `h`
in `unionDbs W_tree r.1`. -/
def preSignGoodSet {n : ℕ} (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P roots : Fin n → Word) (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (u : Fin n) (e : Idx) (x_c : QuantumBridge.X) (h : Word) :
    Set (HwReg QuantumBridge.X QuantumBridge.Z M0) :=
  {r | ∀ x' : QuantumBridge.X, x' ≠ x_c → isDigitsUE P roots u e x' →
    hashOf1Block π (unionDbs W_tree r.1) x' ≠ some h}

/-- Lift a `HwReg` set to a register product `A × HwReg`. -/
def liftHwSet {A : QReg} (S : Set (HwReg QuantumBridge.X QuantumBridge.Z M0)) :
    Set (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) :=
  {p | p.2 ∈ S}

/-- Optional diagonal projection onto `liftHwSet S` controlled by a Boolean flag. -/
noncomputable def optRetain {A : QReg} (flag : Bool)
    (S : Set (HwReg QuantumBridge.X QuantumBridge.Z M0))
    (ρ : SubState (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))) :
    SubState (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) :=
  if flag then Window.retain (liftHwSet (A := A) S) ρ else ρ

/-- Selector for `DIGITS` keys belonging to `(u, e, msg)` triples not yet in `seen`. -/
def unsignedUEM {n : ℕ} (P roots : Fin n → Word) (seen : Set (Fin n × Idx × Msg))
    (x : QuantumBridge.X) : Prop :=
  ∃ u e msg, (u, e, msg) ∉ seen ∧ isDigitsUEM P roots u e msg x

/-- Selector for `DIGITS` keys belonging to `(u, e)` slots that are still `.fresh` in `sm`. -/
def unsignedUE {n : ℕ} (P roots : Fin n → Word) (sm : SlotMemo n) (x : QuantumBridge.X) : Prop :=
  ∃ u e, sm (u, e) = .fresh ∧ isDigitsUE P roots u e x

/-- Evaluate `rem` explicit tries (followed by the `A - c` tail unless `cfg.dropTail` is set)
of a single signing call, calling continuation `K` on the outcome.
Parameterizing by symbolic `A : ℕ` ensures large constants (`ATTEMPTS = 2^32`) never unfold. -/
noncomputable def evalTries (b : Fin (H + 1)) {n m : ℕ} (cfg : RunCfg) (A : ℕ) (isFresh : Bool)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (u : Fin n) (r : Req) (w : Word) (E : QReg)
    (K : Option (Bytes × List ℕ) →
      SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) →
      ℝ≥0∞) :
    (rem c : ℕ) →
    SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) →
    ℝ≥0∞
  | 0, c, ρ =>
      if cfg.dropTail then 0
      else
        let tail := frameComp E
          (mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π (P u)
            (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)) r.1.val r.2
            (Spec.toNat w.toList) (A - c) c)
        ∑' res : Option (Bytes × List ℕ),
          K res (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments tail).post
            ρ ⟨QReg.of (U × E), ⟨rfl, res⟩⟩)
  | rem + 1, c, ρ =>
      let roots := fun u' ↦ rootVal b (spongePerm t₀ π) (P u') (starts u') (surr u')
      let R_w := shiftWord w c
      let x_c := digitsBlock (P u) (roots u) r.1 r.2 R_w
      ∑ ok : Option QuantumBridge.Z,
        let ρ1 := (readOptInst (QReg.of (U × E)) (.readK x_c fun m' _ ↦ m')).post ρ ok
        let p := π (x_c, ok.getD 0)
        let ρ1' := optRetain cfg.cutK' (emptyK'Set π W_tree x_c p.1) ρ1
        ∑ ok' : Option QuantumBridge.Z,
          let ρ2 := (readOptInst (QReg.of (U × E)) (.readK' p.1 fun m' _ ↦ m')).post ρ1' ok'
          let z_out := p.2 + ok'.getD 0
          let ρ2' := optRetain cfg.cutH (freshHSet π W_tree p.1 z_out) ρ2
          ∑ oh : Option QuantumBridge.X,
            let ρ3 := (readOptInst (QReg.of (U × E)) (.readH z_out fun m' _ ↦ m')).post ρ2' oh
            let h := wordOf160 (truncate160 (p.1 + oh.getD 0))
            let digs := digitsOfWord h
            if digs.sum = T then
              let ρ3' := optRetain (cfg.cutPre && isFresh)
                (preSignGoodSet π P roots W_tree u r.1 x_c h) ρ3
              K (some (R_w.toList, digs)) ρ3'
            else
              evalTries (m := m) b cfg A isFresh t₀ π P starts surr W_tree u r w E K rem (c + 1) ρ3

/-- Evaluate a `memoAbort`-wrapped program `x` on `mixR` with lazy `R0` sampling and configurable
orthogonal-projection cuts `cfg`, parameterized by symbolic window length `L` and attempt cap `A`. -/
noncomputable def evalRun (b : Fin (H + 1)) {n m : ℕ} {α : Type} (cfg : RunCfg) (L A : ℕ)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (F : Option α → SlotMemo n →
      SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞) :
    ∀ {B : QReg}
      (_ : QuantumComp LocalSig.instruments (spec (Rpm m) n) (QuantumComp₂.Leaf U (Option α)) B),
      SlotMemo n →
      SubState (QReg.of (B × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞
  | _, .pure ⟨hEq, a⟩, sm, ρ => by
      subst hEq; exact F a sm ρ
  | _, .liftBind (.prim ⟨Ω, nextO, ins⟩) next, sm, ρ =>
      ∑' ω : Ω, evalRun b cfg L A t₀ π P starts surr W_tree F (next ⟨ω⟩) sm
        ((ins.frame (mixR QuantumBridge.X QuantumBridge.Z m m0).D).post ρ ω)
  | _, .liftBind (.query (.direct d) E ℓ) next, sm, ρ =>
      let blk := layerBlock Unit Unit (m := m) π d E ℓ
      evalRun b cfg L A t₀ π P starts surr W_tree F (next ⟨()⟩) sm
        (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments blk).post
          ρ ⟨QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E), ⟨rfl, ()⟩⟩)
  | _, .liftBind (.query (.sign u r) E ℓ) next, sm, ρ =>
      let roots := fun u' ↦ rootVal b (spongePerm t₀ π) (P u') (starts u') (surr u')
      let ρ0 := ((SubInstrument.relabel ℓ).frame (mixR QuantumBridge.X QuantumBridge.Z m m0).D).post ρ ()
      avg fun w : Word ↦
        let ρ0' := optRetain cfg.cutWin (clearWindowSet P roots W_tree u r.1 r.2 L w) ρ0
        evalTries (m := m) b cfg A (decide (sm (u, r.1) = .fresh)) t₀ π P starts surr W_tree u r w E
          (fun res ρ_end ↦
            let ans := res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2
            let sm' := updateSlotMemo sm u r.1 r.2 res
            evalRun b cfg L A t₀ π P starts surr W_tree F (next ⟨ans⟩) sm' ρ_end)
          L 0 ρ0'

@[simp] theorem evalRun_pure (b : Fin (H + 1)) {n m : ℕ} {α : Type} (cfg : RunCfg) (L A : ℕ)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (F : Option α → SlotMemo n →
      SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞)
    (a : Option α) (sm : SlotMemo n)
    (ρ : SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))) :
    evalRun (m := m) b cfg L A t₀ π P starts surr W_tree F
      (QuantumComp.pure (⟨rfl, a⟩ : QuantumComp₂.Leaf U (Option α) U)) sm ρ = F a sm ρ := rfl

@[simp] theorem evalRun_primBind (b : Fin (H + 1)) {n m : ℕ} {α : Type} (cfg : RunCfg) (L A : ℕ)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (F : Option α → SlotMemo n →
      SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞)
    {B : QReg} (o : LocalSig.instruments.Op B)
    (next : (b : LocalSig.instruments.Outcome o) →
      QuantumComp LocalSig.instruments (spec (Rpm m) n) (QuantumComp₂.Leaf U (Option α))
        (LocalSig.instruments.next o b))
    (sm : SlotMemo n)
    (ρ : SubState (QReg.of (B × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))) :
    evalRun b cfg L A t₀ π P starts surr W_tree F (QuantumComp.primBind o next) sm ρ =
      ∑' ω : o.1, evalRun b cfg L A t₀ π P starts surr W_tree F (next ω) sm
        ((o.2.2.frame (mixR QuantumBridge.X QuantumBridge.Z m m0).D).post ρ ω) := by
  rcases o with ⟨Ω, nextO, ins⟩; rfl

@[simp] theorem evalRun_queryBind_direct (b : Fin (H + 1)) {n m : ℕ} {α : Type} (cfg : RunCfg) (L A : ℕ)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (F : Option α → SlotMemo n →
      SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞)
    {B : QReg} (d : Fin m → Bool) (E : QReg)
    (ℓ : B ≃ (spec (Rpm m) n).In (Port.direct d) × E)
    (next : (spec (Rpm m) n).Result (Port.direct d) →
      QuantumComp LocalSig.instruments (spec (Rpm m) n) (QuantumComp₂.Leaf U (Option α))
        (QReg.of ((spec (Rpm m) n).Out (Port.direct d) × E)))
    (sm : SlotMemo n)
    (ρ : SubState (QReg.of (B × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))) :
    evalRun b cfg L A t₀ π P starts surr W_tree F (QuantumComp.queryBind (.direct d) E ℓ next) sm ρ =
      evalRun b cfg L A t₀ π P starts surr W_tree F (next ()) sm
        (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
          (layerBlock Unit Unit (m := m) π d E ℓ)).post
          ρ ⟨QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E), ⟨rfl, ()⟩⟩) := rfl

theorem evalRun_queryBind_sign (b : Fin (H + 1)) {n m : ℕ} {α : Type} (cfg : RunCfg) (L A : ℕ)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (F : Option α → SlotMemo n →
      SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞)
    {B : QReg} (u : Fin n) (r : Req) (E : QReg)
    (ℓ : B ≃ U × E)
    (next : QuantumGame.Resp →
      QuantumComp LocalSig.instruments (spec (Rpm m) n) (QuantumComp₂.Leaf U (Option α))
        (QReg.of (U × E)))
    (sm : SlotMemo n)
    (ρ : SubState (QReg.of (B × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))) :
    evalRun b cfg L A t₀ π P starts surr W_tree F (QuantumComp.queryBind (.sign u r) E ℓ next) sm ρ =
      let roots := fun u' ↦ rootVal b (spongePerm t₀ π) (P u') (starts u') (surr u')
      let ρ0 := ((SubInstrument.relabel ℓ).frame (mixR QuantumBridge.X QuantumBridge.Z m m0).D).post ρ ()
      avg fun w : Word ↦
        let ρ0' := optRetain cfg.cutWin (clearWindowSet P roots W_tree u r.1 r.2 L w) ρ0
        evalTries (m := m) b cfg A (decide (sm (u, r.1) = .fresh)) t₀ π P starts surr W_tree u r w E
          (fun res ρ_end ↦
            let ans := res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2
            let sm' := updateSlotMemo sm u r.1 r.2 res
            evalRun b cfg L A t₀ π P starts surr W_tree F (next ans) sm' ρ_end)
          L 0 ρ0' := rfl

/-- **Involution identity**: averaging `g (f i₀) f` over uniform `f : I → V` when `g` does not
depend on `f i₀` equals averaging over `v : V` and `f : I → V` independently. -/
theorem avg_update_coord {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (i₀ : I) (g : V → (I → V) → ℝ≥0∞)
    (hind : ∀ v f₁ f₂, (∀ i, i ≠ i₀ → f₁ i = f₂ i) → g v f₁ = g v f₂) :
    avg (fun f : I → V ↦ g (f i₀) f) = avg (fun v : V ↦ avg (fun f : I → V ↦ g v f)) := by
  let inv : V × (I → V) ≃ V × (I → V) :=
    { toFun := fun p ↦ (p.2 i₀, Function.update p.2 i₀ p.1)
      invFun := fun p ↦ (p.2 i₀, Function.update p.2 i₀ p.1)
      left_inv := fun ⟨v, f⟩ ↦ Prod.ext (by simp) (by funext i; by_cases h : i = i₀ <;> simp [h])
      right_inv := fun ⟨v, f⟩ ↦ Prod.ext (by simp) (by funext i; by_cases h : i = i₀ <;> simp [h]) }
  have h1 : avg (fun f : I → V ↦ g (f i₀) f) =
      avg (fun p : V × (I → V) ↦ g (p.2 i₀) p.2) := by
    unfold avg
    rw [Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)), Fintype.sum_prod_type]
    have hconst : (∑ _v : V, ∑ f : I → V, g (f i₀) f) = (Fintype.card V : ℝ≥0∞) * ∑ f : I → V, g (f i₀) f := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [show (∑ x : V, ∑ y : I → V, g ((x, y).2 i₀) (x, y).2) = ∑ _v : V, ∑ f : I → V, g (f i₀) f from rfl,
      hconst, mul_comm ((Fintype.card V : ℝ≥0∞)⁻¹), mul_assoc, ← mul_assoc (Fintype.card V : ℝ≥0∞)⁻¹,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_mul]
  have h2 : avg (fun p : V × (I → V) ↦ g (p.2 i₀) p.2) =
      avg (fun p : V × (I → V) ↦ g p.1 p.2) := by
    unfold avg; congr 1
    rw [← Fintype.sum_equiv inv (fun p ↦ g (p.2 i₀) p.2) (fun p ↦ g p.1 p.2)]
    intro ⟨v, f⟩
    dsimp only [inv, Equiv.coe_fn_mk]
    exact hind (f i₀) f (Function.update f i₀ v) fun i hi ↦ (Function.update_of_ne hi v f).symm
  have h3 : avg (fun p : V × (I → V) ↦ g p.1 p.2) =
      avg (fun v : V ↦ avg (fun f : I → V ↦ g v f)) := by
    unfold avg
    rw [Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)), Fintype.sum_prod_type, mul_assoc, Finset.mul_sum]
  exact h1.trans (h2.trans h3)

private theorem mixRandStep_eq_reads {m : ℕ}
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P root : Word) (e : Idx) (msg : Msg) (w : Word) (c : ℕ) :
    mixRandStep (S := Unit) (M' := Unit) (m := m) π P root e.val msg (Spec.toNat w.toList) c =
      let R_w := shiftWord w c
      let x_c := digitsBlock P root e msg R_w
      (mixReadK x_c fun m' _ ↦ m').bind fun ok ↦
        let p := π (x_c, ok.getD 0)
        (mixReadK' p.1 fun m' _ ↦ m').bind fun ok' ↦
          (mixReadH (p.2 + ok'.getD 0) fun m' _ ↦ m').bind fun oh ↦
            let h := wordOf160 (truncate160 (p.1 + oh.getD 0))
            let digs := digitsOfWord h
            (IFreeM.pure ⟨rfl, if digs.sum = T then some (R_w.toList, digs) else none⟩ :
              QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U (Option (Bytes × List ℕ))) := by
  dsimp only [mixRandStep]
  have hRw : be N ((Spec.toNat w.toList + c) % 2 ^ (8 * N)) = (shiftWord w c).toList :=
    (shiftWord_toList w c).symm
  rw [hRw, blocks_digitsInput_eq_singleton]
  set x_c := digitsBlock P root e msg (shiftWord w c)
  have hzeroX : (0 : QuantumBridge.X) + x_c = x_c := zero_add x_c
  change (((((mixReadK (0 + x_c) fun m' _ ↦ m').bind fun ok ↦
      let p := π (0 + x_c, 0 + ok.getD 0)
      (mixReadK' p.1 fun m' _ ↦ m').bind fun ok' ↦
        (mixReadH (p.2 + ok'.getD 0) fun m' _ ↦ m').bind fun oh ↦
          IFreeM.pure ⟨rfl, (p.1 + oh.getD 0, p.2 + ok'.getD 0)⟩).bind
      fun s' ↦ IFreeM.pure ⟨rfl, s'⟩).bind fun s ↦ IFreeM.pure ⟨rfl, s.1⟩).bind fun out ↦
        (IFreeM.pure ⟨rfl, if (digitsOfWord (wordOf160 (truncate160 out))).sum = T
          then some ((shiftWord w c).toList, digitsOfWord (wordOf160 (truncate160 out))) else none⟩ :
          QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U (Option (Bytes × List ℕ)))) = _
  simp only [hzeroX, zero_add]
  simp only [QuantumComp₂.bind]
  rfl

private theorem qcomp_bind_congr_mix {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {m : ℕ} {α β : Type}
    (x : QComp (mixSpec X Z Unit Unit m) U U α)
    {k₁ k₂ : α → QComp (mixSpec X Z Unit Unit m) U U β}
    (h : ∀ a, k₁ a = k₂ a) :
    x.bind k₁ = x.bind k₂ :=
  congrArg (QuantumComp₂.bind x) (funext h)

private theorem mixRandomizerAux_succ {m : ℕ}
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P root : Word) (e : ℕ) (msg : Msg) (R0 attempts c : ℕ) :
    mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π P root e msg R0 (attempts + 1) c =
      (mixRandStep (S := Unit) (M' := Unit) (m := m) π P root e msg R0 c).bind fun res ↦
        match res with
        | some a => (IFreeM.pure ⟨rfl, some a⟩ : QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U (Option (Bytes × List ℕ)))
        | none => mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π P root e msg R0 attempts (c + 1) := by
  unfold mixRandomizerAux
  conv_lhs => rw [mixRetry]
  exact qcomp_bind_congr_mix _ fun res ↦ by cases res <;> rfl

private theorem qcomp_bind_assoc_mix {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {m : ℕ} {α β γ : Type}
    (x : QComp (mixSpec X Z Unit Unit m) U U α)
    (k : α → QComp (mixSpec X Z Unit Unit m) U U β)
    (l : β → QComp (mixSpec X Z Unit Unit m) U U γ) :
    (x.bind k).bind l = x.bind (fun a ↦ (k a).bind l) :=
  FreeM₂.bind_assoc x k l

private theorem qcomp_pure_bind_mix {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {m : ℕ} {α β : Type} (a : α) (k : α → QComp (mixSpec X Z Unit Unit m) U U β) :
    QuantumComp₂.bind (IFreeM.pure (⟨rfl, a⟩ : QuantumComp₂.Leaf U α U)) k = k a := rfl

private theorem run_mixRandomizerAux_eq_evalTries (b : Fin (H + 1)) {n m : ℕ} (A_cap : ℕ) (isFresh : Bool)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (u : Fin n) (r : Req) (w : Word) (E : QReg)
    (K : Option (Bytes × List ℕ) →
      SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) →
      ℝ≥0∞)
    (hK0 : ∀ res (ρ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
      ρ.matrix = 0 → K res ρ = 0)
    (hKadd : ∀ res (ρ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))))
      {ι : Type} [Fintype ι] (σ : ι → SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
      ρ.matrix = ∑ i, (σ i).matrix → K res ρ = ∑ i, K res (σ i)) :
    ∀ (rem c : ℕ) (_hrc : rem + c ≤ A_cap)
      (ρ : SubState (QReg.of (QReg.of (U × E) × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
      (∑' res : Option (Bytes × List ℕ),
        K res (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
          (frameComp E (mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π (P u)
            (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)) r.1.val r.2
            (Spec.toNat w.toList) (A_cap - c) c))).post
          ρ ⟨QReg.of (U × E), ⟨rfl, res⟩⟩)) =
      evalTries (m := m) b cfgUncut A_cap isFresh t₀ π P starts surr W_tree u r w E K rem c ρ
  | 0, c, _, ρ => by simp [evalTries, cfgUncut]
  | rem + 1, c, _, ρ => by
      let root := rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)
      let R_w := shiftWord w c
      let x_c := digitsBlock (P u) root r.1 r.2 R_w
      have hatt : A_cap - c = (A_cap - (c + 1)) + 1 := by omega
      have hrec : mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π (P u) root r.1.val r.2
          (Spec.toNat w.toList) (A_cap - c) c =
        (mixReadK x_c fun m' _ ↦ m').bind fun ok ↦
          let p := π (x_c, ok.getD 0)
          (mixReadK' p.1 fun m' _ ↦ m').bind fun ok' ↦
            (mixReadH (p.2 + ok'.getD 0) fun m' _ ↦ m').bind fun oh ↦
              let h := wordOf160 (truncate160 (p.1 + oh.getD 0))
              let digs := digitsOfWord h
              if digs.sum = T then
                (IFreeM.pure ⟨rfl, some (R_w.toList, digs)⟩ :
                  QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U (Option (Bytes × List ℕ)))
              else mixRandomizerAux π (P u) root r.1.val r.2 (Spec.toNat w.toList)
                (A_cap - (c + 1)) (c + 1) := by
        rw [hatt, mixRandomizerAux_succ, mixRandStep_eq_reads π (P u) root r.1 r.2 w c]
        rw [qcomp_bind_assoc_mix]
        refine qcomp_bind_congr_mix _ fun ok ↦ ?_
        rw [qcomp_bind_assoc_mix]
        refine qcomp_bind_congr_mix _ fun ok' ↦ ?_
        have hstep3 :
            QuantumComp₂.bind
              (QuantumComp₂.bind (mixReadH ((π (x_c, ok.getD 0)).2 + ok'.getD 0) fun m' _ ↦ m')
                (fun oh : Option QuantumBridge.X ↦
                  let h := wordOf160 (truncate160 ((π (x_c, ok.getD 0)).1 + oh.getD 0))
                  let digs := digitsOfWord h
                  (IFreeM.pure ⟨rfl, if digs.sum = T then some (R_w.toList, digs) else none⟩ :
                    QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U (Option (Bytes × List ℕ)))))
              (fun res ↦ match res with
                | some a => (IFreeM.pure ⟨rfl, some a⟩ :
                    QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U (Option (Bytes × List ℕ)))
                | none => mixRandomizerAux π (P u) root r.1.val r.2 (Spec.toNat w.toList)
                    (A_cap - (c + 1)) (c + 1)) =
            QuantumComp₂.bind (mixReadH ((π (x_c, ok.getD 0)).2 + ok'.getD 0) fun m' _ ↦ m')
              (fun oh ↦
                let h := wordOf160 (truncate160 ((π (x_c, ok.getD 0)).1 + oh.getD 0))
                let digs := digitsOfWord h
                if digs.sum = T then
                  (IFreeM.pure ⟨rfl, some (R_w.toList, digs)⟩ :
                    QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U (Option (Bytes × List ℕ)))
                else mixRandomizerAux π (P u) root r.1.val r.2 (Spec.toNat w.toList)
                  (A_cap - (c + 1)) (c + 1)) := by
          refine (qcomp_bind_assoc_mix (mixReadH ((π (x_c, ok.getD 0)).2 + ok'.getD 0) fun m' _ ↦ m')
            (fun oh : Option QuantumBridge.X ↦
              let h := wordOf160 (truncate160 ((π (x_c, ok.getD 0)).1 + oh.getD 0))
              let digs := digitsOfWord h
              (IFreeM.pure ⟨rfl, if digs.sum = T then some (R_w.toList, digs) else none⟩ :
                QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U (Option (Bytes × List ℕ))))
            _).trans ?_
          refine qcomp_bind_congr_mix _ fun oh ↦ ?_
          rw [qcomp_pure_bind_mix]
          by_cases hsum : (digitsOfWord (wordOf160 (truncate160 ((π (x_c, ok.getD 0)).1 + oh.getD 0)))).sum = T
          · simp only [hsum, ↓reduceIte]; rfl
          · simp only [hsum, ↓reduceIte]
        exact hstep3
      rw [hrec, tsum_post_frameComp_bind E _ _ K hKadd ρ]
      rw [evalTries]
      simp only [cfgUncut, optRetain, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_congr rfl fun ok _ ↦ ?_
      rw [post_frameComp_mixReadK, tsum_post_frameComp_bind E _ _ K hKadd _]
      refine Finset.sum_congr rfl fun ok' _ ↦ ?_
      rw [post_frameComp_mixReadK', tsum_post_frameComp_bind E _ _ K hKadd _]
      refine Finset.sum_congr rfl fun oh _ ↦ ?_
      rw [post_frameComp_mixReadH]
      dsimp only [x_c, R_w, root]
      by_cases hsum : (digitsOfWord (wordOf160 (truncate160
          ((π (digitsBlock (P u) (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)) r.1 r.2 (shiftWord w c),
            ok.getD 0)).1 + oh.getD 0)))).sum = T
      · simp only [hsum, ↓reduceIte]
        exact tsum_post_frameComp_pure E _ K hK0 _
      · simp only [hsum, ↓reduceIte]
        exact run_mixRandomizerAux_eq_evalTries b A_cap isFresh t₀ π P starts surr W_tree u r w E K hK0 hKadd
          rem (c + 1) (by omega) _

/-- **Exact lazy-`R0` equivalence**: averaging `compileMixAux (signBlockOf b ... A_cap ... (R0 (u, r.1, r.2)))`
over uniform `R0 : Fin n × Idx × Msg → Word` on `mixR` equals `evalRun b cfgUncut L A_cap` on any fresh-sign
program whenever `L ≤ A_cap`! -/
theorem avg_R0_mixR_eq_evalRun_uncut (b : Fin (H + 1)) {n m : ℕ} {α : Type} (L A_cap : ℕ) (hLA : L ≤ A_cap)
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z)
    (F : Option α → SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))) → ℝ≥0∞)
    (hF0 : ∀ a (ρ : SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
      ρ.matrix = 0 → F a ρ = 0)
    (hFadd : ∀ a (ρ : SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))))
      {ι : Type} [Fintype ι] (σ : ι → SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
      ρ.matrix = ∑ i, (σ i).matrix → F a ρ = ∑ i, F a (σ i))
    (hFtsum : ∀ a (ρ : SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0))))
      {ι : Type} (σ : ι → SubState (QReg.of (U × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
      Summable (fun i ↦ (σ i).matrix) →
      (∀ p q, ρ.matrix p q = ∑' i, (σ i).matrix p q) → F a ρ = ∑' i, F a (σ i)) :
    ∀ {B : QReg}
      (x : QuantumComp LocalSig.instruments.{0} (spec (Rpm m) n) (QuantumComp₂.Leaf U (Option α)) B)
      (seen : Set (Fin n × Idx × Msg)) (_ : FreshSigns x seen) (sm : SlotMemo n)
      (ρ : SubState (QReg.of (B × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))),
      avg (fun R0 : Fin n × Idx × Msg → Word ↦
        ∑' a : Option α,
          F a (((mixR QuantumBridge.X QuantumBridge.Z m m0).run .instruments
            (compileMixAux (S := Unit) (M' := Unit) π
              (fun u r ↦ signBlockOf (m := m) b t₀ π P starts surr A_cap u r (R0 (u, r.1, r.2))) x)).post
            ρ ⟨U, ⟨rfl, a⟩⟩)) =
      evalRun (m := m) b cfgUncut L A_cap t₀ π P starts surr W_tree (fun a _ σ ↦ F a σ) x sm ρ
  | B, x, seen, hfresh, sm, ρ => by
      let R := mixR QuantumBridge.X QuantumBridge.Z m m0
      let sb (R0 : Fin n × Idx × Msg → Word) (u : Fin n) (r : Req) :
          QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U QuantumGame.Resp :=
        signBlockOf (m := m) b t₀ π P starts surr A_cap u r (R0 (u, r.1, r.2))
      let runOf (R0 : Fin n × Idx × Msg → Word) {B : QReg}
          (y : QuantumComp LocalSig.instruments.{0} (spec (Rpm m) n) (QuantumComp₂.Leaf U (Option α)) B)
          (σ : SubState (QReg.of (B × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))) : ℝ≥0∞ :=
        ∑' a : Option α,
          F a ((R.run LocalSig.Interp.instruments.{0}
            (compileMixAux (S := Unit) (M' := Unit) π (sb R0) y)).post
            σ ⟨U, ⟨rfl, a⟩⟩)
      have hind_R0 : ∀ {B : QReg}
          (y : QuantumComp LocalSig.instruments.{0} (spec (Rpm m) n) (QuantumComp₂.Leaf U (Option α)) B)
          (S : Set (Fin n × Idx × Msg)), FreshSigns y S →
          ∀ (R0₁ R0₂ : Fin n × Idx × Msg → Word), (∀ k, k ∉ S → R0₁ k = R0₂ k) →
            compileMixAux (S := Unit) (M' := Unit) π (sb R0₁) y =
            compileMixAux (S := Unit) (M' := Unit) π (sb R0₂) y := by
        intro B y S hfy R0₁ R0₂ heq
        induction y using QuantumComp.inductionOn generalizing S with
        | pure B v => rfl
        | primBind B o k ih =>
            have h1 : compileMixAux (S := Unit) (M' := Unit) π (sb R0₁) (QuantumComp.primBind o k) =
                QuantumComp.primBind o fun b' ↦ compileMixAux (S := Unit) (M' := Unit) π (sb R0₁) (k b') := rfl
            have h2 : compileMixAux (S := Unit) (M' := Unit) π (sb R0₂) (QuantumComp.primBind o k) =
                QuantumComp.primBind o fun b' ↦ compileMixAux (S := Unit) (M' := Unit) π (sb R0₂) (k b') := rfl
            rw [h1, h2]
            congr 1; funext b'
            exact ih b' S (hfy ⟨b'⟩) heq
        | queryBind B i E ℓ k ih =>
            cases i with
            | direct d =>
                change QuantumComp.bind (layerBlock Unit Unit π d E ℓ) _ =
                  QuantumComp.bind (layerBlock Unit Unit π d E ℓ) _
                congr 1; funext u l
                rcases l with ⟨hEq, _⟩; subst hEq
                exact ih () S (hfy ⟨()⟩) heq
            | sign u r =>
                change QuantumComp.bind (frameBlock (sb R0₁ u r) E ℓ) _ =
                  QuantumComp.bind (frameBlock (sb R0₂ u r) E ℓ) _
                have hnot : (u, r.1, r.2) ∉ S := hfy.1
                have hsb_eq : sb R0₁ u r = sb R0₂ u r := by
                  dsimp only [sb]; rw [heq (u, r.1, r.2) hnot]
                rw [hsb_eq]
                congr 1; funext u' l
                rcases l with ⟨hEq, ans⟩; subst hEq
                exact ih ans (insert (u, r.1, r.2) S) (hfy.2 ⟨ans⟩) fun k' hk' ↦
                  heq k' fun hm ↦ hk' (Set.mem_insert_of_mem _ hm)
      induction x using QuantumComp.inductionOn generalizing seen sm with
      | pure A v =>
          rcases v with ⟨hEq, a₀⟩
          subst hEq
          have hpt (R0 : Fin n × Idx × Msg → Word) :
              runOf R0 (QuantumComp.pure (L := LocalSig.instruments.{0}) (X := QuantumComp₂.Leaf U (Option α)) ⟨rfl, a₀⟩) ρ = F a₀ ρ := by
            dsimp only [runOf, compileMixAux]
            rw [tsum_eq_single a₀]
            · congr 1; apply SubState.ext
              change ((R.run LocalSig.Interp.instruments.{0}
                (QuantumComp.pure (L := LocalSig.instruments.{0}) (X := QuantumComp₂.Leaf U (Option α)) ⟨rfl, a₀⟩)).branch
                ⟨U, ⟨rfl, a₀⟩⟩ ρ.matrix) = ρ.matrix
              erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_self]; rfl
            · intro a ha
              refine hF0 a _ ?_
              change ((R.run LocalSig.Interp.instruments.{0}
                (QuantumComp.pure (L := LocalSig.instruments.{0}) (X := QuantumComp₂.Leaf U (Option α)) ⟨rfl, a₀⟩)).branch
                ⟨U, ⟨rfl, a⟩⟩ ρ.matrix) = 0
              erw [QuantumRuntime.run_pure]
              have hne : (⟨U, ⟨rfl, a⟩⟩ : Σ u, QuantumComp₂.Leaf U (Option α) u) ≠ ⟨U, ⟨rfl, a₀⟩⟩ :=
                fun h ↦ ha (by cases h; rfl)
              rw [DSubInstrument.branch_ret_of_ne _ hne]; rfl
          change avg (fun R0 ↦ runOf R0 (QuantumComp.pure (L := LocalSig.instruments.{0}) (X := QuantumComp₂.Leaf U (Option α)) ⟨rfl, a₀⟩) ρ) = _
          rw [evalRun_pure, avg_congr hpt, avg_const]
      | primBind A o next ih =>
          rcases o with ⟨Ω, nextO, ins⟩
          have hpt (R0 : Fin n × Idx × Msg → Word) :
              runOf R0 (QuantumComp.primBind (L := LocalSig.instruments.{0}) ⟨Ω, nextO, ins⟩ next) ρ =
                ∑' ω : Ω, runOf R0 (next ω) ((ins.frame R.D).post ρ ω) := by
            dsimp only [runOf, compileMixAux]
            have hbr (a : Option α) :
                F a ((R.run LocalSig.Interp.instruments.{0} (QuantumComp.primBind (L := LocalSig.instruments.{0}) ⟨Ω, nextO, ins⟩
                  fun ω ↦ compileMixAux (S := Unit) (M' := Unit) π (sb R0) (next ω))).post ρ ⟨U, ⟨rfl, a⟩⟩) =
                ∑' ω : Ω, F a ((R.run LocalSig.Interp.instruments.{0} (compileMixAux (S := Unit) (M' := Unit) π (sb R0) (next ω))).post
                  ((ins.frame R.D).post ρ ω) ⟨U, ⟨rfl, a⟩⟩) := by
              have hsum := ((ins.frame R.D).isCPTNIFamily.comp_eval
                (fun ω ↦ (R.run .instruments (compileMixAux (S := Unit) (M' := Unit) π (sb R0) (next ω))).isCPTNIFamily)
                ⟨U, ⟨rfl, a⟩⟩).summable_apply ρ.matrix
              refine hFtsum a _ _ hsum fun p q ↦ ?_
              change ((R.run LocalSig.Interp.instruments.{0} (QuantumComp.primBind (L := LocalSig.instruments.{0}) ⟨Ω, nextO, ins⟩
                fun ω ↦ compileMixAux (S := Unit) (M' := Unit) π (sb R0) (next ω))).branch ⟨U, ⟨rfl, a⟩⟩ ρ.matrix) p q = _
              erw [QuantumRuntime.run_primBind, DSubInstrument.branch_bind_apply]
              exact ((Pi.hasSum.mp (Pi.hasSum.mp hsum.hasSum p)) q).tsum_eq.symm
            exact (tsum_congr hbr).trans tsum_comm
          change avg (fun R0 ↦ runOf R0 _ ρ) = _
          rw [avg_congr hpt, evalRun_primBind, avg_tsum]
          exact tsum_congr fun ω ↦ ih ω seen (hfresh ⟨ω⟩) sm _
      | queryBind A i E ℓ next ih =>
          cases i with
          | direct d =>
              have hpt (R0 : Fin n × Idx × Msg → Word) :
                  runOf R0 (QuantumComp.queryBind (.direct d) E ℓ next) ρ =
                    runOf R0 (next ()) (((R.run .instruments (layerBlock Unit Unit (m := m) π d E ℓ)).post
                      ρ ⟨QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E), ⟨rfl, ()⟩⟩)) := by
                dsimp only [runOf, compileMixAux]
                refine tsum_congr fun a ↦ congrArg (F a) ?_
                exact post_run_qcomp_bind_unit (layerBlock Unit Unit (m := m) π d E ℓ)
                  (compileMixAux (S := Unit) (M' := Unit) π (sb R0) (next ())) ρ ⟨U, ⟨rfl, a⟩⟩
              change avg (fun R0 ↦ runOf R0 _ ρ) = _
              rw [avg_congr hpt, evalRun_queryBind_direct]
              exact ih () seen (hfresh ⟨()⟩) sm _
          | sign u r =>
              let root := rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)
              let ρ0 := ((SubInstrument.relabel ℓ).frame R.D).post ρ ()
              have hpt (R0 : Fin n × Idx × Msg → Word) :
                  runOf R0 (QuantumComp.queryBind (.sign u r) E ℓ next) ρ =
                    ∑' res : Option (Bytes × List ℕ),
                      let ans := res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2
                      runOf R0 (next ans)
                        ((R.run .instruments (frameComp E
                          (mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π (P u) root
                            r.1.val r.2 (Spec.toNat (R0 (u, r.1, r.2)).toList) A_cap 0))).post
                          ρ0 ⟨QReg.of (U × E), ⟨rfl, res⟩⟩) := by
                dsimp only [runOf, compileMixAux]
                have hbr (a : Option α) :
                    F a ((R.run .instruments (QuantumComp.bind
                      (frameBlock (sb R0 u r) E ℓ)
                      fun _ l ↦ by obtain ⟨hEq, ans⟩ := l; subst hEq; exact compileMixAux (S := Unit) (M' := Unit) π (sb R0) (next ans))).post
                      ρ (⟨U, ⟨rfl, a⟩⟩ : Σ u, QuantumComp₂.Leaf U (Option α) u)) =
                    ∑' res : Option (Bytes × List ℕ),
                      let ans := res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2
                      F a ((R.run .instruments (compileMixAux (S := Unit) (M' := Unit) π (sb R0) (next ans))).post
                        ((R.run .instruments (frameComp E
                          (mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π (P u) root
                            r.1.val r.2 (Spec.toNat (R0 (u, r.1, r.2)).toList) A_cap 0))).post
                          ρ0 ⟨QReg.of (U × E), ⟨rfl, res⟩⟩) (⟨U, ⟨rfl, a⟩⟩ : Σ u, QuantumComp₂.Leaf U (Option α) u)) := by
                  let mr := mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π (P u) root
                    r.1.val r.2 (Spec.toNat (R0 (u, r.1, r.2)).toList) A_cap 0
                  let f_asm : Option (Bytes × List ℕ) → QuantumGame.Resp :=
                    fun res ↦ res.map fun pp ↦ assembleSig b t₀ π P starts surr u r.1 pp.1 pp.2
                  let KnextA : (p' : Σ u', QuantumComp₂.Leaf (QReg.of (U × E)) (Option (Bytes × List ℕ)) u') →
                      DSubInstrument (p'.1 × R.D) (Σ u', QuantumComp₂.Leaf U (Option α) u') (fun q' ↦ q'.1 × R.D) :=
                    fun p' ↦ match p' with
                      | ⟨_, ⟨hEq', res⟩⟩ => by subst hEq'; exact R.run .instruments (compileMixAux (S := Unit) (M' := Unit) π (sb R0) (next (f_asm res)))
                  let eA : (Σ u', QuantumComp₂.Leaf (QReg.of (U × E)) (Option (Bytes × List ℕ)) u') ≃ Option (Bytes × List ℕ) :=
                    { toFun := fun p' ↦ p'.2.2
                      invFun := fun res ↦ ⟨QReg.of (U × E), ⟨rfl, res⟩⟩
                      left_inv := fun ⟨_, ⟨hEq', _⟩⟩ ↦ by subst hEq'; rfl
                      right_inv := fun _ ↦ rfl }
                  have hsum_mr := (((R.run .instruments (frameComp E mr)).isCPTNIFamily.comp_eval
                    (fun p' ↦ (KnextA p').isCPTNIFamily) ⟨U, ⟨rfl, a⟩⟩).summable_apply ρ0.matrix).comp_injective eA.symm.injective
                  refine hFtsum a _ _ hsum_mr fun p q ↦ ?_
                  have hsb_def : sb R0 u r = mr.bind fun res ↦
                      (IFreeM.pure ⟨rfl, f_asm res⟩ : QComp (mixSpec QuantumBridge.X QuantumBridge.Z Unit Unit m) U U QuantumGame.Resp) := rfl
                  change ((R.run .instruments (QuantumComp.bind (frameBlock (sb R0 u r) E ℓ)
                    fun _ l ↦ by obtain ⟨hEq, ans⟩ := l; subst hEq; exact compileMixAux (S := Unit) (M' := Unit) π (sb R0) (next ans))).branch
                    (⟨U, ⟨rfl, a⟩⟩ : Σ u, QuantumComp₂.Leaf U (Option α) u) ρ.matrix) p q = _
                  rw [hsb_def]
                  exact branch_run_frameBlock_map_bind ℓ mr f_asm
                    (fun ans ↦ compileMixAux (S := Unit) (M' := Unit) π (sb R0) (next ans))
                    ρ ⟨U, ⟨rfl, a⟩⟩ p q
                exact (tsum_congr hbr).trans tsum_comm
              change avg (fun R0 ↦ runOf R0 _ ρ) = _
              rw [avg_congr hpt, evalRun_queryBind_sign]
              have hinv := avg_update_coord (u, r.1, r.2)
                (fun w (R0 : Fin n × Idx × Msg → Word) ↦
                  ∑' res : Option (Bytes × List ℕ),
                    let ans := res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2
                    runOf R0 (next ans)
                      ((R.run .instruments (frameComp E
                        (mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π (P u) root
                          r.1.val r.2 (Spec.toNat w.toList) A_cap 0))).post
                        ρ0 ⟨QReg.of (U × E), ⟨rfl, res⟩⟩))
                (fun w R0₁ R0₂ hne ↦ tsum_congr fun res ↦ by
                  dsimp only [runOf]
                  rw [hind_R0 (next _) (insert (u, r.1, r.2) seen) (hfresh.2 ⟨_⟩) R0₁ R0₂
                    fun k hk ↦ hne k fun heq ↦ hk (heq ▸ Set.mem_insert _ _)])
              rw [hinv]
              refine avg_congr fun w ↦ ?_
              rw [avg_tsum]
              have hih : ∀ res : Option (Bytes × List ℕ),
                  avg (fun R0 : Fin n × Idx × Msg → Word ↦
                    runOf R0 (next (res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2))
                      ((R.run .instruments (frameComp E
                        (mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π (P u) root
                          r.1.val r.2 (Spec.toNat w.toList) A_cap 0))).post
                        ρ0 ⟨QReg.of (U × E), ⟨rfl, res⟩⟩)) =
                  evalRun (m := m) b cfgUncut L A_cap t₀ π P starts surr W_tree (fun a _ σ ↦ F a σ)
                    (next (res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2))
                    (updateSlotMemo sm u r.1 r.2 res)
                    ((R.run .instruments (frameComp E
                      (mixRandomizerAux (S := Unit) (M' := Unit) (m := m) π (P u) root
                        r.1.val r.2 (Spec.toNat w.toList) A_cap 0))).post
                      ρ0 ⟨QReg.of (U × E), ⟨rfl, res⟩⟩) := fun res ↦
                ih _ (insert (u, r.1, r.2) seen) (hfresh.2 ⟨_⟩) _ _
              simp_rw [hih]
              have hK0 : ∀ res σ, σ.matrix = 0 →
                  evalRun (m := m) b cfgUncut L A_cap t₀ π P starts surr W_tree (fun a _ τ ↦ F a τ)
                    (next (res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2))
                    (updateSlotMemo sm u r.1 r.2 res) σ = 0 := by
                intro res σ hσ0
                rw [← ih _ (insert (u, r.1, r.2) seen) (hfresh.2 ⟨_⟩) _ σ]
                have hzero (R0 : Fin n × Idx × Msg → Word) :
                    runOf R0 (next (res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2)) σ = 0 := by
                  dsimp only [runOf]
                  refine tsum_eq_zero_iff.mpr fun a ↦ hF0 a _ ?_
                  change ((R.run .instruments (compileMixAux (S := Unit) (M' := Unit) π (sb R0)
                    (next (res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2)))).branch
                    ⟨U, ⟨rfl, a⟩⟩ σ.matrix) = 0
                  rw [hσ0]
                  exact map_zero _
                rw [avg_congr hzero, avg_const]
              have hKadd : ∀ res σ {ι : Type} [Fintype ι] (τ : ι → _),
                  σ.matrix = ∑ i, (τ i).matrix →
                  evalRun (m := m) b cfgUncut L A_cap t₀ π P starts surr W_tree (fun a _ τ' ↦ F a τ')
                    (next (res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2))
                    (updateSlotMemo sm u r.1 r.2 res) σ =
                  ∑ i, evalRun (m := m) b cfgUncut L A_cap t₀ π P starts surr W_tree (fun a _ τ' ↦ F a τ')
                    (next (res.map fun p ↦ assembleSig b t₀ π P starts surr u r.1 p.1 p.2))
                    (updateSlotMemo sm u r.1 r.2 res) (τ i) := by
                intro res σ ι _ τ hsum_τ
                rw [← ih _ (insert (u, r.1, r.2) seen) (hfresh.2 ⟨_⟩) _ σ]
                simp_rw [← ih _ (insert (u, r.1, r.2) seen) (hfresh.2 ⟨_⟩) _ (τ _)]
                rw [← avg_finset_sum]
                refine avg_congr fun R0 ↦ ?_
                rw [← tsum_finset_sum_ennreal Finset.univ]
                refine tsum_congr fun a ↦ hFadd a _ (fun i ↦
                  ((R.run .instruments (compileMixAux (S := Unit) (M' := Unit) π (sb R0) (next _))).post (τ i) ⟨U, ⟨rfl, a⟩⟩)) ?_
                change ((R.run .instruments (compileMixAux (S := Unit) (M' := Unit) π (sb R0) (next _))).branch
                  ⟨U, ⟨rfl, a⟩⟩ σ.matrix) = _
                exact (congrArg _ hsum_τ).trans (map_sum _ _ _)
              have htb : L + 0 ≤ A_cap := by omega
              simpa only [Nat.sub_zero, cfgUncut, optRetain, Bool.false_eq_true, ↓reduceIte] using
                run_mixRandomizerAux_eq_evalTries (m := m) b A_cap (decide (sm (u, r.1) = .fresh))
                  t₀ π P starts surr W_tree u r w E _ hK0 hKadd L 0 htb ρ0

end EvalRun

end leanXMSS.QuantumGame.Xmss.WindowCut
