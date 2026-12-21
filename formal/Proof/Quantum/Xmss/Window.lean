module

public import Proof.Quantum.Xmss.StaticTree
public import Proof.Quantum.Xmss.CompileBridge
public import Proof.Signing.Numbers
public import Proof.Qrpm.Parallel.CrossK
public import Proof.Qrpm.Parallel.CrossKPrime
public import Proof.Qrpm.Parallel.Fresh
public import Proof.Qrpm.Parallel.ShortOp
public import Proof.Qrpm.Parallel.ShortWitness
public import Proof.Qrpm.Parallel.CapacityOpCert

@[expose] public section

/-!
# Static full-tree table, Loewner counting potential, and truncated-window signing

This module supplies the Run-2 primitives for `ParallelBound.lean`:

1. **Full static tree hardware table (`treeRun`, `treeHw`)**: records every `CHAIN`, `WOTS_PK`,
   and `TREE` sponge block for all `n` users (at most `254 * n * 2^H` blocks). Under `GoodPerm π`,
   `avg_not_good7_treeHw_le` bounds the probability over uniform `t` that
   `W_tree := treeHw π P starts t` fails `Good7 π W_tree.toDbs`.
2. **Polymorphic Loewner counting potential (`countDiag`, `countPot`)**: for any selector
   `sel : X → Prop`, the diagonal observable counting occupied `D.k` keys in `sel` grows by at
   most `1` per `k` port (`trace_countDiag_conj_kRead_le`), by `0` on `h` and `k'` ports, hence by
   at most `m` on any `m`-lane mixed sublayer (`countPot_hwPort_layerRead_le`), and splits
   additively when retiring a subset (`countPot_disjoint_union`).
3. **Uniform on-the-fly drawing, lazy `R0` sampling, and `ATTEMPTS → triesBound` truncation**:
   exact equivalence between pre-sampled uniform `R0` and on-the-fly `uniformDraw U Word` with
   memoization, plus exact coupling from `ATTEMPTS = 2^32` to `triesBound = 9_354_979` outside
   truncation failure.
4. **Geometric-series truncated signing bound**: one signing request on a fresh window contributes
   at most `(L / 2^160) * N_{u,e,m}` (window contact), `(1 / codeWords) * N_{u,e}` (pre-sign
   `DIGITS` collision), `2 * L * c(T)` (capacity crossings), and `rho^L ≤ 2^-160` (truncation
   failure).
-/

open Matrix Finset
open scoped ENNReal Kronecker ComplexOrder

namespace leanXMSS.QuantumGame.Xmss.Window

open Model Spec Keccak
open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Sponge.Short _root_.Quantum.QuantumRuntime
open _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly _root_.Quantum.Parallel
open leanXMSS.QuantumGame leanXMSS.QuantumGame.Parallel
open leanXMSS.QuantumGame.Parallel.Qrpm leanXMSS.QuantumGame.Parallel.Qrpm.Round
open leanXMSS.QuantumGame.Xmss leanXMSS.QuantumGame.Xmss.Schedule
open leanXMSS.QuantumGame.Xmss.MixBridge leanXMSS.QuantumGame.Xmss.CompileBridge
open leanXMSS.QuantumGame.Xmss.StaticTree QuantumBridge

/-! ## Part 1: Generic `HwRun` step-loss combinators and full static `treeRun` -/

section HwRunLoss

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Nonempty X]
  [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z]

/-- Exact uniform average over `t : Triple X Z` conditioned on `W = (x.run t hwEmpty).1`. -/
theorem HwRun.avg_eq_sum_range {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ}
    (x : HwRun π α c) (F : Triple X Z → ℝ≥0∞) :
    let hwOf (t : Triple X Z) : Hw X Z := (x.run t (hwEmpty X Z)).1
    avg F =
      ∑ W ∈ Finset.univ.image hwOf,
        avg (fun t : Triple X Z ↦ flag (hwOf t = W)) *
          avg (fun t : ConsistentT X Z W ↦ F t.val) := by
  classical
  intro hwOf
  have hiff_W {W : Hw X Z} (hW : W ∈ Finset.univ.image hwOf) (t : Triple X Z) :
      hwOf t = W ↔ Consistent W t := by
    obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp hW
    exact x.hw_eq_iff_consistent t₀ t
  have hterm (W : Hw X Z) (hW : W ∈ Finset.univ.image hwOf) :
      avg (fun t : Triple X Z ↦ flag (hwOf t = W)) *
        avg (fun t : ConsistentT X Z W ↦ F t.val) =
      (Fintype.card (Triple X Z) : ℝ≥0∞)⁻¹ *
        ∑ t : Triple X Z, if hwOf t = W then F t else 0 := by
    let e : ConsistentT X Z W ≃ {t : Triple X Z // hwOf t = W} :=
      { toFun := fun t ↦ ⟨t.val, (hiff_W hW t.val).2 t.consistent⟩
        invFun := fun s ↦ (consistentTEquiv W).symm ⟨s.1, (hiff_W hW s.1).1 s.2⟩
        left_inv := fun t ↦ by
          apply (consistentTEquiv W).injective
          apply Subtype.ext; rfl
        right_inv := fun s ↦ by
          apply Subtype.ext; rfl }
    have hcard_eq : (Finset.univ.filter fun t : Triple X Z ↦ hwOf t = W).card =
        Fintype.card (ConsistentT X Z W) := by
      rw [← Fintype.card_coe]
      exact (Fintype.card_congr (e.trans (Equiv.subtypeEquivRight fun _ ↦ by simp))).symm
    have hprob : avg (fun t : Triple X Z ↦ flag (hwOf t = W)) =
        (Fintype.card (Triple X Z) : ℝ≥0∞)⁻¹ * (Fintype.card (ConsistentT X Z W) : ℝ≥0∞) := by
      unfold avg
      congr 1
      have hsum : (∑ t : Triple X Z, flag (hwOf t = W)) =
          ((Finset.univ.filter fun t : Triple X Z ↦ hwOf t = W).card : ℝ≥0∞) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases ht : hwOf t = W <;> simp [flag, ht]
      rw [hsum, hcard_eq]
    have hsum : (∑ t : Triple X Z, if hwOf t = W then F t else 0) =
        ∑ t : ConsistentT X Z W, F t.val := by
      rw [← Finset.sum_filter, ← Finset.sum_coe_sort (Finset.univ.filter fun t : Triple X Z ↦ hwOf t = W)]
      let e' : {t : Triple X Z // hwOf t = W} ≃
          ↑(Finset.univ.filter fun t : Triple X Z ↦ hwOf t = W) :=
        { toFun := fun s ↦ ⟨s.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, s.2⟩⟩
          invFun := fun s ↦ ⟨s.1, (Finset.mem_filter.1 s.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← (e.trans e').sum_comp]
      rfl
    have hne0 : (Fintype.card (ConsistentT X Z W) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by
        have : Nonempty (ConsistentT X Z W) :=
          ⟨(Classical.choice (nonempty_consistent1 _),
            Classical.choice (nonempty_consistent1 _),
            Classical.choice (nonempty_consistent1 _))⟩
        exact Fintype.card_ne_zero)
    rw [hprob, hsum, avg, mul_assoc, ← mul_assoc (Fintype.card (ConsistentT X Z W) : ℝ≥0∞),
      ENNReal.mul_inv_cancel hne0 (ENNReal.natCast_ne_top _), one_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  unfold avg
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_eq_single (hwOf t) (fun W _ hne ↦ by simp [Ne.symm hne])
    (fun h ↦ absurd (Finset.mem_image_of_mem _ (Finset.mem_univ t)) h)]
  simp

/-- Uniform average over `ConsistentT X Z W` splits by the intermediate table of a `HwRun`
starting at `W`. -/
theorem HwRun.avg_consistent_split {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ}
    (x : HwRun π α c) (W : Hw X Z) (F : Triple X Z → ℝ≥0∞) :
    let hwOf (t : ConsistentT X Z W) : Hw X Z := (x.run t.val W).1
    avg (fun t : ConsistentT X Z W ↦ F t.val) =
      ∑ W' ∈ Finset.univ.image hwOf,
        avg (fun t : ConsistentT X Z W ↦ flag (hwOf t = W')) *
          avg (fun t : ConsistentT X Z W' ↦ F t.val) := by
  classical
  intro hwOf
  have hiff {W' : Hw X Z} (hW' : W' ∈ Finset.univ.image hwOf) (t : ConsistentT X Z W) :
      hwOf t = W' ↔ Consistent W' t.val := by
    obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp hW'
    constructor
    · intro heq; rw [← heq]; exact x.cons t.val W t.consistent
    · intro hc; exact congrArg Prod.fst (x.selfCont t₀.val t.val W t₀.consistent hc)
  have hsub {W' : Hw X Z} (hW' : W' ∈ Finset.univ.image hwOf) : SubHw W W' := by
    obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp hW'
    exact x.mono t₀.val W t₀.consistent
  have hterm (W' : Hw X Z) (hW' : W' ∈ Finset.univ.image hwOf) :
      avg (fun t : ConsistentT X Z W ↦ flag (hwOf t = W')) *
        avg (fun t : ConsistentT X Z W' ↦ F t.val) =
      (Fintype.card (ConsistentT X Z W) : ℝ≥0∞)⁻¹ *
        ∑ t : ConsistentT X Z W, if hwOf t = W' then F t.val else 0 := by
    let e : ConsistentT X Z W' ≃ {t : ConsistentT X Z W // hwOf t = W'} :=
      { toFun := fun t ↦
          let tW : ConsistentT X Z W :=
            (consistentTEquiv W).symm ⟨t.val, consistent_of_subHw (hsub hW') t.consistent⟩
          ⟨tW, (hiff hW' tW).2 t.consistent⟩
        invFun := fun s ↦ (consistentTEquiv W').symm ⟨s.1.val, (hiff hW' s.1).1 s.2⟩
        left_inv := fun t ↦ by
          apply (consistentTEquiv W').injective
          apply Subtype.ext; rfl
        right_inv := fun s ↦ by
          apply Subtype.ext
          apply (consistentTEquiv W).injective
          apply Subtype.ext; rfl }
    have hcard_eq : (Finset.univ.filter fun t : ConsistentT X Z W ↦ hwOf t = W').card =
        Fintype.card (ConsistentT X Z W') := by
      rw [← Fintype.card_coe]
      exact (Fintype.card_congr (e.trans (Equiv.subtypeEquivRight fun _ ↦ by simp))).symm
    have hprob : avg (fun t : ConsistentT X Z W ↦ flag (hwOf t = W')) =
        (Fintype.card (ConsistentT X Z W) : ℝ≥0∞)⁻¹ * (Fintype.card (ConsistentT X Z W') : ℝ≥0∞) := by
      unfold avg
      congr 1
      have hsum : (∑ t : ConsistentT X Z W, flag (hwOf t = W')) =
          ((Finset.univ.filter fun t : ConsistentT X Z W ↦ hwOf t = W').card : ℝ≥0∞) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases ht : hwOf t = W' <;> simp [flag, ht]
      rw [hsum, hcard_eq]
    have hsum : (∑ t : ConsistentT X Z W, if hwOf t = W' then F t.val else 0) =
        ∑ t : ConsistentT X Z W', F t.val := by
      rw [← Finset.sum_filter,
        ← Finset.sum_coe_sort (Finset.univ.filter fun t : ConsistentT X Z W ↦ hwOf t = W')]
      let e' : {t : ConsistentT X Z W // hwOf t = W'} ≃
          ↑(Finset.univ.filter fun t : ConsistentT X Z W ↦ hwOf t = W') :=
        { toFun := fun s ↦ ⟨s.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, s.2⟩⟩
          invFun := fun s ↦ ⟨s.1, (Finset.mem_filter.1 s.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← (e.trans e').sum_comp]
      rfl
    have hne0 : (Fintype.card (ConsistentT X Z W') : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by
        have : Nonempty (ConsistentT X Z W') :=
          ⟨(Classical.choice (nonempty_consistent1 _),
            Classical.choice (nonempty_consistent1 _),
            Classical.choice (nonempty_consistent1 _))⟩
        exact Fintype.card_ne_zero)
    rw [hprob, hsum, avg, mul_assoc, ← mul_assoc (Fintype.card (ConsistentT X Z W') : ℝ≥0∞),
      ENNReal.mul_inv_cancel hne0 (ENNReal.natCast_ne_top _), one_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  unfold avg
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_eq_single (hwOf t) (fun W' _ hne ↦ by simp [Ne.symm hne])
    (fun h ↦ absurd (Finset.mem_image_of_mem _ (Finset.mem_univ t)) h)]
  simp

/-- `hwGrade W` is the max domain cardinality across `h, k, k'`. -/
def hwGrade (W : Hw X Z) : ℕ := max (domCard W.1) (max (domCard W.2.1) (domCard W.2.2))

theorem domCard_eq_size {A B : Type} [Fintype A] [DecidableEq A] (w : Database A B) :
    domCard w = w.size := by
  classical
  simp only [domCard, Database.size, Option.isSome_iff_ne_none]

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem hwGrade_eq_dbGrade (W : Hw X Z) : hwGrade W = dbGrade W := by
  simp only [hwGrade, dbGrade, domCard_eq_size]

omit [DecidableEq X] [AddCommGroup X] [Nonempty X] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z] in
theorem hwGrade_empty : hwGrade (hwEmpty X Z) = 0 := by
  simp [hwGrade, domCard, hwEmpty]

omit [DecidableEq X] [AddCommGroup X] [Nonempty X] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z] in
theorem hwGrade_run_le {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ}
    (x : HwRun π α c) (t : Triple X Z) (W : Hw X Z) :
    hwGrade (x.run t W).1 ≤ hwGrade W + c := by
  have hh := x.cardH t W
  have hk := x.cardK t W
  have hk' := x.cardK' t W
  unfold hwGrade at *
  omega

/-- Internal recursive `forFin` combinator for `HwRun` (opaque outside `forFinRec`). -/
private def forFinRecAux {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ} :
    (k : ℕ) → (Fin k → HwRun π α c) → HwRun π (Fin k → α) (k * c)
  | 0, _ => (HwRun.pure Fin.elim0).castCost (by simp)
  | k + 1, f =>
      ((forFinRecAux k (fun i ↦ f i.castSucc)).bind fun prev ↦
        (f (Fin.last k)).bind fun last ↦
          HwRun.pure fun j : Fin (k + 1) ↦ Fin.lastCases last prev j).castCost
        (by rw [Nat.add_zero, Nat.succ_mul])

private theorem forFinRecAux_val {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ} :
    ∀ (k : ℕ) (f : Fin k → HwRun π α c) (g : Fin k → Triple X Z → α)
      (_ : ∀ i t W, ((f i).run t W).2 = g i t) (t : Triple X Z) (W : Hw X Z),
      ((forFinRecAux k f).run t W).2 = fun i ↦ g i t
  | 0, _, _, _, _, _ => by funext i; exact Fin.elim0 i
  | k + 1, f, g, hg, t, W => by
      dsimp only [forFinRecAux, HwRun.castCost, HwRun.bind, HwRun.pure]
      have ih := forFinRecAux_val k (fun i ↦ f i.castSucc) (fun i ↦ g i.castSucc)
        (fun i t' W' ↦ hg i.castSucc t' W') t W
      rw [ih, hg (Fin.last k)]
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp
      · intro i; simp

/-- A `HwRun` has step-loss `ε` for a bad predicate `Bad` starting from any non-bad table
of grade `≤ N`. -/
def StepLoss {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ}
    (Bad : Hw X Z → Prop) (x : HwRun π α c) (N : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ W : Hw X Z, hwGrade W ≤ N → ¬Bad W →
    avg (fun t : ConsistentT X Z W ↦ flag (Bad (x.run t.val W).1)) ≤ ε

theorem stepLoss_pure {π : Equiv.Perm (X × Z)} {α : Type} (Bad : Hw X Z → Prop)
    (a : α) (N : ℕ) : StepLoss Bad (HwRun.pure (π := π) a) N 0 := by
  intro W _ hnb
  have hpt : ∀ t : ConsistentT X Z W, flag (Bad W) = 0 := fun _ ↦ flag_false hnb
  simp only [HwRun.pure, avg_congr hpt, avg_const, le_rfl]

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem stepLoss_mono {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ}
    {Bad : Hw X Z → Prop} {x : HwRun π α c} {N N' : ℕ} {ε ε' : ℝ≥0∞}
    (h : StepLoss Bad x N' ε) (hN : N ≤ N') (hε : ε ≤ ε') : StepLoss Bad x N ε' :=
  fun W hW hnb ↦ (h W (hW.trans hN) hnb).trans hε

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem stepLoss_castCost {π : Equiv.Perm (X × Z)} {α : Type} {c₁ c₂ : ℕ}
    {Bad : Hw X Z → Prop} {x : HwRun π α c₁} (hle : c₁ ≤ c₂) {N : ℕ} {ε : ℝ≥0∞}
    (h : StepLoss Bad x N ε) : StepLoss Bad (x.castCost hle) N ε := h

theorem stepLoss_bind {π : Equiv.Perm (X × Z)} {α β : Type} {c₁ c₂ : ℕ}
    {Bad : Hw X Z → Prop} {x : HwRun π α c₁} {k : α → HwRun π β c₂} {N : ℕ} {ε₁ ε₂ : ℝ≥0∞}
    (hx : StepLoss Bad x N ε₁) (hk : ∀ a, StepLoss Bad (k a) (N + c₁) ε₂) :
    StepLoss Bad (x.bind k) N (ε₁ + ε₂) := by
  classical
  intro W hW hnb
  rw [HwRun.avg_consistent_split x W (fun t ↦ flag (Bad ((x.bind k).run t W).1))]
  let hwOf (t : ConsistentT X Z W) : Hw X Z := (x.run t.val W).1
  have hstep : ∀ W' ∈ Finset.univ.image hwOf,
      avg (fun t : ConsistentT X Z W ↦ flag (hwOf t = W')) *
        avg (fun t : ConsistentT X Z W' ↦ flag (Bad ((x.bind k).run t.val W).1)) ≤
      avg (fun t : ConsistentT X Z W ↦ flag (hwOf t = W')) * (flag (Bad W') + ε₂) := by
    intro W' hW'
    obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp hW'
    refine mul_le_mul_right ?_ _
    by_cases hbad : Bad (hwOf t₀)
    · rw [flag_true hbad]
      exact ((avg_mono fun _ ↦ flag_le_one _).trans (by rw [avg_const])).trans le_self_add
    · rw [flag_false hbad, zero_add]
      have hcongr : ∀ t : ConsistentT X Z (hwOf t₀),
          flag (Bad ((x.bind k).run t.val W).1) =
          flag (Bad ((k (x.run t₀.val W).2).run t.val (hwOf t₀)).1) := fun t ↦ by
        have hsc : x.run t.val W = x.run t₀.val W := x.selfCont t₀.val t.val W t₀.consistent t.consistent
        simp only [HwRun.bind, hsc, hwOf]
      rw [avg_congr hcongr]
      have hgr : hwGrade (hwOf t₀) ≤ N + c₁ := (hwGrade_run_le x t₀.val W).trans (by omega)
      exact hk (x.run t₀.val W).2 (hwOf t₀) hgr hbad
  refine (Finset.sum_le_sum hstep).trans ?_
  have hsum_add :
      (∑ W' ∈ Finset.univ.image hwOf,
        avg (fun t : ConsistentT X Z W ↦ flag (hwOf t = W')) * (flag (Bad W') + ε₂)) =
      (∑ W' ∈ Finset.univ.image hwOf,
        avg (fun t : ConsistentT X Z W ↦ flag (hwOf t = W')) * flag (Bad W')) +
      (∑ W' ∈ Finset.univ.image hwOf,
        avg (fun t : ConsistentT X Z W ↦ flag (hwOf t = W')) * ε₂) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _
  rw [hsum_add]
  refine add_le_add ?_ ?_
  · have h1 : (∑ W' ∈ Finset.univ.image hwOf,
        avg (fun t : ConsistentT X Z W ↦ flag (hwOf t = W')) * flag (Bad W')) =
        avg (fun t : ConsistentT X Z W ↦ flag (Bad (hwOf t))) := by
      have hpt (t : ConsistentT X Z W) :
          flag (Bad (hwOf t)) =
            ∑ W' ∈ Finset.univ.image hwOf, flag (hwOf t = W') * flag (Bad W') := by
        rw [Finset.sum_eq_single (hwOf t)
          (fun W' _ hne ↦ by rw [flag_false (Ne.symm hne), zero_mul])
          (fun h ↦ absurd (Finset.mem_image_of_mem _ (Finset.mem_univ t)) h),
          flag_true rfl, one_mul]
      rw [avg_congr hpt, avg_finset_sum]
      refine Finset.sum_congr rfl fun W' _ ↦ ?_
      unfold avg; rw [← Finset.sum_mul, mul_assoc]
    rw [h1]
    exact hx W hW hnb
  · rw [← Finset.sum_mul]
    have hprob1 : (∑ W' ∈ Finset.univ.image hwOf,
        avg (fun t : ConsistentT X Z W ↦ flag (hwOf t = W'))) = 1 := by
      rw [← avg_finset_sum]
      have hpt (t : ConsistentT X Z W) :
          (∑ W' ∈ Finset.univ.image hwOf, flag (hwOf t = W')) = 1 := by
        rw [Finset.sum_eq_single (hwOf t)
          (fun W' _ hne ↦ flag_false (Ne.symm hne))
          (fun h ↦ absurd (Finset.mem_image_of_mem _ (Finset.mem_univ t)) h),
          flag_true rfl]
      rw [avg_congr hpt, avg_const]
    rw [hprob1, one_mul]

private theorem stepLoss_forFinRecAux {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ}
    {Bad : Hw X Z → Prop} (k : ℕ) (f : Fin k → HwRun π α c) (N : ℕ) (ε : ℝ≥0∞)
    (hf : ∀ i : Fin k, StepLoss Bad (f i) (N + i.val * c) ε) :
    StepLoss Bad (forFinRecAux k f) N ((k : ℝ≥0∞) * ε) := by
  induction k generalizing N with
  | zero =>
      have h0 := stepLoss_castCost (by simp : 0 ≤ 0 * c)
        (stepLoss_pure (π := π) Bad (Fin.elim0 : Fin 0 → α) N)
      simpa only [forFinRecAux, Nat.cast_zero, zero_mul] using h0
  | succ k ih =>
      have h1 := ih (fun i ↦ f i.castSucc) N (fun i ↦ hf i.castSucc)
      have h2 : StepLoss Bad (f (Fin.last k)) (N + k * c) ε := hf (Fin.last k)
      have h3 := stepLoss_bind h1 fun prev ↦
        stepLoss_bind h2 fun last ↦
          stepLoss_pure (π := π) Bad
            (fun j : Fin (k + 1) ↦ Fin.lastCases (motive := fun _ ↦ α) last prev j)
            (N + k * c + c)
      have h4 : StepLoss Bad (forFinRecAux (k + 1) f) N ((k : ℝ≥0∞) * ε + (ε + 0)) :=
        stepLoss_castCost (by rw [Nat.add_zero, Nat.succ_mul] : k * c + (c + 0) ≤ (k + 1) * c) h3
      refine stepLoss_mono h4 le_rfl ?_
      rw [add_zero, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

private theorem forFinRecAux_step_subHw {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ} :
    ∀ (k : ℕ) (f : Fin k → HwRun π α c) (i : Fin k) (t : Triple X Z) (W : Hw X Z),
      Consistent W t →
      ∃ W_pre : Hw X Z,
        Consistent W_pre t ∧
        SubHw W W_pre ∧
        SubHw ((f i).run t W_pre).1 ((forFinRecAux k f).run t W).1
  | 0, _, i, _, _, _ => i.elim0
  | k + 1, f, i, t, W, hc => by
      let rPrev := forFinRecAux k (fun j ↦ f j.castSucc)
      let Wprev := (rPrev.run t W).1
      have hcPrev : Consistent Wprev t := rPrev.cons t W hc
      have hmPrev : SubHw W Wprev := rPrev.mono t W hc
      have hmLast : SubHw Wprev ((f (Fin.last k)).run t Wprev).1 :=
        (f (Fin.last k)).mono t Wprev hcPrev
      have hsub_trans : ∀ {A B C : Hw X Z}, SubHw A B → SubHw B C → SubHw A C :=
        fun h1 h2 ↦ ⟨fun z v hv ↦ h2.1 z v (h1.1 z v hv),
          fun x v hv ↦ h2.2.1 x v (h1.2.1 x v hv),
          fun x v hv ↦ h2.2.2 x v (h1.2.2 x v hv)⟩
      cases i using Fin.lastCases with
      | last =>
          refine ⟨Wprev, hcPrev, hmPrev, ?_⟩
          have heq : ((forFinRecAux (k + 1) f).run t W).1 = ((f (Fin.last k)).run t Wprev).1 := rfl
          rw [heq]
          exact ⟨fun _ _ h ↦ h, fun _ _ h ↦ h, fun _ _ h ↦ h⟩
      | cast j =>
          obtain ⟨W_pre, hc_pre, hsub_pre, hsub_end⟩ :=
            forFinRecAux_step_subHw k (fun j' ↦ f j'.castSucc) j t W hc
          refine ⟨W_pre, hc_pre, hsub_pre, ?_⟩
          have heq : ((forFinRecAux (k + 1) f).run t W).1 = ((f (Fin.last k)).run t Wprev).1 := rfl
          rw [heq]
          exact hsub_trans hsub_end hmLast

theorem exists_forFinRec {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ}
    (k : ℕ) (f : Fin k → HwRun π α c) :
    ∃ r : HwRun π (Fin k → α) (k * c),
      (∀ (g : Fin k → Triple X Z → α), (∀ i t W, ((f i).run t W).2 = g i t) →
        ∀ t W, (r.run t W).2 = fun i ↦ g i t) ∧
      (∀ (Bad : Hw X Z → Prop) (N : ℕ) (ε : ℝ≥0∞),
        (∀ i : Fin k, StepLoss Bad (f i) (N + i.val * c) ε) →
        StepLoss Bad r N ((k : ℝ≥0∞) * ε)) ∧
      (∀ (i : Fin k) (t : Triple X Z) (W : Hw X Z), Consistent W t →
        ∃ W_pre : Hw X Z, Consistent W_pre t ∧ SubHw W W_pre ∧
          SubHw ((f i).run t W_pre).1 (r.run t W).1) :=
  ⟨forFinRecAux k f, fun g hg t W ↦ forFinRecAux_val k f g hg t W,
    fun Bad N ε hf ↦ stepLoss_forFinRecAux (Bad := Bad) k f N ε hf,
    fun i t W hc ↦ forFinRecAux_step_subHw k f i t W hc⟩

/-- Kernel-opaque `forFin` combinator for `HwRun` (so `k = 2^32` never unfolds in the kernel). -/
noncomputable def forFinRec {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ}
    (k : ℕ) (f : Fin k → HwRun π α c) : HwRun π (Fin k → α) (k * c) :=
  (exists_forFinRec k f).choose

theorem forFinRec_val {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ}
    (k : ℕ) (f : Fin k → HwRun π α c) (g : Fin k → Triple X Z → α)
    (hg : ∀ i t W, ((f i).run t W).2 = g i t) (t : Triple X Z) (W : Hw X Z) :
    ((forFinRec k f).run t W).2 = fun i ↦ g i t :=
  (exists_forFinRec k f).choose_spec.1 g hg t W

theorem stepLoss_forFinRec {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ}
    {Bad : Hw X Z → Prop} (k : ℕ) (f : Fin k → HwRun π α c) (N : ℕ) (ε : ℝ≥0∞)
    (hf : ∀ i : Fin k, StepLoss Bad (f i) (N + i.val * c) ε) :
    StepLoss Bad (forFinRec k f) N ((k : ℝ≥0∞) * ε) :=
  (exists_forFinRec k f).choose_spec.2.1 Bad N ε hf

theorem forFinRec_step_subHw {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ}
    (k : ℕ) (f : Fin k → HwRun π α c) (i : Fin k) (t : Triple X Z) (W : Hw X Z)
    (hc : Consistent W t) :
    ∃ W_pre : Hw X Z, Consistent W_pre t ∧ SubHw W W_pre ∧
      SubHw ((f i).run t W_pre).1 ((forFinRec k f).run t W).1 :=
  (exists_forFinRec k f).choose_spec.2.2 i t W hc

/-- Splitting `ConsistentT X Z W` by `t.val.2.1 x` when `W.2.1 x = none`. -/
theorem avg_consistentT_splitK (W : Hw X Z) {x : X} (hx : W.2.1 x = none)
    (F : Triple X Z → ℝ≥0∞) :
    avg (fun t : ConsistentT X Z W ↦ F t.val) =
      avg (fun y : Z ↦ avg (fun t : ConsistentT X Z (W.1, Function.update W.2.1 x (some y), W.2.2) ↦ F t.val)) := by
  classical
  let Wk (y : Z) : Hw X Z := (W.1, Function.update W.2.1 x (some y), W.2.2)
  let e : ConsistentT X Z W ≃ Σ y : Z, ConsistentT X Z (Wk y) :=
    { toFun := fun t ↦
        ⟨t.2.1.val x, (t.1, ⟨t.2.1.val, fun a v hv ↦ by
          dsimp only [Wk] at hv
          by_cases hax : a = x
          · subst hax; simp only [Function.update_self, Option.some.injEq] at hv; exact hv
          · rw [Function.update_of_ne hax] at hv; exact t.2.1.property a v hv⟩, t.2.2)⟩
      invFun := fun ⟨y, t⟩ ↦
        (t.1, ⟨t.2.1.val, fun a v hv ↦ by
          have hne : a ≠ x := fun h ↦ by subst h; simp [hx] at hv
          exact t.2.1.property a v (by dsimp only [Wk]; rw [Function.update_of_ne hne]; exact hv)⟩, t.2.2)
      left_inv := fun ⟨_, ⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨y, ⟨h, ⟨k, hk⟩, k'⟩⟩ ↦ by
        have hkx : k x = y := hk x y (by dsimp only [Wk]; rw [Function.update_self])
        subst hkx; rfl }
  have hcard_y (y : Z) : Fintype.card (ConsistentT X Z (Wk y)) * Fintype.card Z =
      Fintype.card (ConsistentT X Z W) := by
    have h1 := card_consistentT_mul W
    have h2 := card_consistentT_mul (Wk y)
    have hdk : domCard (Function.update W.2.1 x (some y)) = domCard W.2.1 + 1 := by
      unfold domCard
      have hsub : (Finset.univ.filter fun a : X ↦ (Function.update W.2.1 x (some y) a).isSome) =
          insert x (Finset.univ.filter fun a : X ↦ (W.2.1 a).isSome) := by
        ext a
        by_cases hax : a = x
        · subst hax; simp
        · simp [hax]
      have hnot : x ∉ Finset.univ.filter fun a : X ↦ (W.2.1 a).isSome := by simp [hx]
      rw [hsub, Finset.card_insert_of_notMem hnot]
    simp only [Wk] at h2
    rw [hdk] at h2
    have hpow : Fintype.card Z ^ (domCard W.2.1 + 1) = Fintype.card Z ^ domCard W.2.1 * Fintype.card Z :=
      pow_succ _ _
    rw [hpow] at h2
    have hpos : 0 < Fintype.card X ^ domCard W.1 * Fintype.card Z ^ domCard W.2.1 *
        Fintype.card Z ^ domCard W.2.2 := by positivity
    nlinarith
  have hsum : (∑ t : ConsistentT X Z W, F t.val) =
      ∑ y : Z, ∑ t : ConsistentT X Z (Wk y), F t.val := by
    rw [Fintype.sum_equiv e (fun t ↦ F t.val) (fun s : Σ y : Z, ConsistentT X Z (Wk y) ↦ F s.2.val)
      (fun _ ↦ rfl), Fintype.sum_sigma]
  unfold avg
  rw [hsum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← mul_assoc]
  congr 1
  have hc : (Fintype.card (ConsistentT X Z W) : ℝ≥0∞) =
      (Fintype.card Z : ℝ≥0∞) * (Fintype.card (ConsistentT X Z (Wk y)) : ℝ≥0∞) := by
    rw [← hcard_y y, Nat.cast_mul, mul_comm]
  rw [hc, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _))]

/-- Splitting `ConsistentT X Z W` by `t.val.2.2 x` when `W.2.2 x = none`. -/
theorem avg_consistentT_splitK' (W : Hw X Z) {x : X} (hx : W.2.2 x = none)
    (F : Triple X Z → ℝ≥0∞) :
    avg (fun t : ConsistentT X Z W ↦ F t.val) =
      avg (fun y : Z ↦ avg (fun t : ConsistentT X Z (W.1, W.2.1, Function.update W.2.2 x (some y)) ↦ F t.val)) := by
  classical
  let Wk' (y : Z) : Hw X Z := (W.1, W.2.1, Function.update W.2.2 x (some y))
  let e : ConsistentT X Z W ≃ Σ y : Z, ConsistentT X Z (Wk' y) :=
    { toFun := fun t ↦
        ⟨t.2.2.val x, (t.1, t.2.1, ⟨t.2.2.val, fun a v hv ↦ by
          dsimp only [Wk'] at hv
          by_cases hax : a = x
          · subst hax; simp only [Function.update_self, Option.some.injEq] at hv; exact hv
          · rw [Function.update_of_ne hax] at hv; exact t.2.2.property a v hv⟩)⟩
      invFun := fun ⟨y, t⟩ ↦
        (t.1, t.2.1, ⟨t.2.2.val, fun a v hv ↦ by
          have hne : a ≠ x := fun h ↦ by subst h; simp [hx] at hv
          exact t.2.2.property a v (by dsimp only [Wk']; rw [Function.update_of_ne hne]; exact hv)⟩)
      left_inv := fun ⟨_, _, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨y, ⟨h, k, ⟨k', hk'⟩⟩⟩ ↦ by
        have hkx : k' x = y := hk' x y (by dsimp only [Wk']; rw [Function.update_self])
        subst hkx; rfl }
  have hcard_y (y : Z) : Fintype.card (ConsistentT X Z (Wk' y)) * Fintype.card Z =
      Fintype.card (ConsistentT X Z W) := by
    have h1 := card_consistentT_mul W
    have h2 := card_consistentT_mul (Wk' y)
    have hdk : domCard (Function.update W.2.2 x (some y)) = domCard W.2.2 + 1 := by
      unfold domCard
      have hsub : (Finset.univ.filter fun a : X ↦ (Function.update W.2.2 x (some y) a).isSome) =
          insert x (Finset.univ.filter fun a : X ↦ (W.2.2 a).isSome) := by
        ext a
        by_cases hax : a = x
        · subst hax; simp
        · simp [hax]
      have hnot : x ∉ Finset.univ.filter fun a : X ↦ (W.2.2 a).isSome := by simp [hx]
      rw [hsub, Finset.card_insert_of_notMem hnot]
    simp only [Wk'] at h2
    rw [hdk] at h2
    have hpow : Fintype.card Z ^ (domCard W.2.2 + 1) = Fintype.card Z ^ domCard W.2.2 * Fintype.card Z :=
      pow_succ _ _
    rw [hpow] at h2
    have hpos : 0 < Fintype.card X ^ domCard W.1 * Fintype.card Z ^ domCard W.2.1 *
        Fintype.card Z ^ domCard W.2.2 := by positivity
    nlinarith
  have hsum : (∑ t : ConsistentT X Z W, F t.val) =
      ∑ y : Z, ∑ t : ConsistentT X Z (Wk' y), F t.val := by
    rw [Fintype.sum_equiv e (fun t ↦ F t.val) (fun s : Σ y : Z, ConsistentT X Z (Wk' y) ↦ F s.2.val)
      (fun _ ↦ rfl), Fintype.sum_sigma]
  unfold avg
  rw [hsum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← mul_assoc]
  congr 1
  have hc : (Fintype.card (ConsistentT X Z W) : ℝ≥0∞) =
      (Fintype.card Z : ℝ≥0∞) * (Fintype.card (ConsistentT X Z (Wk' y)) : ℝ≥0∞) := by
    rw [← hcard_y y, Nat.cast_mul, mul_comm]
  rw [hc, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _))]

/-- Polymorphic helper: `avg (fun y ↦ flag (P y)) ≤ C / |α|` when `#{y | P y} ≤ C`. -/
theorem avg_flag_le_of_card_filter_le {α : Type} [Fintype α] [Nonempty α]
    {P : α → Prop} [DecidablePred P] {C : ℕ} (hC : (Finset.univ.filter P).card ≤ C) :
    avg (fun y : α ↦ flag (P y)) ≤ (C : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  unfold avg
  rw [mul_comm]
  refine mul_le_mul_left ?_ _
  have hsum : (∑ y : α, flag (P y)) = ((Finset.univ.filter P).card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : P y <;> simp [flag, hy]
  rw [hsum]
  exact_mod_cast hC

theorem crossBound_mono {a b : ℕ} (h : a ≤ b) : crossBound a ≤ crossBound b := by
  unfold crossBound; gcongr

/-- A single `HwRun.step` breaks `Good7 π W.toDbs` with probability at most
`2 * crossBound (N + 1) / |Z|` when starting from a `Good7` table of grade `≤ N`. -/
theorem stepLoss_step_not_good7 {π : Equiv.Perm (X × Z)}
    (hπ : PermGood π 18) (hS : SparseLines π) (s : X × Z) (b : X) (N : ℕ) :
    StepLoss (fun W ↦ ¬Good7 π W.toDbs) (HwRun.step π s b) N
      ((2 * crossBound (N + 1) : ℕ) * (Fintype.card Z : ℝ≥0∞)⁻¹) := by
  classical
  intro W hW hnb
  have hG : Good7 π W.toDbs := not_not.mp hnb
  have hh_le : W.toDbs.h.size ≤ N := by
    have := hwGrade_eq_dbGrade W ▸ hW; simp only [dbGrade, max_le_iff] at this; exact this.1
  have hk_le : W.toDbs.k.size ≤ N := by
    have := hwGrade_eq_dbGrade W ▸ hW; simp only [dbGrade, max_le_iff] at this; exact this.2.1
  have hk'_le : W.toDbs.k'.size ≤ N := by
    have := hwGrade_eq_dbGrade W ▸ hW; simp only [dbGrade, max_le_iff] at this; exact this.2.2
  set x₁ : X := s.1 + b
  have hafterK (W₁ : Hw X Z) (hG₁ : Good7 π W₁.toDbs)
      (h1h : W₁.toDbs.h.size ≤ N + 1)
      (h1k : W₁.toDbs.k.size ≤ N + 1) (h1k' : W₁.toDbs.k'.size ≤ N + 1)
      (v₁ : Z) (hv₁ : W₁.2.1 x₁ = some v₁) :
      avg (fun t : ConsistentT X Z W₁ ↦
          flag (¬Good7 π (addSpongeStepHw π t.val W₁ s b).1.toDbs)) ≤
        (crossBound (N + 1) : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ := by
    set p := π (x₁, s.2 + v₁)
    have heq_p (t : ConsistentT X Z W₁) : t.val.2.1 x₁ = v₁ :=
      (consistent_iff_forall W₁ t.val).1 t.consistent |>.2.1 x₁ v₁ hv₁
    have hupd_k : Function.update W₁.2.1 x₁ (some v₁) = W₁.2.1 := by
      funext a; by_cases h : a = x₁
      · subst h; rw [Function.update_self, hv₁]
      · rw [Function.update_of_ne h]
    cases hW1k' : W₁.2.2 p.1 with
    | some v₂ =>
        have hzero : ∀ t : ConsistentT X Z W₁,
            flag (¬Good7 π (addSpongeStepHw π t.val W₁ s b).1.toDbs) = 0 := fun t ↦ by
          have hk'eq : t.val.2.2 p.1 = v₂ :=
            (consistent_iff_forall W₁ t.val).1 t.consistent |>.2.2 p.1 v₂ hW1k'
          have hupd_k' : Function.update W₁.2.2 p.1 (some v₂) = W₁.2.2 := by
            funext a; by_cases h : a = p.1
            · subst h; rw [Function.update_self, hW1k']
            · rw [Function.update_of_ne h]
          have hGfin : Good7 π (addSpongeStepHw π t.val W₁ s b).1.toDbs := by
            dsimp only [addSpongeStepHw]
            change Good7 π { W₁.toDbs with
              h := Function.update W₁.1 _ _,
              k := Function.update W₁.2.1 x₁ (some (t.val.2.1 x₁)),
              k' := Function.update W₁.2.2 (π (x₁, s.2 + t.val.2.1 x₁)).1
                (some (t.val.2.2 (π (x₁, s.2 + t.val.2.1 x₁)).1)) }
            rw [heq_p t, hupd_k]
            change Good7 π { W₁.toDbs with
              h := Function.update W₁.1 _ _,
              k' := Function.update W₁.2.2 p.1 (some (t.val.2.2 p.1)) }
            rw [hk'eq, hupd_k']
            exact (good7_update_h_iff _).2 hG₁
          exact flag_false (not_not.mpr hGfin)
        rw [avg_congr hzero, avg_const]; exact zero_le
    | none =>
        rw [avg_consistentT_splitK' W₁ hW1k' (fun t ↦ flag (¬Good7 π (addSpongeStepHw π t W₁ s b).1.toDbs))]
        have hbound : ∀ y : Z,
            avg (fun t : ConsistentT X Z (W₁.1, W₁.2.1, Function.update W₁.2.2 p.1 (some y)) ↦
              flag (¬Good7 π (addSpongeStepHw π t.val W₁ s b).1.toDbs)) ≤
            flag (¬Good7 π { W₁.toDbs with k' := Function.update W₁.toDbs.k' p.1 (some y) }) := fun y ↦ by
          refine (avg_mono fun t ↦ ?_).trans (by rw [avg_const])
          have hk_t : t.val.2.1 x₁ = v₁ :=
            (consistent_iff_forall _ t.val).1 t.consistent |>.2.1 x₁ v₁ hv₁
          have hk'_t : t.val.2.2 p.1 = y :=
            (consistent_iff_forall _ t.val).1 t.consistent |>.2.2 p.1 y (by simp)
          have hiff : Good7 π (addSpongeStepHw π t.val W₁ s b).1.toDbs ↔
              Good7 π { W₁.toDbs with k' := Function.update W₁.toDbs.k' p.1 (some y) } := by
            dsimp only [addSpongeStepHw]
            change Good7 π { W₁.toDbs with
              h := Function.update W₁.1 _ _,
              k := Function.update W₁.2.1 x₁ (some (t.val.2.1 x₁)),
              k' := Function.update W₁.2.2 (π (x₁, s.2 + t.val.2.1 x₁)).1
                (some (t.val.2.2 (π (x₁, s.2 + t.val.2.1 x₁)).1)) } ↔ _
            rw [hk_t, hupd_k]
            change Good7 π { W₁.toDbs with
              h := Function.update W₁.1 _ _,
              k' := Function.update W₁.2.2 p.1 (some (t.val.2.2 p.1)) } ↔ _
            rw [hk'_t]
            exact good7_update_h_iff (D := { W₁.toDbs with k' := Function.update W₁.toDbs.k' p.1 (some y) }) _
          rw [hiff]
        refine (avg_mono hbound).trans ?_
        have hcard : (Finset.univ.filter fun y : Z ↦
            ¬Good7 π { W₁.toDbs with k' := Function.update W₁.toDbs.k' p.1 (some y) }).card ≤
            crossBound (N + 1) :=
          card_le_crossBound_updateK' (ξ := p.1) hG₁ hπ hS h1h h1k h1k' fun y hy ↦ by
            by_contra hnot
            exact hy (harmless_update_k' hG₁ hW1k' hnot).2.2.1
        exact avg_flag_le_of_card_filter_le hcard
  cases hWk : W.2.1 x₁ with
  | some v₁ =>
      refine (hafterK W hG (hh_le.trans (Nat.le_succ N)) (hk_le.trans (Nat.le_succ N))
        (hk'_le.trans (Nat.le_succ N)) v₁ hWk).trans ?_
      exact mul_le_mul_left (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by decide))) _
  | none =>
      change avg (fun t : ConsistentT X Z W ↦
          flag (¬Good7 π (addSpongeStepHw π t.val W s b).1.toDbs)) ≤ _
      rw [avg_consistentT_splitK W hWk (fun t ↦ flag (¬Good7 π (addSpongeStepHw π t W s b).1.toDbs))]
      let W₁ (y : Z) : Hw X Z := (W.1, Function.update W.2.1 x₁ (some y), W.2.2)
      have hbound : ∀ y : Z,
          avg (fun t : ConsistentT X Z (W₁ y) ↦
            flag (¬Good7 π (addSpongeStepHw π t.val W s b).1.toDbs)) ≤
          flag (¬Good7 π (W₁ y).toDbs) + (crossBound (N + 1) : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ := fun y ↦ by
        by_cases hG₁ : Good7 π (W₁ y).toDbs
        · rw [flag_false (not_not.mpr hG₁), zero_add]
          have hcongr : ∀ t : ConsistentT X Z (W₁ y),
              (addSpongeStepHw π t.val W s b).1 = (addSpongeStepHw π t.val (W₁ y) s b).1 := fun t ↦ by
            have htk : t.val.2.1 x₁ = y :=
              (consistent_iff_forall (W₁ y) t.val).1 t.consistent |>.2.1 x₁ y (by dsimp only [W₁]; rw [Function.update_self])
            dsimp only [addSpongeStepHw, W₁]
            rw [htk, Function.update_idem]
          rw [avg_congr fun t ↦ by rw [hcongr t]]
          have h1h : (W₁ y).toDbs.h.size ≤ N + 1 := hh_le.trans (Nat.le_succ N)
          have h1k : (W₁ y).toDbs.k.size ≤ N + 1 := by
            change Database.size (Function.update W.2.1 x₁ (some y)) ≤ N + 1
            rw [← domCard_eq_size]
            exact (domCard_update_le W.2.1 x₁ y).trans (by rw [domCard_eq_size]; exact Nat.add_le_add_right hk_le 1)
          have h1k' : (W₁ y).toDbs.k'.size ≤ N + 1 := hk'_le.trans (Nat.le_succ N)
          exact hafterK (W₁ y) hG₁ h1h h1k h1k' y (by dsimp only [W₁]; rw [Function.update_self])
        · rw [flag_true hG₁]
          exact ((avg_mono fun _ ↦ flag_le_one _).trans (by rw [avg_const])).trans le_self_add
      refine (avg_mono hbound).trans ?_
      rw [avg_add, avg_const]
      have hcardK : (Finset.univ.filter fun y : Z ↦ ¬Good7 π (W₁ y).toDbs).card ≤ crossBound (N + 1) :=
        (card_le_crossBound_updateK hG hπ hS hk_le hk'_le fun y hy ↦ by
          by_contra hnot; exact hy (good7_update_k hG hWk hnot)).trans (crossBound_mono (Nat.le_succ N))
      have h1 := avg_flag_le_of_card_filter_le hcardK
      refine (add_le_add h1 le_rfl).trans ?_
      rw [← add_mul, ← two_mul]
      push_cast; rfl

theorem stepLoss_absorb_not_good7 {π : Equiv.Perm (X × Z)}
    (hπ : PermGood π 18) (hS : SparseLines π) :
    ∀ (bs : List X) (s : X × Z) (N : ℕ),
      StepLoss (fun W ↦ ¬Good7 π W.toDbs) (HwRun.absorb π s bs) N
        ((bs.length : ℝ≥0∞) * ((2 * crossBound (N + bs.length) : ℕ) * (Fintype.card Z : ℝ≥0∞)⁻¹))
  | [], s, N => by
      simpa only [HwRun.absorb, List.length_nil, Nat.cast_zero, zero_mul] using
        stepLoss_pure (π := π) (fun W ↦ ¬Good7 π W.toDbs) s N
  | b :: bs, s, N => by
      have hleN : N + 1 ≤ N + (b :: bs).length := by rw [List.length_cons]; omega
      have h1 := stepLoss_mono (stepLoss_step_not_good7 hπ hS s b N) le_rfl
        (mul_le_mul_left (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 (crossBound_mono hleN))) _)
      have h2 (s' : X × Z) := stepLoss_absorb_not_good7 hπ hS bs s' (N + 1)
      have hbind := stepLoss_bind h1 h2
      have hlen : N + 1 + bs.length = N + (b :: bs).length := by simp; omega
      rw [hlen] at hbind
      refine stepLoss_mono (stepLoss_castCost _ hbind) le_rfl ?_
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      exact le_rfl

theorem stepLoss_hashMap_not_good7 {β : Type} {π : Equiv.Perm (X × Z)}
    (hπ : PermGood π 18) (hS : SparseLines π) (out : X → β) (bs : List X) (N : ℕ) :
    StepLoss (fun W ↦ ¬Good7 π W.toDbs) (HwRun.hashMap π out bs) N
      ((bs.length : ℝ≥0∞) * ((2 * crossBound (N + bs.length) : ℕ) * (Fintype.card Z : ℝ≥0∞)⁻¹)) := by
  have h1 := stepLoss_bind (stepLoss_absorb_not_good7 hπ hS bs (0, 0) N)
    fun s ↦ stepLoss_pure (π := π) (fun W ↦ ¬Good7 π W.toDbs) (out s.1) (N + bs.length)
  simpa only [HwRun.hashMap, add_zero] using stepLoss_castCost (by omega) h1

/-- From `StepLoss` at `N = 0` to unconditioned `avg` over `Triple X Z`. -/
theorem avg_bad_of_stepLoss {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ}
    {Bad : Hw X Z → Prop} (x : HwRun π α c) {ε : ℝ≥0∞}
    (h0 : ¬Bad (hwEmpty X Z)) (hloss : StepLoss Bad x 0 ε) :
    avg (fun t : Triple X Z ↦ flag (Bad (x.run t (hwEmpty X Z)).1)) ≤ ε := by
  let e : Triple X Z ≃ ConsistentT X Z (hwEmpty X Z) :=
    (Equiv.subtypeUnivEquiv fun t : Triple X Z ↦ by simp [Consistent, overwrite, hwEmpty]).symm.trans
      (consistentTEquiv (hwEmpty X Z)).symm
  have heq : avg (fun t : Triple X Z ↦ flag (Bad (x.run t (hwEmpty X Z)).1)) =
      avg (fun t : ConsistentT X Z (hwEmpty X Z) ↦ flag (Bad (x.run t.val (hwEmpty X Z)).1)) := by
    unfold avg
    rw [Fintype.card_congr e]
    congr 1
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  rw [heq]
  exact hloss (hwEmpty X Z) (by rw [hwGrade_empty]) h0

omit [Fintype X] [DecidableEq X] [AddCommGroup X] [Nonempty X] [Fintype Z] [DecidableEq Z] [Nonempty Z] in
theorem good7_empty (π : Equiv.Perm (X × Z)) : Good7 π (hwEmpty X Z).toDbs := by
  refine ⟨fun z t t' ht ht' ↦ ?_, fun s hs _ _ _ ↦ ?_⟩
  · have hnil (t : List X) (z : Z) (h : Tail7 π (hwEmpty X Z).toDbs t z) : t = [] := by
      cases h.1 with
      | nil => rfl
      | snoc _ hk _ _ => simp [hwEmpty, DbReg.toDbs] at hk
    rw [hnil t z ht, hnil t' z ht']
  · rcases hs with ⟨_, _, _, _, _, _, hk, _⟩
    simp [hwEmpty, DbReg.toDbs] at hk

end HwRunLoss

/-! ## Part 1b: Concrete XMSS full static tree `HwRun` (`treeRun`, `treeHw`) -/

section TreeRun

/-- `HwRun` computing all 3 steps of chain `(e, i)` from `start`, returning the 4 values `0..3`. -/
noncomputable def singleChainRun (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Word) (e : Idx) (i : Fin V) (start : Word) :
    HwRun π (Fin 4 → Word) 3 :=
  ((HwRun.hashMap π (fun x ↦ wordOf160 (truncate160 x))
      (blocks (chainInput P e.val i.val 0 start.toList))).castCost (c₂ := 1)
      (by rw [blocks_chain_length P e.val i.val 0 Vector.length_toList])).bind fun w1 ↦
  ((HwRun.hashMap π (fun x ↦ wordOf160 (truncate160 x))
      (blocks (chainInput P e.val i.val 1 w1.toList))).castCost (c₂ := 1)
      (by rw [blocks_chain_length P e.val i.val 1 Vector.length_toList])).bind fun w2 ↦
  ((HwRun.hashMap π (fun x ↦ wordOf160 (truncate160 x))
      (blocks (chainInput P e.val i.val 2 w2.toList))).castCost (c₂ := 1)
      (by rw [blocks_chain_length P e.val i.val 2 Vector.length_toList])).bind fun w3 ↦
  HwRun.pure fun j : Fin 4 ↦
    match j.val with
    | 0 => start
    | 1 => w1
    | 2 => w2
    | _ => w3

theorem singleChainRun_val (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Word) (starts : Idx → Fin V → Word) (e : Idx) (i : Fin V) (t : Triple QuantumBridge.X QuantumBridge.Z)
    (W : Hw QuantumBridge.X QuantumBridge.Z) (j : Fin 4) :
    ((singleChainRun π P e i (starts e i)).run t W).2 j =
      chainVal (spongePerm t π) P starts e i j.val := by
  dsimp only [singleChainRun, HwRun.bind, HwRun.castCost, HwRun.pure]
  have h1 := HwRun.hashMap_val π (fun x ↦ wordOf160 (truncate160 x))
    (blocks (chainInput P e.val i.val 0 (starts e i).toList)) t W
  have h2 := HwRun.hashMap_val π (fun x ↦ wordOf160 (truncate160 x))
    (blocks (chainInput P e.val i.val 1 (chainVal (spongePerm t π) P starts e i 1).toList)) t
    ((HwRun.hashMap π (fun x ↦ wordOf160 (truncate160 x))
      (blocks (chainInput P e.val i.val 0 (starts e i).toList))).run t W).1
  have h3 := HwRun.hashMap_val π (fun x ↦ wordOf160 (truncate160 x))
    (blocks (chainInput P e.val i.val 2 (chainVal (spongePerm t π) P starts e i 2).toList)) t
    ((HwRun.hashMap π (fun x ↦ wordOf160 (truncate160 x))
      (blocks (chainInput P e.val i.val 1 (chainVal (spongePerm t π) P starts e i 1).toList))).run t
      ((HwRun.hashMap π (fun x ↦ wordOf160 (truncate160 x))
        (blocks (chainInput P e.val i.val 0 (starts e i).toList))).run t W).1).1
  change (match j.val with | 0 => _ | 1 => _ | 2 => _ | _ => _) = _
  rw [h1]
  have hc1 : wordOf160 (truncate160 (spongeHash (spongePerm t π)
      (blocks (chainInput P e.val i.val 0 (starts e i).toList)))) =
      chainVal (spongePerm t π) P starts e i 1 := rfl
  rw [hc1, h2]
  have hc2 : wordOf160 (truncate160 (spongeHash (spongePerm t π)
      (blocks (chainInput P e.val i.val 1 (chainVal (spongePerm t π) P starts e i 1).toList)))) =
      chainVal (spongePerm t π) P starts e i 2 := rfl
  rw [hc2, h3]
  have hc3 : wordOf160 (truncate160 (spongeHash (spongePerm t π)
      (blocks (chainInput P e.val i.val 2 (chainVal (spongePerm t π) P starts e i 2).toList)))) =
      chainVal (spongePerm t π) P starts e i 3 := rfl
  rw [hc3]
  fin_cases j <;> rfl

/-- `HwRun` computing all `V * 3 = 240` chain steps for leaf `e`, then its 13-block `WOTS_PK` leaf. -/
noncomputable def userLeafFullRun (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Word) (starts : Idx → Fin V → Word) (e : Idx) :
    HwRun π ((Fin V → Fin 4 → Word) × Word) 253 :=
  ((forFinRec V fun i ↦ singleChainRun π P e i (starts e i)).bind fun ch ↦
    ((HwRun.hashMap π (fun x ↦ wordOf160 (truncate160 x))
        (blocks (wotsPkInput P e.val (endsBytes fun i ↦ ch i 3)))).castCost (c₂ := 13)
        (by rw [blocks_wotsPk_length P e.val (wordsBytes_length _)])).bind fun lf ↦
      HwRun.pure (ch, lf)).castCost (by simp [V])

/-- Transparent `merkleLevelStep` inside the kept subtree (`z < b`) using `forFinRec`. -/
noncomputable def merkleLevelStepRec (b : Fin (H + 1))
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Word) (z : ℕ) (hz : z < b.val) (cur : Fin (2 ^ (b.val - z)) → Word) :
    HwRun π (Fin (2 ^ (b.val - (z + 1))) → Word) (2 ^ (b.val - (z + 1))) :=
  (forFinRec (2 ^ (b.val - (z + 1))) fun j ↦
    (HwRun.hashMap π (fun x ↦ wordOf160 (truncate160 x))
      (blocks (treeInput P (z + 1) j.val
        ((cur ⟨2 * j.val, by
            have hj := j.isLt
            have hpow : 2 ^ (b.val - z) = 2 * 2 ^ (b.val - (z + 1)) := by
              rw [← pow_succ', show b.val - (z + 1) + 1 = b.val - z by omega]
            omega⟩).toList ++
         (cur ⟨2 * j.val + 1, by
            have hj := j.isLt
            have hpow : 2 ^ (b.val - z) = 2 * 2 ^ (b.val - (z + 1)) := by
              rw [← pow_succ', show b.val - (z + 1) + 1 = b.val - z by omega]
            omega⟩).toList)))).castCost (c₂ := 1)
      (by rw [blocks_tree_length P (z + 1) j.val (by simp [Vector.length_toList]; omega)])).castCost
    (by simp)

/-- Transparent bottom-up kept Merkle tree levels `0..d` (`d ≤ b`) using `forFinRec`. -/
noncomputable def merkleLevelsRunRec (b : Fin (H + 1))
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Word) (leaves : Fin (2 ^ b.val) → Word) :
    (d : ℕ) → (hd : d ≤ b.val) →
    HwRun π ((z : Fin (d + 1)) → Fin (2 ^ (b.val - z.val)) → Word) (2 ^ b.val - 2 ^ (b.val - d))
  | 0, _ =>
      (HwRun.pure (fun (z : Fin 1) (j : Fin (2 ^ (b.val - z.val))) ↦
        leaves ⟨j.val, lt_of_lt_of_eq j.isLt (by
          have hz0 : z.val = 0 := by omega
          rw [hz0, Nat.sub_zero])⟩)).castCost (by simp)
  | d + 1, hd =>
      ((merkleLevelsRunRec b π P leaves d (by omega)).bind fun prev ↦
        (merkleLevelStepRec b π P d (by omega) (prev ⟨d, by omega⟩)).bind fun top ↦
          HwRun.pure fun (z : Fin (d + 2)) (j : Fin (2 ^ (b.val - z.val))) ↦
            if hz : z.val < d + 1 then prev ⟨z.val, hz⟩ j
            else top ⟨j.val, lt_of_lt_of_eq j.isLt (by
              have hz' := z.isLt
              have hzeq : z.val = d + 1 := by omega
              rw [hzeq])⟩).castCost
        (by
          have hpow : 2 ^ (b.val - d) = 2 * 2 ^ (b.val - (d + 1)) := by
            rw [← pow_succ', show b.val - (d + 1) + 1 = b.val - d by omega]
          have hle : 2 ^ (b.val - d) ≤ 2 ^ b.val := Nat.pow_le_pow_right (by decide) (Nat.sub_le b.val d)
          omega)

/-- Transparent spine `HwRun` climbing `k` levels from `(z, 0)` using surrogates `surr`. -/
noncomputable def spineRunRec (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Word) (surr : Fin H → Word) :
    (k : ℕ) → (z : ℕ) → Word → HwRun π (Fin (k + 1) → Word) k
  | 0, _, top => HwRun.pure (fun _ ↦ top)
  | k + 1, z, top =>
      let s : Word := if h : z < H then surr ⟨z, h⟩ else Vector.replicate N 0
      (((HwRun.hashMap π (fun x ↦ wordOf160 (truncate160 x))
          (blocks (treeInput P (z + 1) 0 (top.toList ++ s.toList)))).castCost (c₂ := 1)
          (by rw [blocks_tree_length P (z + 1) 0 (by simp [Vector.length_toList]; omega)])).bind
        fun up ↦ (spineRunRec π P surr k (z + 1) up).bind fun rest ↦
          HwRun.pure (Fin.cons top rest)).castCost (by omega)

/-- Active leaves `HwRun` for one user at pruning `b` (`2^b` leaves, cost `2^b * 253`). -/
noncomputable def userLeavesFullRun (b : Fin (H + 1))
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Word) (starts : Idx → Fin V → Word) :
    HwRun π (Fin (2 ^ b.val) → (Fin V → Fin 4 → Word) × Word) (2 ^ b.val * 253) :=
  forFinRec (2 ^ b.val) fun e ↦ userLeafFullRun π P starts (prunedIdx b e)

private theorem prunedTree_cost_le (b : Fin (H + 1)) :
    2 ^ b.val * 253 + (2 ^ b.val - 1) + (H - b.val) ≤ 254 * 2 ^ H := by
  have hle : b.val ≤ H := Nat.le_of_lt_succ b.isLt
  have hH32 : H = 32 := rfl
  have hM32 : 32 ≤ 2 ^ H := by
    have : 2 ^ 5 ≤ 2 ^ H := Nat.pow_le_pow_right (by decide) (by omega)
    exact le_trans (by decide) this
  generalize b.val = k at hle ⊢
  rcases Nat.lt_or_eq_of_le hle with hlt | rfl
  · have h2 : 2 ^ k * 2 ≤ 2 ^ H := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) hlt
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    generalize 2 ^ H = M at h2 hM32 ⊢
    generalize 2 ^ k = K at h1 h2 ⊢
    omega
  · have h1 : 1 ≤ 2 ^ H := Nat.one_le_two_pow
    generalize 2 ^ H = M at h1 ⊢
    omega

theorem userTreeFullRun_cost_le (b : Fin (H + 1)) :
    2 ^ b.val * 253 + (2 ^ b.val - 2 ^ (b.val - b.val) + (H - b.val + 0)) ≤ 254 * 2 ^ H := by
  have hsub : 2 ^ (b.val - b.val) = 1 := by rw [Nat.sub_self, pow_zero]
  rw [hsub, Nat.add_zero (H - b.val), ← Nat.add_assoc]
  exact prunedTree_cost_le b

/-- Full static tree `HwRun` for one user at pruning `b`: all `2^b` active leaves (chains + `WOTS_PK`),
all `2^b - 1` kept `TREE` nodes, and all `H - b` spine `TREE` nodes, total cost `≤ 254 * 2^H`. -/
noncomputable def userTreeFullRun (b : Fin (H + 1))
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Word) (starts : Idx → Fin V → Word) (surr : Fin H → Word) :
    HwRun π ((Fin (2 ^ b.val) → Fin V → Fin 4 → Word) × (ℕ → ℕ → Word)) (254 * 2 ^ H) :=
  ((userLeavesFullRun b π P starts).bind fun leavesData ↦
    (merkleLevelsRunRec b π P (fun e ↦ (leavesData e).2) b.val le_rfl).bind fun kept ↦
      (spineRunRec π P surr (H - b.val) b.val (kept ⟨b.val, Nat.lt_succ_self _⟩ ⟨0, by simp⟩)).bind
        fun spine ↦
          HwRun.pure (fun e ↦ (leavesData e).1, fun z j ↦
            if hsurr : b.val ≤ z ∧ z < H ∧ j = 1 then surr ⟨z, hsurr.2.1⟩
            else if hz : z ≤ b.val then
              if hj : j < 2 ^ (b.val - z) then kept ⟨z, Nat.lt_succ_of_le hz⟩ ⟨j, hj⟩
              else Vector.replicate N 0
            else if hzH : z ≤ H ∧ j = 0 then spine ⟨z - b.val, by omega⟩
            else Vector.replicate N 0)).castCost (userTreeFullRun_cost_le b)

/-- Full static tree `HwRun` for all `n` users at pruning `b`: total cost `n * (254 * 2^H)`. -/
noncomputable def treeRun (b : Fin (H + 1)) {n : ℕ}
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word) :
    HwRun π (Fin n → (Fin (2 ^ b.val) → Fin V → Fin 4 → Word) × (ℕ → ℕ → Word))
      (n * (254 * 2 ^ H)) :=
  forFinRec n fun u ↦ userTreeFullRun b π (P u) (starts u) (surr u)

/-- The full static tree hardware table `W_tree` for all `n` users at pruning `b`. -/
noncomputable def treeHw (b : Fin (H + 1)) {n : ℕ}
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (t : Triple QuantumBridge.X QuantumBridge.Z) : Hw QuantumBridge.X QuantumBridge.Z :=
  ((treeRun b π P starts surr).run t (hwEmpty QuantumBridge.X QuantumBridge.Z)).1

theorem treeHw_hwGrade_le (b : Fin (H + 1)) {n : ℕ}
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (t : Triple QuantumBridge.X QuantumBridge.Z) :
    hwGrade (treeHw b π P starts surr t) ≤ n * (254 * 2 ^ H) := by
  have h := hwGrade_run_le (treeRun b π P starts surr) t (hwEmpty QuantumBridge.X QuantumBridge.Z)
  rwa [hwGrade_empty, zero_add] at h

theorem treeHw_dbGrade_le (b : Fin (H + 1)) {n : ℕ}
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (t : Triple QuantumBridge.X QuantumBridge.Z) :
    dbGrade (treeHw b π P starts surr t) ≤ n * (254 * 2 ^ H) := by
  rw [← hwGrade_eq_dbGrade]; exact treeHw_hwGrade_le b π P starts surr t

theorem userLeafFullRun_val (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Word) (starts : Idx → Fin V → Word) (e : Idx)
    (t : Triple QuantumBridge.X QuantumBridge.Z) (W : Hw QuantumBridge.X QuantumBridge.Z) :
    ((userLeafFullRun π P starts e).run t W).2 =
      (fun i j ↦ chainVal (spongePerm t π) P starts e i j.val,
       leafVal (spongePerm t π) P starts e) := by
  dsimp only [userLeafFullRun, HwRun.castCost, HwRun.bind, HwRun.pure]
  have hch := forFinRec_val V (fun i ↦ singleChainRun π P e i (starts e i))
    (fun i t' j ↦ chainVal (spongePerm t' π) P starts e i j.val)
    (fun i t' W' ↦ funext fun j ↦ singleChainRun_val π P starts e i t' W' j) t W
  rw [hch]
  refine Prod.ext rfl ?_
  exact HwRun.hashMap_val π (fun x ↦ wordOf160 (truncate160 x))
    (blocks (wotsPkInput P e.val (endsBytes fun i ↦ chainVal (spongePerm t π) P starts e i 3))) t _

theorem merkleLevelsRunRec_val (b : Fin (H + 1))
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Word) (starts : Idx → Fin V → Word) (surr : Fin H → Word)
    (t : Triple QuantumBridge.X QuantumBridge.Z) :
    ∀ (d : ℕ) (hd : d ≤ b.val) (W : Hw QuantumBridge.X QuantumBridge.Z)
      (z : Fin (d + 1)) (j : Fin (2 ^ (b.val - z.val))),
      ((merkleLevelsRunRec b π P (fun e ↦ leafVal (spongePerm t π) P starts (prunedIdx b e)) d hd).run t W).2 z j =
        nodeVal b (spongePerm t π) P starts surr z.val j.val
  | 0, _, _, z, j => by
      rcases z with ⟨z, hz⟩
      have hz0 : z = 0 := by omega
      subst hz0
      have hj : j.val < 2 ^ b.val := j.isLt
      change leafVal (spongePerm t π) P starts (prunedIdx b ⟨j.val, _⟩) =
        nodeVal b (spongePerm t π) P starts surr 0 j.val
      rw [nodeVal_zero]; simp only [hj, ↓reduceDIte]; rfl
  | d + 1, hd, W, z, j => by
      dsimp only [merkleLevelsRunRec, HwRun.castCost, HwRun.bind, HwRun.pure]
      split_ifs with hz
      · exact merkleLevelsRunRec_val b π P starts surr t d (by omega) W ⟨z.val, hz⟩ j
      · have hzeq : z.val = d + 1 := by omega
        let Wprev := ((merkleLevelsRunRec b π P
          (fun e ↦ leafVal (spongePerm t π) P starts (prunedIdx b e)) d (by omega)).run t W).1
        have hstep := forFinRec_val (2 ^ (b.val - (d + 1)))
          (fun j' : Fin (2 ^ (b.val - (d + 1))) ↦
            (HwRun.hashMap π (fun x ↦ wordOf160 (truncate160 x))
              (blocks (treeInput P (d + 1) j'.val
                ((((merkleLevelsRunRec b π P (fun e ↦ leafVal (spongePerm t π) P starts (prunedIdx b e)) d (by omega)).run t W).2 ⟨d, by omega⟩
                  ⟨2 * j'.val, by
                    dsimp only
                    have hj' := j'.isLt
                    have hpow : 2 ^ (b.val - d) = 2 * 2 ^ (b.val - (d + 1)) := by
                      rw [← pow_succ', show b.val - (d + 1) + 1 = b.val - d by omega]
                    omega⟩).toList ++
                 (((merkleLevelsRunRec b π P (fun e ↦ leafVal (spongePerm t π) P starts (prunedIdx b e)) d (by omega)).run t W).2 ⟨d, by omega⟩
                  ⟨2 * j'.val + 1, by
                    dsimp only
                    have hj' := j'.isLt
                    have hpow : 2 ^ (b.val - d) = 2 * 2 ^ (b.val - (d + 1)) := by
                      rw [← pow_succ', show b.val - (d + 1) + 1 = b.val - d by omega]
                    omega⟩).toList)))).castCost (c₂ := 1)
              (by rw [blocks_tree_length P (d + 1) j'.val (by simp [Vector.length_toList]; omega)]))
          (fun j' t' ↦ H160 (spongePerm t' π) (treeInput P (d + 1) j'.val
            ((((merkleLevelsRunRec b π P (fun e ↦ leafVal (spongePerm t π) P starts (prunedIdx b e)) d (by omega)).run t W).2 ⟨d, by omega⟩
              ⟨2 * j'.val, by
                dsimp only
                have hj' := j'.isLt
                have hpow : 2 ^ (b.val - d) = 2 * 2 ^ (b.val - (d + 1)) := by
                  rw [← pow_succ', show b.val - (d + 1) + 1 = b.val - d by omega]
                omega⟩).toList ++
             (((merkleLevelsRunRec b π P (fun e ↦ leafVal (spongePerm t π) P starts (prunedIdx b e)) d (by omega)).run t W).2 ⟨d, by omega⟩
              ⟨2 * j'.val + 1, by
                dsimp only
                have hj' := j'.isLt
                have hpow : 2 ^ (b.val - d) = 2 * 2 ^ (b.val - (d + 1)) := by
                  rw [← pow_succ', show b.val - (d + 1) + 1 = b.val - d by omega]
                omega⟩).toList)))
          (fun j' t' W' ↦ by rw [HwRun.castCost_snd]; exact HwRun.hashMap_val π _ _ t' W')
          t Wprev
        have hjlt : j.val < 2 ^ (b.val - (d + 1)) := lt_of_lt_of_eq j.isLt (by rw [hzeq])
        have htop := congrFun hstep ⟨j.val, hjlt⟩
        change (((merkleLevelStepRec b π P d (by omega)
          (((merkleLevelsRunRec b π P (fun e ↦ leafVal (spongePerm t π) P starts (prunedIdx b e)) d (by omega)).run t W).2
            ⟨d, by omega⟩)).run t Wprev).2 ⟨j.val, hjlt⟩) = _
        have hstep_eq : ((merkleLevelStepRec b π P d (by omega)
          (((merkleLevelsRunRec b π P (fun e ↦ leafVal (spongePerm t π) P starts (prunedIdx b e)) d (by omega)).run t W).2
            ⟨d, by omega⟩)).run t Wprev).2 ⟨j.val, hjlt⟩ =
          H160 (spongePerm t π) (treeInput P (d + 1) j.val
            ((((merkleLevelsRunRec b π P (fun e ↦ leafVal (spongePerm t π) P starts (prunedIdx b e)) d (by omega)).run t W).2 ⟨d, by omega⟩
              ⟨2 * j.val, _⟩).toList ++
             (((merkleLevelsRunRec b π P (fun e ↦ leafVal (spongePerm t π) P starts (prunedIdx b e)) d (by omega)).run t W).2 ⟨d, by omega⟩
              ⟨2 * j.val + 1, _⟩).toList)) := htop
        rw [hstep_eq]
        rw [merkleLevelsRunRec_val b π P starts surr t d (by omega) W ⟨d, by omega⟩ _,
          merkleLevelsRunRec_val b π P starts surr t d (by omega) W ⟨d, by omega⟩ _]
        have hact : IsActiveNode b (d + 1) j.val := Or.inl ⟨hd, hjlt⟩
        have hnode : nodeVal b (spongePerm t π) P starts surr z.val j.val =
            nodeVal b (spongePerm t π) P starts surr (d + 1) j.val :=
          congrArg (fun k ↦ nodeVal b (spongePerm t π) P starts surr k j.val) hzeq
        rw [hnode, nodeVal_succ_active (spongePerm t π) P starts surr hact]

theorem spineRunRec_val (b : Fin (H + 1)) (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Word) (starts : Idx → Fin V → Word) (surr : Fin H → Word)
    (t : Triple QuantumBridge.X QuantumBridge.Z) :
    ∀ (k z : ℕ), b.val ≤ z → z + k = H → ∀ (W : Hw QuantumBridge.X QuantumBridge.Z) (d : Fin (k + 1)),
      ((spineRunRec π P surr k z (nodeVal b (spongePerm t π) P starts surr z 0)).run t W).2 d =
        nodeVal b (spongePerm t π) P starts surr (z + d.val) 0
  | 0, z, _, _, _, d => by
      have hd0 : d.val = 0 := by omega
      rw [hd0]
      simp [spineRunRec, HwRun.pure]
  | k + 1, z, hbz, hzk, W, d => by
      have hzH : z < H := by omega
      dsimp only [spineRunRec, HwRun.castCost, HwRun.bind, HwRun.pure]
      have hsurr : (if h : z < H then surr ⟨z, h⟩ else Vector.replicate N 0) =
          nodeVal b (spongePerm t π) P starts surr z 1 := by
        simp only [hzH, ↓reduceDIte]
        exact (nodeVal_surr (spongePerm t π) P starts surr hbz hzH).symm
      have hact : IsActiveNode b (z + 1) 0 := Or.inr ⟨by omega, by omega, rfl⟩
      have hup : ((HwRun.hashMap π (fun x ↦ wordOf160 (truncate160 x))
          (blocks (treeInput P (z + 1) 0
            ((nodeVal b (spongePerm t π) P starts surr z 0).toList ++
              (if h : z < H then surr ⟨z, h⟩ else Vector.replicate N 0).toList)))).run t W).2 =
          nodeVal b (spongePerm t π) P starts surr (z + 1) 0 := by
        rw [HwRun.hashMap_val, hsurr, nodeVal_succ_active (spongePerm t π) P starts surr hact]
        rfl
      refine Fin.cases ?_ (fun d' ↦ ?_) d
      · simp
      · simp only [Fin.cons_succ]
        rw [hup]
        refine (spineRunRec_val b π P starts surr t k (z + 1) (by omega) (by omega) _ d').trans ?_
        rw [Fin.val_succ, show z + 1 + d'.val = z + (d'.val + 1) by omega]

theorem treeRun_val (b : Fin (H + 1)) {n : ℕ}
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (t : Triple QuantumBridge.X QuantumBridge.Z) (W : Hw QuantumBridge.X QuantumBridge.Z)
    (u : Fin n) :
    (((treeRun b π P starts surr).run t W).2 u).1 =
      (fun e i j ↦ chainVal (spongePerm t π) (P u) (starts u) (prunedIdx b e) i j.val) ∧
    ∀ z j, IsActiveNode b z j ∨ IsSurrogateNode b z j →
      (((treeRun b π P starts surr).run t W).2 u).2 z j =
        nodeVal b (spongePerm t π) (P u) (starts u) (surr u) z j := by
  classical
  have huser (u : Fin n) (t' : Triple QuantumBridge.X QuantumBridge.Z)
      (W' : Hw QuantumBridge.X QuantumBridge.Z) :
      ((userTreeFullRun b π (P u) (starts u) (surr u)).run t' W').2 =
        (fun e i j ↦ chainVal (spongePerm t' π) (P u) (starts u) (prunedIdx b e) i j.val,
         fun z j ↦
           if IsActiveNode b z j ∨ IsSurrogateNode b z j then
             nodeVal b (spongePerm t' π) (P u) (starts u) (surr u) z j
           else Vector.replicate N 0) := by
    have hlf : ((userLeavesFullRun b π (P u) (starts u)).run t' W').2 = fun e ↦
        (fun i j ↦ chainVal (spongePerm t' π) (P u) (starts u) (prunedIdx b e) i j.val,
         leafVal (spongePerm t' π) (P u) (starts u) (prunedIdx b e)) := by
      unfold userLeavesFullRun
      exact forFinRec_val (2 ^ b.val) (fun e ↦ userLeafFullRun π (P u) (starts u) (prunedIdx b e))
        (fun e t'' ↦ (fun i j ↦ chainVal (spongePerm t'' π) (P u) (starts u) (prunedIdx b e) i j.val,
          leafVal (spongePerm t'' π) (P u) (starts u) (prunedIdx b e)))
        (fun e t'' W'' ↦ userLeafFullRun_val π (P u) (starts u) (prunedIdx b e) t'' W'') t' W'
    unfold userTreeFullRun
    rw [HwRun.castCost_snd, HwRun.bind_snd, hlf, HwRun.bind_snd, HwRun.bind_snd]
    dsimp only [HwRun.pure]
    refine Prod.ext rfl (funext fun z' ↦ funext fun j' ↦ ?_)
    dsimp only
    let W₁ := ((userLeavesFullRun b π (P u) (starts u)).run t' W').1
    have htop := merkleLevelsRunRec_val b π (P u) (starts u) (surr u) t' b.val le_rfl W₁
      ⟨b.val, Nat.lt_succ_self _⟩ ⟨0, by simp⟩
    set rhs : Word :=
      if IsActiveNode b z' j' ∨ IsSurrogateNode b z' j' then
        nodeVal b (spongePerm t' π) (P u) (starts u) (surr u) z' j'
      else Vector.replicate N 0
    split_ifs with hsurr hz hj hzH
    · have hsr : IsSurrogateNode b z' j' := hsurr
      have hrhs : rhs = nodeVal b (spongePerm t' π) (P u) (starts u) (surr u) z' j' :=
        ite_eq_left (Or.inr hsr)
      rw [hrhs]
      rcases hsurr with ⟨hbz, hzH, rfl⟩
      exact (nodeVal_surr (spongePerm t' π) (P u) (starts u) (surr u) hbz hzH).symm
    · have ha : IsActiveNode b z' j' := Or.inl ⟨hz, hj⟩
      have hrhs : rhs = nodeVal b (spongePerm t' π) (P u) (starts u) (surr u) z' j' :=
        ite_eq_left (Or.inl ha)
      rw [hrhs]
      exact merkleLevelsRunRec_val b π (P u) (starts u) (surr u) t' b.val le_rfl W₁
        ⟨z', Nat.lt_succ_of_le hz⟩ ⟨j', hj⟩
    · have hnot : ¬(IsActiveNode b z' j' ∨ IsSurrogateNode b z' j') := by
        rintro ((⟨_, hlt⟩ | ⟨hlt, _, _⟩) | hsr)
        · exact hj hlt
        · omega
        · exact hsurr hsr
      exact (ite_eq_right hnot).symm
    · have ha : IsActiveNode b z' j' := Or.inr ⟨by omega, hzH.1, hzH.2⟩
      have hrhs : rhs = nodeVal b (spongePerm t' π) (P u) (starts u) (surr u) z' j' :=
        ite_eq_left (Or.inl ha)
      rw [hrhs]
      change ((spineRunRec π (P u) (surr u) (H - b.val) b.val
        (((merkleLevelsRunRec b π (P u) (fun e ↦ leafVal (spongePerm t' π) (P u) (starts u) (prunedIdx b e))
          b.val le_rfl).run t' W₁).2 ⟨b.val, Nat.lt_succ_self _⟩ ⟨0, by simp⟩)).run t' _).2
        ⟨z' - b.val, by omega⟩ = _
      rw [htop]
      refine (spineRunRec_val b π (P u) (starts u) (surr u) t' (H - b.val) b.val le_rfl
        (Nat.add_sub_of_le (Nat.le_of_lt_succ b.isLt)) _ ⟨z' - b.val, by omega⟩).trans ?_
      rcases hzH with ⟨_, rfl⟩
      rw [Nat.add_sub_of_le (show b.val ≤ z' by omega)]
    · have hnot : ¬(IsActiveNode b z' j' ∨ IsSurrogateNode b z' j') := by
        rintro ((⟨hle, _⟩ | ⟨_, hle, hj0⟩) | hsr)
        · exact hz hle
        · exact hzH ⟨hle, hj0⟩
        · exact hsurr hsr
      exact (ite_eq_right hnot).symm
  have htr := congrFun (forFinRec_val n (fun u ↦ userTreeFullRun b π (P u) (starts u) (surr u)) _ huser t W) u
  unfold treeRun
  refine ⟨congrArg Prod.fst htr, fun z j hnode ↦ ?_⟩
  have h2 := congrFun (congrFun (congrArg Prod.snd htr) z) j
  simpa only [hnode, ↓reduceIte] using h2

/-- Any `t` consistent with `treeHw b π P starts surr t₀` yields the exact same active chains,
active leaves, active/surrogate nodes, roots, and active Merkle paths as `t₀`. -/
theorem treeHw_vals_eq {b : Fin (H + 1)} {n : ℕ}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {P : Fin n → Word} {starts : Fin n → Idx → Fin V → Word} {surr : Fin n → Fin H → Word}
    {t₀ t : Triple QuantumBridge.X QuantumBridge.Z}
    (hc : Consistent (treeHw b π P starts surr t₀) t) (u : Fin n) :
    (∀ (e : Idx), e.val < 2 ^ b.val → ∀ i (j : Fin 4),
      chainVal (spongePerm t π) (P u) (starts u) e i j.val =
      chainVal (spongePerm t₀ π) (P u) (starts u) e i j.val) ∧
    (∀ (z j : ℕ), IsActiveNode b z j ∨ IsSurrogateNode b z j →
      nodeVal b (spongePerm t π) (P u) (starts u) (surr u) z j =
      nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) z j) := by
  have hval := congrFun (HwRun.val_eq_of_consistent (treeRun b π P starts surr) hc) u
  have h1 := treeRun_val b π P starts surr t (hwEmpty _ _) u
  have h0 := treeRun_val b π P starts surr t₀ (hwEmpty _ _) u
  refine ⟨fun e he i j ↦ ?_, fun z j hnode ↦ ?_⟩
  · have hch := congrFun (congrFun (congrFun (congrArg Prod.fst hval) ⟨e.val, he⟩) i) j
    rw [h1.1, h0.1] at hch
    exact hch
  · have hnd := congrFun (congrFun (congrArg Prod.snd hval) z) j
    rw [h1.2 z j hnode, h0.2 z j hnode] at hnd
    exact hnd

theorem singleChainRun_stepLoss {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    (hπ : PermGood π 18) (hS : SparseLines π) (P : Word) (e : Idx) (i : Fin V) (start : Word)
    (N : ℕ) :
    StepLoss (fun W ↦ ¬Good7 π W.toDbs) (singleChainRun π P e i start) N
      (3 * ((2 * crossBound (N + 3) : ℕ) * (2 ^ 512 : ℝ≥0∞)⁻¹)) := by
  have hstep (j : ℕ) (w : Word) (k : ℕ) (hk : k ≤ 2) :
      StepLoss (fun W ↦ ¬Good7 π W.toDbs)
        ((HwRun.hashMap π (fun x ↦ wordOf160 (truncate160 x))
          (blocks (chainInput P e.val i.val j w.toList))).castCost (c₂ := 1)
          (by rw [blocks_chain_length P e.val i.val j Vector.length_toList]))
        (N + k)
        ((2 * crossBound (N + 3) : ℕ) * (2 ^ 512 : ℝ≥0∞)⁻¹) := by
    have h := stepLoss_castCost
      (by rw [blocks_chain_length P e.val i.val j Vector.length_toList] : _ ≤ 1)
      (stepLoss_hashMap_not_good7 hπ hS (fun x ↦ wordOf160 (truncate160 x))
        (blocks (chainInput P e.val i.val j w.toList)) (N + k))
    refine stepLoss_mono h le_rfl ?_
    rw [blocks_chain_length P e.val i.val j Vector.length_toList, card_keccakCapacity]
    simp only [Nat.cast_one, one_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_left (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 (crossBound_mono (by omega)))) _
  have h1 := stepLoss_bind (hstep 0 start 0 (by omega)) fun w1 ↦
    stepLoss_bind (hstep 1 w1 1 (by omega)) fun w2 ↦
      stepLoss_bind (hstep 2 w2 2 (by omega)) fun w3 ↦
        stepLoss_pure (π := π) (fun W ↦ ¬Good7 π W.toDbs)
          (fun j : Fin 4 ↦ match j.val with | 0 => start | 1 => w1 | 2 => w2 | _ => w3)
          (N + 0 + 1 + 1 + 1)
  refine stepLoss_mono h1 le_rfl ?_
  generalize (2 ^ 512 : ℝ≥0∞)⁻¹ = inv
  rw [add_zero]; ring_nf; exact le_rfl

theorem userLeafFullRun_stepLoss {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    (hπ : PermGood π 18) (hS : SparseLines π) (P : Word) (starts : Idx → Fin V → Word) (e : Idx)
    (N : ℕ) :
    StepLoss (fun W ↦ ¬Good7 π W.toDbs) (userLeafFullRun π P starts e) N
      (253 * ((2 * crossBound (N + 253) : ℕ) * (2 ^ 512 : ℝ≥0∞)⁻¹)) := by
  have hch := stepLoss_forFinRec V (fun i ↦ singleChainRun π P e i (starts e i)) N
    (3 * ((2 * crossBound (N + 253) : ℕ) * (2 ^ 512 : ℝ≥0∞)⁻¹)) fun i ↦ by
      refine stepLoss_mono (singleChainRun_stepLoss hπ hS P e i (starts e i) (N + i.val * 3))
        le_rfl ?_
      refine mul_le_mul_right (mul_le_mul_left ?_ _) _
      exact_mod_cast Nat.mul_le_mul_left 2 (crossBound_mono (by
        have := i.isLt; simp only [V] at this; omega))
  have hlf (ch : Fin V → Fin 4 → Word) :
      StepLoss (fun W ↦ ¬Good7 π W.toDbs)
        ((HwRun.hashMap π (fun x ↦ wordOf160 (truncate160 x))
          (blocks (wotsPkInput P e.val (endsBytes fun i ↦ ch i 3)))).castCost (c₂ := 13)
          (by rw [blocks_wotsPk_length P e.val (wordsBytes_length _)]))
        (N + V * 3)
        (13 * ((2 * crossBound (N + 253) : ℕ) * (2 ^ 512 : ℝ≥0∞)⁻¹)) := by
    have h := stepLoss_castCost
      (by rw [blocks_wotsPk_length P e.val (wordsBytes_length _)] : _ ≤ 13)
      (stepLoss_hashMap_not_good7 hπ hS (fun x ↦ wordOf160 (truncate160 x))
        (blocks (wotsPkInput P e.val (endsBytes fun i ↦ ch i 3))) (N + V * 3))
    refine stepLoss_mono h le_rfl ?_
    rw [blocks_wotsPk_length P e.val (wordsBytes_length _), card_keccakCapacity]
    simp only [V, Nat.cast_ofNat, Nat.cast_pow]
    exact le_rfl
  have hbind := stepLoss_bind hch fun ch ↦
    stepLoss_bind (hlf ch) fun lf ↦
      stepLoss_pure (π := π) (fun W ↦ ¬Good7 π W.toDbs) (ch, lf) (N + V * 3 + 13)
  refine stepLoss_mono (stepLoss_castCost _ hbind) le_rfl ?_
  generalize (2 ^ 512 : ℝ≥0∞)⁻¹ = inv
  simp only [V, add_zero, Nat.cast_ofNat]
  ring_nf; exact le_rfl

theorem merkleLevelStepRec_stepLoss (b : Fin (H + 1))
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    (hπ : PermGood π 18) (hS : SparseLines π) (P : Word) (d : ℕ) (hd : d < b.val)
    (cur : Fin (2 ^ (b.val - d)) → Word) (N : ℕ) :
    StepLoss (fun W ↦ ¬Good7 π W.toDbs) (merkleLevelStepRec b π P d hd cur) N
      (((2 ^ (b.val - (d + 1)) : ℕ) : ℝ≥0∞) *
        ((2 * crossBound (N + 2 ^ (b.val - (d + 1))) : ℕ) * (2 ^ 512 : ℝ≥0∞)⁻¹)) := by
  let inp (j : Fin (2 ^ (b.val - (d + 1)))) : List UInt8 :=
    treeInput P (d + 1) j.val
      ((cur ⟨2 * j.val, by
          have hj := j.isLt
          have hpow : 2 ^ (b.val - d) = 2 * 2 ^ (b.val - (d + 1)) := by
            rw [← pow_succ', show b.val - (d + 1) + 1 = b.val - d by omega]
          omega⟩).toList ++
       (cur ⟨2 * j.val + 1, by
          have hj := j.isLt
          have hpow : 2 ^ (b.val - d) = 2 * 2 ^ (b.val - (d + 1)) := by
            rw [← pow_succ', show b.val - (d + 1) + 1 = b.val - d by omega]
          omega⟩).toList)
  have hlen (j : Fin (2 ^ (b.val - (d + 1)))) : (blocks (inp j)).length = 1 :=
    blocks_tree_length P (d + 1) j.val (by simp [Vector.length_toList]; omega)
  have hstep := stepLoss_forFinRec (Bad := fun W ↦ ¬Good7 π W.toDbs) (2 ^ (b.val - (d + 1)))
    (fun j : Fin (2 ^ (b.val - (d + 1))) ↦
      (HwRun.hashMap π (fun x ↦ wordOf160 (truncate160 x)) (blocks (inp j))).castCost (c₂ := 1)
        (le_of_eq (hlen j)))
    N
    ((2 * crossBound (N + 2 ^ (b.val - (d + 1))) : ℕ) * (2 ^ 512 : ℝ≥0∞)⁻¹) fun j ↦ by
      have hj := stepLoss_castCost (le_of_eq (hlen j))
        (stepLoss_hashMap_not_good7 hπ hS (fun x ↦ wordOf160 (truncate160 x))
          (blocks (inp j)) (N + j.val * 1))
      refine stepLoss_mono hj le_rfl ?_
      rw [hlen j, card_keccakCapacity]
      simp only [Nat.cast_one, one_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hleJ : N + j.val * 1 + 1 ≤ N + 2 ^ (b.val - (d + 1)) := by
        have hjlt : j.val + 1 ≤ 2 ^ (b.val - (d + 1)) := j.isLt
        rw [Nat.mul_one]; omega
      exact mul_le_mul_left (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 (crossBound_mono hleJ))) _
  exact stepLoss_castCost _ hstep

theorem merkleLevelsRunRec_stepLoss (b : Fin (H + 1))
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    (hπ : PermGood π 18) (hS : SparseLines π) (P : Word) (leaves : Fin (2 ^ b.val) → Word) :
    ∀ (d : ℕ) (hd : d ≤ b.val) (N : ℕ),
      StepLoss (fun W ↦ ¬Good7 π W.toDbs) (merkleLevelsRunRec b π P leaves d hd) N
        (((2 ^ b.val - 2 ^ (b.val - d) : ℕ) : ℝ≥0∞) *
          ((2 * crossBound (N + (2 ^ b.val - 2 ^ (b.val - d))) : ℕ) * (2 ^ 512 : ℝ≥0∞)⁻¹))
  | 0, _, N => by
      simp only [merkleLevelsRunRec, Nat.sub_zero, Nat.sub_self, Nat.cast_zero, zero_mul]
      exact stepLoss_castCost _ (stepLoss_pure (π := π) _ _ N)
  | d + 1, hd, N => by
      have hpow : 2 ^ (b.val - d) = 2 * 2 ^ (b.val - (d + 1)) := by
        rw [← pow_succ', show b.val - (d + 1) + 1 = b.val - d by omega]
      have hle : 2 ^ (b.val - d) ≤ 2 ^ b.val := Nat.pow_le_pow_right (by decide) (Nat.sub_le b.val d)
      have hdiff : (2 ^ b.val - 2 ^ (b.val - d)) + 2 ^ (b.val - (d + 1)) = 2 ^ b.val - 2 ^ (b.val - (d + 1)) := by omega
      have hle_N : N + (2 ^ b.val - 2 ^ (b.val - d)) ≤ N + (2 ^ b.val - 2 ^ (b.val - (d + 1))) := by
        rw [← hdiff]; omega
      have h1 := stepLoss_mono (merkleLevelsRunRec_stepLoss b hπ hS P leaves d (by omega) N)
        le_rfl (mul_le_mul_right (mul_le_mul_left (Nat.cast_le.mpr
          (Nat.mul_le_mul_left 2 (crossBound_mono hle_N))) _) _)
      have h2 (prev : (z : Fin (d + 1)) → Fin (2 ^ (b.val - z.val)) → Word) :
          StepLoss (fun W ↦ ¬Good7 π W.toDbs)
            (merkleLevelStepRec b π P d (by omega) (prev ⟨d, by omega⟩))
            (N + (2 ^ b.val - 2 ^ (b.val - d)))
            (((2 ^ (b.val - (d + 1)) : ℕ) : ℝ≥0∞) *
              ((2 * crossBound (N + (2 ^ b.val - 2 ^ (b.val - (d + 1)))) : ℕ) * (2 ^ 512 : ℝ≥0∞)⁻¹)) := by
        have h := merkleLevelStepRec_stepLoss b hπ hS P d (by omega) (prev ⟨d, by omega⟩)
          (N + (2 ^ b.val - 2 ^ (b.val - d)))
        rw [Nat.add_assoc, hdiff] at h
        exact h
      have hbind := stepLoss_bind h1 fun prev ↦
        stepLoss_bind (h2 prev) fun top ↦
          stepLoss_pure (π := π) (fun W ↦ ¬Good7 π W.toDbs)
            (fun (z : Fin (d + 2)) (j : Fin (2 ^ (b.val - z.val))) ↦
              if hz : z.val < d + 1 then prev ⟨z.val, hz⟩ j
              else top ⟨j.val, lt_of_lt_of_eq j.isLt (by
                have hz' := z.isLt; congr 2; omega)⟩)
            (N + (2 ^ b.val - 2 ^ (b.val - d)) + 2 ^ (b.val - (d + 1)))
      have hcast : StepLoss (fun W ↦ ¬Good7 π W.toDbs) (merkleLevelsRunRec b π P leaves (d + 1) hd) N _ :=
        stepLoss_castCost _ hbind
      refine stepLoss_mono hcast le_rfl ?_
      rw [add_zero, ← add_mul, ← Nat.cast_add, hdiff]

theorem spineRunRec_stepLoss {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    (hπ : PermGood π 18) (hS : SparseLines π) (P : Word) (surr : Fin H → Word) :
    ∀ (k z : ℕ) (top : Word) (N : ℕ),
      StepLoss (fun W ↦ ¬Good7 π W.toDbs) (spineRunRec π P surr k z top) N
        ((k : ℝ≥0∞) * ((2 * crossBound (N + k) : ℕ) * (2 ^ 512 : ℝ≥0∞)⁻¹))
  | 0, _, top, N => by
      simp only [spineRunRec, Nat.cast_zero, zero_mul]
      exact stepLoss_pure (π := π) _ _ N
  | k + 1, z, top, N => by
      let s : Word := if h : z < H then surr ⟨z, h⟩ else Vector.replicate Spec.N 0
      have hlen : (blocks (treeInput P (z + 1) 0 (top.toList ++ s.toList))).length = 1 :=
        blocks_tree_length P (z + 1) 0 (by simp [Vector.length_toList]; omega)
      have h1 : StepLoss (fun W ↦ ¬Good7 π W.toDbs)
          ((HwRun.hashMap π (fun x ↦ wordOf160 (truncate160 x))
            (blocks (treeInput P (z + 1) 0 (top.toList ++ s.toList)))).castCost (c₂ := 1)
            (le_of_eq hlen))
          N ((2 * crossBound (N + (k + 1)) : ℕ) * (2 ^ 512 : ℝ≥0∞)⁻¹) := by
        have h := stepLoss_castCost (le_of_eq hlen)
          (stepLoss_hashMap_not_good7 hπ hS (fun x ↦ wordOf160 (truncate160 x))
            (blocks (treeInput P (z + 1) 0 (top.toList ++ s.toList))) N)
        refine stepLoss_mono h le_rfl ?_
        rw [hlen, card_keccakCapacity]
        simp only [Nat.cast_one, one_mul, Nat.cast_pow, Nat.cast_ofNat]
        exact mul_le_mul_left (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 (crossBound_mono (by omega)))) _
      have hbind := stepLoss_bind h1 fun up ↦
        stepLoss_bind (spineRunRec_stepLoss hπ hS P surr k (z + 1) up (N + 1)) fun rest ↦
          stepLoss_pure (π := π) (fun W ↦ ¬Good7 π W.toDbs) (Fin.cons (α := fun _ ↦ Word) top rest) (N + 1 + k)
      have hcast : StepLoss (fun W ↦ ¬Good7 π W.toDbs) (spineRunRec π P surr (k + 1) z top) N _ :=
        stepLoss_castCost (by omega) hbind
      refine stepLoss_mono hcast le_rfl ?_
      rw [add_zero, show N + 1 + k = N + (k + 1) by omega, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, add_comm]

/-- **Probability that `treeHw b π P starts surr t` fails `Good7 π W_tree.toDbs`** over uniform `t`. -/
theorem avg_not_good7_treeHw_le (b : Fin (H + 1)) {n : ℕ}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    (hπ : PermGood π 18) (hS : SparseLines π) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word) :
    avg (fun t : Triple QuantumBridge.X QuantumBridge.Z ↦
        flag (¬Good7 π (treeHw b π P starts surr t).toDbs)) ≤
      ((n * (254 * 2 ^ H) : ℕ) : ℝ≥0∞) *
        ((2 * crossBound (n * (254 * 2 ^ H)) : ℕ) * (2 ^ 512 : ℝ≥0∞)⁻¹) := by
  have hcost := prunedTree_cost_le b
  have huser (u : Fin n) (N : ℕ) :
      StepLoss (fun W ↦ ¬Good7 π W.toDbs) (userTreeFullRun b π (P u) (starts u) (surr u)) N
        (((254 * 2 ^ H : ℕ) : ℝ≥0∞) *
          ((2 * crossBound (N + 254 * 2 ^ H) : ℕ) * (2 ^ 512 : ℝ≥0∞)⁻¹)) := by
    have hlf : StepLoss (fun W ↦ ¬Good7 π W.toDbs) (userLeavesFullRun b π (P u) (starts u)) N
        (((2 ^ b.val * 253 : ℕ) : ℝ≥0∞) *
          ((2 * crossBound (N + 254 * 2 ^ H) : ℕ) * (2 ^ 512 : ℝ≥0∞)⁻¹)) := by
      have h := stepLoss_forFinRec (2 ^ b.val) (fun e ↦ userLeafFullRun π (P u) (starts u) (prunedIdx b e)) N
        (253 * ((2 * crossBound (N + 254 * 2 ^ H) : ℕ) * (2 ^ 512 : ℝ≥0∞)⁻¹)) fun e ↦ by
          refine stepLoss_mono (userLeafFullRun_stepLoss hπ hS (P u) (starts u) (prunedIdx b e) (N + e.val * 253))
            le_rfl ?_
          refine mul_le_mul_right (mul_le_mul_left ?_ _) _
          exact Nat.cast_le.mpr (Nat.mul_le_mul_left 2 (crossBound_mono (by
            have he : e.val + 1 ≤ 2 ^ b.val := e.isLt
            have hle : (e.val + 1) * 253 ≤ 2 ^ b.val * 253 := Nat.mul_le_mul_right 253 he
            omega)))
      refine stepLoss_mono h le_rfl ?_
      exact le_of_eq (by rw [← mul_assoc]; congr 1; rw [Nat.cast_mul]; rfl)
    have htr (leavesData : Fin (2 ^ b.val) → (Fin V → Fin 4 → Word) × Word) :
        StepLoss (fun W ↦ ¬Good7 π W.toDbs)
          (merkleLevelsRunRec b π (P u) (fun e ↦ (leavesData e).2) b.val le_rfl)
          (N + 2 ^ b.val * 253)
          (((2 ^ b.val - 1 : ℕ) : ℝ≥0∞) *
            ((2 * crossBound (N + 254 * 2 ^ H) : ℕ) * (2 ^ 512 : ℝ≥0∞)⁻¹)) := by
      have h := merkleLevelsRunRec_stepLoss b hπ hS (P u) (fun e ↦ (leavesData e).2) b.val le_rfl
        (N + 2 ^ b.val * 253)
      refine stepLoss_mono h le_rfl ?_
      rw [Nat.sub_self, pow_zero]
      exact mul_le_mul_right (mul_le_mul_left (Nat.cast_le.mpr
        (Nat.mul_le_mul_left 2 (crossBound_mono (by omega)))) _) _
    have hsp (kept : (z : Fin (b.val + 1)) → Fin (2 ^ (b.val - z.val)) → Word) :
        StepLoss (fun W ↦ ¬Good7 π W.toDbs)
          (spineRunRec π (P u) (surr u) (H - b.val) b.val (kept ⟨b.val, Nat.lt_succ_self _⟩ ⟨0, by simp⟩))
          (N + 2 ^ b.val * 253 + (2 ^ b.val - 2 ^ (b.val - b.val)))
          (((H - b.val : ℕ) : ℝ≥0∞) *
            ((2 * crossBound (N + 254 * 2 ^ H) : ℕ) * (2 ^ 512 : ℝ≥0∞)⁻¹)) := by
      have h := spineRunRec_stepLoss hπ hS (P u) (surr u) (H - b.val) b.val
        (kept ⟨b.val, Nat.lt_succ_self _⟩ ⟨0, by simp⟩)
        (N + 2 ^ b.val * 253 + (2 ^ b.val - 2 ^ (b.val - b.val)))
      refine stepLoss_mono h le_rfl ?_
      refine mul_le_mul_right (mul_le_mul_left (Nat.cast_le.mpr
        (Nat.mul_le_mul_left 2 (crossBound_mono ?_))) _) _
      rw [Nat.sub_self, pow_zero]
      omega
    have hbind := stepLoss_bind hlf fun leavesData ↦
      stepLoss_bind (htr leavesData) fun kept ↦
        stepLoss_bind (hsp kept) fun spine ↦
          stepLoss_pure (π := π) (fun W ↦ ¬Good7 π W.toDbs)
            (fun e ↦ (leavesData e).1, fun z j ↦
              if hsurr : b.val ≤ z ∧ z < H ∧ j = 1 then surr u ⟨z, hsurr.2.1⟩
              else if hz : z ≤ b.val then
                if hj : j < 2 ^ (b.val - z) then kept ⟨z, Nat.lt_succ_of_le hz⟩ ⟨j, hj⟩
                else Vector.replicate Spec.N 0
              else if hzH : z ≤ H ∧ j = 0 then spine ⟨z - b.val, by omega⟩
              else Vector.replicate Spec.N 0)
            (N + 2 ^ b.val * 253 + (2 ^ b.val - 2 ^ (b.val - b.val)) + (H - b.val))
    refine stepLoss_mono (stepLoss_castCost (userTreeFullRun_cost_le b) hbind) le_rfl ?_
    rw [add_zero, ← add_mul, ← add_mul, ← Nat.cast_add, ← Nat.cast_add, ← Nat.add_assoc]
    exact mul_le_mul_left (Nat.cast_le.mpr hcost) _
  have hall := stepLoss_forFinRec n (fun u ↦ userTreeFullRun b π (P u) (starts u) (surr u)) 0
    (((254 * 2 ^ H : ℕ) : ℝ≥0∞) *
      ((2 * crossBound (n * (254 * 2 ^ H)) : ℕ) * (2 ^ 512 : ℝ≥0∞)⁻¹)) fun u ↦ by
      refine stepLoss_mono (huser u (0 + u.val * (254 * 2 ^ H))) le_rfl ?_
      refine mul_le_mul_right (mul_le_mul_left ?_ _) _
      exact_mod_cast Nat.mul_le_mul_left 2 (crossBound_mono (by
        have hu : u.val + 1 ≤ n := u.isLt
        have hmul : (u.val + 1) * (254 * 2 ^ H) ≤ n * (254 * 2 ^ H) := Nat.mul_le_mul_right _ hu
        linarith))
  have havg := avg_bad_of_stepLoss (treeRun b π P starts surr)
    (not_not.mpr (good7_empty π)) hall
  refine havg.trans ?_
  rw [← mul_assoc, ← Nat.cast_mul]

end TreeRun

/-! ## Part 2: Polymorphic Loewner counting potential on `D.k` -/

section LoewnerCount

variable {X Z M : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Nonempty X]
  [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z]
  [Fintype M] [DecidableEq M]

/-- Number of occupied keys in `dk : Database X Z` satisfying `sel`. -/
noncomputable def countK (sel : X → Prop) (dk : Database X Z) : ℕ :=
  letI := Classical.decPred fun x : X ↦ sel x ∧ dk x ≠ none
  (Finset.univ.filter fun x : X ↦ sel x ∧ dk x ≠ none).card

omit [DecidableEq X] [AddCommGroup X] [Nonempty X] [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z] in
theorem countK_empty (sel : X → Prop) : countK sel (Database.empty : Database X Z) = 0 := by
  classical
  unfold countK
  simp [Database.empty]

omit [AddCommGroup X] [Nonempty X] [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z] in
theorem countK_disjoint_union (sel₁ sel₂ : X → Prop) (hd : ∀ x, ¬(sel₁ x ∧ sel₂ x))
    (dk : Database X Z) :
    countK (fun x ↦ sel₁ x ∨ sel₂ x) dk = countK sel₁ dk + countK sel₂ dk := by
  classical
  unfold countK
  have hunion :
      (Finset.univ.filter fun x : X ↦ (sel₁ x ∨ sel₂ x) ∧ dk x ≠ none) =
      (Finset.univ.filter fun x : X ↦ sel₁ x ∧ dk x ≠ none) ∪
      (Finset.univ.filter fun x : X ↦ sel₂ x ∧ dk x ≠ none) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
  have hdisj : Disjoint (Finset.univ.filter fun x : X ↦ sel₁ x ∧ dk x ≠ none)
      (Finset.univ.filter fun x : X ↦ sel₂ x ∧ dk x ≠ none) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hd x ⟨h1.1, h2.1⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [← hunion] at hcard
  have hEq : ∀ {p : X → Prop} (d₁ d₂ : DecidablePred p),
      (@Finset.filter _ p d₁ Finset.univ) = (@Finset.filter _ p d₂ Finset.univ) := by
    intro p d₁ d₂; ext x; simp
  simpa only [hEq (Classical.decPred _)] using hcard

omit [AddCommGroup X] [Nonempty X] [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z] in
theorem countK_update_eq_of_not_sel {sel : X → Prop} {x : X} (hx : ¬sel x)
    (dk : Database X Z) (v : Option Z) :
    countK sel (Function.update dk x v) = countK sel dk := by
  classical
  unfold countK
  congr 1; ext a
  by_cases hax : a = x
  · subst hax; simp [hx]
  · simp [Function.update_of_ne hax]

omit [AddCommGroup X] [Nonempty X] [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z] in
theorem countK_update_eq_add_indicator {sel : X → Prop} {x : X} (hx : sel x)
    (dk : Database X Z) (v : Option Z) :
    countK sel (Function.update dk x v) =
      countK sel (Function.update dk x none) + if v ≠ none then 1 else 0 := by
  classical
  unfold countK
  have hnot : x ∉ Finset.univ.filter fun a : X ↦ sel a ∧ Function.update dk x none a ≠ none := by
    simp
  cases v with
  | none => simp
  | some z =>
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
      have heq : (Finset.univ.filter fun a : X ↦ sel a ∧ Function.update dk x (some z) a ≠ none) =
          insert x (Finset.univ.filter fun a : X ↦ sel a ∧ Function.update dk x none a ≠ none) := by
        ext a
        by_cases hax : a = x
        · subst hax; simp [hx]
        · simp [hax]
      have hcard := Finset.card_insert_of_notMem hnot
      rw [← heq] at hcard
      have hEq : ∀ {p : X → Prop} (d₁ d₂ : DecidablePred p),
          (@Finset.filter _ p d₁ Finset.univ) = (@Finset.filter _ p d₂ Finset.univ) := by
        intro p d₁ d₂; ext x; simp
      simpa only [hEq (Classical.decPred _)] using hcard

/-- Diagonal observable on `HwReg X Z M` measuring `countK sel r.1.2.1`. -/
noncomputable def countDiag (sel : X → Prop) : Matrix (HwReg X Z M) (HwReg X Z M) ℂ :=
  diagonal fun r ↦ (countK sel r.1.2.1 : ℂ)

/-- Expected count of occupied `sel`-keys in `D.k` under a substate `ρ` on `A × HwReg X Z M`. -/
noncomputable def countPot {A : Type} [Fintype A] [DecidableEq A] (sel : X → Prop)
    (ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (((1 : Matrix A A ℂ) ⊗ₖ countDiag (M := M) sel) * ρ).trace.re

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem trace_countDiag_eq_sum {A : Type} [Fintype A] [DecidableEq A] (sel : X → Prop)
    (ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ) :
    (((1 : Matrix A A ℂ) ⊗ₖ countDiag (M := M) sel) * ρ).trace.re =
      ∑ p : A × HwReg X Z M, (countK sel p.2.1.2.1 : ℝ) * (ρ p p).re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply,
    countDiag, diagonal_apply]
  have hterm (p : A × HwReg X Z M) :
      (∑ q : A × HwReg X Z M,
        (if p.1 = q.1 then (1 : ℂ) else 0) * (if p.2 = q.2 then (countK sel p.2.1.2.1 : ℂ) else 0) *
          ρ q p) = (countK sel p.2.1.2.1 : ℂ) * ρ p p := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hne
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h2 ↦ hne (Prod.ext h1.symm h2.symm)
        simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ p) h
  simp only [hterm, Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero]

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem trace_countDiag_nonneg {A : Type} [Fintype A] [DecidableEq A] (sel : X → Prop)
    {ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ (((1 : Matrix A A ℂ) ⊗ₖ countDiag (M := M) sel) * ρ).trace.re := by
  rw [trace_countDiag_eq_sum]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (Nat.cast_nonneg _) (Complex.nonneg_iff.mp hρ.diag_nonneg).1

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem countPot_disjoint_union {A : Type} [Fintype A] [DecidableEq A]
    (sel₁ sel₂ : X → Prop) (hd : ∀ x, ¬(sel₁ x ∧ sel₂ x))
    {ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ} (hρ : ρ.PosSemidef) :
    countPot (fun x ↦ sel₁ x ∨ sel₂ x) ρ = countPot sel₁ ρ + countPot sel₂ ρ := by
  unfold countPot
  rw [← ENNReal.ofReal_add (trace_countDiag_nonneg sel₁ hρ) (trace_countDiag_nonneg sel₂ hρ)]
  congr 1
  simp only [trace_countDiag_eq_sum, countK_disjoint_union sel₁ sel₂ hd, Nat.cast_add, add_mul,
    Finset.sum_add_distrib]

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem countPot_add {A : Type} [Fintype A] [DecidableEq A] (sel : X → Prop)
    {ρ₁ ρ₂ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ}
    (h1 : ρ₁.PosSemidef) (h2 : ρ₂.PosSemidef) :
    countPot sel (ρ₁ + ρ₂) = countPot sel ρ₁ + countPot sel ρ₂ := by
  unfold countPot
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re,
    ENNReal.ofReal_add (trace_countDiag_nonneg sel h1) (trace_countDiag_nonneg sel h2)]

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem countPot_smul {A : Type} [Fintype A] [DecidableEq A] (sel : X → Prop)
    {c : ℝ} (hc : 0 ≤ c) {ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ} :
    countPot sel ((c : ℂ) • ρ) = ENNReal.ofReal c * countPot sel ρ := by
  unfold countPot
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, ENNReal.ofReal_mul hc]

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem countPot_tsum {A ι : Type} [Fintype A] [DecidableEq A] [Fintype ι] (sel : X → Prop)
    (f : ι → Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ) (hf : ∀ i, (f i).PosSemidef) :
    countPot sel (∑ i, f i) = ∑ i, countPot sel (f i) := by
  classical
  have hpsd : ∀ s : Finset ι, (∑ i ∈ s, f i).PosSemidef := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hf a).add ih
  have go : ∀ s : Finset ι, countPot sel (∑ i ∈ s, f i) = ∑ i ∈ s, countPot sel (f i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [countPot]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          countPot_add sel (hf a) (hpsd s), ih]
  exact go Finset.univ

/-- Square root of `countDiag sel`, bridging `countPot` to `QuantumRuntime.potential`. -/
noncomputable def countDiagSqrt (sel : X → Prop) : Matrix (HwReg X Z M) (HwReg X Z M) ℂ :=
  diagonal fun r ↦ (Real.sqrt (countK sel r.1.2.1 : ℝ) : ℂ)

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
theorem countPot_eq_potential {A : QReg} (sel : X → Prop)
    (ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ) :
    countPot sel ρ = QuantumRuntime.potential (countDiagSqrt (M := M) sel) ρ := by
  unfold countPot QuantumRuntime.potential
  rw [MatrixMap.amplifyLeft_conj, MatrixMap.conj_apply]
  congr 1; congr 1
  have hsq : ((1 : Matrix A.carrier A.carrier ℂ) ⊗ₖ countDiagSqrt (X := X) (Z := Z) (M := M) sel)ᴴ *
      ((1 : Matrix A.carrier A.carrier ℂ) ⊗ₖ countDiagSqrt (X := X) (Z := Z) (M := M) sel) =
      (1 : Matrix A.carrier A.carrier ℂ) ⊗ₖ countDiag (X := X) (Z := Z) (M := M) sel := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    congr 1; ext a b
    simp only [Matrix.mul_apply, conjTranspose_apply, countDiagSqrt, countDiag, diagonal_apply]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a (fun c _ hne ↦ by simp [hne]) (by simp)]
      simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
    · rw [ite_eq_right hab]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hca : c = a
      · subst hca; simp [hab]
      · simp [hca]
  rw [← hsq, Matrix.mul_assoc, Matrix.trace_mul_comm]

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
/-- **Frame invariance**: any trace-nonincreasing local instrument on `A` preserves or decreases
`countPot`. -/
theorem tsum_countPot_frame_le {A : QReg} (sel : X → Prop)
    {L : LocalSig.{0, 0}} (I : L.Interp) (o : L.Op A)
    {ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ} (hρ : ρ.PosSemidef) :
    ∑' b, countPot sel (((I o).frame (QReg.of (HwReg X Z M))).branch b ρ) ≤
      countPot sel ρ := by
  simp_rw [countPot_eq_potential]
  exact tsum_potential_frame_le (countDiagSqrt (M := M) sel) (I o) hρ

omit [Nonempty X] [Nonempty Z] in
/-- **Core 4-line Loewner inequality on a single `k` port**:
`U† (1 ⊗ countDiag sel) U ≤ (1 ⊗ countDiag sel) + 1`, so `countPot` grows by at most `tr ρ`. -/
theorem trace_countDiag_conj_kRead_le (sel : X → Prop)
    {ρ : Matrix ((X × Z) × HwReg X Z M) ((X × Z) × HwReg X Z M) ℂ} (hρ : ρ.PosSemidef) :
    (((1 : Matrix (X × Z) (X × Z) ℂ) ⊗ₖ countDiag (M := M) sel) *
      MatrixMap.conj (portOp (compressReg X Z M) (kRead (X := X) (Z := Z) (M := M))) ρ).trace.re ≤
    (((1 : Matrix (X × Z) (X × Z) ℂ) ⊗ₖ countDiag (M := M) sel) * ρ).trace.re + ρ.trace.re := by
  let U : Matrix ((X × Z) × HwReg X Z M) ((X × Z) × HwReg X Z M) ℂ :=
    portOp (compressReg X Z M) (kRead (X := X) (Z := Z) (M := M))
  let D : Matrix ((X × Z) × HwReg X Z M) ((X × Z) × HwReg X Z M) ℂ :=
    (1 : Matrix (X × Z) (X × Z) ℂ) ⊗ₖ countDiag (M := M) sel
  have hU : Uᴴ * U = 1 :=
    (Matrix.mem_unitaryGroup_iff'.mp (hwPort_mem_unitaryGroup (kRead (X := X) (Z := Z) (M := M))))
  -- Key observation: for every `ω, ω'` with `U ω' ω ≠ 0`, `ω'.1.1 = ω.1.1` and `ω'.2.1.2.1` agrees
  -- with `ω.2.1.2.1` off `ω.1.1`. Hence the base count `base(ω) := countK sel (update ω.2.1.2.1 ω.1.1 none)`
  -- is invariant under `U` (`B * U = U * B`), and `0 ≤ D - B ≤ 1`!
  let baseFn (ω : (X × Z) × HwReg X Z M) : ℕ :=
    countK sel (Function.update ω.2.1.2.1 ω.1.1 none)
  let B : Matrix ((X × Z) × HwReg X Z M) ((X × Z) × HwReg X Z M) ℂ :=
    diagonal fun ω ↦ (baseFn ω : ℂ)
  have hBU : B * U = U * B := by
    ext ω' ω
    simp only [B, diagonal_mul, mul_diagonal]
    by_cases h0 : U ω' ω = 0
    · simp [h0]
    · have h' : (spongeHardwired X Z ω.2.2.1 ω.2.2.2).U .k ω' ω ≠ 0 := h0
      obtain ⟨-, ha', hD⟩ := eraseCell_of_spongeHardwired_U_ne_zero _ _ .k ω.1 ω'.1 ω.2 ω'.2 h'
      have hdk : Function.update ω'.2.1.2.1 ω'.1.1 none = Function.update ω.2.1.2.1 ω.1.1 none :=
        congrArg (fun d : DbReg X Z ↦ d.2.1) ((congrFun ha' ω'.2.1).trans hD)
      have hbf : baseFn ω' = baseFn ω := by simp only [baseFn, hdk]
      rw [hbf, mul_comm]
  have hB_le_D : ∀ ω, (baseFn ω : ℝ) ≤ (countK sel ω.2.1.2.1 : ℝ) := fun ω ↦ by
    by_cases hs : sel ω.1.1
    · have h := countK_update_eq_add_indicator hs ω.2.1.2.1 (ω.2.1.2.1 ω.1.1)
      rw [Function.update_eq_self] at h
      rw [h]; push_cast; split_ifs <;> linarith
    · have h := countK_update_eq_of_not_sel hs ω.2.1.2.1 none
      simp only [baseFn, h, le_rfl]
  have hD_le_B1 : ∀ ω, (countK sel ω.2.1.2.1 : ℝ) ≤ (baseFn ω : ℝ) + 1 := fun ω ↦ by
    by_cases hs : sel ω.1.1
    · have h := countK_update_eq_add_indicator hs ω.2.1.2.1 (ω.2.1.2.1 ω.1.1)
      rw [Function.update_eq_self] at h
      rw [h]; push_cast; split_ifs <;> linarith
    · have h := countK_update_eq_of_not_sel hs ω.2.1.2.1 none
      simp only [baseFn, h]; linarith
  have hUρ : (MatrixMap.conj U ρ).PosSemidef := posSemidef_conj U hρ
  have htrD_eq (σ : Matrix ((X × Z) × HwReg X Z M) ((X × Z) × HwReg X Z M) ℂ) :
      (D * σ).trace.re = ∑ ω, (countK sel ω.2.1.2.1 : ℝ) * (σ ω ω).re :=
    trace_countDiag_eq_sum sel σ
  have htrB_eq (σ : Matrix ((X × Z) × HwReg X Z M) ((X × Z) × HwReg X Z M) ℂ) :
      (B * σ).trace.re = ∑ ω, (baseFn ω : ℝ) * (σ ω ω).re := by
    simp only [Matrix.trace, Matrix.diag, B, diagonal_mul, Complex.re_sum, Complex.mul_re,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  have htrB_conj : (B * MatrixMap.conj U ρ).trace.re = (B * ρ).trace.re := by
    have h1 : (B * (U * ρ * Uᴴ)).trace = (B * ρ).trace := by
      calc (B * (U * ρ * Uᴴ)).trace
          = (B * U * ρ * Uᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (Uᴴ * (B * U * ρ)).trace := Matrix.trace_mul_comm _ _
        _ = (Uᴴ * U * B * ρ).trace := by rw [hBU]; simp only [Matrix.mul_assoc]
        _ = (B * ρ).trace := by rw [hU, Matrix.one_mul]
    exact congrArg Complex.re h1
  have htr_conj : (MatrixMap.conj U ρ).trace.re = ρ.trace.re := by
    have h1 : (U * ρ * Uᴴ).trace = ρ.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    exact congrArg Complex.re h1
  calc (D * MatrixMap.conj U ρ).trace.re
      = ∑ ω, (countK sel ω.2.1.2.1 : ℝ) * (MatrixMap.conj U ρ ω ω).re := htrD_eq _
    _ ≤ ∑ ω, ((baseFn ω : ℝ) + 1) * (MatrixMap.conj U ρ ω ω).re :=
        Finset.sum_le_sum fun ω _ ↦
          mul_le_mul_of_nonneg_right (hD_le_B1 ω) (Complex.nonneg_iff.mp hUρ.diag_nonneg).1
    _ = (B * MatrixMap.conj U ρ).trace.re + (MatrixMap.conj U ρ).trace.re := by
        rw [htrB_eq]
        simp only [add_mul, one_mul, Finset.sum_add_distrib, Matrix.trace, Matrix.diag,
          Complex.re_sum]
    _ = (B * ρ).trace.re + ρ.trace.re := by rw [htrB_conj, htr_conj]
    _ ≤ (D * ρ).trace.re + ρ.trace.re := by
        refine add_le_add_left ?_ _
        rw [htrB_eq, htrD_eq]
        exact Finset.sum_le_sum fun ω _ ↦
          mul_le_mul_of_nonneg_right (hB_le_D ω) (Complex.nonneg_iff.mp hρ.diag_nonneg).1

omit [Nonempty X] [Nonempty Z] in
/-- `h` and `k'` ports preserve `countDiag sel` exactly. -/
theorem commute_countDiag_hRead (sel : X → Prop) :
    ((1 : Matrix (Z × X) (Z × X) ℂ) ⊗ₖ countDiag (M := M) sel) *
      portOp (compressReg X Z M) (hRead (X := X) (Z := Z) (M := M)) =
    portOp (compressReg X Z M) (hRead (X := X) (Z := Z) (M := M)) *
      ((1 : Matrix (Z × X) (Z × X) ℂ) ⊗ₖ countDiag (M := M) sel) := by
  ext ω' ω
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, countDiag, diagonal_apply]
  have hl : (∑ x : (Z × X) × HwReg X Z M,
      (if ω'.1 = x.1 then (1 : ℂ) else 0) * (if ω'.2 = x.2 then (countK sel ω'.2.1.2.1 : ℂ) else 0) *
        portOp (compressReg X Z M) (hRead (X := X) (Z := Z) (M := M)) x ω) =
      (countK sel ω'.2.1.2.1 : ℂ) *
        portOp (compressReg X Z M) (hRead (X := X) (Z := Z) (M := M)) ω' ω := by
    rw [Finset.sum_eq_single ω']
    · simp
    · intro x _ hne
      by_cases h1 : ω'.1 = x.1
      · have h2 : ω'.2 ≠ x.2 := fun h2 ↦ hne (Prod.ext h1.symm h2.symm)
        simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ ω') h
  have hr : (∑ x : (Z × X) × HwReg X Z M,
      portOp (compressReg X Z M) (hRead (X := X) (Z := Z) (M := M)) ω' x *
        ((if x.1 = ω.1 then (1 : ℂ) else 0) * (if x.2 = ω.2 then (countK sel x.2.1.2.1 : ℂ) else 0))) =
      portOp (compressReg X Z M) (hRead (X := X) (Z := Z) (M := M)) ω' ω *
        (countK sel ω.2.1.2.1 : ℂ) := by
    rw [Finset.sum_eq_single ω]
    · simp
    · intro x _ hne
      by_cases h1 : x.1 = ω.1
      · have h2 : x.2 ≠ ω.2 := fun h2 ↦ hne (Prod.ext h1 h2)
        simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ ω) h
  rw [hl, hr]
  by_cases h0 : portOp (compressReg X Z M) (hRead (X := X) (Z := Z) (M := M)) ω' ω = 0
  · simp [h0]
  · have h' : (spongeHardwired X Z ω.2.2.1 ω.2.2.2).U .h ω' ω ≠ 0 := h0
    obtain ⟨-, -, hD⟩ := eraseCell_of_spongeHardwired_U_ne_zero _ _ .h ω.1 ω'.1 ω.2 ω'.2 h'
    have hdk : ω'.2.1.2.1 = ω.2.1.2.1 := by simpa [eraseCell] using congrArg (fun d : DbReg X Z ↦ d.2.1) hD
    rw [hdk, mul_comm]

omit [Nonempty X] [Nonempty Z] in
theorem commute_countDiag_k'Read (sel : X → Prop) :
    ((1 : Matrix (X × Z) (X × Z) ℂ) ⊗ₖ countDiag (M := M) sel) *
      portOp (compressReg X Z M) (k'Read (X := X) (Z := Z) (M := M)) =
    portOp (compressReg X Z M) (k'Read (X := X) (Z := Z) (M := M)) *
      ((1 : Matrix (X × Z) (X × Z) ℂ) ⊗ₖ countDiag (M := M) sel) := by
  ext ω' ω
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, countDiag, diagonal_apply]
  have hl : (∑ x : (X × Z) × HwReg X Z M,
      (if ω'.1 = x.1 then (1 : ℂ) else 0) * (if ω'.2 = x.2 then (countK sel ω'.2.1.2.1 : ℂ) else 0) *
        portOp (compressReg X Z M) (k'Read (X := X) (Z := Z) (M := M)) x ω) =
      (countK sel ω'.2.1.2.1 : ℂ) *
        portOp (compressReg X Z M) (k'Read (X := X) (Z := Z) (M := M)) ω' ω := by
    rw [Finset.sum_eq_single ω']
    · simp
    · intro x _ hne
      by_cases h1 : ω'.1 = x.1
      · have h2 : ω'.2 ≠ x.2 := fun h2 ↦ hne (Prod.ext h1.symm h2.symm)
        simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ ω') h
  have hr : (∑ x : (X × Z) × HwReg X Z M,
      portOp (compressReg X Z M) (k'Read (X := X) (Z := Z) (M := M)) ω' x *
        ((if x.1 = ω.1 then (1 : ℂ) else 0) * (if x.2 = ω.2 then (countK sel x.2.1.2.1 : ℂ) else 0))) =
      portOp (compressReg X Z M) (k'Read (X := X) (Z := Z) (M := M)) ω' ω *
        (countK sel ω.2.1.2.1 : ℂ) := by
    rw [Finset.sum_eq_single ω]
    · simp
    · intro x _ hne
      by_cases h1 : x.1 = ω.1
      · have h2 : x.2 ≠ ω.2 := fun h2 ↦ hne (Prod.ext h1 h2)
        simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ ω) h
  rw [hl, hr]
  by_cases h0 : portOp (compressReg X Z M) (k'Read (X := X) (Z := Z) (M := M)) ω' ω = 0
  · simp [h0]
  · have h' : (spongeHardwired X Z ω.2.2.1 ω.2.2.2).U .k' ω' ω ≠ 0 := h0
    obtain ⟨-, -, hD⟩ := eraseCell_of_spongeHardwired_U_ne_zero _ _ .k' ω.1 ω'.1 ω.2 ω'.2 h'
    have hdk : ω'.2.1.2.1 = ω.2.1.2.1 := by simpa [eraseCell] using congrArg (fun d : DbReg X Z ↦ d.2.1) hD
    rw [hdk, mul_comm]


omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] [Fintype M] in
private theorem countDiag_conjTranspose (sel : X → Prop) :
    (countDiag (X := X) (Z := Z) (M := M) sel)ᴴ = countDiag (X := X) (Z := Z) (M := M) sel := by
  ext a b
  simp only [conjTranspose_apply, countDiag, diagonal_apply]
  by_cases h : b = a
  · subst h; simp
  · simp [h, Ne.symm h]

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
private theorem trace_countDiag_conj_of_commute {A : Type} [Fintype A] [DecidableEq A]
    (sel : X → Prop) {U : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ}
    (hU : Uᴴ * U = 1)
    (hcomm : ((1 : Matrix A A ℂ) ⊗ₖ countDiag (X := X) (Z := Z) (M := M) sel) * U =
      U * ((1 : Matrix A A ℂ) ⊗ₖ countDiag (X := X) (Z := Z) (M := M) sel))
    (σ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ) :
    (((1 : Matrix A A ℂ) ⊗ₖ countDiag (X := X) (Z := Z) (M := M) sel) * MatrixMap.conj U σ).trace.re =
      (((1 : Matrix A A ℂ) ⊗ₖ countDiag (X := X) (Z := Z) (M := M) sel) * σ).trace.re := by
  let D := (1 : Matrix A A ℂ) ⊗ₖ countDiag (X := X) (Z := Z) (M := M) sel
  have hc : D * U = U * D := hcomm
  have h1 : (D * (U * σ * Uᴴ)).trace = (D * σ).trace := by
    calc (D * (U * σ * Uᴴ)).trace
        = (D * U * σ * Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (D * U * σ)).trace := Matrix.trace_mul_comm _ _
      _ = (Uᴴ * U * D * σ).trace := by rw [hc]; simp only [Matrix.mul_assoc]
      _ = (D * σ).trace := by rw [hU, Matrix.one_mul]
  exact congrArg Complex.re h1

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
private theorem commute_countDiag_subOp {P : ℕ} {A Y E : Type} [Fintype A] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E] [DecidableEq E] (sel : X → Prop) :
    ((1 : Matrix (_root_.Quantum.Parallel.Lane P A Y E) (_root_.Quantum.Parallel.Lane P A Y E) ℂ) ⊗ₖ
        countDiag (X := X) (Z := Z) (M := M) sel) *
      (subOp (P := P) (A := A) (Y := Y) (E := E) (S := HwReg X Z M)) =
    subOp *
      ((1 : Matrix (_root_.Quantum.Parallel.Lane P A Y E) (_root_.Quantum.Parallel.Lane P A Y E) ℂ) ⊗ₖ
        countDiag (X := X) (Z := Z) (M := M) sel) := by
  ext ω' ω
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, countDiag, diagonal_apply]
  have hl : (∑ x, (if ω'.1 = x.1 then (1 : ℂ) else 0) *
      (if ω'.2 = x.2 then (countK sel ω'.2.1.2.1 : ℂ) else 0) * subOp x ω) =
      (countK sel ω'.2.1.2.1 : ℂ) * subOp ω' ω := by
    rw [Finset.sum_eq_single ω']
    · simp
    · intro x _ hne
      by_cases h1 : ω'.1 = x.1
      · have h2 : ω'.2 ≠ x.2 := fun h2 ↦ hne (Prod.ext h1.symm h2.symm)
        simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ ω') h
  have hr : (∑ x, subOp ω' x * ((if x.1 = ω.1 then (1 : ℂ) else 0) *
      (if x.2 = ω.2 then (countK sel x.2.1.2.1 : ℂ) else 0))) =
      subOp ω' ω * (countK sel ω.2.1.2.1 : ℂ) := by
    rw [Finset.sum_eq_single ω]
    · simp
    · intro x _ hne
      by_cases h1 : x.1 = ω.1
      · have h2 : x.2 ≠ ω.2 := fun h2 ↦ hne (Prod.ext h1 h2)
        simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ ω) h
  rw [hl, hr]
  by_cases h0 : subOp ω' ω = 0
  · simp [h0]
  · have hsnd := congrArg Prod.snd (keeps_subOp ω ω' h0)
    simp only at hsnd; rw [hsnd, mul_comm]

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
private theorem commute_countDiag_subOp_conjTranspose {P : ℕ} {A Y E : Type} [Fintype A]
    [DecidableEq A] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E] [DecidableEq E]
    (sel : X → Prop) :
    ((1 : Matrix (_root_.Quantum.Parallel.Lane P A Y E) (_root_.Quantum.Parallel.Lane P A Y E) ℂ) ⊗ₖ
        countDiag (X := X) (Z := Z) (M := M) sel) *
      (subOp (P := P) (A := A) (Y := Y) (E := E) (S := HwReg X Z M))ᴴ =
    subOpᴴ *
      ((1 : Matrix (_root_.Quantum.Parallel.Lane P A Y E) (_root_.Quantum.Parallel.Lane P A Y E) ℂ) ⊗ₖ
        countDiag (X := X) (Z := Z) (M := M) sel) := by
  have h := congrArg conjTranspose (commute_countDiag_subOp (X := X) (Z := Z) (P := P) (A := A)
    (Y := Y) (E := E) (M := M) sel)
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
    countDiag_conjTranspose] at h
  exact h.symm

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] [Fintype M] in
private theorem wireOp_countDiag {P : ℕ} {A Y E : Type} [Fintype A] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] (sel : X → Prop) (j : Fin P) :
    wireOp (E := E) j ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ countDiag (X := X) (Z := Z) (M := M) sel) =
      (1 : Matrix (_root_.Quantum.Parallel.Lane P A Y E) (_root_.Quantum.Parallel.Lane P A Y E) ℂ) ⊗ₖ
        countDiag (X := X) (Z := Z) (M := M) sel := by
  ext ω' ω
  rw [wireOp_apply]
  simp only [kroneckerMap_apply, Matrix.one_apply, countDiag, diagonal_apply]
  by_cases h1 : ω'.1 = ω.1
  · have hc : ω'.1.2 = ω.1.2 ∧ ∀ k, k ≠ j → ω'.1.1 k = ω.1.1 k := by
      rw [h1]; exact ⟨rfl, fun _ _ ↦ rfl⟩
    simp [h1]
  · by_cases hc : ω'.1.2 = ω.1.2 ∧ ∀ k, k ≠ j → ω'.1.1 k = ω.1.1 k
    · have hj : ω'.1.1 j ≠ ω.1.1 j := by
        intro hj
        apply h1
        apply Prod.ext
        · funext k
          by_cases hkj : k = j
          · subst hkj; exact hj
          · exact hc.2 k hkj
        · exact hc.1
      simp [hc, hj, h1]
    · simp [hc, h1]

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
private theorem commute_countDiag_ind {A : Type} [Fintype A] [DecidableEq A]
    (sel : X → Prop) (p : A × HwReg X Z M → Prop) :
    ((1 : Matrix A A ℂ) ⊗ₖ countDiag (X := X) (Z := Z) (M := M) sel) * _root_.Quantum.Parallel.ind p =
      _root_.Quantum.Parallel.ind p * ((1 : Matrix A A ℂ) ⊗ₖ countDiag (X := X) (Z := Z) (M := M) sel) := by
  classical
  ext ω' ω
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, countDiag,
    _root_.Quantum.Parallel.ind, diagonal_apply]
  rw [Finset.sum_eq_single ω (fun x _ hne ↦ by simp [hne]) (by simp),
    Finset.sum_eq_single ω' (fun x _ hne ↦ by simp [Ne.symm hne]) (by simp)]
  by_cases h : ω' = ω
  · subst h; simp [mul_comm]
  · have h12 : ¬(ω'.1 = ω.1 ∧ ω'.2 = ω.2) := fun ⟨h1, h2⟩ ↦ h (Prod.ext h1 h2)
    by_cases h1 : ω'.1 = ω.1
    · have h2 : ω'.2 ≠ ω.2 := fun h2 ↦ h12 ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]

omit [Nonempty X] [Nonempty Z] in
private theorem commute_countDiag_layerOp_of {P : ℕ} {A Y E : Type} [Fintype A] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype E] [DecidableEq E]
    (read : HwReg X Z M → A → Y) (sel : X → Prop)
    (hcomm : ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ countDiag (X := X) (Z := Z) (M := M) sel) *
        portOp (compressReg X Z M) read =
      portOp (compressReg X Z M) read *
        ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ countDiag (X := X) (Z := Z) (M := M) sel)) :
    ((1 : Matrix (_root_.Quantum.Parallel.Lane P A Y E) (_root_.Quantum.Parallel.Lane P A Y E) ℂ) ⊗ₖ
        countDiag (X := X) (Z := Z) (M := M) sel) *
      layerOp (P := P) (E := E) (compressReg X Z M) (allRead read) =
    layerOp (P := P) (E := E) (compressReg X Z M) (allRead read) *
      ((1 : Matrix (_root_.Quantum.Parallel.Lane P A Y E) (_root_.Quantum.Parallel.Lane P A Y E) ℂ) ⊗ₖ
        countDiag (X := X) (Z := Z) (M := M) sel) := by
  let D := (1 : Matrix (_root_.Quantum.Parallel.Lane P A Y E) (_root_.Quantum.Parallel.Lane P A Y E) ℂ) ⊗ₖ
      countDiag (X := X) (Z := Z) (M := M) sel
  have hcomm_rep (j : Fin P) :
      D * repW (P := P) (E := E) (compressReg X Z M) read j =
        repW (P := P) (E := E) (compressReg X Z M) read j * D := by
    rw [repW_eq read compressReg_mul_self j]
    have hw : D * wireOp (E := E) j (portOp (compressReg X Z M) read) =
        wireOp (E := E) j (portOp (compressReg X Z M) read) * D := by
      dsimp only [D]
      rw [← wireOp_countDiag (E := E) sel j, ← wireOp_mul, ← wireOp_mul, hcomm]
    have hi : D * _root_.Quantum.Parallel.ind (isRep (P := P) (A := A) (Y := Y) (E := E) (S := HwReg X Z M) j) =
        _root_.Quantum.Parallel.ind (isRep (P := P) (A := A) (Y := Y) (E := E) (S := HwReg X Z M) j) * D :=
      commute_countDiag_ind sel _
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, ← Matrix.mul_assoc, hi, Matrix.mul_assoc, hw, ← Matrix.mul_assoc]
  have hcomm_prod : ∀ l : List (Matrix (_root_.Quantum.Parallel.Lane P A Y E × HwReg X Z M)
      (_root_.Quantum.Parallel.Lane P A Y E × HwReg X Z M) ℂ),
      (∀ B ∈ l, D * B = B * D) → D * l.prod = l.prod * D := fun l ↦ by
    induction l with
    | nil => intro _; simp
    | cons B ls ih =>
        intro h
        rw [List.prod_cons, ← Matrix.mul_assoc, h B List.mem_cons_self, Matrix.mul_assoc,
          ih fun C hC ↦ h C (List.mem_cons_of_mem _ hC), ← Matrix.mul_assoc]
  have hV : layerOp (P := P) (E := E) (compressReg X Z M) (allRead read) =
      (subOp (S := HwReg X Z M))ᴴ * ((List.ofFn (repW (P := P) (E := E) (compressReg X Z M) read)).prod * subOp) := by
    calc layerOp (P := P) (E := E) (compressReg X Z M) (allRead read)
        = (subOp (S := HwReg X Z M))ᴴ * subOp * layerOp (compressReg X Z M) (allRead read) := by
          rw [conjTranspose_subOp_mul_self, Matrix.one_mul]
      _ = _ := by
          rw [Matrix.mul_assoc, subOp_mul_layerOp_allRead, prod_repW (E := E) read compressReg_mul_self]
  change D * layerOp (P := P) (E := E) (compressReg X Z M) (allRead read) =
      layerOp (P := P) (E := E) (compressReg X Z M) (allRead read) * D
  have hsub1 : D * (subOp (S := HwReg X Z M))ᴴ = (subOp (S := HwReg X Z M))ᴴ * D :=
    commute_countDiag_subOp_conjTranspose (X := X) (Z := Z) sel
  have hsub2 : D * (subOp (S := HwReg X Z M)) = (subOp (S := HwReg X Z M)) * D :=
    commute_countDiag_subOp (X := X) (Z := Z) sel
  have hpr : D * (List.ofFn (repW (P := P) (E := E) (compressReg X Z M) read)).prod =
      (List.ofFn (repW (P := P) (E := E) (compressReg X Z M) read)).prod * D :=
    hcomm_prod _ fun B hB ↦ by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hB; exact hcomm_rep j
  rw [hV, ← Matrix.mul_assoc, hsub1, Matrix.mul_assoc, ← Matrix.mul_assoc D _ subOp, hpr,
    Matrix.mul_assoc, hsub2]
  simp only [Matrix.mul_assoc]

omit [Nonempty X] [Nonempty Z] in
/-- A single-wire framed call `wireOp j` on port `k` raises `countPot` by at most `tr ρ`. -/
private theorem trace_countDiag_conj_wireOp_k_le {P : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (sel : X → Prop) (j : Fin P)
    {ρ : Matrix (_root_.Quantum.Parallel.Lane P X Z E × HwReg X Z M)
      (_root_.Quantum.Parallel.Lane P X Z E × HwReg X Z M) ℂ} (hρ : ρ.PosSemidef) :
    (((1 : Matrix (_root_.Quantum.Parallel.Lane P X Z E) (_root_.Quantum.Parallel.Lane P X Z E) ℂ) ⊗ₖ
        countDiag (X := X) (Z := Z) (M := M) sel) *
      MatrixMap.conj (wireOp (E := E) j (portOp (compressReg X Z M) kRead)) ρ).trace.re ≤
    (((1 : Matrix (_root_.Quantum.Parallel.Lane P X Z E) (_root_.Quantum.Parallel.Lane P X Z E) ℂ) ⊗ₖ
        countDiag (X := X) (Z := Z) (M := M) sel) * ρ).trace.re + ρ.trace.re := by
  let e := wireEquiv (P := P) (A := X) (Y := Z) (E := E) (S := HwReg X Z M) j
  let U := portOp (compressReg X Z M) (kRead (X := X) (Z := Z) (M := M))
  let D := (1 : Matrix (X × Z) (X × Z) ℂ) ⊗ₖ countDiag (X := X) (Z := Z) (M := M) sel
  let ρ' := ρ.submatrix e.symm e.symm
  have hρ' : ρ'.PosSemidef := hρ.submatrix e.symm
  have hconj : (MatrixMap.conj (wireOp (E := E) j U) ρ).submatrix e.symm e.symm =
      MatrixMap.conj (U ⊗ₖ (1 : Matrix (({i : Fin P // i ≠ j} → X × Z) × E)
        (({i : Fin P // i ≠ j} → X × Z) × E) ℂ)) ρ' := by
    change ((wireOp (E := E) j U) * ρ * (wireOp (E := E) j U)ᴴ).submatrix e.symm e.symm = _
    simp only [wireOp, conjTranspose_submatrix]
    rw [← submatrix_mul_equiv _ _ _ e.symm, ← submatrix_mul_equiv _ _ _ e.symm]
    have hsub (A : Matrix (((X × Z) × HwReg X Z M) × (({i : Fin P // i ≠ j} → X × Z) × E))
        (((X × Z) × HwReg X Z M) × (({i : Fin P // i ≠ j} → X × Z) × E)) ℂ) :
        (A.submatrix e e).submatrix e.symm e.symm = A := by
      ext a c; simp
    rw [hsub, hsub]
    rfl
  have htr_eq (σ : Matrix (_root_.Quantum.Parallel.Lane P X Z E × HwReg X Z M)
      (_root_.Quantum.Parallel.Lane P X Z E × HwReg X Z M) ℂ) :
      (((1 : Matrix _ _ ℂ) ⊗ₖ countDiag (X := X) (Z := Z) (M := M) sel) * σ).trace.re =
      ∑ r, (D * Matrix.of fun (x' x : (X × Z) × HwReg X Z M) ↦ σ (e.symm (x', r)) (e.symm (x, r))).trace.re := by
    rw [trace_countDiag_eq_sum]
    have hsum := Fintype.sum_equiv e.symm
      (fun p ↦ (countK sel (e.symm p).2.1.2.1 : ℝ) * (σ (e.symm p) (e.symm p)).re)
      (fun q ↦ (countK sel q.2.1.2.1 : ℝ) * (σ q q).re) (fun _ ↦ rfl)
    rw [← hsum, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [trace_countDiag_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsnd : (e.symm (x, r)).2 = x.2 := snd_wireEquiv_symm j x r
    rw [hsnd]
    rfl
  have htr_tot : ρ.trace.re =
      ∑ r, (Matrix.of fun (x' x : (X × Z) × HwReg X Z M) ↦ ρ (e.symm (x', r)) (e.symm (x, r))).trace.re := by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    have hsum := Fintype.sum_equiv e.symm
      (fun p ↦ (ρ (e.symm p) (e.symm p)).re) (fun q ↦ (ρ q q).re) (fun _ ↦ rfl)
    rw [← hsum, Fintype.sum_prod_type_right]
    rfl
  rw [htr_eq, htr_eq, htr_tot, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  let σr : Matrix ((X × Z) × HwReg X Z M) ((X × Z) × HwReg X Z M) ℂ :=
    Matrix.of fun x' x ↦ ρ (e.symm (x', r)) (e.symm (x, r))
  have hσr : σr.PosSemidef := hρ'.submatrix (fun x ↦ (x, r))
  have hslice : (Matrix.of fun (x' x : (X × Z) × HwReg X Z M) ↦
      (MatrixMap.conj (wireOp (E := E) j U) ρ) (e.symm (x', r)) (e.symm (x, r))) =
      MatrixMap.conj U σr := by
    ext x' x
    have h1 := congrArg (fun M : Matrix _ _ ℂ ↦ M (x', r) (x, r)) hconj
    simp only [submatrix_apply, MatrixMap.conj_apply, Matrix.mul_apply, conjTranspose_apply,
      kroneckerMap_apply, Matrix.one_apply] at h1
    simp only [of_apply, MatrixMap.conj_apply, Matrix.mul_apply, conjTranspose_apply, σr]
    rw [h1]
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single r
      (fun r' _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne.symm]) (by simp)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [↓reduceIte, mul_one]
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single r
      (fun r' _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne.symm]) (by simp)]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ by simp [ρ', submatrix_apply]
  rw [hslice]
  exact trace_countDiag_conj_kRead_le sel hσr

omit [Nonempty X] [Nonempty Z] in
/-- A single-wire `repW` on port `k` raises `countPot` by at most `tr ρ`. -/
theorem trace_countDiag_conj_repW_k_le {P : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (sel : X → Prop) (j : Fin P)
    {ρ : Matrix (_root_.Quantum.Parallel.Lane P X Z E × HwReg X Z M)
      (_root_.Quantum.Parallel.Lane P X Z E × HwReg X Z M) ℂ} (hρ : ρ.PosSemidef) :
    (((1 : Matrix (_root_.Quantum.Parallel.Lane P X Z E) (_root_.Quantum.Parallel.Lane P X Z E) ℂ) ⊗ₖ
        countDiag (X := X) (Z := Z) (M := M) sel) *
      MatrixMap.conj (repW (P := P) (E := E) (compressReg X Z M) kRead j) ρ).trace.re ≤
    (((1 : Matrix (_root_.Quantum.Parallel.Lane P X Z E) (_root_.Quantum.Parallel.Lane P X Z E) ℂ) ⊗ₖ
        countDiag (X := X) (Z := Z) (M := M) sel) * ρ).trace.re + ρ.trace.re := by
  let D := (1 : Matrix (_root_.Quantum.Parallel.Lane P X Z E) (_root_.Quantum.Parallel.Lane P X Z E) ℂ) ⊗ₖ
      countDiag (X := X) (Z := Z) (M := M) sel
  let Pj := _root_.Quantum.Parallel.ind (isRep (P := P) (A := X) (Y := Z) (E := E) (S := HwReg X Z M) j)
  let Qj := 1 - Pj
  let W := wireOp (E := E) j (portOp (compressReg X Z M) (kRead (X := X) (Z := Z) (M := M)))
  have hPjH : Pjᴴ = Pj := conjTranspose_ind _
  have hPj2 : Pj * Pj = Pj := by simp only [Pj, ind_mul_ind, and_self]
  have hQjH : Qjᴴ = Qj := by simp only [Qj, conjTranspose_sub, conjTranspose_one, hPjH]
  have hQj2 : Qj * Qj = Qj := by
    simp only [Qj, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPj2, sub_self, sub_zero]
  have hPQ : Pj * Qj = 0 := by simp only [Qj, Matrix.mul_sub, Matrix.mul_one, hPj2, sub_self]
  have hQP : Qj * Pj = 0 := by simp only [Qj, Matrix.sub_mul, Matrix.one_mul, hPj2, sub_self]
  have hDP : D * Pj = Pj * D := commute_countDiag_ind sel _
  have hDQ : D * Qj = Qj * D := by
    simp only [Qj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hDP]
  have hPW : Pj * W = W * Pj := by
    classical
    ext ω' ω
    simp only [Pj, _root_.Quantum.Parallel.ind, diagonal_mul, mul_diagonal, W, wireOp_apply]
    by_cases hc : ω'.1.2 = ω.1.2 ∧ ∀ k, k ≠ j → ω'.1.1 k = ω.1.1 k
    · simp only [hc]
      by_cases h0 : portOp (compressReg X Z M) (kRead (X := X) (Z := Z) (M := M)) (ω'.1.1 j, ω'.2) (ω.1.1 j, ω.2) = 0
      · simp [h0]
      · have hj := keeps_portOp_addr (compressReg X Z M) (kRead (X := X) (Z := Z) (M := M)) _ _ h0
        have haddr : addr ω'.1 = addr ω.1 := funext fun k ↦ by
          by_cases hkj : k = j
          · subst hkj; exact hj
          · exact congrArg Prod.fst (hc.2 k hkj)
        have hrep : isRep j ω' ↔ isRep j ω := by simp only [isRep, haddr]
        by_cases hr : isRep j ω'
        · simp [hr, hrep.mp hr]
        · simp [hr, mt hrep.mpr hr]
    · simp [hc]
  have hPWH : Pj * Wᴴ = Wᴴ * Pj := by
    have := congrArg conjTranspose hPW
    rw [conjTranspose_mul, conjTranspose_mul, hPjH] at this
    exact this.symm
  have hrep : repW (P := P) (E := E) (compressReg X Z M) kRead j = Pj * W + Qj :=
    repW_eq kRead compressReg_mul_self j
  let ρP := MatrixMap.conj Pj ρ
  let ρQ := MatrixMap.conj Qj ρ
  have hρP : ρP.PosSemidef := posSemidef_conj _ hρ
  have hρQ : ρQ.PosSemidef := posSemidef_conj _ hρ
  have htr_split : (D * MatrixMap.conj (repW (P := P) (E := E) (compressReg X Z M) kRead j) ρ).trace =
      (D * MatrixMap.conj W ρP).trace + (D * ρQ).trace := by
    rw [hrep]
    change (D * ((Pj * W + Qj) * ρ * (Pj * W + Qj)ᴴ)).trace =
      (D * (W * (Pj * ρ * Pjᴴ) * Wᴴ)).trace + (D * (Qj * ρ * Qjᴴ)).trace
    rw [conjTranspose_add, conjTranspose_mul, hPjH, hQjH]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
    have h1 : Pj * W * ρ * (Wᴴ * Pj) = W * (Pj * ρ * Pj) * Wᴴ := by
      calc Pj * W * ρ * (Wᴴ * Pj)
          = W * Pj * ρ * (Pj * Wᴴ) := by rw [hPW, hPWH]
        _ = W * (Pj * ρ * Pj) * Wᴴ := by simp only [Matrix.mul_assoc]
    have h2 : (D * (Pj * W * ρ * Qj)).trace = 0 := by
      calc (D * (Pj * W * ρ * Qj)).trace
          = ((D * (Pj * W * ρ)) * Qj).trace := by simp only [Matrix.mul_assoc]
        _ = (Qj * (D * (Pj * W * ρ))).trace := Matrix.trace_mul_comm _ _
        _ = ((Qj * D) * Pj * W * ρ).trace := by simp only [Matrix.mul_assoc]
        _ = (D * (Qj * Pj) * W * ρ).trace := by rw [← hDQ]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hQP, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
    have h3 : (D * (Qj * ρ * (Wᴴ * Pj))).trace = 0 := by
      calc (D * (Qj * ρ * (Wᴴ * Pj))).trace
          = ((D * (Qj * ρ * Wᴴ)) * Pj).trace := by simp only [Matrix.mul_assoc]
        _ = (Pj * (D * (Qj * ρ * Wᴴ))).trace := Matrix.trace_mul_comm _ _
        _ = ((Pj * D) * Qj * ρ * Wᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (D * (Pj * Qj) * ρ * Wᴴ).trace := by rw [← hDP]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPQ, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
    rw [h1, h2, h3, add_zero, zero_add]
  have htr_D : (D * ρP).trace + (D * ρQ).trace = (D * ρ).trace := by
    have hP : (D * ρP).trace = (D * Pj * ρ).trace := by
      change (D * (Pj * ρ * Pjᴴ)).trace = _
      rw [hPjH]
      calc (D * (Pj * ρ * Pj)).trace
          = ((D * Pj * ρ) * Pj).trace := by simp only [Matrix.mul_assoc]
        _ = (Pj * (D * Pj * ρ)).trace := Matrix.trace_mul_comm _ _
        _ = ((Pj * D) * Pj * ρ).trace := by simp only [Matrix.mul_assoc]
        _ = (D * (Pj * Pj) * ρ).trace := by rw [← hDP]; simp only [Matrix.mul_assoc]
        _ = (D * Pj * ρ).trace := by rw [hPj2]
    have hQ : (D * ρQ).trace = (D * Qj * ρ).trace := by
      change (D * (Qj * ρ * Qjᴴ)).trace = _
      rw [hQjH]
      calc (D * (Qj * ρ * Qj)).trace
          = ((D * Qj * ρ) * Qj).trace := by simp only [Matrix.mul_assoc]
        _ = (Qj * (D * Qj * ρ)).trace := Matrix.trace_mul_comm _ _
        _ = ((Qj * D) * Qj * ρ).trace := by simp only [Matrix.mul_assoc]
        _ = (D * (Qj * Qj) * ρ).trace := by rw [← hDQ]; simp only [Matrix.mul_assoc]
        _ = (D * Qj * ρ).trace := by rw [hQj2]
    rw [hP, hQ, ← Matrix.trace_add, ← Matrix.add_mul, ← Matrix.mul_add]
    have hPQ1 : Pj + Qj = 1 := by simp only [Qj, add_sub_cancel]
    rw [hPQ1, Matrix.mul_one]
  have htr_tot : ρP.trace + ρQ.trace = ρ.trace := by
    have hP : ρP.trace = (Pj * ρ).trace := by
      change (Pj * ρ * Pjᴴ).trace = _
      rw [hPjH, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPj2]
    have hQ : ρQ.trace = (Qj * ρ).trace := by
      change (Qj * ρ * Qjᴴ).trace = _
      rw [hQjH, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQj2]
    rw [hP, hQ, ← Matrix.trace_add, ← Matrix.add_mul]
    have hPQ1 : Pj + Qj = 1 := by simp only [Qj, add_sub_cancel]
    rw [hPQ1, Matrix.one_mul]
  have hleW := trace_countDiag_conj_wireOp_k_le sel j hρP
  have hP_le : ρP.trace.re ≤ ρ.trace.re := by
    have hre := congrArg Complex.re htr_tot
    rw [Complex.add_re] at hre
    linarith [hρQ.trace_re_nonneg]
  have hsplit_re := congrArg Complex.re htr_split
  have hD_re := congrArg Complex.re htr_D
  rw [Complex.add_re] at hsplit_re hD_re
  change (D * MatrixMap.conj (repW (P := P) (E := E) (compressReg X Z M) kRead j) ρ).trace.re ≤
    (D * ρ).trace.re + ρ.trace.re
  linarith

omit [Nonempty X] [Nonempty Z] in
private theorem trace_countDiag_conj_layerOp_k_le {P : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (sel : X → Prop)
    {σ : Matrix (_root_.Quantum.Parallel.Lane P X Z E × HwReg X Z M)
      (_root_.Quantum.Parallel.Lane P X Z E × HwReg X Z M) ℂ} (hσ : σ.PosSemidef) :
    (((1 : Matrix (_root_.Quantum.Parallel.Lane P X Z E) (_root_.Quantum.Parallel.Lane P X Z E) ℂ) ⊗ₖ
        countDiag (M := M) sel) *
      MatrixMap.conj (layerOp (P := P) (E := E) (compressReg X Z M) (allRead kRead)) σ).trace.re ≤
    (((1 : Matrix (_root_.Quantum.Parallel.Lane P X Z E) (_root_.Quantum.Parallel.Lane P X Z E) ℂ) ⊗ₖ
        countDiag (M := M) sel) * σ).trace.re + (P : ℝ) * σ.trace.re := by
  have hV : layerOp (P := P) (E := E) (compressReg X Z M) (allRead kRead) =
      (subOp (S := HwReg X Z M))ᴴ * ((List.ofFn (repW (P := P) (E := E) (compressReg X Z M) kRead)).prod * subOp) := by
    calc layerOp (P := P) (E := E) (compressReg X Z M) (allRead kRead)
        = (subOp (S := HwReg X Z M))ᴴ * subOp * layerOp (compressReg X Z M) (allRead kRead) := by
          rw [conjTranspose_subOp_mul_self, Matrix.one_mul]
      _ = _ := by
          rw [Matrix.mul_assoc, subOp_mul_layerOp_allRead, prod_repW kRead compressReg_mul_self]
  rw [hV, MatrixMap.conj_mul, LinearMap.comp_apply, MatrixMap.conj_mul, LinearMap.comp_apply]
  rw [trace_countDiag_conj_of_commute sel
    (by rw [conjTranspose_conjTranspose]; exact subOp_mul_conjTranspose_self)
    (commute_countDiag_subOp_conjTranspose sel)]
  have hrepU (i : Fin P) :
      (repW (P := P) (E := E) (compressReg X Z M) kRead i)ᴴ *
        repW (P := P) (E := E) (compressReg X Z M) kRead i = 1 :=
    conjTranspose_layerOp_mul_self compressReg_mul_self conjTranspose_compressReg _
  have hprodU : ∀ (ks : List (Fin P)),
      (ks.map (repW (P := P) (E := E) (compressReg X Z M) kRead)).prodᴴ *
        (ks.map (repW (P := P) (E := E) (compressReg X Z M) kRead)).prod = 1 := fun ks ↦ by
    induction ks with
    | nil => simp
    | cons a as iha =>
        rw [List.map_cons, List.prod_cons, conjTranspose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc _ (repW _ _ a), hrepU a, Matrix.one_mul, iha]
  have hprod_le : ∀ (l : List (Fin P))
      (τ : Matrix (_root_.Quantum.Parallel.Lane P X Z E × HwReg X Z M)
        (_root_.Quantum.Parallel.Lane P X Z E × HwReg X Z M) ℂ), τ.PosSemidef →
      (((1 : Matrix (_root_.Quantum.Parallel.Lane P X Z E) (_root_.Quantum.Parallel.Lane P X Z E) ℂ) ⊗ₖ
          countDiag (X := X) (Z := Z) (M := M) sel) *
        MatrixMap.conj (l.map (repW (P := P) (E := E) (compressReg X Z M) kRead)).prod τ).trace.re ≤
      (((1 : Matrix (_root_.Quantum.Parallel.Lane P X Z E) (_root_.Quantum.Parallel.Lane P X Z E) ℂ) ⊗ₖ
          countDiag (X := X) (Z := Z) (M := M) sel) * τ).trace.re + (l.length : ℝ) * τ.trace.re := fun l ↦ by
    induction l with
    | nil => intro τ _; simp
    | cons j js ih =>
        intro τ hτ
        rw [List.map_cons, List.prod_cons, MatrixMap.conj_mul, LinearMap.comp_apply]
        have hτ' : (MatrixMap.conj (js.map (repW (P := P) (E := E) (compressReg X Z M) kRead)).prod τ).PosSemidef :=
          posSemidef_conj _ hτ
        have htr_τ' : (MatrixMap.conj (js.map (repW (P := P) (E := E) (compressReg X Z M) kRead)).prod τ).trace.re =
            τ.trace.re := by
          have h1 : ((js.map (repW (P := P) (E := E) (compressReg X Z M) kRead)).prod * τ *
              (js.map (repW (P := P) (E := E) (compressReg X Z M) kRead)).prodᴴ).trace = τ.trace := by
            rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hprodU js, Matrix.one_mul]
          exact congrArg Complex.re h1
        have h1 := trace_countDiag_conj_repW_k_le sel j hτ'
        have h2 := ih τ hτ
        rw [htr_τ'] at h1
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
  rw [List.ofFn_eq_map]
  have hres := hprod_le (List.finRange P) (MatrixMap.conj (subOp (S := HwReg X Z M)) σ)
    (posSemidef_conj _ hσ)
  rw [List.length_finRange, trace_countDiag_conj_of_commute sel conjTranspose_subOp_mul_self
    (commute_countDiag_subOp sel)] at hres
  have htr_sub : (MatrixMap.conj (subOp (S := HwReg X Z M)) σ).trace.re = σ.trace.re := by
    have h1 : (subOp * σ * (subOp (S := HwReg X Z M))ᴴ).trace = σ.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_subOp_mul_self, Matrix.one_mul]
    exact congrArg Complex.re h1
  rwa [htr_sub] at hres

omit [Nonempty X] [Nonempty Z] in
/-- **Parallel mixed-sublayer Loewner counting bound**:
for any `m`-lane mixed sublayer `V = hwPort (layerRead read2 b)`,
`countPot sel (conj V ρ) ≤ countPot sel ρ + m * tr ρ`! -/
theorem countPot_hwPort_layerRead_le {P : ℕ} (b : Fin P → SpongePort)
    (sel : X → Prop)
    {ρ : Matrix (Round.Lane X Z b × HwReg X Z M) (Round.Lane X Z b × HwReg X Z M) ℂ}
    (hρ : ρ.PosSemidef) :
    countPot sel (MatrixMap.conj (hwPort (layerRead (read2 (X := X) (Z := Z) (M := M)) b)) ρ) ≤
      countPot sel ρ + (P : ℝ≥0∞) * ENNReal.ofReal ρ.trace.re := by
  have hgroup_eq (p : SpongePort)
      (hcomm : ((1 : Matrix (Round.Addr X Z p × Round.Resp X Z p) (Round.Addr X Z p × Round.Resp X Z p) ℂ) ⊗ₖ
          countDiag (M := M) sel) * portOp (compressReg X Z M) (read2 p) =
        portOp (compressReg X Z M) (read2 p) *
          ((1 : Matrix (Round.Addr X Z p × Round.Resp X Z p) (Round.Addr X Z p × Round.Resp X Z p) ℂ) ⊗ₖ
            countDiag (M := M) sel))
      (σ : Matrix (Round.Lane X Z b × HwReg X Z M) (Round.Lane X Z b × HwReg X Z M) ℂ) :
      (((1 : Matrix (Round.Lane X Z b) (Round.Lane X Z b) ℂ) ⊗ₖ countDiag (M := M) sel) *
        MatrixMap.conj (groupOp (compressReg X Z M) read2 b p) σ).trace.re =
      (((1 : Matrix (Round.Lane X Z b) (Round.Lane X Z b) ℂ) ⊗ₖ countDiag (M := M) sel) * σ).trace.re := by
    let e := groupEquiv (X := X) (Z := Z) (S := HwReg X Z M) b p
    have hD_sub : ((1 : Matrix (_root_.Quantum.Parallel.Lane (cnt b p) (Round.Addr X Z p) (Round.Resp X Z p) (Rest X Z b p)) _ ℂ) ⊗ₖ
        countDiag (M := M) sel).submatrix e e =
        (1 : Matrix (Round.Lane X Z b) (Round.Lane X Z b) ℂ) ⊗ₖ countDiag (M := M) sel := by
      ext ω' ω
      simp only [submatrix_apply, kroneckerMap_apply, Matrix.one_apply, countDiag, diagonal_apply,
        e, groupEquiv, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply,
        (laneEquiv b p).injective.eq_iff]
    refine trace_countDiag_conj_of_commute (X := X) (Z := Z) sel
      (conjTranspose_submatrix_mul_self
        (conjTranspose_layerOp_mul_self compressReg_mul_self conjTranspose_compressReg _) _) ?_ σ
    rw [← hD_sub]
    change ((1 ⊗ₖ countDiag (X := X) (Z := Z) (M := M) sel).submatrix e e) *
        ((layerOp (compressReg X Z M) (allRead (read2 p))).submatrix e e) =
      ((layerOp (compressReg X Z M) (allRead (read2 p))).submatrix e e) *
        ((1 ⊗ₖ countDiag (X := X) (Z := Z) (M := M) sel).submatrix e e)
    rw [submatrix_mul_equiv _ _ _ e, submatrix_mul_equiv _ _ _ e,
      commute_countDiag_layerOp_of (X := X) (Z := Z) (read2 p) sel hcomm]
  have hreal :
      (((1 : Matrix (Round.Lane X Z b) (Round.Lane X Z b) ℂ) ⊗ₖ countDiag (X := X) (Z := Z) (M := M) sel) *
        MatrixMap.conj (hwPort (layerRead (read2 (X := X) (Z := Z) (M := M)) b)) ρ).trace.re ≤
      (((1 : Matrix (Round.Lane X Z b) (Round.Lane X Z b) ℂ) ⊗ₖ countDiag (X := X) (Z := Z) (M := M) sel) * ρ).trace.re +
        (P : ℝ) * ρ.trace.re := by
    change (((1 : Matrix (Round.Lane X Z b) (Round.Lane X Z b) ℂ) ⊗ₖ countDiag (X := X) (Z := Z) (M := M) sel) *
        MatrixMap.conj (portOp (compressReg X Z M) (layerRead (read2 (X := X) (Z := Z) (M := M)) b)) ρ).trace.re ≤ _
    rw [portOp_layerRead_eq_groups b compressReg_mul_self,
      MatrixMap.conj_mul, LinearMap.comp_apply, MatrixMap.conj_mul, LinearMap.comp_apply]
    rw [hgroup_eq .k' (commute_countDiag_k'Read sel)]
    set ρ₁ := MatrixMap.conj (groupOp (compressReg X Z M) read2 b .h) ρ
    have hρ₁ : ρ₁.PosSemidef := posSemidef_conj _ hρ
    have htr_ρ₁ : ρ₁.trace.re = ρ.trace.re := by
      have hUh : (groupOp (compressReg X Z M) read2 b .h)ᴴ *
          groupOp (compressReg X Z M) read2 b .h = 1 :=
        conjTranspose_submatrix_mul_self
          (conjTranspose_layerOp_mul_self compressReg_mul_self conjTranspose_compressReg _) _
      have h1 : (groupOp (compressReg X Z M) read2 b .h * ρ *
          (groupOp (compressReg X Z M) read2 b .h)ᴴ).trace = ρ.trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUh, Matrix.one_mul]
      exact congrArg Complex.re h1
    let e : Round.Lane X Z b × HwReg X Z M ≃
        _root_.Quantum.Parallel.Lane (cnt b .k) X Z (Rest X Z b .k) × HwReg X Z M :=
      groupEquiv (X := X) (Z := Z) (S := HwReg X Z M) b .k
    let σ₀ : Matrix (_root_.Quantum.Parallel.Lane (cnt b .k) X Z (Rest X Z b .k) × HwReg X Z M)
        (_root_.Quantum.Parallel.Lane (cnt b .k) X Z (Rest X Z b .k) × HwReg X Z M) ℂ :=
      ρ₁.submatrix e.symm e.symm
    have hσ₀ : σ₀.PosSemidef := hρ₁.submatrix e.symm
    have htr_σ₀ : σ₀.trace.re = ρ₁.trace.re := by
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum, σ₀]
      exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    have hD_sub (τ : Matrix (_root_.Quantum.Parallel.Lane (cnt b .k) X Z (Rest X Z b .k) × HwReg X Z M)
        (_root_.Quantum.Parallel.Lane (cnt b .k) X Z (Rest X Z b .k) × HwReg X Z M) ℂ) :
        (((1 : Matrix (Round.Lane X Z b) (Round.Lane X Z b) ℂ) ⊗ₖ countDiag (X := X) (Z := Z) (M := M) sel) *
          τ.submatrix e e).trace.re =
        (((1 : Matrix _ _ ℂ) ⊗ₖ countDiag (X := X) (Z := Z) (M := M) sel) * τ).trace.re := by
      rw [trace_countDiag_eq_sum, trace_countDiag_eq_sum]
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    have hconj_sub : MatrixMap.conj (groupOp (compressReg X Z M) read2 b .k) ρ₁ =
        (MatrixMap.conj (layerOp (E := Rest X Z b .k) (compressReg X Z M) (allRead kRead)) σ₀).submatrix e e := by
      have hρ₁_eq : ρ₁ = σ₀.submatrix e e := by ext a c; simp [σ₀]
      conv_lhs => rw [hρ₁_eq]
      change (layerOp (E := Rest X Z b .k) (compressReg X Z M) (allRead kRead)).submatrix e e *
          (σ₀.submatrix e e) *
          ((layerOp (E := Rest X Z b .k) (compressReg X Z M) (allRead kRead)).submatrix e e)ᴴ = _
      rw [conjTranspose_submatrix, submatrix_mul_equiv _ _ _ e, submatrix_mul_equiv _ _ _ e]
      rfl
    have hD_ρ₁ : (((1 : Matrix (Round.Lane X Z b) (Round.Lane X Z b) ℂ) ⊗ₖ countDiag (X := X) (Z := Z) (M := M) sel) * ρ₁).trace.re =
        (((1 : Matrix _ _ ℂ) ⊗ₖ countDiag (X := X) (Z := Z) (M := M) sel) * σ₀).trace.re := by
      have hρ₁_eq : ρ₁ = σ₀.submatrix e e := by ext a c; simp [σ₀]
      rw [hρ₁_eq]; exact hD_sub σ₀
    rw [hconj_sub, hD_sub]
    refine (trace_countDiag_conj_layerOp_k_le sel hσ₀).trans ?_
    have hh_comm : ((1 : Matrix (Round.Addr X Z .h × Round.Resp X Z .h) (Round.Addr X Z .h × Round.Resp X Z .h) ℂ) ⊗ₖ
        countDiag (X := X) (Z := Z) (M := M) sel) * portOp (compressReg X Z M) (read2 .h) =
      portOp (compressReg X Z M) (read2 .h) *
        ((1 : Matrix (Round.Addr X Z .h × Round.Resp X Z .h) (Round.Addr X Z .h × Round.Resp X Z .h) ℂ) ⊗ₖ
          countDiag (X := X) (Z := Z) (M := M) sel) :=
      commute_countDiag_hRead (X := X) (Z := Z) (M := M) sel
    rw [← hD_ρ₁, htr_σ₀, hgroup_eq .h hh_comm, htr_ρ₁]
    have hcnt_le : (cnt b .k : ℝ) ≤ P := by
      exact_mod_cast (by have := cnt_add_cnt_add_cnt b; omega : cnt b .k ≤ P)
    exact add_le_add_right (mul_le_mul_of_nonneg_right hcnt_le hρ.trace_re_nonneg) _
  unfold countPot
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_add (trace_countDiag_nonneg sel hρ)
    (mul_nonneg (Nat.cast_nonneg P) hρ.trace_re_nonneg),
    ENNReal.ofReal_mul (Nat.cast_nonneg P), ENNReal.ofReal_natCast]

/-! ### Classical reads, projections, and grade upper bound for `countPot` -/

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
/-- Any complete Kraus family on `HwReg` whose operators preserve `countK sel` preserves `countPot`. -/
theorem sum_countPot_conj_eq_of_keeps {A ι : Type} [Fintype A] [DecidableEq A] [Fintype ι]
    (sel : X → Prop) (K : ι → Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ)
    (hK : ∑ r, (K r)ᴴ * K r = 1)
    (hkeeps : ∀ r ω' ω, K r ω' ω ≠ 0 → countK sel ω'.2.1.2.1 = countK sel ω.2.1.2.1)
    {ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ} (hρ : ρ.PosSemidef) :
    ∑ r, countPot sel (MatrixMap.conj (K r) ρ) = countPot sel ρ := by
  let D := (1 : Matrix A A ℂ) ⊗ₖ countDiag (X := X) (Z := Z) (M := M) sel
  have hcomm (r : ι) : D * K r = K r * D := by
    ext ω' ω
    simp only [D, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, countDiag, diagonal_apply]
    rw [Finset.sum_eq_single ω' (fun x _ hne ↦ by
        by_cases h1 : ω'.1 = x.1
        · have h2 : ω'.2 ≠ x.2 := fun h2 ↦ hne (Prod.ext h1.symm h2.symm)
          simp [h2]
        · simp [h1]) (by simp),
      Finset.sum_eq_single ω (fun x _ hne ↦ by
        by_cases h1 : x.1 = ω.1
        · have h2 : x.2 ≠ ω.2 := fun h2 ↦ hne (Prod.ext h1 h2)
          simp [h2]
        · simp [h1]) (by simp)]
    simp only [↓reduceIte, one_mul]
    by_cases h0 : K r ω' ω = 0
    · simp [h0]
    · rw [hkeeps r ω' ω h0, mul_comm]
  unfold countPot
  rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ trace_countDiag_nonneg sel (posSemidef_conj _ hρ)]
  congr 1
  have htr : (∑ r, (D * MatrixMap.conj (K r) ρ).trace) = (D * ρ).trace := by
    calc (∑ r, (D * MatrixMap.conj (K r) ρ).trace)
        = ∑ r, ((K r)ᴴ * K r * (D * ρ)).trace := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            change (D * (K r * ρ * (K r)ᴴ)).trace = _
            calc (D * (K r * ρ * (K r)ᴴ)).trace
                = ((D * K r * ρ) * (K r)ᴴ).trace := by simp only [Matrix.mul_assoc]
              _ = ((K r)ᴴ * (D * K r * ρ)).trace := Matrix.trace_mul_comm _ _
              _ = ((K r)ᴴ * (K r * D * ρ)).trace := by rw [hcomm r]
              _ = ((K r)ᴴ * K r * (D * ρ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((∑ r, (K r)ᴴ * K r) * (D * ρ)).trace := by
            rw [← Matrix.trace_sum, ← Finset.sum_mul]
      _ = (D * ρ).trace := by rw [hK, Matrix.one_mul]
  simpa only [Complex.re_sum] using congrArg Complex.re htr

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] [Fintype M] in
private theorem readKrausH_keeps_dk (z : Z) (upd : M → Option X → M) (r : Option X × M)
    {ω' ω : HwReg X Z M} (h : readKrausH z upd r ω' ω ≠ 0) :
    ω'.1.2.1 = ω.1.2.1 := by
  simp only [readKrausH, clsKraus, of_apply, kroneckerMap_apply, Matrix.one_apply] at h
  split_ifs at h <;> simp_all

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] [Fintype M] in
private theorem readKrausK'_keeps_dk (x : X) (upd : M → Option Z → M) (r : Option Z × M)
    {ω' ω : HwReg X Z M} (h : readKrausK' x upd r ω' ω ≠ 0) :
    ω'.1.2.1 = ω.1.2.1 := by
  simp only [readKrausK', clsKraus, of_apply, kroneckerMap_apply, Matrix.one_apply] at h
  split_ifs at h <;> simp_all

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] [Fintype M] in
private theorem readKrausK_keeps_countK {sel : X → Prop} {x : X} (hx : ¬sel x)
    (upd : M → Option Z → M) (r : Option Z × M)
    {ω' ω : HwReg X Z M} (h : readKrausK x upd r ω' ω ≠ 0) :
    countK sel ω'.1.2.1 = countK sel ω.1.2.1 := by
  simp only [readKrausK, clsKraus, of_apply, kroneckerMap_apply, Matrix.one_apply] at h
  have hcell : cellRead ω.2.1.2.1 x r.1 ω'.1.2.1 ω.1.2.1 ≠ 0 := by
    split_ifs at h <;> simp_all
  classical
  unfold countK
  congr 1; ext a
  by_cases hax : a = x
  · subst hax; simp [hx]
  · simp [cellRead_apply_ne_zero hcell a hax]

omit [Nonempty X] [Nonempty Z] in
/-- Classical reads `readH` and `readK'` preserve `countPot sel`, as does `readK x` when `¬sel x`. -/
theorem sum_countPot_hwRead_eq (sel : X → Prop) (c : HwRead X Z M)
    (hc : match c with | .readK x _ => ¬sel x | _ => True)
    {ρ : Matrix (Unit × HwReg X Z M) (Unit × HwReg X Z M) ℂ} (hρ : ρ.PosSemidef) :
    ∑ r, countPot sel (MatrixMap.conj (hwReadKraus c r) ρ) = countPot sel ρ := by
  refine sum_countPot_conj_eq_of_keeps sel (hwReadKraus c) (sum_hwReadKraus c) ?_ hρ
  intro r ω' ω h
  cases c with
  | readH z upd =>
      simp only [hwReadKraus, kroneckerMap_apply, Matrix.one_apply] at h
      exact congrArg (countK sel) (readKrausH_keeps_dk z upd r (right_ne_zero_of_mul h))
  | readK' x upd =>
      simp only [hwReadKraus, kroneckerMap_apply, Matrix.one_apply] at h
      exact congrArg (countK sel) (readKrausK'_keeps_dk x upd r (right_ne_zero_of_mul h))
  | readK x upd =>
      simp only [hwReadKraus, kroneckerMap_apply, Matrix.one_apply] at h
      exact readKrausK_keeps_countK hc upd r (right_ne_zero_of_mul h)

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
/-- Diagonal projection (`setProj G`) never increases `countPot`. -/
theorem countPot_setProj_le {A : Type} [Fintype A] [DecidableEq A] (sel : X → Prop)
    (G : Set (A × HwReg X Z M))
    {ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ} (hρ : ρ.PosSemidef) :
    countPot sel (MatrixMap.conj (setProj G) ρ) ≤ countPot sel ρ := by
  classical
  unfold countPot
  refine ENNReal.ofReal_le_ofReal ?_
  rw [trace_countDiag_eq_sum, trace_countDiag_eq_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hdiag : ((MatrixMap.conj (setProj G) ρ) p p).re =
      if p ∈ G then (ρ p p).re else 0 := by
    simp only [MatrixMap.conj_apply, Matrix.mul_apply, conjTranspose_apply, setProj, diagonal_apply]
    rw [Finset.sum_eq_single p (fun q _ hne ↦ by simp [Ne.symm hne]) (by simp),
      Finset.sum_eq_single p (fun q _ hne ↦ by simp [Ne.symm hne]) (by simp)]
    by_cases hp : p ∈ G <;> simp [hp]
  rw [hdiag]
  by_cases hp : p ∈ G
  · simp [hp]
  · simp only [hp, ↓reduceIte, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Complex.nonneg_iff.mp hρ.diag_nonneg).1

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
/-- On a state supported on `dbGrade ≤ T`, `countPot sel ρ ≤ T * wt ρ`. -/
theorem countPot_le_grade {A : Type} [Fintype A] [DecidableEq A] (sel : X → Prop) {T : ℕ}
    {ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ} (hρ : ρ.PosSemidef)
    (hsupp : QuerySupportedOn (fun p : A × HwReg X Z M ↦ dbGrade p.2.1) (Set.Iic T) ρ) :
    countPot sel ρ ≤ (T : ℝ≥0∞) * ENNReal.ofReal ρ.trace.re := by
  classical
  unfold countPot
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg T)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [trace_countDiag_eq_sum]
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases h0 : ρ p p = 0
  · simp [h0]
  · have hle : dbGrade p.2.1 ≤ T := (hsupp p p h0).1
    have hcnt : countK sel p.2.1.2.1 ≤ dbGrade p.2.1 := by
      unfold countK dbGrade Database.size
      have h1 : (Finset.univ.filter fun x : X ↦ sel x ∧ p.2.1.2.1 x ≠ none).card ≤
          (Finset.univ.filter fun x : X ↦ (p.2.1.2.1 x).isSome).card :=
        Finset.card_le_card fun x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_ne_none] at hx ⊢
          exact hx.2
      have hEq : (@Finset.filter _ (fun x : X ↦ sel x ∧ p.2.1.2.1 x ≠ none) (Classical.decPred _) Finset.univ) =
          (Finset.univ.filter fun x : X ↦ sel x ∧ p.2.1.2.1 x ≠ none) := by ext x; simp
      rw [hEq]
      exact h1.trans (by omega)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcnt.trans hle))
      (Complex.nonneg_iff.mp hρ.diag_nonneg).1

omit [AddCommGroup X] [Nonempty X] [AddCommGroup Z] [Nonempty Z] in
/-- `countPot` is monotone in the selector. -/
theorem countPot_mono {A : Type} [Fintype A] [DecidableEq A] {sel₁ sel₂ : X → Prop}
    (hle : ∀ x, sel₁ x → sel₂ x)
    {ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ} (hρ : ρ.PosSemidef) :
    countPot sel₁ ρ ≤ countPot sel₂ ρ := by
  classical
  unfold countPot
  refine ENNReal.ofReal_le_ofReal ?_
  rw [trace_countDiag_eq_sum, trace_countDiag_eq_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (Complex.nonneg_iff.mp hρ.diag_nonneg).1
  unfold countK
  exact Finset.card_le_card fun x hx ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hle x hx.1, hx.2⟩

end LoewnerCount

/-! ## Part 3a: Orthogonal-projection `Twin` invariant (for amortized window & pre-sign cuts) -/

section TwinCut

open _root_.Quantum.Hybrid

/-- Substate weight `wt ρ = ofReal (tr ρ).re`. -/
noncomputable def wt {A : QReg} (ρ : SubState A) : ℝ≥0∞ :=
  ENNReal.ofReal ρ.matrix.trace.re

/-- Retain only the diagonal support `G` of a substate `ρ`. -/
noncomputable def retain {A : QReg} (G : Set A) (ρ : SubState A) : SubState A where
  matrix := MatrixMap.conj (setProj G) ρ.matrix
  posSemidef := ρ.posSemidef.mul_mul_conjTranspose_same (setProj G)
  trace_re_le_one := by
    have hle : (MatrixMap.conj (setProj G) ρ.matrix).trace.re ≤ ρ.matrix.trace.re := by
      have htr : (MatrixMap.conj (setProj G) ρ.matrix).trace = (setProj G * ρ.matrix).trace := by
        rw [MatrixMap.trace_conj_apply, conjTranspose_setProj, setProj_mul_self]
      have h1 := ofReal_trace_setProj_mul G ρ.posSemidef
      have h2 := diagMass_le G ρ.posSemidef
      rw [← h1] at h2
      rw [htr]
      exact (ENNReal.ofReal_le_ofReal_iff ρ.posSemidef.trace_re_nonneg).mp h2
    exact hle.trans ρ.trace_re_le_one

/-- Two substates are `ε`-twins when they come from one positive source `D` through two finite
Kraus ensembles whose operatorwise differences carry total weight at most `ε`. -/
def Twin {A : QReg} (ρ σ : SubState A) (ε : ℝ≥0∞) : Prop :=
  ∃ (N J : Type) (_ : Fintype N) (_ : Fintype J) (D : Matrix N N ℂ)
    (K L : J → Matrix A N ℂ),
    D.PosSemidef ∧ ρ.matrix = ∑ j, MatrixMap.conj (K j) D ∧
      σ.matrix = ∑ j, MatrixMap.conj (L j) D ∧ ∑ j, leafW (K j - L j) D ≤ ε

private theorem leafW_neg {N M : Type} [Fintype N] [Fintype M]
    (X : Matrix M N ℂ) (D : Matrix N N ℂ) : leafW (-X) D = leafW X D := by
  simp [leafW, MatrixMap.conj_apply]

private theorem ofReal_trace_sum_conj {N M J : Type} [Fintype N] [Fintype M] [Fintype J]
    {D : Matrix N N ℂ} (hD : D.PosSemidef) (K : J → Matrix M N ℂ) :
    ENNReal.ofReal (∑ j, MatrixMap.conj (K j) D).trace.re = ∑ j, leafW (K j) D := by
  rw [Matrix.trace_sum, Complex.re_sum]
  exact ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (hD.mul_mul_conjTranspose_same (K j)).trace_re_nonneg

private theorem leafW_sum {N M M' J : Type} [Fintype N] [Fintype M] [Fintype M'] [Fintype J]
    {D : Matrix N N ℂ} (hD : D.PosSemidef) (K : Matrix M' M ℂ) (P : J → Matrix M N ℂ) :
    leafW K (∑ j, MatrixMap.conj (P j) D) = ∑ j, leafW (K * P j) D := by
  have h : MatrixMap.conj K (∑ j, MatrixMap.conj (P j) D) = ∑ j, MatrixMap.conj (K * P j) D := by
    simp only [map_sum, MatrixMap.conj_mul, LinearMap.comp_apply]
  rw [leafW, h, ofReal_trace_sum_conj hD]

private theorem leafW_conj_eq {N M M' : Type} [Fintype N] [Fintype M] [Fintype M']
    (K : Matrix M' M ℂ) (P : Matrix M N ℂ) (D : Matrix N N ℂ) :
    leafW K (MatrixMap.conj P D) = leafW (K * P) D := by
  simp only [leafW, ← LinearMap.comp_apply, ← MatrixMap.conj_mul]

theorem Twin.refl {A : QReg} (ρ : SubState A) : Twin ρ ρ 0 :=
  ⟨A, Unit, inferInstance, inferInstance, ρ.matrix, fun _ ↦ 1, fun _ ↦ 1, ρ.posSemidef,
    by simp, by simp, by simp [leafW]⟩

theorem Twin.mono {A : QReg} {ρ σ : SubState A} {ε ε' : ℝ≥0∞}
    (h : Twin ρ σ ε) (he : ε ≤ ε') : Twin ρ σ ε' := by
  obtain ⟨N, J, _, _, D, K, L, hD, hρ, hσ, hε⟩ := h
  exact ⟨N, J, inferInstance, inferInstance, D, K, L, hD, hρ, hσ, hε.trans he⟩

theorem Twin.symm {A : QReg} {ρ σ : SubState A} {ε : ℝ≥0∞} (h : Twin ρ σ ε) :
    Twin σ ρ ε := by
  obtain ⟨N, J, _, _, D, K, L, hD, hρ, hσ, hε⟩ := h
  refine ⟨N, J, inferInstance, inferInstance, D, L, K, hD, hσ, hρ,
    le_of_eq_of_le (Finset.sum_congr rfl fun j _ ↦ ?_) hε⟩
  rw [← neg_sub, leafW_neg]

theorem Twin.wt {A : QReg} {ρ σ : SubState A} {ε : ℝ≥0∞} (h : Twin ρ σ ε) :
    wt σ ^ (2⁻¹ : ℝ) ≤ wt ρ ^ (2⁻¹ : ℝ) + ε ^ (2⁻¹ : ℝ) := by
  obtain ⟨N, J, _, _, D, K, L, hD, hρ, hσ, hε⟩ := h
  rw [Window.wt, Window.wt, hρ, hσ, ofReal_trace_sum_conj hD, ofReal_trace_sum_conj hD]
  have hj (j : J) : leafW (L j) D ^ (2⁻¹ : ℝ) ≤
      leafW (K j) D ^ (2⁻¹ : ℝ) + leafW (L j - K j) D ^ (2⁻¹ : ℝ) := by
    have h1 := MatrixMap.ofReal_trace_conj_add_rpow_le hD (K j) (L j - K j)
    rw [add_sub_cancel] at h1
    exact h1
  have key := rpow_inv_two_tsum_le_of_le_add hj
  simp only [tsum_fintype] at key
  refine key.trans (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
  refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ ↦ ?_) hε
  rw [← neg_sub, leafW_neg]

private theorem leafW_setProj {A : QReg} (S : Set A) {M : Matrix A A ℂ} (hM : M.PosSemidef) :
    leafW (setProj S) M = diagMass S M := by
  rw [leafW, MatrixMap.trace_conj_apply, conjTranspose_setProj, setProj_mul_self,
    ofReal_trace_setProj_mul _ hM]

private theorem setProj_compl_mul {A : QReg} (G : Set A) : setProj Gᶜ * setProj G = 0 := by
  ext i j
  by_cases h : i = j
  · subst j; by_cases hi : i ∈ G <;> simp [setProj, hi]
  · simp [setProj, diagonal_apply_ne _ h]

private theorem leafW_split {A : QReg} {N : Type} [Fintype N] (G : Set A) (X : Matrix A N ℂ)
    {D : Matrix N N ℂ} (hD : D.PosSemidef) :
    leafW X D = leafW (setProj G * X) D + leafW (setProj Gᶜ * X) D := by
  have hP (S : Set A) : (setProj S * X)ᴴ * (setProj S * X) = Xᴴ * setProj S * X := by
    rw [conjTranspose_mul, conjTranspose_setProj, Matrix.mul_assoc, ← Matrix.mul_assoc (setProj S),
      setProj_mul_self, Matrix.mul_assoc]
  have hsum_proj : setProj G + setProj Gᶜ = 1 := by
    ext i j
    by_cases h : i = j
    · subst j; by_cases hi : i ∈ G <;> simp [setProj, hi]
    · simp [setProj, h]
  have ht : (MatrixMap.conj X D).trace = (MatrixMap.conj (setProj G * X) D).trace +
      (MatrixMap.conj (setProj Gᶜ * X) D).trace := by
    rw [MatrixMap.trace_conj_apply, MatrixMap.trace_conj_apply, MatrixMap.trace_conj_apply, hP, hP,
      ← Matrix.trace_add, ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add, hsum_proj,
      Matrix.mul_one]
  unfold leafW
  rw [ht, Complex.add_re]
  exact ENNReal.ofReal_add (hD.mul_mul_conjTranspose_same _).trace_re_nonneg
    (hD.mul_mul_conjTranspose_same _).trace_re_nonneg

/-- **Orthogonal projection lemma**: projecting the second twin onto `G` adds ONLY the diagonal
mass `diagMass Gᶜ ρ.matrix` (not its square root!) to the squared twin discrepancy `ε`. -/
theorem Twin.retain {A : QReg} {ρ σ : SubState A} {ε : ℝ≥0∞}
    (h : Twin ρ σ ε) (G : Set A) :
    Twin ρ (Window.retain G σ) (ε + diagMass Gᶜ ρ.matrix) := by
  obtain ⟨N, J, _, _, D, K, L, hD, hρ, hσ, hε⟩ := h
  refine ⟨N, J, inferInstance, inferInstance, D, K, fun j ↦ setProj G * L j, hD, hρ, ?_, ?_⟩
  · change MatrixMap.conj _ σ.matrix = _
    rw [hσ, map_sum]
    simp only [MatrixMap.conj_mul, LinearMap.comp_apply]
  · have hs (j : J) : leafW (K j - setProj G * L j) D =
        leafW (setProj G * (K j - L j)) D + leafW (setProj Gᶜ * K j) D := by
      rw [leafW_split G (K j - setProj G * L j) hD]
      simp only [Matrix.mul_sub, ← Matrix.mul_assoc, setProj_mul_self, setProj_compl_mul,
        Matrix.zero_mul, sub_zero]
    simp only [hs, Finset.sum_add_distrib]
    refine add_le_add ((Finset.sum_le_sum fun j _ ↦ ?_).trans hε) (le_of_eq ?_)
    · rw [← leafW_conj_eq, leafW_setProj (M := MatrixMap.conj (K j - L j) D) _
        (hD.mul_mul_conjTranspose_same _)]
      exact diagMass_le _ (hD.mul_mul_conjTranspose_same _)
    · rw [← leafW_sum hD, ← hρ, leafW_setProj _ ρ.posSemidef]

/-- Projecting both twins by the same projector `G` costs nothing. -/
theorem Twin.both {A : QReg} {ρ σ : SubState A} {ε : ℝ≥0∞}
    (h : Twin ρ σ ε) (G : Set A) :
    Twin (Window.retain G ρ) (Window.retain G σ) ε := by
  obtain ⟨N, J, _, _, D, K, L, hD, hρ, hσ, hε⟩ := h
  refine ⟨N, J, inferInstance, inferInstance, D, fun j ↦ setProj G * K j,
    fun j ↦ setProj G * L j, hD, ?_, ?_, (Finset.sum_le_sum fun j _ ↦ ?_).trans hε⟩
  · change MatrixMap.conj _ ρ.matrix = _
    rw [hρ, map_sum]; simp only [MatrixMap.conj_mul, LinearMap.comp_apply]
  · change MatrixMap.conj _ σ.matrix = _
    rw [hσ, map_sum]; simp only [MatrixMap.conj_mul, LinearMap.comp_apply]
  · rw [← Matrix.mul_sub, ← leafW_conj_eq,
      leafW_setProj (M := MatrixMap.conj (K j - L j) D) _ (hD.mul_mul_conjTranspose_same _)]
    exact diagMass_le _ (hD.mul_mul_conjTranspose_same _)

/-- Twins stay twins branchwise after any dependent subinstrument, with the squared error split
over outcomes. -/
theorem Twin.post {A : QReg} {ι : Type} {Y : ι → QReg} {ρ σ : SubState A} {ε : ℝ≥0∞}
    (h : Twin ρ σ ε) (d : DSubInstrument A ι (fun i ↦ (Y i).carrier)) :
    ∃ e : ι → ℝ≥0∞, (∑' i, e i) ≤ ε ∧
      ∀ i, Twin (A := Y i) (d.post ρ i) (d.post σ i) (e i) := by
  obtain ⟨N, J, _, _, D, K, L, hD, hρ, hσ, hε⟩ := h
  refine ⟨fun i ↦ ∑ j, ENNReal.ofReal (d.branch i (MatrixMap.conj (K j - L j) D)).trace.re,
    ?_, fun i ↦ ?_⟩
  · calc ∑' i, ∑ j, ENNReal.ofReal (d.branch i (MatrixMap.conj (K j - L j) D)).trace.re
        = ∑' i, ∑' j, ENNReal.ofReal (d.branch i (MatrixMap.conj (K j - L j) D)).trace.re := by
          simp only [tsum_fintype]
      _ = ∑' j, ∑' i, ENNReal.ofReal (d.branch i (MatrixMap.conj (K j - L j) D)).trace.re :=
          tsum_comm
      _ ≤ ∑' j, leafW (K j - L j) D :=
          tsum_le_tsum fun j ↦
            d.isCPTNIFamily.tsum_ofReal_trace_re_le (hD.mul_mul_conjTranspose_same _)
      _ = ∑ j, leafW (K j - L j) D := tsum_fintype _
      _ ≤ ε := hε
  obtain ⟨M, hM⟩ := d.exists_kraus_branch i
  have hb (P : J → Matrix A N ℂ) :
      d.branch i (∑ j, MatrixMap.conj (P j) D) =
        ∑ p : ((Y i).carrier × A.carrier) × J, MatrixMap.conj (M p.1 * P p.2) D := by
    rw [Fintype.sum_prod_type, hM, LinearMap.sum_apply]
    simp only [map_sum, MatrixMap.conj_mul, LinearMap.comp_apply]
  refine ⟨N, ((Y i).carrier × A.carrier) × J, inferInstance, inferInstance, D,
    fun p ↦ M p.1 * K p.2, fun p ↦ M p.1 * L p.2, hD,
    by rw [DSubInstrument.matrix_post, hρ, hb],
    by rw [DSubInstrument.matrix_post, hσ, hb], le_of_eq ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hM, LinearMap.sum_apply]
  have htr_sum := ofReal_trace_sum_conj (D := MatrixMap.conj (K j - L j) D)
    (hD.mul_mul_conjTranspose_same (K j - L j)) M
  rw [htr_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [leafW_conj_eq, Matrix.mul_sub]

/-- Branchwise sum of amplitude comparisons with nonnegative credits `C i`. -/
theorem Twin.paired_credit {A : QReg} {ι : Type} {Y : ι → QReg} {ρ σ : SubState A} {ε : ℝ≥0∞}
    (d : DSubInstrument A ι (fun i ↦ (Y i).carrier)) (h : Twin ρ σ ε)
    (C f g : ι → ℝ≥0∞)
    (hfg : ∀ i e, Twin (A := Y i) (d.post ρ i) (d.post σ i) e →
      f i ^ (2⁻¹ : ℝ) ≤ g i ^ (2⁻¹ : ℝ) + (e + C i) ^ (2⁻¹ : ℝ)) :
    (∑' i, f i) ^ (2⁻¹ : ℝ) ≤ (∑' i, g i) ^ (2⁻¹ : ℝ) + (ε + ∑' i, C i) ^ (2⁻¹ : ℝ) := by
  obtain ⟨e, he, ht⟩ := h.post d
  refine (rpow_inv_two_tsum_le_of_le_add fun i ↦ hfg i (e i) (ht i)).trans
    (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
  rw [tsum_add]
  exact add_le_add he le_rfl

/-- Sum of post-substate weights after a dependent subinstrument is at most the input weight. -/
theorem tsum_wt_post_le {A : QReg} {ι : Type} {Y : ι → QReg}
    (d : DSubInstrument A ι (fun i ↦ (Y i).carrier)) (ρ : SubState A) :
    ∑' i, wt (A := Y i) (d.post ρ i) ≤ wt ρ :=
  d.isCPTNIFamily.tsum_ofReal_trace_re_le ρ.posSemidef

end TwinCut

/-! ## Part 3b: Exact empty-cell read law and `DIGITS` window combinatorics -/

section EmptyCellRead

open _root_.Quantum.Sponge

private theorem cellRead_mul_self_of_none {A Y : Type} [Fintype A] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] (w : Database A Y) (a : A) (hw : w a = none)
    (o : Option Y) :
    (cellRead w a o)ᴴ * cellRead w a o = cellRead w a o := by
  rw [conjTranspose_cellRead]
  simp only [cellRead, hw]
  have hd : (diagonal fun D : Database A Y ↦ if D a = o then (1 : ℂ) else 0) *
      (diagonal fun D : Database A Y ↦ if D a = o then (1 : ℂ) else 0) =
      diagonal fun D : Database A Y ↦ if D a = o then (1 : ℂ) else 0 := by
    rw [diagonal_mul_diagonal]; congr 1; funext D; split_ifs <;> simp
  calc compressAt Y a * diagonal (fun D ↦ if D a = o then 1 else 0) * compressAt Y a *
        (compressAt Y a * diagonal (fun D ↦ if D a = o then 1 else 0) * compressAt Y a)
      = compressAt Y a * diagonal (fun D ↦ if D a = o then 1 else 0) *
          (compressAt Y a * compressAt Y a) *
          diagonal (fun D ↦ if D a = o then 1 else 0) * compressAt Y a := by
          simp only [Matrix.mul_assoc]
    _ = compressAt Y a * diagonal (fun D ↦ if D a = o then 1 else 0) * compressAt Y a := by
          rw [compressAt_mul_self, Matrix.mul_one, Matrix.mul_assoc (compressAt Y a), hd]

theorem cellRead_empty_apply {A Y : Type} [Fintype A] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] (w : Database A Y) (a : A) (hw : w a = none)
    (o : Option Y) {D₁ D₂ : Database A Y} (h1 : D₁ a = none) (h2 : D₂ a = none) :
    ((cellRead w a o)ᴴ * cellRead w a o) D₁ D₂ =
      if D₁ = D₂ then
        match o with | none => 0 | some _ => (((Fintype.card Y : ℝ)⁻¹ : ℝ) : ℂ)
      else 0 := by
  rw [cellRead_mul_self_of_none w a hw o]
  simp only [cellRead, hw]
  rw [Matrix.mul_apply]
  simp only [mul_diagonal]
  by_cases hD : D₁ = D₂
  · subst hD
    rw [ite_eq_left rfl]
    rw [Finset.sum_eq_single (Function.update D₁ a o)]
    · simp only [Function.update_self, ↓reduceIte, mul_one]
      have hcomp (u v : Option Y) :
          compressAt Y a (Function.update D₁ a u) (Function.update D₁ a v) =
            (cr u v : ℂ) := by
        simp only [compressAt, piKron_apply]
        rw [Finset.prod_eq_single a]
        · simp only [Pi.mulSingle_eq_same, Function.update_self]
          unfold cellCompress cellAmp cr
          cases u <;> cases v <;> simp [apply_ite]
        · intro x _ hxa
          simp [Pi.mulSingle_eq_of_ne hxa, Function.update_of_ne hxa]
        · intro h; exact absurd (Finset.mem_univ a) h
      have hupd1 : Function.update D₁ a none = D₁ := by rw [← h1, Function.update_eq_self]
      have hL : compressAt Y a D₁ (Function.update D₁ a o) = (cr none o : ℂ) := by
        simpa [hupd1] using hcomp none o
      have hR : compressAt Y a (Function.update D₁ a o) D₁ = (cr o none : ℂ) := by
        simpa [hupd1] using hcomp o none
      rw [hL, hR]
      cases o with
      | none => simp [cr]
      | some y =>
          simp only [cr]
          exact_mod_cast (show (Real.sqrt (Fintype.card Y))⁻¹ * (Real.sqrt (Fintype.card Y))⁻¹ =
            (Fintype.card Y : ℝ)⁻¹ by rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)])
    · intro D' _ hne
      by_cases hDa : D' a = o
      · have hne_other : ∃ x, x ≠ a ∧ D₁ x ≠ D' x := by
          by_contra hall
          push Not at hall
          apply hne
          funext x
          by_cases hxa : x = a
          · subst hxa; simp [hDa]
          · simp [Function.update_of_ne hxa, hall x hxa]
        obtain ⟨x, hxa, hneq⟩ := hne_other
        have hzero : compressAt Y a D₁ D' = 0 := by
          by_contra h0
          exact hneq (compressAt_apply_ne_zero h0 x hxa)
        simp [hzero]
      · simp [hDa]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hD]
    have hne_other : ∃ x, x ≠ a ∧ D₁ x ≠ D₂ x := by
      by_contra hall
      push Not at hall
      apply hD
      funext x
      by_cases hxa : x = a
      · subst hxa; rw [h1, h2]
      · exact hall x hxa
    obtain ⟨x, hxa, hneq⟩ := hne_other
    refine Finset.sum_eq_zero fun D' _ ↦ ?_
    by_cases h1' : compressAt Y a D₁ D' = 0
    · simp [h1']
    · have h2' : compressAt Y a D' D₂ = 0 := by
        by_contra h0
        exact hneq ((compressAt_apply_ne_zero h1' x hxa).trans
          (compressAt_apply_ne_zero h0 x hxa))
      simp [h2']

/-- Generic trace identity for a Kraus family on `HwReg` that preserves a diagonal real observable
`f` and acts as a scalar `c` on the support of `ρ`. -/
private theorem trace_diag_conj_scalar_on_supp {X Z M A : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] [Fintype M] [DecidableEq M] [Fintype A] [DecidableEq A]
    (K : M → Matrix (HwReg X Z M) (HwReg X Z M) ℂ) (c : ℝ)
    (P : HwReg X Z M → Prop)
    (f : HwReg X Z M → ℝ)
    (hf : ∀ r' r m, K m r' r ≠ 0 → f r' = f r)
    (hKK : ∀ r₁ r₂, P r₁ → P r₂ →
      (∑ m : M, (K m)ᴴ * K m) r₁ r₂ = if r₁ = r₂ then (c : ℂ) else 0)
    {ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ}
    (hsupp : ∀ p q, ρ p q ≠ 0 → P p.2 ∧ P q.2) :
    ∑ m : M, (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r ↦ (f r : ℂ)) *
        MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ K m) ρ).trace.re =
      c * (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r ↦ (f r : ℂ)) * ρ).trace.re := by
  let F := (1 : Matrix A A ℂ) ⊗ₖ diagonal fun r : HwReg X Z M ↦ (f r : ℂ)
  let Km (m : M) := (1 : Matrix A A ℂ) ⊗ₖ K m
  have hcomm (m : M) : F * Km m = Km m * F := by
    ext ⟨a', r'⟩ ⟨a, r⟩
    simp only [F, Km, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, diagonal_apply]
    rw [Finset.sum_eq_single (a', r') (fun p _ hne ↦ by
        by_cases h1 : a' = p.1
        · have h2 : r' ≠ p.2 := fun h2 ↦ hne (Prod.ext h1.symm h2.symm)
          simp [h2]
        · simp [h1]) (by simp),
      Finset.sum_eq_single (a, r) (fun p _ hne ↦ by
        by_cases h1 : p.1 = a
        · have h2 : p.2 ≠ r := fun h2 ↦ hne (Prod.ext h1 h2)
          simp [h2]
        · simp [h1]) (by simp)]
    by_cases ha : a' = a
    · subst ha
      simp only [↓reduceIte, one_mul]
      by_cases h0 : K m r' r = 0
      · simp [h0]
      · rw [hf r' r m h0, mul_comm]
    · simp [ha]
  have hsum_KK : ∀ p q : A × HwReg X Z M, P p.2 → P q.2 →
      (∑ m : M, (Km m)ᴴ * Km m) p q = if p = q then (c : ℂ) else 0 := by
    intro ⟨a₁, r₁⟩ ⟨a₂, r₂⟩ h1 h2
    simp only [Km, Matrix.sum_apply, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Matrix.one_mul, kroneckerMap_apply, Matrix.one_apply]
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [↓reduceIte, one_mul]
      have h := hKK r₁ r₂ h1 h2
      rw [Matrix.sum_apply] at h
      rw [h]
      by_cases hr : r₁ = r₂ <;> simp [hr]
    · simp [ha]
  have htr : (∑ m : M, (F * MatrixMap.conj (Km m) ρ).trace) = (c : ℂ) * (F * ρ).trace := by
    have h1 : (∑ m : M, (F * MatrixMap.conj (Km m) ρ).trace) =
        ((∑ m : M, (Km m)ᴴ * Km m) * (F * ρ)).trace := by
      rw [Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      change (F * (Km m * ρ * (Km m)ᴴ)).trace = _
      calc (F * (Km m * ρ * (Km m)ᴴ)).trace
          = ((F * Km m * ρ) * (Km m)ᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = ((Km m)ᴴ * (F * Km m * ρ)).trace := Matrix.trace_mul_comm _ _
        _ = ((Km m)ᴴ * (Km m * F * ρ)).trace := by rw [hcomm m]
        _ = ((Km m)ᴴ * Km m * (F * ρ)).trace := by simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hFp (q : A × HwReg X Z M) : (F * ρ) q p = (f q.2 : ℂ) * ρ q p := by
      simp only [F, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, diagonal_apply]
      rw [Finset.sum_eq_single q (fun x _ hne ↦ by
        by_cases h1 : q.1 = x.1
        · have h2 : q.2 ≠ x.2 := fun h2 ↦ hne (Prod.ext h1.symm h2.symm)
          simp [h2]
        · simp [h1]) (by simp)]
      simp
    rw [Matrix.mul_apply, hFp p]
    refine Eq.trans (Finset.sum_congr rfl fun q _ ↦ by rw [hFp q]) ?_
    by_cases h0 : ρ p p = 0
    · have hzero : ∀ q, (∑ m : M, (Km m)ᴴ * Km m) p q * ((f q.2 : ℂ) * ρ q p) = 0 := fun q ↦ by
        by_cases hqp : ρ q p = 0
        · rw [hqp, mul_zero, mul_zero]
        · obtain ⟨hP2, hP1⟩ := hsupp q p hqp
          rw [hsum_KK p q hP1 hP2]
          by_cases hpq : p = q
          · subst hpq; rw [h0, mul_zero, mul_zero]
          · rw [ite_eq_right hpq, zero_mul]
      rw [Finset.sum_eq_zero fun q _ ↦ hzero q, h0, mul_zero, mul_zero]
    · obtain ⟨hP1, _⟩ := hsupp p p h0
      rw [Finset.sum_eq_single p]
      · rw [hsum_KK p p hP1 hP1, ite_eq_left rfl]
      · intro q _ hqp
        by_cases hρqp : ρ q p = 0
        · rw [hρqp, mul_zero, mul_zero]
        · obtain ⟨hP2, _⟩ := hsupp q p hρqp
          rw [hsum_KK p q hP1 hP2, ite_eq_right (Ne.symm hqp), zero_mul]
      · intro h; exact absurd (Finset.mem_univ p) h
  have hre := congrArg Complex.re htr
  rw [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  exact hre

/-- Exact empty-cell law for `readK`: outputs `none` with weight `0` and every `some z` with
factor `|Z|⁻¹`. -/
theorem trace_diag_conj_readK_empty {X Z M A : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] [Fintype M] [DecidableEq M]
    [Fintype A] [DecidableEq A]
    (x : X) (upd : M → Option Z → M) (o : Option Z)
    (f : HwReg X Z M → ℝ)
    (hf : ∀ r' r m, readKrausK x upd (o, m) r' r ≠ 0 → f r' = f r)
    {ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ}
    (hempty : ∀ p q, ρ p q ≠ 0 → p.2.2.1.2.1 x = none ∧ p.2.1.2.1 x = none ∧
      q.2.2.1.2.1 x = none ∧ q.2.1.2.1 x = none) :
    ∑ m : M, (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r ↦ (f r : ℂ)) *
        MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ readKrausK x upd (o, m)) ρ).trace.re =
      (match o with | none => 0 | some _ => ((Fintype.card Z : ℝ)⁻¹)) *
        (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r ↦ (f r : ℂ)) * ρ).trace.re := by
  refine trace_diag_conj_scalar_on_supp (fun m ↦ readKrausK x upd (o, m))
    (match o with | none => 0 | some _ => (Fintype.card Z : ℝ)⁻¹)
    (fun r ↦ r.2.1.2.1 x = none ∧ r.1.2.1 x = none) f hf ?_
    (fun p q h ↦ let ⟨a, b, c, d⟩ := hempty p q h; ⟨⟨a, b⟩, ⟨c, d⟩⟩)
  intro r₁ r₂ ⟨hW1, hD1⟩ ⟨hW2, hD2⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, readKrausK, clsKraus,
    of_apply, kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single r₁.2.2
    (fun m _ hm ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hm]) (by simp)]
  by_cases hm : r₂.2.2 = r₁.2.2
  · by_cases hW : r₁.2.1 = r₂.2.1
    · by_cases h1 : r₁.1.1 = r₂.1.1
      · by_cases h3 : r₁.1.2.2 = r₂.1.2.2
        · have hsum_r : (∑ r' : HwReg X Z M,
              star (if r₁.2.2 = r₁.2.2 ∧ r'.2 = (r₁.2.1, upd r₁.2.2 o) then
                (if r'.1.1 = r₁.1.1 then 1 else 0) *
                  (cellRead r₁.2.1.2.1 x o r'.1.2.1 r₁.1.2.1 * if r'.1.2.2 = r₁.1.2.2 then 1 else 0)
                else 0) *
              (if r₂.2.2 = r₁.2.2 ∧ r'.2 = (r₂.2.1, upd r₁.2.2 o) then
                (if r'.1.1 = r₂.1.1 then 1 else 0) *
                  (cellRead r₂.2.1.2.1 x o r'.1.2.1 r₂.1.2.1 * if r'.1.2.2 = r₂.1.2.2 then 1 else 0)
                else 0)) =
              ((cellRead r₁.2.1.2.1 x o)ᴴ * cellRead r₁.2.1.2.1 x o) r₁.1.2.1 r₂.1.2.1 := by
            rw [Fintype.sum_prod_type_right,
              Finset.sum_eq_single (r₁.2.1, upd r₁.2.2 o)
                (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb]) (by simp)]
            rw [Fintype.sum_prod_type,
              Finset.sum_eq_single r₁.1.1
                (fun d1 _ hd1 ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hd1]) (by simp)]
            rw [Fintype.sum_prod_type]
            simp only [Matrix.mul_apply, conjTranspose_apply]
            refine Finset.sum_congr rfl fun d2 _ ↦ ?_
            rw [Finset.sum_eq_single r₁.1.2.2 (fun d3 _ hd3 ↦ by simp [hd3]) (by simp)]
            simp [hm, hW, h1, h3]
          rw [hsum_r, cellRead_empty_apply r₁.2.1.2.1 x hW1 o hD1 hD2]
          by_cases h2 : r₁.1.2.1 = r₂.1.2.1
          · have hr : r₁ = r₂ := Prod.ext (Prod.ext h1 (Prod.ext h2 h3)) (Prod.ext hW hm.symm)
            rw [ite_eq_left h2, ite_eq_left hr]; cases o <;> simp
          · have hr : r₁ ≠ r₂ := fun h ↦ h2 (congrArg (fun r : HwReg X Z M ↦ r.1.2.1) h)
            rw [ite_eq_right h2, ite_eq_right hr]
        · have hr : r₁ ≠ r₂ := fun h ↦ h3 (congrArg (fun r : HwReg X Z M ↦ r.1.2.2) h)
          rw [ite_eq_right hr]
          refine Finset.sum_eq_zero fun r' _ ↦ ?_
          by_cases h3' : r'.1.2.2 = r₁.1.2.2
          · have h3'' : r'.1.2.2 ≠ r₂.1.2.2 := h3' ▸ h3
            simp [h3'']
          · simp [h3']
      · have hr : r₁ ≠ r₂ := fun h ↦ h1 (congrArg (fun r : HwReg X Z M ↦ r.1.1) h)
        rw [ite_eq_right hr]
        refine Finset.sum_eq_zero fun r' _ ↦ ?_
        by_cases h1' : r'.1.1 = r₁.1.1
        · have h1'' : r'.1.1 ≠ r₂.1.1 := h1' ▸ h1
          simp [h1'']
        · simp [h1']
    · have hr : r₁ ≠ r₂ := fun h ↦ hW (congrArg (fun r : HwReg X Z M ↦ r.2.1) h)
      rw [ite_eq_right hr]
      refine Finset.sum_eq_zero fun r' _ ↦ ?_
      by_cases hW' : r'.2 = (r₁.2.1, upd r₁.2.2 o)
      · have hW'' : r'.2 ≠ (r₂.2.1, upd r₁.2.2 o) := fun h ↦ hW (Prod.mk.inj (hW'.symm.trans h)).1
        simp [hW'']
      · simp [hW']
  · have hr : r₁ ≠ r₂ := fun h ↦ hm (congrArg (fun r : HwReg X Z M ↦ r.2.2) h.symm)
    rw [ite_eq_right hr]
    refine Finset.sum_eq_zero fun r' _ ↦ by simp [hm]

/-- Exact empty-cell law for `readK'`: outputs `none` with weight `0` and every `some z` with
factor `|Z|⁻¹`. -/
theorem trace_diag_conj_readK'_empty {X Z M A : Type} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] [Fintype M] [DecidableEq M]
    [Fintype A] [DecidableEq A]
    (x : X) (upd : M → Option Z → M) (o : Option Z)
    (f : HwReg X Z M → ℝ)
    (hf : ∀ r' r m, readKrausK' x upd (o, m) r' r ≠ 0 → f r' = f r)
    {ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ}
    (hempty : ∀ p q, ρ p q ≠ 0 → p.2.2.1.2.2 x = none ∧ p.2.1.2.2 x = none ∧
      q.2.2.1.2.2 x = none ∧ q.2.1.2.2 x = none) :
    ∑ m : M, (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r ↦ (f r : ℂ)) *
        MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ readKrausK' x upd (o, m)) ρ).trace.re =
      (match o with | none => 0 | some _ => ((Fintype.card Z : ℝ)⁻¹)) *
        (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r ↦ (f r : ℂ)) * ρ).trace.re := by
  refine trace_diag_conj_scalar_on_supp (fun m ↦ readKrausK' x upd (o, m))
    (match o with | none => 0 | some _ => (Fintype.card Z : ℝ)⁻¹)
    (fun r ↦ r.2.1.2.2 x = none ∧ r.1.2.2 x = none) f hf ?_
    (fun p q h ↦ let ⟨a, b, c, d⟩ := hempty p q h; ⟨⟨a, b⟩, ⟨c, d⟩⟩)
  intro r₁ r₂ ⟨hW1, hD1⟩ ⟨hW2, hD2⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, readKrausK', clsKraus,
    of_apply, kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single r₁.2.2
    (fun m _ hm ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hm]) (by simp)]
  by_cases hm : r₂.2.2 = r₁.2.2
  · by_cases hW : r₁.2.1 = r₂.2.1
    · by_cases h1 : r₁.1.1 = r₂.1.1
      · by_cases h2 : r₁.1.2.1 = r₂.1.2.1
        · have hsum_r : (∑ r' : HwReg X Z M,
              star (if r₁.2.2 = r₁.2.2 ∧ r'.2 = (r₁.2.1, upd r₁.2.2 o) then
                (if r'.1.1 = r₁.1.1 then 1 else 0) *
                  ((if r'.1.2.1 = r₁.1.2.1 then 1 else 0) * cellRead r₁.2.1.2.2 x o r'.1.2.2 r₁.1.2.2)
                else 0) *
              (if r₂.2.2 = r₁.2.2 ∧ r'.2 = (r₂.2.1, upd r₁.2.2 o) then
                (if r'.1.1 = r₂.1.1 then 1 else 0) *
                  ((if r'.1.2.1 = r₂.1.2.1 then 1 else 0) * cellRead r₂.2.1.2.2 x o r'.1.2.2 r₂.1.2.2)
                else 0)) =
              ((cellRead r₁.2.1.2.2 x o)ᴴ * cellRead r₁.2.1.2.2 x o) r₁.1.2.2 r₂.1.2.2 := by
            rw [Fintype.sum_prod_type_right,
              Finset.sum_eq_single (r₁.2.1, upd r₁.2.2 o)
                (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb]) (by simp)]
            rw [Fintype.sum_prod_type,
              Finset.sum_eq_single r₁.1.1
                (fun d1 _ hd1 ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hd1]) (by simp)]
            rw [Fintype.sum_prod_type,
              Finset.sum_eq_single r₁.1.2.1
                (fun d2 _ hd2 ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hd2]) (by simp)]
            simp only [Matrix.mul_apply, conjTranspose_apply]
            refine Finset.sum_congr rfl fun d3 _ ↦ by simp [hm, hW, h1, h2]
          rw [hsum_r, cellRead_empty_apply r₁.2.1.2.2 x hW1 o hD1 hD2]
          by_cases h3 : r₁.1.2.2 = r₂.1.2.2
          · have hr : r₁ = r₂ := Prod.ext (Prod.ext h1 (Prod.ext h2 h3)) (Prod.ext hW hm.symm)
            rw [ite_eq_left h3, ite_eq_left hr]; cases o <;> simp
          · have hr : r₁ ≠ r₂ := fun h ↦ h3 (congrArg (fun r : HwReg X Z M ↦ r.1.2.2) h)
            rw [ite_eq_right h3, ite_eq_right hr]
        · have hr : r₁ ≠ r₂ := fun h ↦ h2 (congrArg (fun r : HwReg X Z M ↦ r.1.2.1) h)
          rw [ite_eq_right hr]
          refine Finset.sum_eq_zero fun r' _ ↦ ?_
          by_cases h2' : r'.1.2.1 = r₁.1.2.1
          · have h2'' : r'.1.2.1 ≠ r₂.1.2.1 := h2' ▸ h2
            simp [h2'']
          · simp [h2']
      · have hr : r₁ ≠ r₂ := fun h ↦ h1 (congrArg (fun r : HwReg X Z M ↦ r.1.1) h)
        rw [ite_eq_right hr]
        refine Finset.sum_eq_zero fun r' _ ↦ ?_
        by_cases h1' : r'.1.1 = r₁.1.1
        · have h1'' : r'.1.1 ≠ r₂.1.1 := h1' ▸ h1
          simp [h1'']
        · simp [h1']
    · have hr : r₁ ≠ r₂ := fun h ↦ hW (congrArg (fun r : HwReg X Z M ↦ r.2.1) h)
      rw [ite_eq_right hr]
      refine Finset.sum_eq_zero fun r' _ ↦ ?_
      by_cases hW' : r'.2 = (r₁.2.1, upd r₁.2.2 o)
      · have hW'' : r'.2 ≠ (r₂.2.1, upd r₁.2.2 o) := fun h ↦ hW (Prod.mk.inj (hW'.symm.trans h)).1
        simp [hW'']
      · simp [hW']
  · have hr : r₁ ≠ r₂ := fun h ↦ hm (congrArg (fun r : HwReg X Z M ↦ r.2.2) h.symm)
    rw [ite_eq_right hr]
    refine Finset.sum_eq_zero fun r' _ ↦ by simp [hm]

/-- Exact empty-cell law for `readH`: outputs `none` with weight `0` and every `some y` with
factor `|X|⁻¹`. -/
theorem trace_diag_conj_readH_empty {X Z M A : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Z] [DecidableEq Z] [Fintype M] [DecidableEq M]
    [Fintype A] [DecidableEq A]
    (z : Z) (upd : M → Option X → M) (o : Option X)
    (f : HwReg X Z M → ℝ)
    (hf : ∀ r' r m, readKrausH z upd (o, m) r' r ≠ 0 → f r' = f r)
    {ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ}
    (hempty : ∀ p q, ρ p q ≠ 0 → p.2.2.1.1 z = none ∧ p.2.1.1 z = none ∧
      q.2.2.1.1 z = none ∧ q.2.1.1 z = none) :
    ∑ m : M, (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r ↦ (f r : ℂ)) *
        MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ readKrausH z upd (o, m)) ρ).trace.re =
      (match o with | none => 0 | some _ => ((Fintype.card X : ℝ)⁻¹)) *
        (((1 : Matrix A A ℂ) ⊗ₖ diagonal fun r ↦ (f r : ℂ)) * ρ).trace.re := by
  refine trace_diag_conj_scalar_on_supp (fun m ↦ readKrausH z upd (o, m))
    (match o with | none => 0 | some _ => (Fintype.card X : ℝ)⁻¹)
    (fun r ↦ r.2.1.1 z = none ∧ r.1.1 z = none) f hf ?_
    (fun p q h ↦ let ⟨a, b, c, d⟩ := hempty p q h; ⟨⟨a, b⟩, ⟨c, d⟩⟩)
  intro r₁ r₂ ⟨hW1, hD1⟩ ⟨hW2, hD2⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, readKrausH, clsKraus,
    of_apply, kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single r₁.2.2
    (fun m _ hm ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hm]) (by simp)]
  by_cases hm : r₂.2.2 = r₁.2.2
  · by_cases hW : r₁.2.1 = r₂.2.1
    · by_cases h23 : r₁.1.2 = r₂.1.2
      · have hsum_r : (∑ r' : HwReg X Z M,
            star (if r₁.2.2 = r₁.2.2 ∧ r'.2 = (r₁.2.1, upd r₁.2.2 o) then
              cellRead r₁.2.1.1 z o r'.1.1 r₁.1.1 * (if r'.1.2 = r₁.1.2 then 1 else 0)
              else 0) *
            (if r₂.2.2 = r₁.2.2 ∧ r'.2 = (r₂.2.1, upd r₁.2.2 o) then
              cellRead r₂.2.1.1 z o r'.1.1 r₂.1.1 * (if r'.1.2 = r₂.1.2 then 1 else 0)
              else 0)) =
            ((cellRead r₁.2.1.1 z o)ᴴ * cellRead r₁.2.1.1 z o) r₁.1.1 r₂.1.1 := by
          rw [Fintype.sum_prod_type_right,
            Finset.sum_eq_single (r₁.2.1, upd r₁.2.2 o)
              (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb]) (by simp)]
          rw [Fintype.sum_prod_type]
          simp only [Matrix.mul_apply, conjTranspose_apply]
          refine Finset.sum_congr rfl fun d1 _ ↦ ?_
          rw [Finset.sum_eq_single r₁.1.2 (fun d23 _ hd23 ↦ by simp [hd23]) (by simp)]
          simp [hm, hW, h23]
        rw [hsum_r, cellRead_empty_apply r₁.2.1.1 z hW1 o hD1 hD2]
        by_cases h1 : r₁.1.1 = r₂.1.1
        · have hr : r₁ = r₂ := Prod.ext (Prod.ext h1 h23) (Prod.ext hW hm.symm)
          rw [ite_eq_left h1, ite_eq_left hr]; cases o <;> simp
        · have hr : r₁ ≠ r₂ := fun h ↦ h1 (congrArg (fun r : HwReg X Z M ↦ r.1.1) h)
          rw [ite_eq_right h1, ite_eq_right hr]
      · have hr : r₁ ≠ r₂ := fun h ↦ h23 (congrArg (fun r : HwReg X Z M ↦ r.1.2) h)
        rw [ite_eq_right hr]
        refine Finset.sum_eq_zero fun r' _ ↦ ?_
        by_cases h23' : r'.1.2 = r₁.1.2
        · have h23'' : r'.1.2 ≠ r₂.1.2 := h23' ▸ h23
          simp [h23'']
        · simp [h23']
    · have hr : r₁ ≠ r₂ := fun h ↦ hW (congrArg (fun r : HwReg X Z M ↦ r.2.1) h)
      rw [ite_eq_right hr]
      refine Finset.sum_eq_zero fun r' _ ↦ ?_
      by_cases hW' : r'.2 = (r₁.2.1, upd r₁.2.2 o)
      · have hW'' : r'.2 ≠ (r₂.2.1, upd r₁.2.2 o) := fun h ↦ hW (Prod.mk.inj (hW'.symm.trans h)).1
        simp [hW'']
      · simp [hW']
  · have hr : r₁ ≠ r₂ := fun h ↦ hm (congrArg (fun r : HwReg X Z M ↦ r.2.2) h.symm)
    rw [ite_eq_right hr]
    refine Finset.sum_eq_zero fun r' _ ↦ by simp [hm]

end EmptyCellRead

section DigitsWindow

/-- The unique 1-block `DIGITS` entering rate block for `(P, root, e, msg, R)`. -/
def digitsBlock (P root : Word) (e : Idx) (msg : Msg) (R : Word) : QuantumBridge.X :=
  QuantumBridge.blockOf (padBlock padFirst (digitsInput R.toList P.toList root.toList msg.toList e.val))

theorem blocks_digitsInput_eq_singleton (P root : Word) (e : Idx) (msg : Msg) (R : Word) :
    blocks (digitsInput R.toList P.toList root.toList msg.toList e.val) =
      [digitsBlock P root e msg R] := by
  have hlen : (digitsInput R.toList P.toList root.toList msg.toList e.val).length = 124 :=
    digitsInput_length Vector.length_toList Vector.length_toList Vector.length_toList
      Vector.length_toList e.val
  exact blocks_of_lt_136 (by rw [hlen]; decide)

/-- Add offset `c` modulo `2^160` to a `Word` (matching `Spec.randomizer`'s `be N ((toNat w + c) % 2^160)`). -/
def shiftWord (w : Word) (c : ℕ) : Word :=
  ⟨(be N ((Spec.toNat w.toList + c) % 2 ^ (8 * N))).toArray, by
    simpa [List.size_toArray] using Spec.Calls.be_length N ((Spec.toNat w.toList + c) % 2 ^ (8 * N))⟩

theorem shiftWord_toList (w : Word) (c : ℕ) :
    (shiftWord w c).toList = be N ((Spec.toNat w.toList + c) % 2 ^ (8 * N)) := by
  simp [shiftWord]

private theorem be_succ_eq (m v : ℕ) :
    be (m + 1) v = (v / 256 ^ m).toUInt8 :: be m (v % 256 ^ m) := by
  simp only [be, List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.map_cons, List.cons.injEq, true_and]
  refine List.map_congr_left fun i hi ↦ ?_
  have him : i < m := List.mem_range.mp (List.mem_reverse.mp hi)
  have hdvd : 256 * 256 ^ i ∣ 256 ^ m := by
    rw [← pow_succ']
    exact Nat.pow_dvd_pow 256 him
  obtain ⟨q, hq⟩ := hdvd
  have hmod : v = v % 256 ^ m + 256 ^ m * (v / 256 ^ m) := (Nat.mod_add_div v (256 ^ m)).symm
  have hpos : 0 < 256 ^ i := by positivity
  have hdiv : (v / 256 ^ i) % 256 = (v % 256 ^ m / 256 ^ i) % 256 := by
    conv_lhs => rw [hmod]
    rw [show 256 ^ m * (v / 256 ^ m) = (256 * q * (v / 256 ^ m)) * 256 ^ i by rw [hq]; ring,
      Nat.add_mul_div_right _ _ hpos,
      show 256 * q * (v / 256 ^ m) = 256 * (q * (v / 256 ^ m)) by ring,
      Nat.add_mul_mod_self_left]
  exact UInt8.toNat_inj.mp (by simpa only [Nat.toUInt8_eq, UInt8.toNat_ofNat'] using hdiv)

private theorem toNat_cons_eq (b : UInt8) (bs : Bytes) :
    Spec.toNat (b :: bs) = b.toNat * 256 ^ bs.length + Spec.toNat bs := by
  have hfold : ∀ (xs : Bytes) (acc : ℕ),
      xs.foldl (fun n byte ↦ 256 * n + byte.toNat) acc = acc * 256 ^ xs.length + Spec.toNat xs := by
    intro xs
    induction xs with
    | nil => intro acc; simp [Spec.toNat]
    | cons c cs ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons]
        rw [ih (256 * acc + c.toNat)]
        have h0 : Spec.toNat (c :: cs) = c.toNat * 256 ^ cs.length + Spec.toNat cs := by
          unfold Spec.toNat; simp only [List.foldl_cons, mul_zero, zero_add]; exact ih c.toNat
        rw [h0]; ring
  unfold Spec.toNat
  simp only [List.foldl_cons, mul_zero, zero_add]
  exact hfold bs b.toNat

theorem be_toNat_eq_of_length {k : ℕ} {l : Bytes} (hl : l.length = k) :
    be k (Spec.toNat l) = l := by
  induction k generalizing l with
  | zero => cases l <;> simp_all [be]
  | succ k ih =>
      cases l with
      | nil => simp at hl
      | cons b bs =>
          have hbs : bs.length = k := by simpa using hl
          have hlt : Spec.toNat bs < 256 ^ k := by
            simpa [hbs] using toNat_lt_256_pow bs
          rw [be_succ_eq, toNat_cons_eq, hbs]
          have hpos : 0 < 256 ^ k := by positivity
          rw [mul_comm b.toNat (256 ^ k), Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, add_zero,
            Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, ih hbs]
          congr 1
          exact UInt8.toNat_inj.mp (by
            rw [Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt b.toNat_lt])

theorem toNat_be_eq_of_lt {k x : ℕ} (hx : x < 256 ^ k) : Spec.toNat (be k x) = x := by
  induction k generalizing x with
  | zero =>
      have hx0 : x = 0 := by simpa using hx
      subst hx0; rfl
  | succ k ih =>
      rw [be_succ_eq, toNat_cons_eq, Spec.Calls.be_length, ih (Nat.mod_lt x (by positivity))]
      have hlt256 : x / 256 ^ k < 256 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        simpa [pow_succ'] using hx
      rw [Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt256, mul_comm]
      exact Nat.div_add_mod x (256 ^ k)

theorem shiftWord_injective_w (c : ℕ) : Function.Injective (fun w : Word ↦ shiftWord w c) := by
  intro w₁ w₂ h
  have h1 : be N ((Spec.toNat w₁.toList + c) % 2 ^ (8 * N)) =
      be N ((Spec.toNat w₂.toList + c) % 2 ^ (8 * N)) := by
    have := congrArg Vector.toList h
    simpa only [shiftWord_toList] using this
  have hpow : 2 ^ (8 * N) = 256 ^ N := by
    rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]
  have hmod : (Spec.toNat w₁.toList + c) % 2 ^ (8 * N) =
      (Spec.toNat w₂.toList + c) % 2 ^ (8 * N) := by
    have h1' := congrArg Spec.toNat h1
    rwa [toNat_be_eq_of_lt (by rw [← hpow]; exact Nat.mod_lt _ (by positivity)),
      toNat_be_eq_of_lt (by rw [← hpow]; exact Nat.mod_lt _ (by positivity))] at h1'
  have hlt1 : Spec.toNat w₁.toList < 2 ^ (8 * N) := by
    rw [hpow]; simpa [Vector.length_toList] using toNat_lt_256_pow w₁.toList
  have hlt2 : Spec.toNat w₂.toList < 2 ^ (8 * N) := by
    rw [hpow]; simpa [Vector.length_toList] using toNat_lt_256_pow w₂.toList
  have hnat : Spec.toNat w₁.toList = Spec.toNat w₂.toList := by
    set M := 2 ^ (8 * N)
    have hMpos : 0 < M := by positivity
    have hmod' : (Spec.toNat w₁.toList + c % M) % M = (Spec.toNat w₂.toList + c % M) % M := by
      rw [Nat.add_mod_mod, Nat.add_mod_mod]; exact hmod
    set c' := c % M
    have hc : c' < M := Nat.mod_lt c hMpos
    by_cases ha : Spec.toNat w₁.toList + c' < M <;> by_cases hb : Spec.toNat w₂.toList + c' < M
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod'; omega
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod'; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at hmod'; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod'; omega
  have hlist : w₁.toList = w₂.toList := by
    rw [← be_toNat_eq_of_length (k := N) (l := w₁.toList) Vector.length_toList,
      ← be_toNat_eq_of_length (k := N) (l := w₂.toList) Vector.length_toList, hnat]
  exact Vector.toList_inj.mp hlist

theorem shiftWord_injective_c (w : Word) {c₁ c₂ : ℕ} (h1 : c₁ < 2 ^ (8 * N)) (h2 : c₂ < 2 ^ (8 * N))
    (heq : shiftWord w c₁ = shiftWord w c₂) : c₁ = c₂ := by
  have hpow : 2 ^ (8 * N) = 256 ^ N := by
    rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]
  have hbe : be N ((Spec.toNat w.toList + c₁) % 2 ^ (8 * N)) =
      be N ((Spec.toNat w.toList + c₂) % 2 ^ (8 * N)) := by
    have := congrArg Vector.toList heq
    simpa only [shiftWord_toList] using this
  have hmod : (Spec.toNat w.toList + c₁) % 2 ^ (8 * N) =
      (Spec.toNat w.toList + c₂) % 2 ^ (8 * N) := by
    have h' := congrArg Spec.toNat hbe
    rwa [toNat_be_eq_of_lt (by rw [← hpow]; exact Nat.mod_lt _ (by positivity)),
      toNat_be_eq_of_lt (by rw [← hpow]; exact Nat.mod_lt _ (by positivity))] at h'
  have hlt : Spec.toNat w.toList < 2 ^ (8 * N) := by
    rw [hpow]; simpa [Vector.length_toList] using toNat_lt_256_pow w.toList
  set M := 2 ^ (8 * N)
  by_cases ha : Spec.toNat w.toList + c₁ < M <;> by_cases hb : Spec.toNat w.toList + c₂ < M
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod; omega
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at hmod; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega

theorem digitsBlock_inj {P₁ P₂ root₁ root₂ : Word} {e₁ e₂ : Idx} {msg₁ msg₂ : Msg} {R₁ R₂ : Word}
    (h : digitsBlock P₁ root₁ e₁ msg₁ R₁ = digitsBlock P₂ root₂ e₂ msg₂ R₂) :
    P₁ = P₂ ∧ root₁ = root₂ ∧ e₁ = e₂ ∧ msg₁ = msg₂ ∧ R₁ = R₂ := by
  have hb : blocks (digitsInput R₁.toList P₁.toList root₁.toList msg₁.toList e₁.val) =
      blocks (digitsInput R₂.toList P₂.toList root₂.toList msg₂.toList e₂.val) := by
    rw [blocks_digitsInput_eq_singleton, blocks_digitsInput_eq_singleton, h]
  have hinp := blocks_injective_of_length_eq
    (by rw [digitsInput_length Vector.length_toList Vector.length_toList Vector.length_toList Vector.length_toList,
            digitsInput_length Vector.length_toList Vector.length_toList Vector.length_toList Vector.length_toList])
    hb
  unfold digitsInput at hinp
  simp only [List.append_assoc] at hinp
  have hR_list : R₁.toList = R₂.toList :=
    (List.append_inj hinp (by simp [Vector.length_toList])).1
  have h1 := (List.append_inj hinp (by simp [Vector.length_toList])).2
  have hP_list : P₁.toList = P₂.toList :=
    (List.append_inj h1 (by simp [Vector.length_toList])).1
  have h2 := (List.append_inj h1 (by simp [Vector.length_toList])).2
  have hrt_list : root₁.toList = root₂.toList :=
    (List.append_inj h2 (by simp [Vector.length_toList])).1
  have h3 := (List.append_inj h2 (by simp [Vector.length_toList])).2
  have h4 := (List.append_inj h3 rfl).2
  have hm_list : msg₁.toList = msg₂.toList :=
    (List.append_inj h4 (by simp [Vector.length_toList])).1
  have he_list : be 4 e₁.val = be 4 e₂.val :=
    (List.append_inj h4 (by simp [Vector.length_toList])).2
  have he : e₁ = e₂ := Fin.ext <| by
    have := congrArg Spec.toNat he_list
    rwa [toNat_be4_eq e₁.isLt, toNat_be4_eq e₂.isLt] at this
  exact ⟨Vector.toList_inj.mp hP_list, Vector.toList_inj.mp hrt_list, he,
    Vector.toList_inj.mp hm_list, Vector.toList_inj.mp hR_list⟩

/-- Polymorphic bijection-cardinality helper (avoids expanding `Fintype Word` in the linter). -/
private theorem card_filter_eq_of_bijective {α β : Type} [Fintype α] [Fintype β]
    (p : α → Prop) [DecidablePred p] (q : β → Prop) [DecidablePred q]
    (f : α → β) (hf : Function.Bijective f) (hpq : ∀ a, p a ↔ q (f a)) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  let e := Equiv.ofBijective f hf
  refine Finset.card_bij (fun a _ ↦ e a) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun b hb ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact (hpq a).1 ha
  · refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact (hpq (e.symm b)).2 (by change q (e (e.symm b)); rw [e.apply_symm_apply]; exact hb)

/-- Exact cardinality of codeword `Word`s (`(digitsOfWord w).sum = T`) equals `Spec.Gen.codeWords`. -/
theorem card_codeWords_word :
    (Finset.univ.filter fun w : Word ↦ (digitsOfWord w).sum = T).card = Spec.Gen.codeWords := by
  rw [← Spec.Gen.codeCount_target, Spec.Gen.codeCount]
  let f : Word → (Fin 80 → Fin 4) := fun w i ↦
    ⟨(digitsOfWord w).getD i.val 0, digitsOfWord_getD_lt w (by simp [V])⟩
  have hf_inj : Function.Injective f := fun w₁ w₂ h ↦ by
    apply digitsOfWord_injective
    apply List.ext_getElem (by rw [digitsOfWord_length, digitsOfWord_length])
    intro i hi₁ hi₂
    have hiV : i < V := by simpa [digitsOfWord_length] using hi₁
    have hfi := congrArg Fin.val (congrFun h ⟨i, by simpa [V] using hiV⟩)
    simp only [f, List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at hfi
    exact hfi
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf_inj, by
      rw [card_word, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      norm_num⟩
  have hsum (w : Word) : (∑ i : Fin 80, (f w i).val) = (digitsOfWord w).sum := by
    have hlen : (digitsOfWord w).length = 80 := digitsOfWord_length w
    have hl : digitsOfWord w = List.ofFn (fun i : Fin 80 ↦ (f w i).val) := by
      apply List.ext_getElem (by rw [hlen, List.length_ofFn])
      intro i hi₁ hi₂
      simp only [List.getElem_ofFn, f, List.getD_eq_getElem _ _ hi₁]
    conv_rhs => rw [hl]
    rw [List.sum_ofFn]
  exact card_filter_eq_of_bijective _ _ f hf_bij fun w ↦ by rw [hsum w]

/-- `triesBound` failure probability bound: `(1 - codeWords / 2^160)^triesBound ≤ (2^160)⁻¹`. -/
theorem truncFail_pow_le :
    (1 - (Spec.Gen.codeWords : ℝ) / 2 ^ 160) ^ Spec.Gen.triesBound ≤ ((2 : ℝ) ^ 160)⁻¹ := by
  refine Spec.Gen.real_bound.trans ?_
  have h1 : (1 + 1 / 200000 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_num)
  exact mul_le_of_le_one_right (inv_nonneg.mpr (pow_nonneg (by norm_num) 160)) h1

/-- Selector for `DIGITS` blocks belonging to `(u, e, msg)`. -/
def isDigitsUEM {n : ℕ} (P roots : Fin n → Word) (u : Fin n) (e : Idx) (msg : Msg)
    (x : QuantumBridge.X) : Prop :=
  ∃ R : Word, x = digitsBlock (P u) (roots u) e msg R

/-- Selector for `DIGITS` blocks belonging to `(u, e)` (any message). -/
def isDigitsUE {n : ℕ} (P roots : Fin n → Word) (u : Fin n) (e : Idx)
    (x : QuantumBridge.X) : Prop :=
  ∃ (msg : Msg) (R : Word), x = digitsBlock (P u) (roots u) e msg R

theorem isDigitsUEM_disjoint {n : ℕ} {P roots : Fin n → Word} (hP : GoodP P)
    {u₁ u₂ : Fin n} {e₁ e₂ : Idx} {m₁ m₂ : Msg}
    (hne : (u₁, e₁, m₁) ≠ (u₂, e₂, m₂)) (x : QuantumBridge.X) :
    ¬(isDigitsUEM P roots u₁ e₁ m₁ x ∧ isDigitsUEM P roots u₂ e₂ m₂ x) := by
  rintro ⟨⟨R₁, h1⟩, ⟨R₂, h2⟩⟩
  obtain ⟨hPu, _, he, hm, _⟩ := digitsBlock_inj (h1.symm.trans h2)
  have hu : u₁ = u₂ := hP.1 hPu
  exact hne (by simp [hu, he, hm])

theorem isDigitsUE_disjoint {n : ℕ} {P roots : Fin n → Word} (hP : GoodP P)
    {u₁ u₂ : Fin n} {e₁ e₂ : Idx}
    (hne : (u₁, e₁) ≠ (u₂, e₂)) (x : QuantumBridge.X) :
    ¬(isDigitsUE P roots u₁ e₁ x ∧ isDigitsUE P roots u₂ e₂ x) := by
  rintro ⟨⟨m₁, R₁, h1⟩, ⟨m₂, R₂, h2⟩⟩
  obtain ⟨hPu, _, he, _, _⟩ := digitsBlock_inj (h1.symm.trans h2)
  have hu : u₁ = u₂ := hP.1 hPu
  exact hne (by simp [hu, he])

/-- Polymorphic window-contact cardinality bound. -/
private theorem card_winContact_poly {W X Z : Type} [Fintype W] [DecidableEq W]
    [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (sel : X → Prop) (f : ℕ → W → X)
    (hmem : ∀ c w, sel (f c w)) (hinj : ∀ c, Function.Injective (f c))
    (L : ℕ) (wk dk : Database X Z) :
    letI := Classical.decPred fun w : W ↦ ∃ c < L, wk (f c w) ≠ none ∨ dk (f c w) ≠ none
    (Finset.univ.filter fun w : W ↦ ∃ c < L, wk (f c w) ≠ none ∨ dk (f c w) ≠ none).card ≤
      L * (countK sel wk + countK sel dk) := by
  classical
  have hEq : ∀ {p : W → Prop} (d₁ d₂ : DecidablePred p),
      (@Finset.filter _ p d₁ Finset.univ) = (@Finset.filter _ p d₂ Finset.univ) := by
    intro p d₁ d₂; ext w; simp
  rw [hEq (Classical.decPred _)]
  have hsub : (Finset.univ.filter fun w : W ↦ ∃ c < L, wk (f c w) ≠ none ∨ dk (f c w) ≠ none) ⊆
      (Finset.range L).biUnion fun c ↦
        (Finset.univ.filter fun w : W ↦ wk (f c w) ≠ none) ∪
        (Finset.univ.filter fun w : W ↦ dk (f c w) ≠ none) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_union] at hw ⊢
    exact hw
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  have hper (c : ℕ) (db : Database X Z) :
      (Finset.univ.filter fun w : W ↦ db (f c w) ≠ none).card ≤ countK sel db := by
    unfold countK
    refine Finset.card_le_card_of_injOn (f c) (fun w hw ↦ ?_) (fun w₁ _ w₂ _ h ↦ hinj c h)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨hmem c w, hw⟩
  have hstep : ∀ c ∈ Finset.range L,
      ((Finset.univ.filter fun w : W ↦ wk (f c w) ≠ none) ∪
       (Finset.univ.filter fun w : W ↦ dk (f c w) ≠ none)).card ≤
      countK sel wk + countK sel dk := fun c _ ↦
    (Finset.card_union_le _ _).trans (add_le_add (hper c wk) (hper c dk))
  refine (Finset.sum_le_sum hstep).trans ?_
  simp [Finset.sum_const, Finset.card_range]

/-- **Window contact bound**: for any length `L`, fixed database `dk` and hardwired `wk`,
the number of starting words `w : Word` whose `L`-window hits `dom wk ∪ dom dk` is at most
`L * (countK (isDigitsUEM ...) wk + countK (isDigitsUEM ...) dk)`. -/
theorem card_winContact_le {n : ℕ} (P roots : Fin n → Word) (u : Fin n) (e : Idx) (msg : Msg)
    (L : ℕ) (wk dk : Database QuantumBridge.X QuantumBridge.Z) :
    letI := Classical.decPred fun w : Word ↦
      ∃ c < L,
        wk (digitsBlock (P u) (roots u) e msg (shiftWord w c)) ≠ none ∨
        dk (digitsBlock (P u) (roots u) e msg (shiftWord w c)) ≠ none
    (Finset.univ.filter fun w : Word ↦
      ∃ c < L,
        wk (digitsBlock (P u) (roots u) e msg (shiftWord w c)) ≠ none ∨
        dk (digitsBlock (P u) (roots u) e msg (shiftWord w c)) ≠ none).card ≤
      L * (countK (isDigitsUEM P roots u e msg) wk + countK (isDigitsUEM P roots u e msg) dk) :=
  card_winContact_poly (isDigitsUEM P roots u e msg)
    (fun c w ↦ digitsBlock (P u) (roots u) e msg (shiftWord w c))
    (fun c w ↦ ⟨shiftWord w c, rfl⟩)
    (fun c _ _ h ↦ shiftWord_injective_w c (digitsBlock_inj h).2.2.2.2) L wk dk

end DigitsWindow

end leanXMSS.QuantumGame.Xmss.Window
