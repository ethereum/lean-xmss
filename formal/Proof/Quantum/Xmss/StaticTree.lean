module

public import Proof.Quantum.Xmss.Classify
public import Proof.Quantum.Xmss.Switch
public import Proof.Quantum.Xmss.LazyMix
public import Proof.Qrpm.Parallel.Difference
public import Proof.Qrpm.Parallel.SparseLines

@[expose] public section

/-!
# Static-tree chain coupling and the hidden-chain bound (Run 1)

Bounds the `UnopenedChainHit` forgery case on the detached `GoodP` world by decoupling every
hidden WOTS+C chain coordinate `(u, e, i, j)` (`j ∈ {0, 1, 2}`) from the public Merkle tree:

1. **Permutation reparameterization (`SpongePermAvg`)**: rewrites uniform `σ : Equiv.Perm KeccakState`
   as `spongeViewInv (spongePerm t π)` over independent uniform `π` and `t = (h, k, k')`, and
   conditions on `GoodPerm π := PermGood π 18 ∧ SparseLines π` (loss `≤ 2^-777 + 2^-1856`).
2. **Polymorphic hardwired trace builder (`HwTools`)**: executes any sequence of sponge hashes
   while recording every `(h, k, k')` cell read into `W : Hw X Z`. Proves `evalHw t₂ = W ↔ Consistent W t₂`
   and exact disjointness transfer `Pr_{t | Consistent H t}[¬DisjointHw (hwOf t) H] = Pr_t[¬DisjointHw (hwOf t) H]`.
3. **Polymorphic chain coupling (`PolyChainCoupling`) & Keccak instantiation (`KeccakChainCoupling`)**:
   reparameterizes `(starts, t)` by the WOTS endpoints `v3`, the independent chain-coordinate table
   `v : ChainCoord n → ChainVal`, and `t : ConsistentT (chainHw π P v3 v)` off `¬NoChainColl`
   (loss `≤ 19 * N_c^2 / 2^512`), then conditions on the public-tree view `W = pubHw π P v3 t`
   off `¬DisjointHw W (chainHw π P v3 v)` (loss `≤ |W| / 2^160 + 19 * N_c * |W| / 2^512`).
4. **Lazy hidden-chain bound (`UnopenedBound`)**: compiles the adversary on `mixSpec` with prefix
   `pre = mixProgList (entriesOfHw W)`, two-phase signing blocks (`mixRandomizerAux`, `mixRec`,
   `mixProgList`), and `mixReadRec` suffix, proving `unopenedChainHit_bound`.
-/

open IPFunctor Matrix MeasureTheory
open scoped ENNReal Kronecker

namespace leanXMSS.QuantumGame.Xmss.StaticTree

open Model Spec Keccak
open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Sponge.Short _root_.Quantum.QuantumRuntime
open _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly _root_.Quantum.Parallel
open leanXMSS.QuantumGame leanXMSS.QuantumGame.Parallel
open leanXMSS.QuantumGame.Parallel.Qrpm.Round
open leanXMSS.QuantumGame.Xmss
open leanXMSS.QuantumGame.Xmss.Schedule
open leanXMSS.QuantumGame.Xmss.MixBridge
open leanXMSS.QuantumGame.Xmss.CompileBridge
open leanXMSS.QuantumGame.Xmss.LazyMix

/-! ## Shared event-winning definition and permutation reparameterization -/

section SpongePermAvg

/-- Detached winning probability restricted to `GoodP` and an event `E` on `(k, φ, o)`. -/
noncomputable def detachedEventWin (b : Fin (H + 1)) (n m : ℕ) (a : Adversary (Rpm m) n)
    (E : DetachedKey n → Equiv.Perm (QuantumBridge.X × QuantumBridge.Z) → Output n → Prop) : ℝ≥0∞ :=
  letI : MeasurableSpace (Output n) := ⊤
  avg fun w : DetachedWorld n ↦
    flag (GoodP w.2.1) *
      lawOf (unitaryOracle (rpmPAct m w.1)) (detachedHonest b n w.2 w.1) a
        {o | E w.2 (QuantumBridge.spongeView w.1) o}

/-- Goodness predicate on the inner Keccak permutation `π : Equiv.Perm (X × Z)`. -/
def GoodPerm (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) : Prop :=
  PermGood π 18 ∧ SparseLines π

/-- Probability that a uniform permutation `π` fails `GoodPerm π`. -/
theorem avg_not_goodPerm_le :
    avg (fun π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z) ↦ flag (¬GoodPerm π)) ≤
      ((2 : ℝ≥0∞) ^ 777)⁻¹ + ((2 : ℝ≥0∞) ^ 1856)⁻¹ := by
  calc avg (fun π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z) ↦ flag (¬GoodPerm π))
      ≤ avg (fun π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z) ↦
          flag (¬PermGood π 18) + flag (PermGood π 18 ∧ ¬SparseLines π)) := by
        refine avg_mono fun π ↦ ?_
        by_cases h1 : PermGood π 18
        · by_cases h2 : SparseLines π
          · rw [flag_false (not_not.2 ⟨h1, h2⟩)]; exact zero_le
          · rw [flag_true (fun h ↦ h2 h.2), flag_true (show PermGood π 18 ∧ ¬SparseLines π from ⟨h1, h2⟩)]
            exact le_add_self
        · rw [flag_true (fun h ↦ h1 h.1), flag_true h1]; exact le_self_add
    _ = avg (fun π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z) ↦ flag (¬PermGood π 18)) +
          avg (fun π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z) ↦
            flag (PermGood π 18 ∧ ¬SparseLines π)) := avg_add _ _
    _ ≤ ((2 : ℝ≥0∞) ^ 777)⁻¹ + ((2 : ℝ≥0∞) ^ 1856)⁻¹ :=
        add_le_add avg_not_permGood avg_permGood_not_sparseLines

/-- For any fixed triple `t = (h, k, k')`, `π ↦ spongePerm t π` is a bijection on `Equiv.Perm (X × Z)`. -/
def spongePermEquiv {X Z : Type} [AddCommGroup X] [AddCommGroup Z]
    (t : (Z → X) × (X → Z) × (X → Z)) :
    Equiv.Perm (X × Z) ≃ Equiv.Perm (X × Z) where
  toFun π := spongePerm t π
  invFun φ := (capacityRound t.2.2)⁻¹ * (rateRound t.1)⁻¹ * φ * (capacityRound t.2.1)⁻¹
  left_inv π := by
    change (capacityRound t.2.2)⁻¹ * (rateRound t.1)⁻¹ *
      (rateRound t.1 * capacityRound t.2.2 * π * capacityRound t.2.1) * (capacityRound t.2.1)⁻¹ = π
    group
  right_inv φ := by
    change rateRound t.1 * capacityRound t.2.2 *
      ((capacityRound t.2.2)⁻¹ * (rateRound t.1)⁻¹ * φ * (capacityRound t.2.1)⁻¹) *
      capacityRound t.2.1 = φ
    group

/-- Reparameterizing a uniform permutation via `spongePerm t π` over independent `π` and `t`. -/
theorem avg_perm_eq_spongePerm_poly {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]
    [Fintype Z] [DecidableEq Z] [AddCommGroup Z] (f : Equiv.Perm (X × Z) → ℝ≥0∞) :
    avg f = avg (fun π : Equiv.Perm (X × Z) ↦
      avg (fun t : (Z → X) × (X → Z) × (X → Z) ↦ f (spongePerm t π))) := by
  rw [avg_comm]
  have hinner (t : (Z → X) × (X → Z) × (X → Z)) :
      avg (fun π : Equiv.Perm (X × Z) ↦ f (spongePerm t π)) = avg f :=
    avg_equiv (spongePermEquiv t) f
  rw [avg_congr hinner, avg_const]

/-- Reparameterizing a uniform Keccak permutation `σ` as `spongeViewInv (spongePerm t π)` over
independent uniform `π` and `t = (h, k, k')`. -/
theorem avg_perm_eq_spongePerm (f : Equiv.Perm KeccakState → ℝ≥0∞) :
    avg f = avg (fun π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z) ↦
      avg (fun t : (QuantumBridge.Z → QuantumBridge.X) ×
          (QuantumBridge.X → QuantumBridge.Z) × (QuantumBridge.X → QuantumBridge.Z) ↦
        f (CompileBridge.spongeViewInv (spongePerm t π)))) := by
  have h1 : avg f = avg (fun φ : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z) ↦
      f (CompileBridge.spongeViewInv φ)) :=
    (avg_equiv QuantumBridge.keccakStateEquiv.symm.permCongr f).symm
  rw [h1]
  exact avg_perm_eq_spongePerm_poly (fun φ ↦ f (CompileBridge.spongeViewInv φ))

/-- Every `lawOf` measure on `Output n` is bounded by `1`. -/
theorem lawOf_le_one {n m : ℕ} (O : QuantumRuntime (directSpec (Rpm m))) (h : Honest n)
    (a : Adversary (Rpm m) n) (E : Set (Output n)) :
    lawOf O h a E ≤ 1 := by
  let : MeasurableSpace (Output n) := ⊤
  unfold lawOf QuantumRuntime.evalDist₂
  exact (measure_mono (Set.subset_univ _)).trans (DSubInstrument.outcomeMeasure_apply_univ_le_one _ _)

end SpongePermAvg

/-! ## Polymorphic hardwired trace builder (`HwRun`) and disjointness transfer -/

section HwTools

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Nonempty X]
  [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z]

abbrev Triple (X Z : Type) := (Z → X) × (X → Z) × (X → Z)

/-- Inclusion of hardwired partial tables (domain and values). -/
def SubHw (W₁ W₂ : Hw X Z) : Prop :=
  (∀ z v, W₁.1 z = some v → W₂.1 z = some v) ∧
  (∀ x v, W₁.2.1 x = some v → W₂.2.1 x = some v) ∧
  (∀ x v, W₁.2.2 x = some v → W₂.2.2 x = some v)

theorem SubHw.refl (W : Hw X Z) : SubHw W W :=
  ⟨fun _ _ h ↦ h, fun _ _ h ↦ h, fun _ _ h ↦ h⟩

theorem SubHw.trans {W₁ W₂ W₃ : Hw X Z} (h12 : SubHw W₁ W₂) (h23 : SubHw W₂ W₃) : SubHw W₁ W₃ :=
  ⟨fun z v h ↦ h23.1 z v (h12.1 z v h),
   fun x v h ↦ h23.2.1 x v (h12.2.1 x v h),
   fun x v h ↦ h23.2.2 x v (h12.2.2 x v h)⟩

theorem consistent_iff_forall (W : Hw X Z) (t : Triple X Z) :
    Consistent W t ↔
      (∀ z v, W.1 z = some v → t.1 z = v) ∧
      (∀ x v, W.2.1 x = some v → t.2.1 x = v) ∧
      (∀ x v, W.2.2 x = some v → t.2.2 x = v) := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p ↦ p.2.1) h
    have h3 := congrArg (fun p ↦ p.2.2) h
    refine ⟨fun z v hv ↦ ?_, fun x v hv ↦ ?_, fun x v hv ↦ ?_⟩
    · have := congrFun h1 z; simpa [overwrite, hv] using this.symm
    · have := congrFun h2 x; simpa [overwrite, hv] using this.symm
    · have := congrFun h3 x; simpa [overwrite, hv] using this.symm
  · rintro ⟨h1, h2, h3⟩
    refine Prod.ext (funext fun z ↦ ?_) (Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_))
    · cases hz : W.1 z with
      | none => simp [overwrite, hz]
      | some v => simp [overwrite, hz, h1 z v hz]
    · cases hx : W.2.1 x with
      | none => simp [overwrite, hx]
      | some v => simp [overwrite, hx, h2 x v hx]
    · cases hx : W.2.2 x with
      | none => simp [overwrite, hx]
      | some v => simp [overwrite, hx, h3 x v hx]

theorem consistent_of_subHw {W₁ W₂ : Hw X Z} {t : Triple X Z} (hsub : SubHw W₁ W₂)
    (hc : Consistent W₂ t) : Consistent W₁ t := by
  rw [consistent_iff_forall] at hc ⊢
  exact ⟨fun z v h ↦ hc.1 z v (hsub.1 z v h),
         fun x v h ↦ hc.2.1 x v (hsub.2.1 x v h),
         fun x v h ↦ hc.2.2 x v (hsub.2.2 x v h)⟩

/-- Domain disjointness of two hardwired tables. -/
def DisjointHw (W₁ W₂ : Hw X Z) : Prop :=
  (∀ z, ¬(W₁.1 z ≠ none ∧ W₂.1 z ≠ none)) ∧
  (∀ x, ¬(W₁.2.1 x ≠ none ∧ W₂.2.1 x ≠ none)) ∧
  (∀ x, ¬(W₁.2.2 x ≠ none ∧ W₂.2.2 x ≠ none))

/-- Left-biased union of two hardwired tables. -/
def unionHw (W₁ W₂ : Hw X Z) : Hw X Z :=
  (fun z ↦ (W₁.1 z).or (W₂.1 z),
   fun x ↦ (W₁.2.1 x).or (W₂.2.1 x),
   fun x ↦ (W₁.2.2 x).or (W₂.2.2 x))

theorem subHw_unionHw_left (W₁ W₂ : Hw X Z) : SubHw W₁ (unionHw W₁ W₂) :=
  ⟨fun z v h ↦ by simp [unionHw, h],
   fun x v h ↦ by simp [unionHw, h],
   fun x v h ↦ by simp [unionHw, h]⟩

theorem subHw_unionHw_right {W₁ W₂ : Hw X Z} (hd : DisjointHw W₁ W₂) :
    SubHw W₂ (unionHw W₁ W₂) := by
  refine ⟨fun z v h ↦ ?_, fun x v h ↦ ?_, fun x v h ↦ ?_⟩
  · have h1 : W₁.1 z = none := by by_contra hne; exact hd.1 z ⟨hne, by simp [h]⟩
    simp [unionHw, h1, h]
  · have h1 : W₁.2.1 x = none := by by_contra hne; exact hd.2.1 x ⟨hne, by simp [h]⟩
    simp [unionHw, h1, h]
  · have h1 : W₁.2.2 x = none := by by_contra hne; exact hd.2.2 x ⟨hne, by simp [h]⟩
    simp [unionHw, h1, h]

theorem consistent_unionHw_iff {W₁ W₂ : Hw X Z} (hd : DisjointHw W₁ W₂) (t : Triple X Z) :
    Consistent (unionHw W₁ W₂) t ↔ Consistent W₁ t ∧ Consistent W₂ t := by
  constructor
  · intro hc
    exact ⟨consistent_of_subHw (subHw_unionHw_left W₁ W₂) hc,
           consistent_of_subHw (subHw_unionHw_right hd) hc⟩
  · rintro ⟨hc1, hc2⟩
    rw [consistent_iff_forall] at hc1 hc2 ⊢
    refine ⟨fun z v h ↦ ?_, fun x v h ↦ ?_, fun x v h ↦ ?_⟩
    · cases hz : W₁.1 z with
      | none => simp [unionHw, hz] at h; exact hc2.1 z v h
      | some v₁ => simp [unionHw, hz] at h; subst h; exact hc1.1 z v₁ hz
    · cases hx : W₁.2.1 x with
      | none => simp [unionHw, hx] at h; exact hc2.2.1 x v h
      | some v₁ => simp [unionHw, hx] at h; subst h; exact hc1.2.1 x v₁ hx
    · cases hx : W₁.2.2 x with
      | none => simp [unionHw, hx] at h; exact hc2.2.2 x v h
      | some v₁ => simp [unionHw, hx] at h; subst h; exact hc1.2.2 x v₁ hx

/-- Domain cardinality of a single partial database. -/
def domCard {A B : Type} [Fintype A] (w : Database A B) : ℕ :=
  (Finset.univ.filter fun a : A ↦ (w a).isSome).card

theorem card_consistent1_mul {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Nonempty B] (w : Database A B) :
    Fintype.card (Consistent1 w) * Fintype.card B ^ domCard w = Fintype.card (A → B) := by
  rw [card_consistent1, Fintype.card_fun, ← pow_add]
  congr 1
  have h1 : (Finset.univ.filter fun a : A ↦ w a = none).card +
      (Finset.univ.filter fun a : A ↦ (w a).isSome).card = Fintype.card A := by
    have hdisj : Disjoint (Finset.univ.filter fun a : A ↦ w a = none)
        (Finset.univ.filter fun a : A ↦ (w a).isSome) :=
      Finset.disjoint_filter.2 fun a _ h1 h2 ↦ by simp [h1] at h2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : (Finset.univ.filter fun a : A ↦ w a = none) ∪
        (Finset.univ.filter fun a : A ↦ (w a).isSome) = Finset.univ := by
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases w a <;> simp
    rw [hunion, Finset.card_univ]
  simpa [domCard, Fintype.card_subtype] using h1

instance instNonemptyConsistentT (W : Hw X Z) : Nonempty (ConsistentT X Z W) :=
  ⟨(Classical.choice (nonempty_consistent1 W.1),
    Classical.choice (nonempty_consistent1 W.2.1),
    Classical.choice (nonempty_consistent1 W.2.2))⟩

theorem card_consistentT_mul (W : Hw X Z) :
    Fintype.card (ConsistentT X Z W) *
        (Fintype.card X ^ domCard W.1 * Fintype.card Z ^ domCard W.2.1 *
          Fintype.card Z ^ domCard W.2.2) = Fintype.card (Triple X Z) := by
  have h1 := card_consistent1_mul W.1
  have h2 := card_consistent1_mul W.2.1
  have h3 := card_consistent1_mul W.2.2
  simp only [ConsistentT, Triple, Fintype.card_prod]
  calc Fintype.card (Consistent1 W.1) *
        (Fintype.card (Consistent1 W.2.1) * Fintype.card (Consistent1 W.2.2)) *
        (Fintype.card X ^ domCard W.1 * Fintype.card Z ^ domCard W.2.1 *
          Fintype.card Z ^ domCard W.2.2)
      = (Fintype.card (Consistent1 W.1) * Fintype.card X ^ domCard W.1) *
        ((Fintype.card (Consistent1 W.2.1) * Fintype.card Z ^ domCard W.2.1) *
          (Fintype.card (Consistent1 W.2.2) * Fintype.card Z ^ domCard W.2.2)) := by ring
    _ = Fintype.card (Z → X) * (Fintype.card (X → Z) * Fintype.card (X → Z)) := by
        rw [h1, h2, h3]

theorem domCard_union_of_disjoint {A B : Type} [Fintype A] [DecidableEq A] {w₁ w₂ : Database A B}
    (hd : ∀ a, ¬(w₁ a ≠ none ∧ w₂ a ≠ none)) :
    domCard (fun a ↦ (w₁ a).or (w₂ a)) = domCard w₁ + domCard w₂ := by
  unfold domCard
  have hdisj : Disjoint (Finset.univ.filter fun a : A ↦ (w₁ a).isSome)
      (Finset.univ.filter fun a : A ↦ (w₂ a).isSome) :=
    Finset.disjoint_filter.2 fun a _ h1 h2 ↦
      hd a ⟨Option.isSome_iff_ne_none.1 h1, Option.isSome_iff_ne_none.1 h2⟩
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  cases w₁ a <;> cases w₂ a <;> simp

theorem card_consistentT_unionHw {W₁ W₂ : Hw X Z} (hd : DisjointHw W₁ W₂) :
    Fintype.card (ConsistentT X Z (unionHw W₁ W₂)) * Fintype.card (Triple X Z) =
      Fintype.card (ConsistentT X Z W₁) * Fintype.card (ConsistentT X Z W₂) := by
  set D₁ := Fintype.card X ^ domCard W₁.1 * Fintype.card Z ^ domCard W₁.2.1 *
      Fintype.card Z ^ domCard W₁.2.2
  set D₂ := Fintype.card X ^ domCard W₂.1 * Fintype.card Z ^ domCard W₂.2.1 *
      Fintype.card Z ^ domCard W₂.2.2
  have hD : Fintype.card X ^ domCard (unionHw W₁ W₂).1 *
      Fintype.card Z ^ domCard (unionHw W₁ W₂).2.1 *
      Fintype.card Z ^ domCard (unionHw W₁ W₂).2.2 = D₁ * D₂ := by
    simp only [D₁, D₂, unionHw, domCard_union_of_disjoint hd.1, domCard_union_of_disjoint hd.2.1,
      domCard_union_of_disjoint hd.2.2, pow_add]
    ring
  have hpos : 0 < D₁ * D₂ := by
    simp only [D₁, D₂]
    positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc Fintype.card (ConsistentT X Z (unionHw W₁ W₂)) * Fintype.card (Triple X Z) * (D₁ * D₂)
      = (Fintype.card (ConsistentT X Z (unionHw W₁ W₂)) * (D₁ * D₂)) * Fintype.card (Triple X Z) := by ring
    _ = Fintype.card (Triple X Z) * Fintype.card (Triple X Z) := by
        rw [← hD, card_consistentT_mul (unionHw W₁ W₂)]
    _ = (Fintype.card (ConsistentT X Z W₁) * D₁) * (Fintype.card (ConsistentT X Z W₂) * D₂) := by
        rw [card_consistentT_mul W₁, card_consistentT_mul W₂]
    _ = Fintype.card (ConsistentT X Z W₁) * Fintype.card (ConsistentT X Z W₂) * (D₁ * D₂) := by ring

/-- Convert a hardwired table `W : Hw X Z` into a list of `HwEntry`s covering every cell in `dom W`. -/
noncomputable def entriesOfHw (W : Hw X Z) : List (HwEntry X Z) :=
  (Finset.univ.toList.filterMap fun z : Z ↦ (W.1 z).map (HwEntry.h z)) ++
  (Finset.univ.toList.filterMap fun x : X ↦ (W.2.1 x).map (HwEntry.k x)) ++
  (Finset.univ.toList.filterMap fun x : X ↦ (W.2.2 x).map (HwEntry.k' x))

theorem mem_entriesOfHw_matches (W : Hw X Z) {t : Triple X Z} (hc : Consistent W t) :
    ∀ e ∈ entriesOfHw W, e.Matches t := by
  rw [consistent_iff_forall] at hc
  intro e he
  simp only [entriesOfHw, List.mem_append, List.mem_filterMap, Finset.mem_toList,
    Finset.mem_univ, true_and] at he
  rcases he with (⟨z, hz⟩ | ⟨x, hx⟩) | ⟨x, hx⟩
  · cases h : W.1 z with
    | none => simp [h] at hz
    | some v => simp [h] at hz; subst hz; exact hc.1 z v h
  · cases h : W.2.1 x with
    | none => simp [h] at hx
    | some v => simp [h] at hx; subst hx; exact hc.2.1 x v h
  · cases h : W.2.2 x with
    | none => simp [h] at hx
    | some v => simp [h] at hx; subst hx; exact hc.2.2 x v h

theorem mem_entriesOfHw_inDom {W L : Hw X Z} (hsub : SubHw W L) :
    ∀ e ∈ entriesOfHw W, e.InDom L := by
  intro e he
  simp only [entriesOfHw, List.mem_append, List.mem_filterMap, Finset.mem_toList,
    Finset.mem_univ, true_and] at he
  rcases he with (⟨z, hz⟩ | ⟨x, hx⟩) | ⟨x, hx⟩
  · cases h : W.1 z with
    | none => simp [h] at hz
    | some v => simp [h] at hz; subst hz; simp [HwEntry.InDom, hsub.1 z v h]
  · cases h : W.2.1 x with
    | none => simp [h] at hx
    | some v => simp [h] at hx; subst hx; simp [HwEntry.InDom, hsub.2.1 x v h]
  · cases h : W.2.2 x with
    | none => simp [h] at hx
    | some v => simp [h] at hx; subst hx; simp [HwEntry.InDom, hsub.2.2 x v h]

theorem mem_entriesOfHw_h {W : Hw X Z} {z : Z} {v : X} (h : W.1 z = some v) :
    HwEntry.h z v ∈ entriesOfHw W := by
  simp only [entriesOfHw, List.mem_append, List.mem_filterMap, Finset.mem_toList,
    Finset.mem_univ, true_and]
  exact Or.inl (Or.inl ⟨z, by simp [h]⟩)

theorem mem_entriesOfHw_k {W : Hw X Z} {x : X} {v : Z} (h : W.2.1 x = some v) :
    HwEntry.k x v ∈ entriesOfHw W := by
  simp only [entriesOfHw, List.mem_append, List.mem_filterMap, Finset.mem_toList,
    Finset.mem_univ, true_and]
  exact Or.inl (Or.inr ⟨x, by simp [h]⟩)

theorem mem_entriesOfHw_k' {W : Hw X Z} {x : X} {v : Z} (h : W.2.2 x = some v) :
    HwEntry.k' x v ∈ entriesOfHw W := by
  simp only [entriesOfHw, List.mem_append, List.mem_filterMap, Finset.mem_toList,
    Finset.mem_univ, true_and]
  exact Or.inr ⟨x, by simp [h]⟩

/-! ### Self-contained hardwired trace monad `HwRun` -/

/-- A single sponge absorption step recording its three `(h, k, k')` reads into `W : Hw X Z`. -/
def addSpongeStepHw (π : Equiv.Perm (X × Z)) (t : Triple X Z) (W : Hw X Z) (s : X × Z) (b : X) :
    Hw X Z × (X × Z) :=
  let xp := s.1 + b
  let kv := t.2.1 xp
  let p := π (xp, s.2 + kv)
  let k'v := t.2.2 p.1
  let zf := p.2 + k'v
  let hv := t.1 zf
  ((Function.update W.1 zf (some hv),
    Function.update W.2.1 xp (some kv),
    Function.update W.2.2 p.1 (some k'v)),
   (p.1 + hv, zf))

theorem domCard_update_le {A B : Type} [Fintype A] [DecidableEq A]
    (w : Database A B) (a : A) (v : B) :
    domCard (Function.update w a (some v)) ≤ domCard w + 1 := by
  unfold domCard
  have hsub : (Finset.univ.filter fun x : A ↦ (Function.update w a (some v) x).isSome) ⊆
      insert a (Finset.univ.filter fun x : A ↦ (w x).isSome) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hx ⊢
    by_cases hxa : x = a
    · exact Or.inl hxa
    · exact Or.inr (by simpa [Function.update_of_ne hxa] using hx)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- A deterministic trace computation over `t : Triple X Z` that only appends consistent reads to `W`,
is self-contained (determined by any `t₂` consistent with its output table), and adds at most `cost`
keys to each of the three tables `h, k, k'`. -/
structure HwRun (π : Equiv.Perm (X × Z)) (α : Type) (cost : ℕ) where
  run : Triple X Z → Hw X Z → Hw X Z × α
  mono : ∀ t W, Consistent W t → SubHw W (run t W).1
  cons : ∀ t W, Consistent W t → Consistent (run t W).1 t
  selfCont : ∀ t₁ t₂ W, Consistent W t₁ → Consistent (run t₁ W).1 t₂ → run t₂ W = run t₁ W
  cardH : ∀ t W, domCard (run t W).1.1 ≤ domCard W.1 + cost
  cardK : ∀ t W, domCard (run t W).1.2.1 ≤ domCard W.2.1 + cost
  cardK' : ∀ t W, domCard (run t W).1.2.2 ≤ domCard W.2.2 + cost

def HwRun.pure {π : Equiv.Perm (X × Z)} {α : Type} (a : α) : HwRun π α 0 where
  run _ W := (W, a)
  mono _ W _ := SubHw.refl W
  cons _ _ hc := hc
  selfCont _ _ _ _ _ := rfl
  cardH _ _ := le_rfl
  cardK _ _ := le_rfl
  cardK' _ _ := le_rfl

def HwRun.bind {π : Equiv.Perm (X × Z)} {α β : Type} {c₁ c₂ : ℕ}
    (x : HwRun π α c₁) (k : α → HwRun π β c₂) : HwRun π β (c₁ + c₂) where
  run t W :=
    let r₁ := x.run t W
    (k r₁.2).run t r₁.1
  mono t W hc := (x.mono t W hc).trans ((k (x.run t W).2).mono t _ (x.cons t W hc))
  cons t W hc := (k (x.run t W).2).cons t _ (x.cons t W hc)
  selfCont t₁ t₂ W hc₁ hc₂ := by
    dsimp only
    have hc12 : Consistent (x.run t₁ W).1 t₂ :=
      consistent_of_subHw ((k (x.run t₁ W).2).mono t₁ _ (x.cons t₁ W hc₁)) hc₂
    have h1 : x.run t₂ W = x.run t₁ W := x.selfCont t₁ t₂ W hc₁ hc12
    rw [h1]
    exact (k (x.run t₁ W).2).selfCont t₁ t₂ _ (x.cons t₁ W hc₁) hc₂
  cardH t W := ((k (x.run t W).2).cardH t _).trans (by have := x.cardH t W; omega)
  cardK t W := ((k (x.run t W).2).cardK t _).trans (by have := x.cardK t W; omega)
  cardK' t W := ((k (x.run t W).2).cardK' t _).trans (by have := x.cardK' t W; omega)

def HwRun.step (π : Equiv.Perm (X × Z)) (s : X × Z) (b : X) : HwRun π (X × Z) 1 where
  run t W := addSpongeStepHw π t W s b
  mono t W hc := by
    rw [consistent_iff_forall] at hc
    refine ⟨fun z v hv ↦ ?_, fun x v hv ↦ ?_, fun x v hv ↦ ?_⟩
    · dsimp only [addSpongeStepHw]
      by_cases hz : z = (π (s.1 + b, s.2 + t.2.1 (s.1 + b))).2 +
          t.2.2 (π (s.1 + b, s.2 + t.2.1 (s.1 + b))).1
      · subst hz; simp [hc.1 _ _ hv]
      · simp [Function.update_of_ne hz, hv]
    · dsimp only [addSpongeStepHw]
      by_cases hx : x = s.1 + b
      · subst hx; simp [hc.2.1 _ _ hv]
      · simp [Function.update_of_ne hx, hv]
    · dsimp only [addSpongeStepHw]
      by_cases hx : x = (π (s.1 + b, s.2 + t.2.1 (s.1 + b))).1
      · subst hx; simp [hc.2.2 _ _ hv]
      · simp [Function.update_of_ne hx, hv]
  cons t W hc := by
    rw [consistent_iff_forall] at hc ⊢
    refine ⟨fun z v hv ↦ ?_, fun x v hv ↦ ?_, fun x v hv ↦ ?_⟩
    · dsimp only [addSpongeStepHw] at hv
      by_cases hz : z = (π (s.1 + b, s.2 + t.2.1 (s.1 + b))).2 +
          t.2.2 (π (s.1 + b, s.2 + t.2.1 (s.1 + b))).1
      · subst hz; simp at hv; exact hv
      · simp [Function.update_of_ne hz] at hv; exact hc.1 z v hv
    · dsimp only [addSpongeStepHw] at hv
      by_cases hx : x = s.1 + b
      · subst hx; simp at hv; exact hv
      · simp [Function.update_of_ne hx] at hv; exact hc.2.1 x v hv
    · dsimp only [addSpongeStepHw] at hv
      by_cases hx : x = (π (s.1 + b, s.2 + t.2.1 (s.1 + b))).1
      · subst hx; simp at hv; exact hv
      · simp [Function.update_of_ne hx] at hv; exact hc.2.2 x v hv
  selfCont t₁ t₂ W _ hc₂ := by
    rw [consistent_iff_forall] at hc₂
    have hk : t₂.2.1 (s.1 + b) = t₁.2.1 (s.1 + b) :=
      hc₂.2.1 (s.1 + b) (t₁.2.1 (s.1 + b)) (by simp [addSpongeStepHw])
    have hk' : t₂.2.2 (π (s.1 + b, s.2 + t₁.2.1 (s.1 + b))).1 =
        t₁.2.2 (π (s.1 + b, s.2 + t₁.2.1 (s.1 + b))).1 :=
      hc₂.2.2 _ _ (by simp [addSpongeStepHw])
    have hh : t₂.1 ((π (s.1 + b, s.2 + t₁.2.1 (s.1 + b))).2 +
          t₁.2.2 (π (s.1 + b, s.2 + t₁.2.1 (s.1 + b))).1) =
        t₁.1 ((π (s.1 + b, s.2 + t₁.2.1 (s.1 + b))).2 +
          t₁.2.2 (π (s.1 + b, s.2 + t₁.2.1 (s.1 + b))).1) :=
      hc₂.1 _ _ (by simp [addSpongeStepHw])
    simp only [addSpongeStepHw, hk, hk', hh]
  cardH t W := domCard_update_le W.1 _ _
  cardK t W := domCard_update_le W.2.1 _ _
  cardK' t W := domCard_update_le W.2.2 _ _

def HwRun.castCost {π : Equiv.Perm (X × Z)} {α : Type} {c₁ c₂ : ℕ} (h : c₁ ≤ c₂)
    (x : HwRun π α c₁) : HwRun π α c₂ where
  run := x.run
  mono := x.mono
  cons := x.cons
  selfCont := x.selfCont
  cardH t W := (x.cardH t W).trans (by omega)
  cardK t W := (x.cardK t W).trans (by omega)
  cardK' t W := (x.cardK' t W).trans (by omega)

def HwRun.absorb (π : Equiv.Perm (X × Z)) (s : X × Z) :
    (bs : List X) → HwRun π (X × Z) bs.length
  | [] => HwRun.pure s
  | b :: bs =>
      ((HwRun.step π s b).bind fun s' ↦ HwRun.absorb π s' bs).castCost (by simp; omega)

theorem HwRun.absorb_val (π : Equiv.Perm (X × Z)) :
    ∀ (s : X × Z) (bs : List X) (t : Triple X Z) (W : Hw X Z),
      ((HwRun.absorb π s bs).run t W).2 = bs.foldl (absorbStep (spongePerm t π)) s
  | s, [], _, _ => rfl
  | s, b :: bs, t, W => by
      change ((HwRun.absorb π (addSpongeStepHw π t W s b).2 bs).run t _).2 = _
      rw [HwRun.absorb_val]
      rfl

def HwRun.hashMap {β : Type} (π : Equiv.Perm (X × Z)) (out : X → β) (bs : List X) :
    HwRun π β bs.length :=
  ((HwRun.absorb π (0, 0) bs).bind fun s ↦ HwRun.pure (out s.1)).castCost (by simp)

theorem HwRun.hashMap_val {β : Type} (π : Equiv.Perm (X × Z)) (out : X → β) (bs : List X)
    (t : Triple X Z) (W : Hw X Z) :
    ((HwRun.hashMap π out bs).run t W).2 = out (spongeHash (spongePerm t π) bs) := by
  change out ((HwRun.absorb π (0, 0) bs).run t W).2.1 = _
  rw [HwRun.absorb_val]
  rfl

theorem HwRun.exists_forFin {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ} :
    ∀ (k : ℕ) (f : Fin k → HwRun π α c),
      ∃ r : HwRun π (Fin k → α) (k * c),
        ∀ (g : Fin k → Triple X Z → α), (∀ i t W, ((f i).run t W).2 = g i t) →
          ∀ t W, (r.run t W).2 = fun i ↦ g i t
  | 0, _ =>
      ⟨(HwRun.pure Fin.elim0).castCost (by simp), fun _ _ _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
  | k + 1, f => by
      obtain ⟨r, hr⟩ := HwRun.exists_forFin k (fun i ↦ f i.castSucc)
      refine ⟨(r.bind fun prev ↦ (f (Fin.last k)).bind fun last ↦
        HwRun.pure (Fin.snoc (α := fun _ ↦ α) prev last)).castCost (by ring_nf; omega),
        fun g hg t W ↦ ?_⟩
      change Fin.snoc (α := fun _ ↦ α) (r.run t W).2 ((f (Fin.last k)).run t _).2 = _
      rw [hr (fun i ↦ g i.castSucc) (fun i ↦ hg i.castSucc) t W, hg (Fin.last k)]
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- Sequence `k` indexed `HwRun` computations (collecting their results into `Fin k → α`).
Defined via `Classical.choose` so the kernel never unfolds `k = 2^32` steps. -/
noncomputable def HwRun.forFin {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ}
    (k : ℕ) (f : Fin k → HwRun π α c) : HwRun π (Fin k → α) (k * c) :=
  (HwRun.exists_forFin k f).choose

theorem HwRun.forFin_val {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ}
    (k : ℕ) (f : Fin k → HwRun π α c) (g : Fin k → Triple X Z → α)
    (hg : ∀ i t W, ((f i).run t W).2 = g i t) (t : Triple X Z) (W : Hw X Z) :
    ((HwRun.forFin k f).run t W).2 = fun i ↦ g i t :=
  (HwRun.exists_forFin k f).choose_spec g hg t W

/-- Self-containedness from the empty table: `eval t₂ = eval t₁` iff `Consistent (eval t₁).1 t₂`. -/
theorem HwRun.hw_eq_iff_consistent {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ}
    (x : HwRun π α c) (t₁ t₂ : Triple X Z) :
    (x.run t₂ (hwEmpty X Z)).1 = (x.run t₁ (hwEmpty X Z)).1 ↔
      Consistent (x.run t₁ (hwEmpty X Z)).1 t₂ := by
  have hempty : ∀ t : Triple X Z, Consistent (hwEmpty X Z) t := fun _ ↦ by
    simp [Consistent, overwrite, hwEmpty]
  constructor
  · intro heq; rw [← heq]; exact x.cons t₂ (hwEmpty X Z) (hempty t₂)
  · intro hc; exact congrArg Prod.fst (x.selfCont t₁ t₂ (hwEmpty X Z) (hempty t₁) hc)

theorem HwRun.val_eq_of_consistent {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ}
    (x : HwRun π α c) {t₁ t₂ : Triple X Z} (hc : Consistent (x.run t₁ (hwEmpty X Z)).1 t₂) :
    (x.run t₂ (hwEmpty X Z)).2 = (x.run t₁ (hwEmpty X Z)).2 :=
  congrArg Prod.snd (x.selfCont t₁ t₂ (hwEmpty X Z) (by simp [Consistent, overwrite, hwEmpty]) hc)

theorem HwRun.domCard_empty_le {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ}
    (x : HwRun π α c) (t : Triple X Z) :
    domCard (x.run t (hwEmpty X Z)).1.1 ≤ c ∧
    domCard (x.run t (hwEmpty X Z)).1.2.1 ≤ c ∧
    domCard (x.run t (hwEmpty X Z)).1.2.2 ≤ c := by
  have h0h : domCard (hwEmpty X Z).1 = 0 := by simp [domCard, hwEmpty]
  have h0k : domCard (hwEmpty X Z).2.1 = 0 := by simp [domCard, hwEmpty]
  have h0k' : domCard (hwEmpty X Z).2.2 = 0 := by simp [domCard, hwEmpty]
  exact ⟨by simpa [h0h] using x.cardH t (hwEmpty X Z),
         by simpa [h0k] using x.cardK t (hwEmpty X Z),
         by simpa [h0k'] using x.cardK' t (hwEmpty X Z)⟩

theorem HwRun.bind_snd {π : Equiv.Perm (X × Z)} {α β : Type} {c₁ c₂ : ℕ}
    (x : HwRun π α c₁) (k : α → HwRun π β c₂) (t : Triple X Z) (W : Hw X Z) :
    ((x.bind k).run t W).2 = ((k (x.run t W).2).run t (x.run t W).1).2 := rfl

theorem HwRun.castCost_snd {π : Equiv.Perm (X × Z)} {α : Type} {c₁ c₂ : ℕ} (h : c₁ ≤ c₂)
    (x : HwRun π α c₁) (t : Triple X Z) (W : Hw X Z) :
    ((x.castCost h).run t W).2 = (x.run t W).2 := rfl

/-- **Exact disjointness transfer for any `HwRun`**: for any fixed `H : Hw X Z` and any
`x : HwRun π α c`, averaging `F t.val` over `t : ConsistentT H` decomposes cleanly into the
disjoint public views `W ∈ range x` (with exact probability `Pr_t[x.hw t = W]`) plus the bad
overlap probability `Pr_t[¬DisjointHw (x.hw t) H]` under **unconditioned** `t`. -/
theorem HwRun.avg_consistent_le_disjoint {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ}
    (x : HwRun π α c) (H : Hw X Z) (F : Triple X Z → ℝ≥0∞) (hF : ∀ t, F t ≤ 1) :
    let hwOf (t : Triple X Z) : Hw X Z := (x.run t (hwEmpty X Z)).1
    let pubRange : Finset (Hw X Z) := Finset.univ.image hwOf
    avg (fun t : ConsistentT X Z H ↦ F t.val) ≤
      avg (fun t : Triple X Z ↦ flag (¬DisjointHw (hwOf t) H)) +
      ∑ W ∈ pubRange,
        avg (fun t : Triple X Z ↦ flag (hwOf t = W)) *
          flag (DisjointHw W H) *
          avg (fun t : ConsistentT X Z (unionHw W H) ↦ F t.val) := by
  classical
  intro hwOf pubRange
  have hcardT0 : (Fintype.card (Triple X Z) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardTt : (Fintype.card (Triple X Z) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcardH0 : (Fintype.card (ConsistentT X Z H) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardHt : (Fintype.card (ConsistentT X Z H) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hiff_W {W : Hw X Z} (hW : W ∈ pubRange) (t : Triple X Z) : hwOf t = W ↔ Consistent W t := by
    obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp hW
    exact x.hw_eq_iff_consistent t₀ t
  have hprob_W {W : Hw X Z} (hW : W ∈ pubRange) :
      avg (fun t : Triple X Z ↦ flag (hwOf t = W)) =
        (Fintype.card (ConsistentT X Z W) : ℝ≥0∞) * (Fintype.card (Triple X Z) : ℝ≥0∞)⁻¹ := by
    unfold avg
    rw [mul_comm]
    congr 1
    have hcnt : (∑ t : Triple X Z, flag (hwOf t = W)) =
        ((Finset.univ.filter fun t : Triple X Z ↦ Consistent W t).card : ℝ≥0∞) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases hc : Consistent W t
      · rw [flag_true ((hiff_W hW t).2 hc)]; simp [hc]
      · rw [flag_false (fun h ↦ hc ((hiff_W hW t).1 h))]; simp [hc]
    rw [hcnt]
    congr 1
    rw [← Fintype.card_subtype (fun t : Triple X Z ↦ Consistent W t)]
    exact (Fintype.card_congr (consistentTEquiv W)).symm
  have hfiber {W : Hw X Z} (hW : W ∈ pubRange) (hd : DisjointHw W H) (G : Triple X Z → ℝ≥0∞) :
      (Fintype.card (ConsistentT X Z H) : ℝ≥0∞)⁻¹ *
          ∑ t : ConsistentT X Z H, (if hwOf t.val = W then G t.val else 0) =
        avg (fun t : Triple X Z ↦ flag (hwOf t = W)) *
          avg (fun t : ConsistentT X Z (unionHw W H) ↦ G t.val) := by
    let e : ConsistentT X Z (unionHw W H) ≃ {t : ConsistentT X Z H // hwOf t.val = W} :=
      { toFun := fun t ↦
          let hc := (consistent_unionHw_iff hd t.val).1 t.consistent
          ⟨(consistentTEquiv H).symm ⟨t.val, hc.2⟩, (hiff_W hW t.val).2 hc.1⟩
        invFun := fun s ↦
          (consistentTEquiv (unionHw W H)).symm
            ⟨s.1.val, (consistent_unionHw_iff hd s.1.val).2 ⟨(hiff_W hW s.1.val).1 s.2, s.1.consistent⟩⟩
        left_inv := fun t ↦ by
          apply (consistentTEquiv (unionHw W H)).injective
          apply Subtype.ext; rfl
        right_inv := fun s ↦ by
          apply Subtype.ext
          apply (consistentTEquiv H).injective
          apply Subtype.ext; rfl }
    have hsum : (∑ t : ConsistentT X Z H, if hwOf t.val = W then G t.val else 0) =
        ∑ t : ConsistentT X Z (unionHw W H), G t.val := by
      rw [← Finset.sum_filter, ← Finset.sum_coe_sort (Finset.univ.filter fun t : ConsistentT X Z H ↦ hwOf t.val = W)]
      let e' : {t : ConsistentT X Z H // hwOf t.val = W} ≃
          ↑(Finset.univ.filter fun t : ConsistentT X Z H ↦ hwOf t.val = W) :=
        { toFun := fun s ↦ ⟨s.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, s.2⟩⟩
          invFun := fun s ↦ ⟨s.1, (Finset.mem_filter.1 s.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← (e.trans e').sum_comp]
      rfl
    have hcard_union : (Fintype.card (ConsistentT X Z (unionHw W H)) : ℝ≥0∞) *
          (Fintype.card (Triple X Z) : ℝ≥0∞) =
        (Fintype.card (ConsistentT X Z W) : ℝ≥0∞) * (Fintype.card (ConsistentT X Z H) : ℝ≥0∞) := by
      exact_mod_cast card_consistentT_unionHw hd
    have hcardU0 : (Fintype.card (ConsistentT X Z (unionHw W H)) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by
        have : Nonempty (ConsistentT X Z (unionHw W H)) :=
          ⟨(Classical.choice (nonempty_consistent1 _),
            Classical.choice (nonempty_consistent1 _),
            Classical.choice (nonempty_consistent1 _))⟩
        exact Fintype.card_ne_zero)
    have hcardUt : (Fintype.card (ConsistentT X Z (unionHw W H)) : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.natCast_ne_top _
    have hratio : (Fintype.card (ConsistentT X Z H) : ℝ≥0∞)⁻¹ =
        ((Fintype.card (ConsistentT X Z W) : ℝ≥0∞) * (Fintype.card (Triple X Z) : ℝ≥0∞)⁻¹) *
          (Fintype.card (ConsistentT X Z (unionHw W H)) : ℝ≥0∞)⁻¹ := by
      calc (Fintype.card (ConsistentT X Z H) : ℝ≥0∞)⁻¹
          = (Fintype.card (ConsistentT X Z H) : ℝ≥0∞)⁻¹ *
              ((Fintype.card (ConsistentT X Z (unionHw W H)) : ℝ≥0∞) *
                (Fintype.card (ConsistentT X Z (unionHw W H)) : ℝ≥0∞)⁻¹) *
              ((Fintype.card (Triple X Z) : ℝ≥0∞) * (Fintype.card (Triple X Z) : ℝ≥0∞)⁻¹) := by
            rw [ENNReal.mul_inv_cancel hcardU0 hcardUt, ENNReal.mul_inv_cancel hcardT0 hcardTt,
              mul_one, mul_one]
        _ = (Fintype.card (ConsistentT X Z H) : ℝ≥0∞)⁻¹ *
              ((Fintype.card (ConsistentT X Z (unionHw W H)) : ℝ≥0∞) *
                (Fintype.card (Triple X Z) : ℝ≥0∞)) *
              (Fintype.card (Triple X Z) : ℝ≥0∞)⁻¹ *
              (Fintype.card (ConsistentT X Z (unionHw W H)) : ℝ≥0∞)⁻¹ := by ring
        _ = ((Fintype.card (ConsistentT X Z H) : ℝ≥0∞)⁻¹ *
              (Fintype.card (ConsistentT X Z H) : ℝ≥0∞)) *
              ((Fintype.card (ConsistentT X Z W) : ℝ≥0∞) * (Fintype.card (Triple X Z) : ℝ≥0∞)⁻¹) *
              (Fintype.card (ConsistentT X Z (unionHw W H)) : ℝ≥0∞)⁻¹ := by
            rw [hcard_union]; ring
        _ = ((Fintype.card (ConsistentT X Z W) : ℝ≥0∞) * (Fintype.card (Triple X Z) : ℝ≥0∞)⁻¹) *
              (Fintype.card (ConsistentT X Z (unionHw W H)) : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.inv_mul_cancel hcardH0 hcardHt, one_mul]
    rw [hsum, hprob_W hW, avg, ← mul_assoc, ← hratio]
  have hgood_eq :
      avg (fun t : ConsistentT X Z H ↦ flag (DisjointHw (hwOf t.val) H)) =
        avg (fun t : Triple X Z ↦ flag (DisjointHw (hwOf t) H)) := by
    have hsplit_H :
        avg (fun t : ConsistentT X Z H ↦ flag (DisjointHw (hwOf t.val) H)) =
          ∑ W ∈ pubRange,
            avg (fun t : Triple X Z ↦ flag (hwOf t = W)) * flag (DisjointHw W H) := by
      have h1 : avg (fun t : ConsistentT X Z H ↦ flag (DisjointHw (hwOf t.val) H)) =
          ∑ W ∈ pubRange, (Fintype.card (ConsistentT X Z H) : ℝ≥0∞)⁻¹ *
            ∑ t : ConsistentT X Z H,
              if hwOf t.val = W then flag (DisjointHw W H) else 0 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        unfold avg
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.sum_eq_single (hwOf t.val) (fun W _ hne ↦ by simp [Ne.symm hne])
          (fun h ↦ absurd (Finset.mem_image_of_mem _ (Finset.mem_univ t.val)) h)]
        simp
      rw [h1]
      refine Finset.sum_congr rfl fun W hW ↦ ?_
      by_cases hd : DisjointHw W H
      · rw [flag_true hd, mul_one]
        have hf := hfiber hW hd (fun _ ↦ 1)
        rw [avg_const, mul_one] at hf
        exact hf
      · rw [flag_false hd, mul_zero]
        simp
    have hsplit_T :
        avg (fun t : Triple X Z ↦ flag (DisjointHw (hwOf t) H)) =
          ∑ W ∈ pubRange,
            avg (fun t : Triple X Z ↦ flag (hwOf t = W)) * flag (DisjointHw W H) := by
      have h1 : (∑ W ∈ pubRange,
            avg (fun t : Triple X Z ↦ flag (hwOf t = W)) * flag (DisjointHw W H)) =
          avg (fun t : Triple X Z ↦ ∑ W ∈ pubRange, flag (hwOf t = W) * flag (DisjointHw W H)) := by
        rw [avg_finset_sum]
        refine Finset.sum_congr rfl fun W _ ↦ ?_
        unfold avg
        rw [mul_assoc, Finset.sum_mul]
      rw [h1]
      refine avg_congr fun t ↦ ?_
      rw [Finset.sum_eq_single (hwOf t)
        (fun W _ hne ↦ by rw [flag_false (Ne.symm hne), zero_mul])
        (fun h ↦ absurd (Finset.mem_image_of_mem _ (Finset.mem_univ t)) h)]
      rw [flag_true rfl, one_mul]
    rw [hsplit_H, hsplit_T]
  have hbad_eq :
      avg (fun t : ConsistentT X Z H ↦ flag (¬DisjointHw (hwOf t.val) H)) =
        avg (fun t : Triple X Z ↦ flag (¬DisjointHw (hwOf t) H)) := by
    have hcomp_H :
        avg (fun t : ConsistentT X Z H ↦ flag (DisjointHw (hwOf t.val) H)) +
          avg (fun t : ConsistentT X Z H ↦ flag (¬DisjointHw (hwOf t.val) H)) = 1 := by
      rw [← avg_add]
      have h1 : ∀ t : ConsistentT X Z H,
          flag (DisjointHw (hwOf t.val) H) + flag (¬DisjointHw (hwOf t.val) H) = 1 := fun t ↦ by
        by_cases h : DisjointHw (hwOf t.val) H
        · rw [flag_true h, flag_false (not_not.2 h), add_zero]
        · rw [flag_false h, flag_true h, zero_add]
      rw [avg_congr h1, avg_const]
    have hcomp_T :
        avg (fun t : Triple X Z ↦ flag (DisjointHw (hwOf t) H)) +
          avg (fun t : Triple X Z ↦ flag (¬DisjointHw (hwOf t) H)) = 1 := by
      rw [← avg_add]
      have h1 : ∀ t : Triple X Z,
          flag (DisjointHw (hwOf t) H) + flag (¬DisjointHw (hwOf t) H) = 1 := fun t ↦ by
        by_cases h : DisjointHw (hwOf t) H
        · rw [flag_true h, flag_false (not_not.2 h), add_zero]
        · rw [flag_false h, flag_true h, zero_add]
      rw [avg_congr h1, avg_const]
    have hfin : avg (fun t : Triple X Z ↦ flag (DisjointHw (hwOf t) H)) ≠ ⊤ :=
      ne_of_lt ((avg_mono (fun _ ↦ flag_le_one _)).trans_lt (by rw [avg_const]; exact ENNReal.one_lt_top))
    rw [hgood_eq] at hcomp_H
    exact (ENNReal.add_right_inj hfin).1 (hcomp_H.trans hcomp_T.symm)
  have hmain : avg (fun t : ConsistentT X Z H ↦ F t.val) ≤
      avg (fun t : ConsistentT X Z H ↦ flag (¬DisjointHw (hwOf t.val) H)) +
      avg (fun t : ConsistentT X Z H ↦ flag (DisjointHw (hwOf t.val) H) * F t.val) := by
    rw [← avg_add]
    refine avg_mono fun t ↦ ?_
    by_cases hd : DisjointHw (hwOf t.val) H
    · rw [flag_false (not_not.2 hd), flag_true hd, zero_add, one_mul]
    · rw [flag_true hd, flag_false hd, zero_mul, add_zero]; exact hF t.val
  refine hmain.trans_eq ?_
  rw [hbad_eq]
  congr 1
  have h1 : avg (fun t : ConsistentT X Z H ↦ flag (DisjointHw (hwOf t.val) H) * F t.val) =
      ∑ W ∈ pubRange, (Fintype.card (ConsistentT X Z H) : ℝ≥0∞)⁻¹ *
        ∑ t : ConsistentT X Z H,
          if hwOf t.val = W then flag (DisjointHw W H) * F t.val else 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    unfold avg
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_eq_single (hwOf t.val) (fun W _ hne ↦ by simp [Ne.symm hne])
      (fun h ↦ absurd (Finset.mem_image_of_mem _ (Finset.mem_univ t.val)) h)]
    simp
  rw [h1]
  refine Finset.sum_congr rfl fun W hW ↦ ?_
  by_cases hd : DisjointHw W H
  · simp only [flag_true hd, one_mul, mul_one]
    exact hfiber hW hd F
  · simp [flag_false hd]

end HwTools

/-! ## Polymorphic chain-coordinate coupling and probability bounds -/

section PolyChainCoupling

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Nonempty X]
  [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z]
  {Coord Word' Upper Ends : Type} [Fintype Coord] [DecidableEq Coord]
  [Fintype Word'] [DecidableEq Word'] [Nonempty Word']
  [Fintype Upper] [DecidableEq Upper] [Nonempty Upper]
  [Fintype Ends] [DecidableEq Ends] [Nonempty Ends]

abbrev PolyChainVal (Word' Z Upper : Type) := Word' × Z × Z × Upper

theorem card_polyChainVal (rateSplit : X ≃ Word' × Upper) :
    Fintype.card (PolyChainVal Word' Z Upper) =
      Fintype.card X * Fintype.card Z * Fintype.card Z := by
  have hx : Fintype.card X = Fintype.card Word' * Fintype.card Upper := by
    rw [Fintype.card_congr rateSplit, Fintype.card_prod]
  simp only [PolyChainVal, Fintype.card_prod, hx]
  ring

def polyMidKey (π : Equiv.Perm (X × Z)) (inKey : Coord → Word' → X)
    (s : Coord) (d : PolyChainVal Word' Z Upper) : X :=
  (π (inKey s d.1, d.2.1)).1

def polyFinKey (π : Equiv.Perm (X × Z)) (inKey : Coord → Word' → X)
    (s : Coord) (d : PolyChainVal Word' Z Upper) : Z :=
  (π (inKey s d.1, d.2.1)).2 + d.2.2.1

def PolyNoColl (π : Equiv.Perm (X × Z)) (inKey : Coord → Word' → X)
    (v : Coord → PolyChainVal Word' Z Upper) : Prop :=
  Function.Injective (fun s : Coord ↦ polyMidKey π inKey s (v s)) ∧
  Function.Injective (fun s : Coord ↦ polyFinKey π inKey s (v s))

noncomputable def polyChainHw (π : Equiv.Perm (X × Z)) (inKey : Coord → Word' → X)
    (hVal : Ends → (Coord → PolyChainVal Word' Z Upper) → Coord → X)
    (v3 : Ends) (v : Coord → PolyChainVal Word' Z Upper) : Hw X Z :=
  letI := Classical.propDecidable
  (fun z ↦ if h : ∃ s : Coord, polyFinKey π inKey s (v s) = z then
      some (hVal v3 v h.choose) else none,
   fun x ↦ if h : ∃ s : Coord, inKey s (v s).1 = x then
      some (v h.choose).2.1 else none,
   fun x ↦ if h : ∃ s : Coord, polyMidKey π inKey s (v s) = x then
      some (v h.choose).2.2.1 else none)

theorem domCard_polyChainHw (π : Equiv.Perm (X × Z)) {inKey : Coord → Word' → X}
    (hinj : Function.Injective fun p : Coord × Word' ↦ inKey p.1 p.2)
    (hVal : Ends → (Coord → PolyChainVal Word' Z Upper) → Coord → X)
    (v3 : Ends) {v : Coord → PolyChainVal Word' Z Upper} (hnc : PolyNoColl π inKey v) :
    domCard (polyChainHw π inKey hVal v3 v).1 = Fintype.card Coord ∧
    domCard (polyChainHw π inKey hVal v3 v).2.1 = Fintype.card Coord ∧
    domCard (polyChainHw π inKey hVal v3 v).2.2 = Fintype.card Coord := by
  have h1 : (Finset.univ.filter fun z : Z ↦ ((polyChainHw π inKey hVal v3 v).1 z).isSome) =
      Finset.univ.image (fun s : Coord ↦ polyFinKey π inKey s (v s)) := by
    ext z; simp only [Finset.mem_univ, true_and, Finset.mem_image, polyChainHw]
    by_cases h : ∃ s, polyFinKey π inKey s (v s) = z <;> simp [h]
  have h2 : (Finset.univ.filter fun x : X ↦ ((polyChainHw π inKey hVal v3 v).2.1 x).isSome) =
      Finset.univ.image (fun s : Coord ↦ inKey s (v s).1) := by
    ext x; simp only [Finset.mem_univ, true_and, Finset.mem_image, polyChainHw]
    by_cases h : ∃ s, inKey s (v s).1 = x <;> simp [h]
  have h3 : (Finset.univ.filter fun x : X ↦ ((polyChainHw π inKey hVal v3 v).2.2 x).isSome) =
      Finset.univ.image (fun s : Coord ↦ polyMidKey π inKey s (v s)) := by
    ext x; simp only [Finset.mem_univ, true_and, Finset.mem_image, polyChainHw]
    by_cases h : ∃ s, polyMidKey π inKey s (v s) = x <;> simp [h]
  have hinjK : Function.Injective (fun s : Coord ↦ inKey s (v s).1) :=
    fun s₁ s₂ h ↦ congrArg Prod.fst (hinj (a₁ := (s₁, (v s₁).1)) (a₂ := (s₂, (v s₂).1)) h)
  refine ⟨?_, ?_, ?_⟩
  · unfold domCard; rw [h1, Finset.card_image_of_injective _ hnc.2, Finset.card_univ]
  · unfold domCard; rw [h2, Finset.card_image_of_injective _ hinjK, Finset.card_univ]
  · unfold domCard; rw [h3, Finset.card_image_of_injective _ hnc.1, Finset.card_univ]

theorem card_polyMidKey_eq_le {π : Equiv.Perm (X × Z)} {G : ℕ} (hπ : PermGood π G)
    (inKey : Coord → Word' → X) (s : Coord) (x' : X) :
    (Finset.univ.filter fun d : PolyChainVal Word' Z Upper ↦ polyMidKey π inKey s d = x').card *
        Fintype.card Z ≤
      G * Fintype.card (PolyChainVal Word' Z Upper) := by
  let e : PolyChainVal Word' Z Upper ≃ (Word' × Upper × Z) × Z :=
    { toFun := fun ⟨w, k, k', u⟩ ↦ ((w, u, k'), k)
      invFun := fun ⟨⟨w, u, k'⟩, k⟩ ↦ (w, k, k', u)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
  have hcard : (Finset.univ.filter fun d : PolyChainVal Word' Z Upper ↦
        polyMidKey π inKey s d = x').card =
      ∑ p : Word' × Upper × Z,
        (Finset.univ.filter fun k : Z ↦ (π (inKey s p.1, k)).1 = x').card := by
    rw [Finset.card_filter, ← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.card_filter]; rfl
  rw [hcard]
  have hle : ∑ p : Word' × Upper × Z,
        (Finset.univ.filter fun k : Z ↦ (π (inKey s p.1, k)).1 = x').card ≤
      ∑ _p : Word' × Upper × Z, G :=
    Finset.sum_le_sum fun p _ ↦ hπ.rate (inKey s p.1) x'
  have htot : Fintype.card (Word' × Upper × Z) * Fintype.card Z =
      Fintype.card (PolyChainVal Word' Z Upper) := by
    rw [← Fintype.card_prod]; exact Fintype.card_congr e.symm
  calc (∑ p : Word' × Upper × Z,
          (Finset.univ.filter fun k : Z ↦ (π (inKey s p.1, k)).1 = x').card) * Fintype.card Z
      ≤ (∑ _p : Word' × Upper × Z, G) * Fintype.card Z := Nat.mul_le_mul_right _ hle
    _ = G * (Fintype.card (Word' × Upper × Z) * Fintype.card Z) := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
    _ = G * Fintype.card (PolyChainVal Word' Z Upper) := by rw [htot]

theorem card_polyFinKey_eq (π : Equiv.Perm (X × Z)) (inKey : Coord → Word' → X)
    (s : Coord) (z' : Z) :
    (Finset.univ.filter fun d : PolyChainVal Word' Z Upper ↦ polyFinKey π inKey s d = z').card *
        Fintype.card Z =
      Fintype.card (PolyChainVal Word' Z Upper) := by
  let e : PolyChainVal Word' Z Upper ≃ (Word' × Z × Upper) × Z :=
    { toFun := fun ⟨w, k, k', u⟩ ↦ ((w, k, u), k')
      invFun := fun ⟨⟨w, k, u⟩, k'⟩ ↦ (w, k, k', u)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
  have hcard : (Finset.univ.filter fun d : PolyChainVal Word' Z Upper ↦
        polyFinKey π inKey s d = z').card =
      Fintype.card (Word' × Z × Upper) := by
    rw [Finset.card_filter, ← e.symm.sum_comp, Fintype.sum_prod_type]
    have h1 (p : Word' × Z × Upper) :
        (∑ k' : Z, if polyFinKey π inKey s (e.symm (p, k')) = z' then (1 : ℕ) else 0) = 1 := by
      change (∑ k' : Z, if (π (inKey s p.1, p.2.1)).2 + k' = z' then (1 : ℕ) else 0) = 1
      rw [Finset.sum_eq_single (z' - (π (inKey s p.1, p.2.1)).2)]
      · simp
      · intro k' _ hne; simp [show (π (inKey s p.1, p.2.1)).2 + k' ≠ z' from
          fun h ↦ hne (eq_sub_of_add_eq' h)]
      · simp
    simp_rw [h1]
    simp
  rw [hcard, ← Fintype.card_prod]
  exact Fintype.card_congr e.symm

theorem card_polyInKey_eq_le {inKey : Coord → Word' → X}
    (hinj : Function.Injective fun p : Coord × Word' ↦ inKey p.1 p.2)
    (s : Coord) (x' : X) :
    (Finset.univ.filter fun d : PolyChainVal Word' Z Upper ↦ inKey s d.1 = x').card *
        Fintype.card Word' ≤
      Fintype.card (PolyChainVal Word' Z Upper) := by
  let e : PolyChainVal Word' Z Upper ≃ (Z × Z × Upper) × Word' :=
    { toFun := fun ⟨w, k, k', u⟩ ↦ ((k, k', u), w)
      invFun := fun ⟨⟨k, k', u⟩, w⟩ ↦ (w, k, k', u)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
  have hcard : (Finset.univ.filter fun d : PolyChainVal Word' Z Upper ↦ inKey s d.1 = x').card ≤
      Fintype.card (Z × Z × Upper) := by
    rw [Finset.card_filter, ← e.symm.sum_comp, Fintype.sum_prod_type]
    have h1 (p : Z × Z × Upper) :
        (∑ w : Word', if inKey s w = x' then (1 : ℕ) else 0) ≤ 1 := by
      by_cases hex : ∃ w : Word', inKey s w = x'
      · obtain ⟨w₀, hw₀⟩ := hex
        rw [Finset.sum_eq_single w₀]
        · simp [hw₀]
        · intro w _ hne
          have hne' : inKey s w ≠ x' := fun h ↦
            hne (congrArg Prod.snd (hinj (a₁ := (s, w)) (a₂ := (s, w₀)) (h.trans hw₀.symm)))
          simp [hne']
        · simp
      · push Not at hex; simp [hex]
    calc (∑ p : Z × Z × Upper, ∑ w : Word', if inKey s w = x' then (1 : ℕ) else 0)
        ≤ ∑ _p : Z × Z × Upper, (1 : ℕ) := Finset.sum_le_sum fun p _ ↦ h1 p
      _ = Fintype.card (Z × Z × Upper) := by simp
  have htot : Fintype.card (Z × Z × Upper) * Fintype.card Word' =
      Fintype.card (PolyChainVal Word' Z Upper) := by
    rw [← Fintype.card_prod]; exact Fintype.card_congr e.symm
  exact (Nat.mul_le_mul_right _ hcard).trans_eq htot

private theorem avg_fun_pred_le {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (s : ι) (Q : α → Prop) [DecidablePred Q] (r : ℝ≥0∞)
    (hr : ((Finset.univ.filter Q).card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ ≤ r) :
    avg (fun v : ι → α ↦ flag (Q (v s))) ≤ r := by
  let split : (ι → α) ≃ α × ({t : ι // t ≠ s} → α) :=
    { toFun := fun v ↦ (v s, fun t ↦ v t.1)
      invFun := fun p t ↦ if h : t = s then p.1 else p.2 ⟨t, h⟩
      left_inv := fun v ↦ funext fun t ↦ by dsimp only; split_ifs with h <;> simp [h]
      right_inv := fun ⟨a, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨t, ht⟩ ↦ by simp [ht]) }
  rw [← avg_equiv split.symm, avg_prod]
  have hc (a : α) : avg (fun g : {t : ι // t ≠ s} → α ↦ flag (Q (split.symm (a, g) s))) = flag (Q a) := by
    simp [split, avg_const]
  rw [avg_congr hc]
  unfold avg
  have hcnt : (∑ a : α, flag (Q a)) = ((Finset.univ.filter Q).card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : Q a <;> simp [flag, h]
  rw [hcnt, mul_comm]
  exact hr

private theorem avg_fun_pair_le {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] {s₁ s₂ : ι} (hne : s₁ ≠ s₂) (R : α → α → Prop)
    [∀ a₁, DecidablePred (R a₁)] (r : ℝ≥0∞)
    (hr : ∀ a₁ : α, ((Finset.univ.filter (R a₁)).card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ ≤ r) :
    avg (fun v : ι → α ↦ flag (R (v s₁) (v s₂))) ≤ r := by
  let split : (ι → α) ≃ α × ({t : ι // t ≠ s₂} → α) :=
    { toFun := fun v ↦ (v s₂, fun t ↦ v t.1)
      invFun := fun p t ↦ if h : t = s₂ then p.1 else p.2 ⟨t, h⟩
      left_inv := fun v ↦ funext fun t ↦ by dsimp only; split_ifs with h <;> simp [h]
      right_inv := fun ⟨a, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨t, ht⟩ ↦ by simp [ht]) }
  rw [← avg_equiv split.symm, avg_prod, avg_comm]
  refine (avg_mono fun g ↦ ?_).trans_eq (avg_const r)
  have h1 : ∀ a₂ : α, flag (R (split.symm (a₂, g) s₁) (split.symm (a₂, g) s₂)) =
      flag (R (g ⟨s₁, hne⟩) a₂) := fun a₂ ↦ by simp [split, hne]
  rw [avg_congr h1]
  unfold avg
  have hcnt : (∑ a₂ : α, flag (R (g ⟨s₁, hne⟩) a₂)) =
      ((Finset.univ.filter (R (g ⟨s₁, hne⟩))).card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    by_cases h : R (g ⟨s₁, hne⟩) a₂ <;> simp [flag, h]
  rw [hcnt, mul_comm]
  exact hr (g ⟨s₁, hne⟩)

private theorem filter_card_mul_inv_le {α : Type} [Fintype α] [Nonempty α]
    {Q : α → Prop} {d₁ : DecidablePred Q} {d₂ : DecidablePred Q} {c m : ℕ} (hm : m ≠ 0)
    (h : (@Finset.filter α Q d₁ Finset.univ).card * m ≤ c * Fintype.card α) :
    ((@Finset.filter α Q d₂ Finset.univ).card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ ≤
      (c : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹ := by
  have heq : (@Finset.filter α Q d₂ Finset.univ).card = (@Finset.filter α Q d₁ Finset.univ).card := by
    congr 1; ext a; simp
  rw [heq]
  have h1 : ((@Finset.filter α Q d₁ Finset.univ).card : ℝ≥0∞) * (m : ℝ≥0∞) ≤
      (c : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞) := by exact_mod_cast h
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hmt : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have ha0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hat : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc ((@Finset.filter α Q d₁ Finset.univ).card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹
      = (((@Finset.filter α Q d₁ Finset.univ).card : ℝ≥0∞) * (m : ℝ≥0∞)) *
          (m : ℝ≥0∞)⁻¹ * (Fintype.card α : ℝ≥0∞)⁻¹ := by
        rw [mul_assoc _ (m : ℝ≥0∞), ENNReal.mul_inv_cancel hm0 hmt, mul_one]
    _ ≤ ((c : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)) * (m : ℝ≥0∞)⁻¹ * (Fintype.card α : ℝ≥0∞)⁻¹ := by gcongr
    _ = (c : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹ * ((Fintype.card α : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹) := by ring
    _ = (c : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹ := by rw [ENNReal.mul_inv_cancel ha0 hat, mul_one]

private theorem avg_polyMidKey_pair_le {π : Equiv.Perm (X × Z)} {G : ℕ} (hπ : PermGood π G)
    (inKey : Coord → Word' → X) {s₁ s₂ : Coord} (hne : s₁ ≠ s₂) :
    avg (fun v : Coord → PolyChainVal Word' Z Upper ↦
        flag (polyMidKey π inKey s₁ (v s₁) = polyMidKey π inKey s₂ (v s₂))) ≤
      (G : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ := by
  refine avg_fun_pair_le hne (fun d₁ d₂ ↦ polyMidKey π inKey s₁ d₁ = polyMidKey π inKey s₂ d₂) _ fun d₁ ↦ ?_
  have h := card_polyMidKey_eq_le (Upper := Upper) hπ inKey s₂ (polyMidKey π inKey s₁ d₁)
  have h' : (Finset.univ.filter fun d₂ : PolyChainVal Word' Z Upper ↦
        polyMidKey π inKey s₁ d₁ = polyMidKey π inKey s₂ d₂).card * Fintype.card Z ≤
      G * Fintype.card (PolyChainVal Word' Z Upper) := by
    have heq : (Finset.univ.filter fun d₂ : PolyChainVal Word' Z Upper ↦
          polyMidKey π inKey s₁ d₁ = polyMidKey π inKey s₂ d₂) =
        (Finset.univ.filter fun d₂ : PolyChainVal Word' Z Upper ↦
          polyMidKey π inKey s₂ d₂ = polyMidKey π inKey s₁ d₁) := by
      ext d₂; simp [eq_comm]
    rw [heq]; exact h
  exact filter_card_mul_inv_le Fintype.card_ne_zero h'

private theorem avg_polyFinKey_pair_le (π : Equiv.Perm (X × Z)) (inKey : Coord → Word' → X)
    {s₁ s₂ : Coord} (hne : s₁ ≠ s₂) :
    avg (fun v : Coord → PolyChainVal Word' Z Upper ↦
        flag (polyFinKey π inKey s₁ (v s₁) = polyFinKey π inKey s₂ (v s₂))) ≤
      (Fintype.card Z : ℝ≥0∞)⁻¹ := by
  refine avg_fun_pair_le hne (fun d₁ d₂ ↦ polyFinKey π inKey s₁ d₁ = polyFinKey π inKey s₂ d₂) _ fun d₁ ↦ ?_
  have h := card_polyFinKey_eq (Upper := Upper) π inKey s₂ (polyFinKey π inKey s₁ d₁)
  have h' : (Finset.univ.filter fun d₂ : PolyChainVal Word' Z Upper ↦
        polyFinKey π inKey s₁ d₁ = polyFinKey π inKey s₂ d₂).card * Fintype.card Z ≤
      1 * Fintype.card (PolyChainVal Word' Z Upper) := by
    have heq : (Finset.univ.filter fun d₂ : PolyChainVal Word' Z Upper ↦
          polyFinKey π inKey s₁ d₁ = polyFinKey π inKey s₂ d₂) =
        (Finset.univ.filter fun d₂ : PolyChainVal Word' Z Upper ↦
          polyFinKey π inKey s₂ d₂ = polyFinKey π inKey s₁ d₁) := by
      ext d₂; simp [eq_comm]
    rw [heq, one_mul]; exact h.le
  exact (filter_card_mul_inv_le Fintype.card_ne_zero h').trans_eq (by rw [Nat.cast_one, one_mul])

theorem avg_not_polyNoColl_le {π : Equiv.Perm (X × Z)} {G : ℕ} (hπ : PermGood π G)
    (inKey : Coord → Word' → X) :
    avg (fun v : Coord → PolyChainVal Word' Z Upper ↦ flag (¬PolyNoColl π inKey v)) ≤
      ((G + 1 : ℕ) : ℝ≥0∞) * (Fintype.card Coord : ℝ≥0∞) ^ 2 * (Fintype.card Z : ℝ≥0∞)⁻¹ := by
  have hpoint (v : Coord → PolyChainVal Word' Z Upper) :
      flag (¬PolyNoColl π inKey v) ≤
        ∑ p : Coord × Coord,
          (if p.1 ≠ p.2 then
            flag (polyMidKey π inKey p.1 (v p.1) = polyMidKey π inKey p.2 (v p.2)) +
            flag (polyFinKey π inKey p.1 (v p.1) = polyFinKey π inKey p.2 (v p.2))
          else 0) := by
    by_cases hnc : PolyNoColl π inKey v
    · rw [flag_false (not_not.2 hnc)]; exact zero_le
    · rw [flag_true hnc]
      have hex : ∃ s₁ s₂ : Coord, s₁ ≠ s₂ ∧
          (polyMidKey π inKey s₁ (v s₁) = polyMidKey π inKey s₂ (v s₂) ∨
           polyFinKey π inKey s₁ (v s₁) = polyFinKey π inKey s₂ (v s₂)) := by
        by_contra h
        push Not at h
        exact hnc ⟨fun s₁ s₂ heq ↦ by_contra fun hne ↦ (h s₁ s₂ hne).1 heq,
                   fun s₁ s₂ heq ↦ by_contra fun hne ↦ (h s₁ s₂ hne).2 heq⟩
      obtain ⟨s₁, s₂, hne, hcoll⟩ := hex
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ (s₁, s₂)))
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
      rcases hcoll with hm | hf
      · rw [flag_true hm]; exact le_self_add
      · rw [flag_true hf]; exact le_add_self
  calc avg (fun v : Coord → PolyChainVal Word' Z Upper ↦ flag (¬PolyNoColl π inKey v))
      ≤ ∑ p : Coord × Coord,
          avg (fun v : Coord → PolyChainVal Word' Z Upper ↦
            if p.1 ≠ p.2 then
              flag (polyMidKey π inKey p.1 (v p.1) = polyMidKey π inKey p.2 (v p.2)) +
              flag (polyFinKey π inKey p.1 (v p.1) = polyFinKey π inKey p.2 (v p.2))
            else 0) := (avg_mono hpoint).trans_eq (avg_finset_sum _ _)
    _ ≤ ∑ _p : Coord × Coord, (((G + 1 : ℕ) : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        by_cases hne : p.1 ≠ p.2
        · simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
          rw [avg_add]
          have h1 := avg_polyMidKey_pair_le (Upper := Upper) hπ inKey hne
          have h2 := avg_polyFinKey_pair_le (Upper := Upper) π inKey hne
          refine (add_le_add h1 h2).trans_eq ?_
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        · simp [hne, avg_const]
    _ = ((G + 1 : ℕ) : ℝ≥0∞) * (Fintype.card Coord : ℝ≥0∞) ^ 2 * (Fintype.card Z : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
          sq, mul_left_comm, ← mul_assoc]

private theorem avg_polyInKey_hit_le {inKey : Coord → Word' → X}
    (hinj : Function.Injective fun p : Coord × Word' ↦ inKey p.1 p.2) (x : X) :
    avg (fun v : Coord → PolyChainVal Word' Z Upper ↦ flag (∃ s : Coord, inKey s (v s).1 = x)) ≤
      (Fintype.card Word' : ℝ≥0∞)⁻¹ := by
  by_cases hex : ∃ p : Coord × Word', inKey p.1 p.2 = x
  · obtain ⟨⟨s₀, w₀⟩, hsw⟩ := hex
    have hiff (v : Coord → PolyChainVal Word' Z Upper) :
        (∃ s : Coord, inKey s (v s).1 = x) ↔ inKey s₀ (v s₀).1 = x := by
      constructor
      · rintro ⟨s, hs⟩
        have heq := hinj (a₁ := (s, (v s).1)) (a₂ := (s₀, w₀)) (hs.trans hsw.symm)
        have hs0 : s = s₀ := congrArg Prod.fst heq
        subst hs0; exact hs
      · intro h; exact ⟨s₀, h⟩
    rw [avg_congr fun v ↦ congrArg flag (propext (hiff v))]
    refine avg_fun_pred_le s₀ (fun d : PolyChainVal Word' Z Upper ↦ inKey s₀ d.1 = x) _ ?_
    exact (filter_card_mul_inv_le Fintype.card_ne_zero (c := 1) (by
      rw [one_mul]; exact card_polyInKey_eq_le (Z := Z) (Upper := Upper) hinj s₀ x)).trans_eq
      (by rw [Nat.cast_one, one_mul])
  · have h0 (v : Coord → PolyChainVal Word' Z Upper) :
        flag (∃ s : Coord, inKey s (v s).1 = x) = 0 :=
      flag_false fun ⟨s, hs⟩ ↦ hex ⟨(s, (v s).1), hs⟩
    rw [avg_congr h0, avg_const]; exact zero_le

private theorem avg_polyMidKey_hit_le {π : Equiv.Perm (X × Z)} {G : ℕ} (hπ : PermGood π G)
    (inKey : Coord → Word' → X) (s : Coord) (x : X) :
    avg (fun v : Coord → PolyChainVal Word' Z Upper ↦ flag (polyMidKey π inKey s (v s) = x)) ≤
      (G : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ := by
  refine avg_fun_pred_le s (fun d : PolyChainVal Word' Z Upper ↦ polyMidKey π inKey s d = x) _ ?_
  exact filter_card_mul_inv_le Fintype.card_ne_zero (card_polyMidKey_eq_le (Upper := Upper) hπ inKey s x)

private theorem avg_polyFinKey_hit_le (π : Equiv.Perm (X × Z)) (inKey : Coord → Word' → X)
    (s : Coord) (z : Z) :
    avg (fun v : Coord → PolyChainVal Word' Z Upper ↦ flag (polyFinKey π inKey s (v s) = z)) ≤
      (Fintype.card Z : ℝ≥0∞)⁻¹ := by
  refine avg_fun_pred_le s (fun d : PolyChainVal Word' Z Upper ↦ polyFinKey π inKey s d = z) _ ?_
  exact (filter_card_mul_inv_le Fintype.card_ne_zero (c := 1) (by
    rw [one_mul]; exact (card_polyFinKey_eq (Upper := Upper) π inKey s z).le)).trans_eq
    (by rw [Nat.cast_one, one_mul])

theorem avg_not_disjointHw_polyChain_le {π : Equiv.Perm (X × Z)} {G : ℕ} (hπ : PermGood π G)
    {inKey : Coord → Word' → X}
    (hinj : Function.Injective fun p : Coord × Word' ↦ inKey p.1 p.2)
    (hVal : Ends → (Coord → PolyChainVal Word' Z Upper) → Coord → X)
    (v3 : Ends) (W : Hw X Z) {B : ℕ}
    (hBh : domCard W.1 ≤ B) (hBk : domCard W.2.1 ≤ B) (hBk' : domCard W.2.2 ≤ B) :
    avg (fun v : Coord → PolyChainVal Word' Z Upper ↦
        flag (¬DisjointHw W (polyChainHw π inKey hVal v3 v))) ≤
      (B : ℝ≥0∞) * (Fintype.card Word' : ℝ≥0∞)⁻¹ +
        ((G + 1 : ℕ) : ℝ≥0∞) * (Fintype.card Coord : ℝ≥0∞) * (B : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ := by
  let Sh := Finset.univ.filter fun z : Z ↦ (W.1 z).isSome
  let Sk := Finset.univ.filter fun x : X ↦ (W.2.1 x).isSome
  let Sk' := Finset.univ.filter fun x : X ↦ (W.2.2 x).isSome
  have hpoint (v : Coord → PolyChainVal Word' Z Upper) :
      flag (¬DisjointHw W (polyChainHw π inKey hVal v3 v)) ≤
        (∑ x ∈ Sk, flag (∃ s : Coord, inKey s (v s).1 = x)) +
        (∑ s : Coord, ∑ x ∈ Sk', flag (polyMidKey π inKey s (v s) = x)) +
        (∑ s : Coord, ∑ z ∈ Sh, flag (polyFinKey π inKey s (v s) = z)) := by
    by_cases hd : DisjointHw W (polyChainHw π inKey hVal v3 v)
    · rw [flag_false (not_not.2 hd)]; exact zero_le
    · rw [flag_true hd]
      have hex : (∃ z, W.1 z ≠ none ∧ (polyChainHw π inKey hVal v3 v).1 z ≠ none) ∨
          (∃ x, W.2.1 x ≠ none ∧ (polyChainHw π inKey hVal v3 v).2.1 x ≠ none) ∨
          (∃ x, W.2.2 x ≠ none ∧ (polyChainHw π inKey hVal v3 v).2.2 x ≠ none) := by
        by_contra h; push Not at h
        exact hd ⟨fun z hz ↦ hz.2 (h.1 z hz.1),
                  fun x hx ↦ hx.2 (h.2.1 x hx.1),
                  fun x hx ↦ hx.2 (h.2.2 x hx.1)⟩
      rcases hex with ⟨z, hzW, hzC⟩ | ⟨x, hxW, hxC⟩ | ⟨x, hxW, hxC⟩
      · have hs : ∃ s, polyFinKey π inKey s (v s) = z := by
          dsimp only [polyChainHw] at hzC; split_ifs at hzC with h; exact h; exact absurd rfl hzC
        obtain ⟨s, hs⟩ := hs
        have hmem : z ∈ Sh := Finset.mem_filter.2 ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.2 hzW⟩
        refine le_trans ?_ le_add_self
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ s))
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) hmem)
        rw [flag_true hs]
      · have hs : ∃ s, inKey s (v s).1 = x := by
          dsimp only [polyChainHw] at hxC; split_ifs at hxC with h; exact h; exact absurd rfl hxC
        have hmem : x ∈ Sk := Finset.mem_filter.2 ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.2 hxW⟩
        refine le_trans ?_ (le_self_add.trans le_self_add)
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) hmem)
        rw [flag_true hs]
      · have hs : ∃ s, polyMidKey π inKey s (v s) = x := by
          dsimp only [polyChainHw] at hxC; split_ifs at hxC with h; exact h; exact absurd rfl hxC
        obtain ⟨s, hs⟩ := hs
        have hmem : x ∈ Sk' := Finset.mem_filter.2 ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.2 hxW⟩
        refine le_trans ?_ (le_add_self.trans le_self_add)
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ s))
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) hmem)
        rw [flag_true hs]
  have hSk : (Sk.card : ℝ≥0∞) ≤ B := by exact_mod_cast hBk
  have hSk' : (Sk'.card : ℝ≥0∞) ≤ B := by exact_mod_cast hBk'
  have hSh : (Sh.card : ℝ≥0∞) ≤ B := by exact_mod_cast hBh
  have h1 : (∑ x ∈ Sk, avg (fun v : Coord → PolyChainVal Word' Z Upper ↦ flag (∃ s, inKey s (v s).1 = x))) ≤
      (B : ℝ≥0∞) * (Fintype.card Word' : ℝ≥0∞)⁻¹ :=
    (Finset.sum_le_sum fun x _ ↦ avg_polyInKey_hit_le (Z := Z) (Upper := Upper) hinj x).trans
      (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_left hSk _)
  have h2 : (∑ s : Coord, ∑ x ∈ Sk',
        avg (fun v : Coord → PolyChainVal Word' Z Upper ↦ flag (polyMidKey π inKey s (v s) = x))) ≤
      (G : ℝ≥0∞) * (Fintype.card Coord : ℝ≥0∞) * (B : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ := by
    refine (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun x _ ↦
      avg_polyMidKey_hit_le (Upper := Upper) hπ inKey s x).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
    have hle : (Fintype.card Coord : ℝ≥0∞) * ((Sk'.card : ℝ≥0∞) * ((G : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹)) ≤
        (Fintype.card Coord : ℝ≥0∞) * ((B : ℝ≥0∞) * ((G : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹)) :=
      mul_le_mul_right (mul_le_mul_left hSk' _) _
    refine hle.trans_eq ?_
    rw [mul_left_comm (B : ℝ≥0∞), mul_left_comm (Fintype.card Coord : ℝ≥0∞), ← mul_assoc, ← mul_assoc]
  have h3 : (∑ s : Coord, ∑ z ∈ Sh,
        avg (fun v : Coord → PolyChainVal Word' Z Upper ↦ flag (polyFinKey π inKey s (v s) = z))) ≤
      (Fintype.card Coord : ℝ≥0∞) * (B : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ := by
    refine (Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun z _ ↦
      avg_polyFinKey_hit_le (Upper := Upper) π inKey s z).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_left (mul_le_mul_right hSh _) _
  have havg : avg (fun v : Coord → PolyChainVal Word' Z Upper ↦
        flag (¬DisjointHw W (polyChainHw π inKey hVal v3 v))) ≤
      (∑ x ∈ Sk, avg (fun v : Coord → PolyChainVal Word' Z Upper ↦ flag (∃ s, inKey s (v s).1 = x))) +
      (∑ s : Coord, ∑ x ∈ Sk',
        avg (fun v : Coord → PolyChainVal Word' Z Upper ↦ flag (polyMidKey π inKey s (v s) = x))) +
      (∑ s : Coord, ∑ z ∈ Sh,
        avg (fun v : Coord → PolyChainVal Word' Z Upper ↦ flag (polyFinKey π inKey s (v s) = z))) := by
    refine (avg_mono hpoint).trans_eq ?_
    rw [avg_add, avg_add, avg_finset_sum, avg_finset_sum, avg_finset_sum]
    simp_rw [avg_finset_sum]
  refine (havg.trans (add_le_add (add_le_add h1 h2) h3)).trans_eq ?_
  rw [add_assoc]
  congr 1
  rw [Nat.cast_add, Nat.cast_one, add_mul, add_mul, add_mul, one_mul]

/-- **Polymorphic Master Chain-Coupling + Public-Tree Conditioning Theorem**. -/
theorem avg_starts_t_le_polyChain_pub {π : Equiv.Perm (X × Z)} {G B : ℕ} (hπ : PermGood π G)
    (rateSplit : X ≃ Word' × Upper)
    {inKey : Coord → Word' → X}
    (hinj : Function.Injective fun p : Coord × Word' ↦ inKey p.1 p.2)
    (hVal : Ends → (Coord → PolyChainVal Word' Z Upper) → Coord → X)
    (startsOf : (Coord → PolyChainVal Word' Z Upper) → Ends)
    (extract : Ends → Triple X Z → Ends × (Coord → PolyChainVal Word' Z Upper))
    (hextract : ∀ v3 v, PolyNoColl π inKey v → ∀ starts t,
      extract starts t = (v3, v) ↔ starts = startsOf v ∧ Consistent (polyChainHw π inKey hVal v3 v) t)
    {α : Type} (pubRun : Ends → HwRun π α B)
    (F : Ends → Triple X Z → ℝ≥0∞) (hF : ∀ starts t, F starts t ≤ 1) :
    let pubHwOf (v3 : Ends) (t : Triple X Z) : Hw X Z := ((pubRun v3).run t (hwEmpty X Z)).1
    avg (fun starts : Ends ↦ avg (fun t : Triple X Z ↦ F starts t)) ≤
      ((G + 1 : ℕ) : ℝ≥0∞) * (Fintype.card Coord : ℝ≥0∞) ^ 2 * (Fintype.card Z : ℝ≥0∞)⁻¹ +
      (B : ℝ≥0∞) * (Fintype.card Word' : ℝ≥0∞)⁻¹ +
      ((G + 1 : ℕ) : ℝ≥0∞) * (Fintype.card Coord : ℝ≥0∞) * (B : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ +
      avg (fun v3 : Ends ↦
        ∑ W ∈ Finset.univ.image (pubHwOf v3),
          avg (fun t : Triple X Z ↦ flag (pubHwOf v3 t = W)) *
          avg (fun v : Coord → PolyChainVal Word' Z Upper ↦
            flag (PolyNoColl π inKey v ∧ DisjointHw W (polyChainHw π inKey hVal v3 v)) *
            avg (fun t : ConsistentT X Z (unionHw W (polyChainHw π inKey hVal v3 v)) ↦
              F (startsOf v) t.val))) := by
  intro pubHwOf
  let Ω := Ends × Triple X Z
  let GoodΩ (ω : Ω) : Prop := PolyNoColl π inKey (extract ω.1 ω.2).2
  have hcard_eq (v3 : Ends) (v : Coord → PolyChainVal Word' Z Upper)
      (hnc : PolyNoColl π inKey v) :
      Fintype.card (ConsistentT X Z (polyChainHw π inKey hVal v3 v)) *
        Fintype.card (Coord → PolyChainVal Word' Z Upper) = Fintype.card (Triple X Z) := by
    have hd := domCard_polyChainHw π hinj hVal v3 hnc
    have hmul := card_consistentT_mul (polyChainHw π inKey hVal v3 v)
    rw [hd.1, hd.2.1, hd.2.2] at hmul
    have hcv : Fintype.card (Coord → PolyChainVal Word' Z Upper) =
        Fintype.card X ^ Fintype.card Coord *
        Fintype.card Z ^ Fintype.card Coord *
        Fintype.card Z ^ Fintype.card Coord := by
      rw [Fintype.card_fun, card_polyChainVal rateSplit, mul_pow, mul_pow]
    rwa [hcv]
  have hgood_sum (G' : Ends → Triple X Z → ℝ≥0∞) :
      avg (fun ω : Ω ↦ flag (GoodΩ ω) * G' ω.1 ω.2) =
        avg (fun v3 : Ends ↦
          avg (fun v : Coord → PolyChainVal Word' Z Upper ↦
            flag (PolyNoColl π inKey v) *
            avg (fun t : ConsistentT X Z (polyChainHw π inKey hVal v3 v) ↦ G' (startsOf v) t.val))) := by
    let GoodV := {p : Ends × (Coord → PolyChainVal Word' Z Upper) // PolyNoColl π inKey p.2}
    let e : {ω : Ω // GoodΩ ω} ≃ Σ p : GoodV, ConsistentT X Z (polyChainHw π inKey hVal p.1.1 p.1.2) :=
      { toFun := fun ⟨⟨starts, t⟩, hgood⟩ ↦
          let p : GoodV := ⟨extract starts t, hgood⟩
          have hc := ((hextract p.1.1 p.1.2 p.2 starts t).1 rfl).2
          ⟨p, (consistentTEquiv _).symm ⟨t, hc⟩⟩
        invFun := fun ⟨⟨⟨v3, v⟩, hnc⟩, t⟩ ↦
          ⟨(startsOf v, t.val), by
            have heq := (hextract v3 v hnc (startsOf v) t.val).2 ⟨rfl, t.consistent⟩
            dsimp only [GoodΩ]; rw [heq]; exact hnc⟩
        left_inv := fun ⟨⟨starts, t⟩, hgood⟩ ↦ by
          apply Subtype.ext
          have heq := (hextract (extract starts t).1 (extract starts t).2 hgood starts t).1 rfl
          exact Prod.ext heq.1.symm rfl
        right_inv := fun ⟨⟨⟨v3, v⟩, hnc⟩, t⟩ ↦ by
          have heq := (hextract v3 v hnc (startsOf v) t.val).2 ⟨rfl, t.consistent⟩
          have hp : (⟨extract (startsOf v) t.val, by rw [heq]; exact hnc⟩ : GoodV) =
              ⟨(v3, v), hnc⟩ := Subtype.ext heq
          refine Sigma.ext hp ?_
          have hcast : ∀ (p : Ends × (Coord → PolyChainVal Word' Z Upper))
              (he : p = (v3, v)) (hc' : Consistent (polyChainHw π inKey hVal p.1 p.2) t.val),
              HEq ((consistentTEquiv (polyChainHw π inKey hVal p.1 p.2)).symm ⟨t.val, hc'⟩) t := by
            intro p he hc'
            subst he
            exact heq_of_eq ((consistentTEquiv _).symm_apply_apply t)
          exact hcast _ heq _ }
    have hsum_lhs : (∑ ω : Ω, flag (GoodΩ ω) * G' ω.1 ω.2) =
        ∑ p : Ends × (Coord → PolyChainVal Word' Z Upper),
          flag (PolyNoColl π inKey p.2) *
          ∑ t : ConsistentT X Z (polyChainHw π inKey hVal p.1 p.2), G' (startsOf p.2) t.val := by
      have hsub_sum : ∀ {α : Type} [Fintype α] (Q : α → Prop) [DecidablePred Q] (f : α → ℝ≥0∞),
          ∑ a : α, flag (Q a) * f a = ∑ a : {a : α // Q a}, f a.1 := fun Q _ f ↦ by
        rw [← Finset.sum_subtype (Finset.univ.filter Q) (fun _ ↦ by simp) f, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases h : Q a <;> simp [flag, h]
      let : DecidablePred GoodΩ := Classical.decPred _
      let : DecidablePred (fun p : Ends × (Coord → PolyChainVal Word' Z Upper) ↦ PolyNoColl π inKey p.2) :=
        Classical.decPred _
      have h1 : (∑ ω : Ω, flag (GoodΩ ω) * G' ω.1 ω.2) =
          ∑ ω : {ω : Ω // GoodΩ ω}, G' ω.1.1 ω.1.2 :=
        hsub_sum GoodΩ (fun ω ↦ G' ω.1 ω.2)
      rw [h1, ← e.symm.sum_comp, Fintype.sum_sigma]
      have h2 : (∑ p : Ends × (Coord → PolyChainVal Word' Z Upper),
            flag (PolyNoColl π inKey p.2) *
            ∑ t : ConsistentT X Z (polyChainHw π inKey hVal p.1 p.2), G' (startsOf p.2) t.val) =
          ∑ p : GoodV, ∑ t : ConsistentT X Z (polyChainHw π inKey hVal p.1.1 p.1.2),
            G' (startsOf p.1.2) t.val :=
        hsub_sum (α := Ends × (Coord → PolyChainVal Word' Z Upper))
          (fun p ↦ PolyNoColl π inKey p.2)
          (fun p ↦ ∑ t : ConsistentT X Z (polyChainHw π inKey hVal p.1 p.2), G' (startsOf p.2) t.val)
      exact (Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun t _ ↦ rfl).trans h2.symm
    unfold avg
    rw [hsum_lhs, Fintype.sum_prod_type]
    have hcardΩ : (Fintype.card Ω : ℝ≥0∞) =
        (Fintype.card Ends : ℝ≥0∞) * (Fintype.card (Triple X Z) : ℝ≥0∞) := by
      simp [Ω, Fintype.card_prod]
    rw [hcardΩ, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v3 _ ↦ ?_
    dsimp only
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hnc : PolyNoColl π inKey v
    · rw [flag_true hnc, one_mul, one_mul]
      have hc : (Fintype.card (ConsistentT X Z (polyChainHw π inKey hVal v3 v)) : ℝ≥0∞) *
          (Fintype.card (Coord → PolyChainVal Word' Z Upper) : ℝ≥0∞) =
          (Fintype.card (Triple X Z) : ℝ≥0∞) := by
        exact_mod_cast hcard_eq v3 v hnc
      have hinv : (Fintype.card (Triple X Z) : ℝ≥0∞)⁻¹ =
          (Fintype.card (Coord → PolyChainVal Word' Z Upper) : ℝ≥0∞)⁻¹ *
            (Fintype.card (ConsistentT X Z (polyChainHw π inKey hVal v3 v)) : ℝ≥0∞)⁻¹ := by
        rw [← hc, mul_comm, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _))]
      rw [hinv, mul_assoc]
    · simp [flag_false hnc]
  have hbadΩ : avg (fun ω : Ω ↦ flag (¬GoodΩ ω)) =
      avg (fun v : Coord → PolyChainVal Word' Z Upper ↦ flag (¬PolyNoColl π inKey v)) := by
    have h1 := hgood_sum (fun _ _ ↦ 1)
    have h1' : avg (fun ω : Ω ↦ flag (GoodΩ ω)) =
        avg (fun v : Coord → PolyChainVal Word' Z Upper ↦ flag (PolyNoColl π inKey v)) := by
      simpa only [mul_one, avg_const] using h1.trans (by
        rw [avg_congr fun _ ↦ avg_congr fun v ↦ by rw [avg_const, mul_one], avg_const])
    have hcomp1 : avg (fun ω : Ω ↦ flag (GoodΩ ω)) + avg (fun ω : Ω ↦ flag (¬GoodΩ ω)) = 1 := by
      rw [← avg_add]
      have hpt : ∀ ω : Ω, flag (GoodΩ ω) + flag (¬GoodΩ ω) = 1 := fun ω ↦ by
        by_cases h : GoodΩ ω <;> simp [flag, h]
      rw [avg_congr hpt, avg_const]
    have hcomp2 : avg (fun v : Coord → PolyChainVal Word' Z Upper ↦ flag (PolyNoColl π inKey v)) +
        avg (fun v : Coord → PolyChainVal Word' Z Upper ↦ flag (¬PolyNoColl π inKey v)) = 1 := by
      rw [← avg_add]
      have hpt : ∀ v : Coord → PolyChainVal Word' Z Upper,
          flag (PolyNoColl π inKey v) + flag (¬PolyNoColl π inKey v) = 1 := fun v ↦ by
        by_cases h : PolyNoColl π inKey v <;> simp [flag, h]
      rw [avg_congr hpt, avg_const]
    have hfin : avg (fun v : Coord → PolyChainVal Word' Z Upper ↦ flag (PolyNoColl π inKey v)) ≠ ⊤ :=
      ne_of_lt ((avg_mono (fun _ ↦ flag_le_one _)).trans_lt (by rw [avg_const]; exact ENNReal.one_lt_top))
    rw [h1'] at hcomp1
    exact (ENNReal.add_right_inj hfin).1 (hcomp1.trans hcomp2.symm)
  have hstep1 : avg (fun starts : Ends ↦ avg (fun t : Triple X Z ↦ F starts t)) ≤
      avg (fun v : Coord → PolyChainVal Word' Z Upper ↦ flag (¬PolyNoColl π inKey v)) +
      avg (fun v3 : Ends ↦
        avg (fun v : Coord → PolyChainVal Word' Z Upper ↦
          flag (PolyNoColl π inKey v) *
          avg (fun t : ConsistentT X Z (polyChainHw π inKey hVal v3 v) ↦ F (startsOf v) t.val))) := by
    rw [← avg_prod (f := fun ω : Ω ↦ F ω.1 ω.2), ← hbadΩ, ← hgood_sum F, ← avg_add]
    refine avg_mono fun ω ↦ ?_
    by_cases hg : GoodΩ ω
    · rw [flag_false (not_not.2 hg), flag_true hg, zero_add, one_mul]
    · rw [flag_true hg, flag_false hg, zero_mul, add_zero]; exact hF ω.1 ω.2
  have hstep2 (v3 : Ends) :
      avg (fun v : Coord → PolyChainVal Word' Z Upper ↦
          flag (PolyNoColl π inKey v) *
          avg (fun t : ConsistentT X Z (polyChainHw π inKey hVal v3 v) ↦ F (startsOf v) t.val)) ≤
        (B : ℝ≥0∞) * (Fintype.card Word' : ℝ≥0∞)⁻¹ +
        ((G + 1 : ℕ) : ℝ≥0∞) * (Fintype.card Coord : ℝ≥0∞) * (B : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ +
        ∑ W ∈ Finset.univ.image (pubHwOf v3),
          avg (fun t : Triple X Z ↦ flag (pubHwOf v3 t = W)) *
          avg (fun v : Coord → PolyChainVal Word' Z Upper ↦
            flag (PolyNoColl π inKey v ∧ DisjointHw W (polyChainHw π inKey hVal v3 v)) *
            avg (fun t : ConsistentT X Z (unionHw W (polyChainHw π inKey hVal v3 v)) ↦
              F (startsOf v) t.val)) := by
    have hinner (v : Coord → PolyChainVal Word' Z Upper) :
        flag (PolyNoColl π inKey v) *
            avg (fun t : ConsistentT X Z (polyChainHw π inKey hVal v3 v) ↦ F (startsOf v) t.val) ≤
          avg (fun t : Triple X Z ↦ flag (¬DisjointHw (pubHwOf v3 t) (polyChainHw π inKey hVal v3 v))) +
          ∑ W ∈ Finset.univ.image (pubHwOf v3),
            avg (fun t : Triple X Z ↦ flag (pubHwOf v3 t = W)) *
            (flag (PolyNoColl π inKey v ∧ DisjointHw W (polyChainHw π inKey hVal v3 v)) *
              avg (fun t : ConsistentT X Z (unionHw W (polyChainHw π inKey hVal v3 v)) ↦
                F (startsOf v) t.val)) := by
      have hdis := (pubRun v3).avg_consistent_le_disjoint (polyChainHw π inKey hVal v3 v)
        (fun t ↦ F (startsOf v) t) (fun t ↦ hF (startsOf v) t)
      calc flag (PolyNoColl π inKey v) *
              avg (fun t : ConsistentT X Z (polyChainHw π inKey hVal v3 v) ↦ F (startsOf v) t.val)
          ≤ flag (PolyNoColl π inKey v) *
              (avg (fun t : Triple X Z ↦
                  flag (¬DisjointHw (pubHwOf v3 t) (polyChainHw π inKey hVal v3 v))) +
               ∑ W ∈ Finset.univ.image (pubHwOf v3),
                 avg (fun t : Triple X Z ↦ flag (pubHwOf v3 t = W)) *
                   flag (DisjointHw W (polyChainHw π inKey hVal v3 v)) *
                   avg (fun t : ConsistentT X Z (unionHw W (polyChainHw π inKey hVal v3 v)) ↦
                     F (startsOf v) t.val)) := mul_le_mul_right hdis _
        _ = flag (PolyNoColl π inKey v) *
              avg (fun t : Triple X Z ↦
                flag (¬DisjointHw (pubHwOf v3 t) (polyChainHw π inKey hVal v3 v))) +
            ∑ W ∈ Finset.univ.image (pubHwOf v3),
              avg (fun t : Triple X Z ↦ flag (pubHwOf v3 t = W)) *
              (flag (PolyNoColl π inKey v ∧ DisjointHw W (polyChainHw π inKey hVal v3 v)) *
                avg (fun t : ConsistentT X Z (unionHw W (polyChainHw π inKey hVal v3 v)) ↦
                  F (startsOf v) t.val)) := by
            rw [mul_add, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun W _ ↦ ?_
            have hflag : flag (PolyNoColl π inKey v) * flag (DisjointHw W (polyChainHw π inKey hVal v3 v)) =
                flag (PolyNoColl π inKey v ∧ DisjointHw W (polyChainHw π inKey hVal v3 v)) := by
              by_cases h1 : PolyNoColl π inKey v <;>
                by_cases h2 : DisjointHw W (polyChainHw π inKey hVal v3 v) <;>
                simp [flag, h1, h2]
            rw [← hflag]; ring
        _ ≤ avg (fun t : Triple X Z ↦
              flag (¬DisjointHw (pubHwOf v3 t) (polyChainHw π inKey hVal v3 v))) +
            ∑ W ∈ Finset.univ.image (pubHwOf v3),
              avg (fun t : Triple X Z ↦ flag (pubHwOf v3 t = W)) *
              (flag (PolyNoColl π inKey v ∧ DisjointHw W (polyChainHw π inKey hVal v3 v)) *
                avg (fun t : ConsistentT X Z (unionHw W (polyChainHw π inKey hVal v3 v)) ↦
                  F (startsOf v) t.val)) := by
            gcongr; exact (mul_le_mul_left (flag_le_one _) _).trans_eq (one_mul _)
    calc avg (fun v ↦ flag (PolyNoColl π inKey v) *
            avg (fun t : ConsistentT X Z (polyChainHw π inKey hVal v3 v) ↦ F (startsOf v) t.val))
        ≤ avg (fun v ↦ avg (fun t : Triple X Z ↦
              flag (¬DisjointHw (pubHwOf v3 t) (polyChainHw π inKey hVal v3 v)))) +
          ∑ W ∈ Finset.univ.image (pubHwOf v3),
            avg (fun t : Triple X Z ↦ flag (pubHwOf v3 t = W)) *
            avg (fun v ↦ flag (PolyNoColl π inKey v ∧ DisjointHw W (polyChainHw π inKey hVal v3 v)) *
              avg (fun t : ConsistentT X Z (unionHw W (polyChainHw π inKey hVal v3 v)) ↦
                F (startsOf v) t.val)) := by
          refine (avg_mono hinner).trans_eq ?_
          rw [avg_add, avg_finset_sum]
          congr 1
          refine Finset.sum_congr rfl fun W _ ↦ ?_
          unfold avg; rw [← Finset.mul_sum, mul_left_comm]
      _ ≤ (B : ℝ≥0∞) * (Fintype.card Word' : ℝ≥0∞)⁻¹ +
          ((G + 1 : ℕ) : ℝ≥0∞) * (Fintype.card Coord : ℝ≥0∞) * (B : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ +
          ∑ W ∈ Finset.univ.image (pubHwOf v3),
            avg (fun t : Triple X Z ↦ flag (pubHwOf v3 t = W)) *
            avg (fun v ↦ flag (PolyNoColl π inKey v ∧ DisjointHw W (polyChainHw π inKey hVal v3 v)) *
              avg (fun t : ConsistentT X Z (unionHw W (polyChainHw π inKey hVal v3 v)) ↦
                F (startsOf v) t.val)) := by
          gcongr
          rw [avg_comm]
          refine (avg_mono fun t ↦ ?_).trans_eq (avg_const _)
          have hd := (pubRun v3).domCard_empty_le t
          exact avg_not_disjointHw_polyChain_le hπ hinj hVal v3 (pubHwOf v3 t) hd.1 hd.2.1 hd.2.2
  calc avg (fun starts ↦ avg (fun t ↦ F starts t))
      ≤ avg (fun v ↦ flag (¬PolyNoColl π inKey v)) +
        avg (fun v3 ↦
          (B : ℝ≥0∞) * (Fintype.card Word' : ℝ≥0∞)⁻¹ +
          ((G + 1 : ℕ) : ℝ≥0∞) * (Fintype.card Coord : ℝ≥0∞) * (B : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ +
          ∑ W ∈ Finset.univ.image (pubHwOf v3),
            avg (fun t : Triple X Z ↦ flag (pubHwOf v3 t = W)) *
            avg (fun v ↦ flag (PolyNoColl π inKey v ∧ DisjointHw W (polyChainHw π inKey hVal v3 v)) *
              avg (fun t : ConsistentT X Z (unionHw W (polyChainHw π inKey hVal v3 v)) ↦
                F (startsOf v) t.val))) :=
        hstep1.trans (add_le_add le_rfl (avg_mono hstep2))
    _ = avg (fun v ↦ flag (¬PolyNoColl π inKey v)) +
        (B : ℝ≥0∞) * (Fintype.card Word' : ℝ≥0∞)⁻¹ +
        ((G + 1 : ℕ) : ℝ≥0∞) * (Fintype.card Coord : ℝ≥0∞) * (B : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ +
        avg (fun v3 ↦ ∑ W ∈ Finset.univ.image (pubHwOf v3),
          avg (fun t : Triple X Z ↦ flag (pubHwOf v3 t = W)) *
          avg (fun v ↦ flag (PolyNoColl π inKey v ∧ DisjointHw W (polyChainHw π inKey hVal v3 v)) *
            avg (fun t : ConsistentT X Z (unionHw W (polyChainHw π inKey hVal v3 v)) ↦
              F (startsOf v) t.val))) := by
        rw [avg_add, avg_const]; ac_rfl
    _ ≤ _ := by
        gcongr
        exact avg_not_polyNoColl_le (Upper := Upper) hπ inKey

end PolyChainCoupling

/-! ## Keccak-256 concrete public tree and chain-coordinate instantiation -/

section KeccakChainCoupling

open QuantumBridge

/-- Pure sponge-backed public leaf from WOTS endpoints `v3`. -/
def pubLeaf (φ : Equiv.Perm (X × Z)) (P : Word) (v3 : Idx → Fin V → Word) (e : Idx) : Word :=
  H160 φ (wotsPkInput P e.val (endsBytes (v3 e)))

/-- Pure sponge-backed Merkle node at height `z` from WOTS endpoints `v3` and surrogates `surr`
at pruning `b`. Mirrors `nodeVal b` with `pubLeaf` replacing `leafVal`. -/
def pubNode (b : Fin (H + 1)) (φ : Equiv.Perm (X × Z)) (P : Word)
    (v3 : Idx → Fin V → Word) (surr : Fin H → Word) : ℕ → ℕ → Word
  | 0, j =>
      if h : j < 2 ^ b.val then
        pubLeaf φ P v3 ⟨j, lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ b.isLt))⟩
      else if b.val = 0 ∧ j = 1 then surr ⟨0, by decide⟩
      else Vector.replicate N 0
  | z + 1, j =>
      if hs : b.val ≤ z + 1 ∧ z + 1 < H ∧ j = 1 then surr ⟨z + 1, hs.2.1⟩
      else H160 φ (treeInput P (z + 1) j
        ((pubNode b φ P v3 surr z (2 * j)).toList ++
         (pubNode b φ P v3 surr z (2 * j + 1)).toList))

theorem pubNode_zero (b : Fin (H + 1)) (φ : Equiv.Perm (X × Z)) (P : Word)
    (v3 : Idx → Fin V → Word) (surr : Fin H → Word) (j : ℕ) :
    pubNode b φ P v3 surr 0 j =
      if h : j < 2 ^ b.val then
        pubLeaf φ P v3 ⟨j, lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ b.isLt))⟩
      else if b.val = 0 ∧ j = 1 then surr ⟨0, by decide⟩
      else Vector.replicate N 0 := rfl

theorem pubNode_succ (b : Fin (H + 1)) (φ : Equiv.Perm (X × Z)) (P : Word)
    (v3 : Idx → Fin V → Word) (surr : Fin H → Word) (z j : ℕ) :
    pubNode b φ P v3 surr (z + 1) j =
      if hs : b.val ≤ z + 1 ∧ z + 1 < H ∧ j = 1 then surr ⟨z + 1, hs.2.1⟩
      else H160 φ (treeInput P (z + 1) j
        ((pubNode b φ P v3 surr z (2 * j)).toList ++
         (pubNode b φ P v3 surr z (2 * j + 1)).toList)) := rfl

theorem pubNode_succ_active {b : Fin (H + 1)} (φ : Equiv.Perm (X × Z)) (P : Word)
    (v3 : Idx → Fin V → Word) (surr : Fin H → Word) {z j : ℕ}
    (ha : IsActiveNode b (z + 1) j) :
    pubNode b φ P v3 surr (z + 1) j =
      H160 φ (treeInput P (z + 1) j
        ((pubNode b φ P v3 surr z (2 * j)).toList ++
         (pubNode b φ P v3 surr z (2 * j + 1)).toList)) := by
  have hns : ¬(b.val ≤ z + 1 ∧ z + 1 < H ∧ j = 1) := isActiveNode_not_isSurrogateNode ha
  rw [pubNode_succ, dite_eq_right_iff.mpr fun h ↦ absurd h hns]

theorem pubNode_surr {b : Fin (H + 1)} (φ : Equiv.Perm (X × Z)) (P : Word)
    (v3 : Idx → Fin V → Word) (surr : Fin H → Word) {z : ℕ}
    (hb : b.val ≤ z) (hz : z < H) :
    pubNode b φ P v3 surr z 1 = surr ⟨z, hz⟩ := by
  cases z with
  | zero =>
      have hb0 : b.val = 0 := by omega
      rw [pubNode_zero]
      simp only [hb0, pow_zero, Nat.lt_irrefl, ↓reduceDIte, and_self, ↓reduceIte]
  | succ z =>
      rw [pubNode_succ]
      simp only [hb, hz, and_self, ↓reduceDIte]

attribute [irreducible] pubNode

theorem pubNode_eq_nodeVal (b : Fin (H + 1)) {φ : Equiv.Perm (X × Z)} {P : Word}
    {starts v3 : Idx → Fin V → Word} {surr : Fin H → Word}
    (hv3 : ∀ e i, v3 e i = chainVal φ P starts e i 3) :
    ∀ z j, pubNode b φ P v3 surr z j = nodeVal b φ P starts surr z j
  | 0, j => by
      rw [pubNode_zero, nodeVal_zero]
      split_ifs with hj
      · unfold pubLeaf leafVal
        have heq : v3 ⟨j, lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ b.isLt))⟩ =
            fun i ↦ chainVal φ P starts
              ⟨j, lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ b.isLt))⟩ i 3 :=
          funext fun i ↦ hv3 _ i
        rw [heq]
      · rfl
      · rfl
  | z + 1, j => by
      rw [pubNode_succ, nodeVal_succ]
      split_ifs
      · rfl
      · rw [pubNode_eq_nodeVal b hv3 z (2 * j), pubNode_eq_nodeVal b hv3 z (2 * j + 1)]

/-- `HwRun` computing all `2^b` active `WOTS_PK` leaves of one user from `v3`. -/
noncomputable def userLeavesRun (b : Fin (H + 1)) (π : Equiv.Perm (X × Z)) (P : Word)
    (v3 : Idx → Fin V → Word) : HwRun π (Fin (2 ^ b.val) → Word) (2 ^ b.val * 13) :=
  HwRun.forFin (2 ^ b.val) fun e ↦
    (HwRun.hashMap π (fun x ↦ wordOf160 (truncate160 x))
      (blocks (wotsPkInput P e.val (endsBytes (v3 (prunedIdx b e)))))).castCost (c₂ := 13)
      (by rw [blocks_wotsPk_length P e.val (wordsBytes_length (v3 (prunedIdx b e)))])

theorem userLeavesRun_val (b : Fin (H + 1)) (π : Equiv.Perm (X × Z)) (P : Word)
    (v3 : Idx → Fin V → Word) (t : Triple X Z) (W : Hw X Z) :
    ((userLeavesRun b π P v3).run t W).2 = fun e ↦ pubLeaf (spongePerm t π) P v3 (prunedIdx b e) :=
  HwRun.forFin_val (2 ^ b.val) _ (fun e t ↦ pubLeaf (spongePerm t π) P v3 (prunedIdx b e))
    (fun e t W ↦ by rw [HwRun.castCost_snd]; exact HwRun.hashMap_val π _ _ t W) t W

/-- One Merkle level step inside the kept subtree (`z < b`) from level `z` (`2^(b - z)` nodes)
to level `z + 1`. -/
noncomputable def merkleLevelStep (b : Fin (H + 1)) (π : Equiv.Perm (X × Z)) (P : Word)
    (z : ℕ) (hz : z < b.val) (cur : Fin (2 ^ (b.val - z)) → Word) :
    HwRun π (Fin (2 ^ (b.val - (z + 1))) → Word) (2 ^ (b.val - (z + 1))) :=
  (HwRun.forFin (2 ^ (b.val - (z + 1))) fun j ↦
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

/-- All kept Merkle tree levels `0..d` (`d ≤ b`) computed bottom-up from the `2^b` leaves. -/
noncomputable def merkleLevelsRun (b : Fin (H + 1)) (π : Equiv.Perm (X × Z)) (P : Word)
    (leaves : Fin (2 ^ b.val) → Word) :
    (d : ℕ) → (hd : d ≤ b.val) →
    HwRun π ((z : Fin (d + 1)) → Fin (2 ^ (b.val - z.val)) → Word) (2 ^ b.val - 2 ^ (b.val - d))
  | 0, _ =>
      (HwRun.pure (fun (z : Fin 1) (j : Fin (2 ^ (b.val - z.val))) ↦
        leaves ⟨j.val, lt_of_lt_of_eq j.isLt (by
          have hz0 : z.val = 0 := by omega
          rw [hz0, Nat.sub_zero])⟩)).castCost (by simp)
  | d + 1, hd =>
      ((merkleLevelsRun b π P leaves d (by omega)).bind fun prev ↦
        (merkleLevelStep b π P d (by omega) (prev ⟨d, by omega⟩)).bind fun top ↦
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

theorem merkleLevelsRun_val (b : Fin (H + 1)) (π : Equiv.Perm (X × Z)) (P : Word)
    (v3 : Idx → Fin V → Word) (surr : Fin H → Word) (t : Triple X Z) :
    ∀ (d : ℕ) (hd : d ≤ b.val) (W : Hw X Z) (z : Fin (d + 1)) (j : Fin (2 ^ (b.val - z.val))),
      ((merkleLevelsRun b π P (fun e ↦ pubLeaf (spongePerm t π) P v3 (prunedIdx b e)) d hd).run t W).2 z j =
        pubNode b (spongePerm t π) P v3 surr z.val j.val
  | 0, _, _, z, j => by
      rcases z with ⟨z, hz⟩
      have hz0 : z = 0 := by omega
      subst hz0
      have hj : j.val < 2 ^ b.val := j.isLt
      change pubLeaf (spongePerm t π) P v3 (prunedIdx b ⟨j.val, _⟩) =
        pubNode b (spongePerm t π) P v3 surr 0 j.val
      rw [pubNode_zero]; simp only [hj, ↓reduceDIte]; rfl
  | d + 1, hd, W, z, j => by
      dsimp only [merkleLevelsRun, HwRun.castCost, HwRun.bind, HwRun.pure]
      split_ifs with hz
      · exact merkleLevelsRun_val b π P v3 surr t d (by omega) W ⟨z.val, hz⟩ j
      · have hzeq : z.val = d + 1 := by omega
        have hstep := HwRun.forFin_val (2 ^ (b.val - (d + 1)))
          (fun j : Fin (2 ^ (b.val - (d + 1))) ↦
            (HwRun.hashMap π (fun x ↦ wordOf160 (truncate160 x))
              (blocks (treeInput P (d + 1) j.val
                ((((merkleLevelsRun b π P (fun e ↦ pubLeaf (spongePerm t π) P v3 (prunedIdx b e)) d (by omega)).run t W).2 ⟨d, by omega⟩
                  ⟨2 * j.val, by
                    dsimp only
                    have hj := j.isLt
                    have hpow : 2 ^ (b.val - d) = 2 * 2 ^ (b.val - (d + 1)) := by
                      rw [← pow_succ', show b.val - (d + 1) + 1 = b.val - d by omega]
                    omega⟩).toList ++
                 (((merkleLevelsRun b π P (fun e ↦ pubLeaf (spongePerm t π) P v3 (prunedIdx b e)) d (by omega)).run t W).2 ⟨d, by omega⟩
                  ⟨2 * j.val + 1, by
                    dsimp only
                    have hj := j.isLt
                    have hpow : 2 ^ (b.val - d) = 2 * 2 ^ (b.val - (d + 1)) := by
                      rw [← pow_succ', show b.val - (d + 1) + 1 = b.val - d by omega]
                    omega⟩).toList)))).castCost (c₂ := 1)
              (by rw [blocks_tree_length P (d + 1) j.val (by simp [Vector.length_toList]; omega)]))
          (fun j t' ↦ H160 (spongePerm t' π) (treeInput P (d + 1) j.val
            ((((merkleLevelsRun b π P (fun e ↦ pubLeaf (spongePerm t π) P v3 (prunedIdx b e)) d (by omega)).run t W).2 ⟨d, by omega⟩
              ⟨2 * j.val, by
                dsimp only
                have hj := j.isLt
                have hpow : 2 ^ (b.val - d) = 2 * 2 ^ (b.val - (d + 1)) := by
                  rw [← pow_succ', show b.val - (d + 1) + 1 = b.val - d by omega]
                omega⟩).toList ++
             (((merkleLevelsRun b π P (fun e ↦ pubLeaf (spongePerm t π) P v3 (prunedIdx b e)) d (by omega)).run t W).2 ⟨d, by omega⟩
              ⟨2 * j.val + 1, by
                dsimp only
                have hj := j.isLt
                have hpow : 2 ^ (b.val - d) = 2 * 2 ^ (b.val - (d + 1)) := by
                  rw [← pow_succ', show b.val - (d + 1) + 1 = b.val - d by omega]
                omega⟩).toList)))
          (fun j t' W' ↦ by rw [HwRun.castCost_snd]; exact HwRun.hashMap_val π _ _ t' W')
          t ((merkleLevelsRun b π P (fun e ↦ pubLeaf (spongePerm t π) P v3 (prunedIdx b e)) d (by omega)).run t W).1
        have hjlt : j.val < 2 ^ (b.val - (d + 1)) := lt_of_lt_of_eq j.isLt (by rw [hzeq])
        have hval := congrFun hstep ⟨j.val, hjlt⟩
        rw [merkleLevelStep, HwRun.castCost_snd, hval]
        have hl := merkleLevelsRun_val b π P v3 surr t d (by omega) W ⟨d, by omega⟩ ⟨2 * j.val, by
          dsimp only
          have hpow : 2 ^ (b.val - d) = 2 * 2 ^ (b.val - (d + 1)) := by
            rw [← pow_succ', show b.val - (d + 1) + 1 = b.val - d by omega]
          omega⟩
        have hr := merkleLevelsRun_val b π P v3 surr t d (by omega) W ⟨d, by omega⟩ ⟨2 * j.val + 1, by
          dsimp only
          have hpow : 2 ^ (b.val - d) = 2 * 2 ^ (b.val - (d + 1)) := by
            rw [← pow_succ', show b.val - (d + 1) + 1 = b.val - d by omega]
          omega⟩
        rw [hl, hr]
        have hact : IsActiveNode b (d + 1) j.val := Or.inl ⟨hd, hjlt⟩
        have hnode : pubNode b (spongePerm t π) P v3 surr z.val j.val =
            pubNode b (spongePerm t π) P v3 surr (d + 1) j.val :=
          congrArg (fun k ↦ pubNode b (spongePerm t π) P v3 surr k j.val) hzeq
        rw [hnode, pubNode_succ_active (spongePerm t π) P v3 surr hact]

attribute [irreducible] merkleLevelsRun

/-- Spine `HwRun` climbing `k` levels from `(z, 0)` using surrogates `surr`. -/
noncomputable def spineRun (π : Equiv.Perm (X × Z)) (P : Word) (surr : Fin H → Word) :
    (k : ℕ) → (z : ℕ) → Word → HwRun π (Fin (k + 1) → Word) k
  | 0, _, top => HwRun.pure (fun _ ↦ top)
  | k + 1, z, top =>
      let s : Word := if h : z < H then surr ⟨z, h⟩ else Vector.replicate N 0
      (((HwRun.hashMap π (fun x ↦ wordOf160 (truncate160 x))
          (blocks (treeInput P (z + 1) 0 (top.toList ++ s.toList)))).castCost (c₂ := 1)
          (by rw [blocks_tree_length P (z + 1) 0 (by simp [Vector.length_toList]; omega)])).bind
        fun up ↦ (spineRun π P surr k (z + 1) up).bind fun rest ↦
          HwRun.pure (Fin.cons top rest)).castCost (by omega)

theorem spineRun_val (b : Fin (H + 1)) (π : Equiv.Perm (X × Z)) (P : Word)
    (v3 : Idx → Fin V → Word) (surr : Fin H → Word) (t : Triple X Z) :
    ∀ (k z : ℕ), b.val ≤ z → z + k = H → ∀ (W : Hw X Z) (d : Fin (k + 1)),
      ((spineRun π P surr k z (pubNode b (spongePerm t π) P v3 surr z 0)).run t W).2 d =
        pubNode b (spongePerm t π) P v3 surr (z + d.val) 0
  | 0, z, _, _, _, d => by
      have hd0 : d.val = 0 := by omega
      rw [hd0]
      simp [spineRun, HwRun.pure]
  | k + 1, z, hbz, hzk, W, d => by
      have hzH : z < H := by omega
      dsimp only [spineRun, HwRun.castCost, HwRun.bind, HwRun.pure]
      have hsurr : (if h : z < H then surr ⟨z, h⟩ else Vector.replicate N 0) =
          pubNode b (spongePerm t π) P v3 surr z 1 := by
        simp only [hzH, ↓reduceDIte]
        exact (pubNode_surr (spongePerm t π) P v3 surr hbz hzH).symm
      have hact : IsActiveNode b (z + 1) 0 := Or.inr ⟨by omega, by omega, rfl⟩
      have hup : ((HwRun.hashMap π (fun x ↦ wordOf160 (truncate160 x))
          (blocks (treeInput P (z + 1) 0
            ((pubNode b (spongePerm t π) P v3 surr z 0).toList ++
              (if h : z < H then surr ⟨z, h⟩ else Vector.replicate N 0).toList)))).run t W).2 =
          pubNode b (spongePerm t π) P v3 surr (z + 1) 0 := by
        rw [HwRun.hashMap_val, hsurr, pubNode_succ_active (spongePerm t π) P v3 surr hact]
        rfl
      refine Fin.cases ?_ (fun d' ↦ ?_) d
      · simp
      · simp only [Fin.cons_succ]
        rw [hup]
        refine (spineRun_val b π P v3 surr t k (z + 1) (by omega) (by omega) _ d').trans ?_
        rw [Fin.val_succ, show z + 1 + d'.val = z + (d'.val + 1) by omega]

attribute [irreducible] spineRun

/-- Full public tree `HwRun` for one user at pruning `b` (cost `≤ 14 * 2^H`). -/
noncomputable def userPubRun (b : Fin (H + 1)) (π : Equiv.Perm (X × Z)) (P : Word)
    (v3 : Idx → Fin V → Word) (surr : Fin H → Word) :
    HwRun π (ℕ → ℕ → Word) (14 * 2 ^ H) :=
  ((userLeavesRun b π P v3).bind fun leaves ↦
    (merkleLevelsRun b π P leaves b.val le_rfl).bind fun kept ↦
      (spineRun π P surr (H - b.val) b.val (kept ⟨b.val, Nat.lt_succ_self _⟩ ⟨0, by simp⟩)).bind
        fun spine ↦
          HwRun.pure fun z j ↦
            if hsurr : b.val ≤ z ∧ z < H ∧ j = 1 then surr ⟨z, hsurr.2.1⟩
            else if hz : z ≤ b.val then
              if hj : j < 2 ^ (b.val - z) then kept ⟨z, Nat.lt_succ_of_le hz⟩ ⟨j, hj⟩
              else Vector.replicate N 0
            else if hzH : z ≤ H ∧ j = 0 then spine ⟨z - b.val, by omega⟩
            else Vector.replicate N 0).castCost
    (by
      have hle : b.val ≤ H := Nat.le_of_lt_succ b.isLt
      generalize b.val = k at hle ⊢
      rw [Nat.sub_self, pow_zero]
      rcases Nat.lt_or_eq_of_le hle with hlt | rfl
      · change 2 ^ k * 13 + (2 ^ k - 1 + (32 - k + 0)) ≤ 14 * 2 ^ 32
        have hlt32 : k < 32 := hlt
        have h2 : 2 ^ k * 2 ≤ 2 ^ 32 := by
          rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) hlt32
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      · have h1 : 1 ≤ 2 ^ H := Nat.one_le_two_pow
        omega)

/-- Full public tree `HwRun` for all `n` users at pruning `b` (cost `n * (14 * 2^H)`). -/
noncomputable def pubTreeRun (b : Fin (H + 1)) {n : ℕ} (π : Equiv.Perm (X × Z)) (P : Fin n → Word)
    (v3 : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word) :
    HwRun π (Fin n → ℕ → ℕ → Word) (n * (14 * 2 ^ H)) :=
  HwRun.forFin n fun u ↦ userPubRun b π (P u) (v3 u) (surr u)

/-- The hardwired public-tree table `pubHw b π P v3 surr t`. -/
noncomputable def pubHw (b : Fin (H + 1)) {n : ℕ} (π : Equiv.Perm (X × Z)) (P : Fin n → Word)
    (v3 : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word) (t : Triple X Z) : Hw X Z :=
  ((pubTreeRun b π P v3 surr).run t (hwEmpty X Z)).1

theorem pubTreeRun_val (b : Fin (H + 1)) {n : ℕ} (π : Equiv.Perm (X × Z)) (P : Fin n → Word)
    (v3 : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (t : Triple X Z) (W : Hw X Z) (u : Fin n) (z j : ℕ)
    (hnode : IsActiveNode b z j ∨ IsSurrogateNode b z j) :
    ((pubTreeRun b π P v3 surr).run t W).2 u z j =
      pubNode b (spongePerm t π) (P u) (v3 u) (surr u) z j := by
  classical
  have huser (u : Fin n) (t' : Triple X Z) (W' : Hw X Z) :
      ((userPubRun b π (P u) (v3 u) (surr u)).run t' W').2 =
        fun z j ↦
          if IsActiveNode b z j ∨ IsSurrogateNode b z j then
            pubNode b (spongePerm t' π) (P u) (v3 u) (surr u) z j
          else Vector.replicate N 0 := by
    funext z' j'
    rw [userPubRun, HwRun.castCost_snd, HwRun.bind_snd, userLeavesRun_val, HwRun.bind_snd,
      HwRun.bind_snd]
    dsimp only [HwRun.pure]
    let W₁ := ((userLeavesRun b π (P u) (v3 u)).run t' W').1
    have htop := merkleLevelsRun_val b π (P u) (v3 u) (surr u) t' b.val le_rfl W₁
      ⟨b.val, Nat.lt_succ_self _⟩ ⟨0, by simp⟩
    set rhs : Word :=
      if IsActiveNode b z' j' ∨ IsSurrogateNode b z' j' then
        pubNode b (spongePerm t' π) (P u) (v3 u) (surr u) z' j'
      else Vector.replicate N 0
    split_ifs with hsurr hz hj hzH
    · have hsr : IsSurrogateNode b z' j' := hsurr
      have hrhs : rhs = pubNode b (spongePerm t' π) (P u) (v3 u) (surr u) z' j' :=
        ite_eq_left (Or.inr hsr)
      rw [hrhs]
      rcases hsurr with ⟨hbz, hzH, rfl⟩
      exact (pubNode_surr (spongePerm t' π) (P u) (v3 u) (surr u) hbz hzH).symm
    · have ha : IsActiveNode b z' j' := Or.inl ⟨hz, hj⟩
      have hrhs : rhs = pubNode b (spongePerm t' π) (P u) (v3 u) (surr u) z' j' :=
        ite_eq_left (Or.inl ha)
      rw [hrhs]
      exact merkleLevelsRun_val b π (P u) (v3 u) (surr u) t' b.val le_rfl W₁
        ⟨z', Nat.lt_succ_of_le hz⟩ ⟨j', hj⟩
    · have hnot : ¬(IsActiveNode b z' j' ∨ IsSurrogateNode b z' j') := by
        rintro ((⟨_, hlt⟩ | ⟨hlt, _, _⟩) | hsr)
        · exact hj hlt
        · omega
        · exact hsurr hsr
      exact (ite_eq_right hnot).symm
    · have ha : IsActiveNode b z' j' := Or.inr ⟨by omega, hzH.1, hzH.2⟩
      have hrhs : rhs = pubNode b (spongePerm t' π) (P u) (v3 u) (surr u) z' j' :=
        ite_eq_left (Or.inl ha)
      rw [hrhs]
      change ((spineRun π (P u) (surr u) (H - b.val) b.val
        (((merkleLevelsRun b π (P u) (fun e ↦ pubLeaf (spongePerm t' π) (P u) (v3 u) (prunedIdx b e))
          b.val le_rfl).run t' W₁).2 ⟨b.val, Nat.lt_succ_self _⟩ ⟨0, by simp⟩)).run t' _).2
        ⟨z' - b.val, by omega⟩ = _
      rw [htop]
      refine (spineRun_val b π (P u) (v3 u) (surr u) t' (H - b.val) b.val le_rfl
        (Nat.add_sub_of_le (Nat.le_of_lt_succ b.isLt)) _ ⟨z' - b.val, by omega⟩).trans ?_
      rcases hzH with ⟨_, rfl⟩
      rw [Nat.add_sub_of_le (show b.val ≤ z' by omega)]
    · have hnot : ¬(IsActiveNode b z' j' ∨ IsSurrogateNode b z' j') := by
        rintro ((⟨hle, _⟩ | ⟨_, hle, hj0⟩) | hsr)
        · exact hz hle
        · exact hzH ⟨hle, hj0⟩
        · exact hsurr hsr
      exact (ite_eq_right hnot).symm
  have h1 := HwRun.forFin_val n (fun u ↦ userPubRun b π (P u) (v3 u) (surr u))
    (fun u t' z' j' ↦
      if IsActiveNode b z' j' ∨ IsSurrogateNode b z' j' then
        pubNode b (spongePerm t' π) (P u) (v3 u) (surr u) z' j'
      else Vector.replicate N 0)
    huser t W
  have h2 := congrFun (congrFun (congrFun h1 u) z) j
  unfold pubTreeRun
  simpa only [hnode, ↓reduceIte] using h2

/-- One hidden chain coordinate `(u, e, i, j)` (`j ∈ {0, 1, 2}`). -/
abbrev ChainCoord (n : ℕ) := Fin n × Idx × Fin V × Fin 3

theorem card_chainCoord (n : ℕ) : Fintype.card (ChainCoord n) = n * 2 ^ H * V * 3 := by
  simp only [ChainCoord, Idx, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The upper 928 rate bits of a 1088-bit Keccak rate (`1088 = 160 + 928`). -/
abbrev Upper928 := Fin 928 → ZMod 2

theorem card_word : Fintype.card Word = 2 ^ 160 := by
  change Fintype.card (Vector UInt8 N) = 2 ^ 160
  rw [Transfer.card_vector_uInt8, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
  rfl

/-- Bijection `(Fin 160 → ZMod 2) ≃ Word`. -/
noncomputable def word160Equiv : (Fin 160 → ZMod 2) ≃ Word :=
  Equiv.ofBijective wordOf160 ((Fintype.bijective_iff_injective_and_card _).2
    ⟨wordOf160_injective, by simp [ZMod.card, card_word]⟩)

/-- Bijection splitting a 1088-bit Keccak rate `X` into its first 160 bits (`Word`) and upper
928 bits (`Upper928`). -/
noncomputable def rateSplitEquiv : X ≃ Word × Upper928 :=
  ({ toFun := fun x ↦ (truncate160 x, fun i : Fin 928 ↦ x ⟨160 + i.val, by omega⟩)
     invFun := fun p i ↦ if h : i.val < 160 then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - 160, by omega⟩
     left_inv := fun x ↦ funext fun i ↦ by
       by_cases h : i.val < 160
       · simp only [truncate160, h, ↓reduceDIte]
       · simp only [h, ↓reduceDIte]
         exact congrArg x (Fin.ext (by dsimp only; omega))
     right_inv := fun ⟨a, b⟩ ↦ Prod.ext
       (funext fun i ↦ by simp only [truncate160, i.isLt, ↓reduceDIte])
       (funext fun i ↦ by
         have hnot : ¬(160 + i.val < 160) := by omega
         simp only [hnot, ↓reduceDIte]
         exact congrArg b (Fin.ext (by dsimp only; omega))) } : X ≃ (Fin 160 → ZMod 2) × Upper928).trans
    (word160Equiv.prodCongr (Equiv.refl Upper928))

theorem rateSplitEquiv_fst (x : X) : (rateSplitEquiv x).1 = wordOf160 (truncate160 x) := rfl

/-- The independent random tuple sampled per chain coordinate: `(w, k_val, k'_val, upper)`. -/
abbrev ChainVal := PolyChainVal Word Z Upper928

/-- The 1-block Keccak entering rate `X` for chain coordinate `s = (u, e, i, j)` with input `w`. -/
def chainInKey {n : ℕ} (P : Fin n → Word) (s : ChainCoord n) (w : Word) : X :=
  (blocks (chainInput (P s.1) s.2.1.val s.2.2.1.val s.2.2.2.val w.toList)).head (blocks_ne_nil _)

theorem blocks_chainInput_eq {n : ℕ} (P : Fin n → Word) (s : ChainCoord n) (w : Word) :
    blocks (chainInput (P s.1) s.2.1.val s.2.2.1.val s.2.2.2.val w.toList) = [chainInKey P s w] := by
  have hlen : (chainInput (P s.1) s.2.1.val s.2.2.1.val s.2.2.2.val w.toList).length = 62 :=
    chainInput_length _ _ _ _ Vector.length_toList
  have hb := blocks_of_lt_136 (by rw [hlen]; decide)
  simp only [chainInKey, hb, List.head_cons]

private theorem be4_inj' {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : be 4 a = be 4 b) :
    a = b := by
  have h1 := congrArg Spec.toNat h
  rw [toNat_be4_eq ha, toNat_be4_eq hb] at h1
  exact h1

private theorem word_of_toList_eq {w₁ w₂ : Word} (h : w₁.toList = w₂.toList) : w₁ = w₂ :=
  Vector.ext fun j hj ↦ by
    have := congrArg (fun l : Bytes ↦ l.getD j 0) h
    rw [List.getD_eq_getElem _ _ (by rw [Vector.length_toList]; exact hj),
      List.getD_eq_getElem _ _ (by rw [Vector.length_toList]; exact hj),
      Vector.getElem_toList, Vector.getElem_toList] at this
    exact this

/-- Under `GoodP P`, `(s, w) ↦ chainInKey P s w` is injective! -/
theorem chainInKey_injective {n : ℕ} {P : Fin n → Word} (hP : GoodP P) :
    Function.Injective (fun p : ChainCoord n × Word ↦ chainInKey P p.1 p.2) := by
  rintro ⟨⟨u₁, e₁, i₁, j₁⟩, w₁⟩ ⟨⟨u₂, e₂, i₂, j₂⟩, w₂⟩ heq
  dsimp only at heq
  have hbl : blocks (chainInput (P u₁) e₁.val i₁.val j₁.val w₁.toList) =
      blocks (chainInput (P u₂) e₂.val i₂.val j₂.val w₂.toList) := by
    rw [blocks_chainInput_eq P (u₁, e₁, i₁, j₁) w₁, blocks_chainInput_eq P (u₂, e₂, i₂, j₂) w₂, heq]
  have hlen1 : (chainInput (P u₁) e₁.val i₁.val j₁.val w₁.toList).length = 62 :=
    chainInput_length _ _ _ _ Vector.length_toList
  have hlen2 : (chainInput (P u₂) e₂.val i₂.val j₂.val w₂.toList).length = 62 :=
    chainInput_length _ _ _ _ Vector.length_toList
  have hci := blocks_injective_of_length_eq (hlen1.trans hlen2.symm) hbl
  unfold chainInput at hci
  have hP1 : (P u₁).toList.length = N := Vector.length_toList
  have hP2 : (P u₂).toList.length = N := Vector.length_toList
  have hpref : (P u₁).toList ++ adrs CHAIN e₁.val i₁.val j₁.val =
      (P u₂).toList ++ adrs CHAIN e₂.val i₂.val j₂.val ∧ w₁.toList = w₂.toList :=
    List.append_inj hci (by simp [hP1, hP2, Spec.Calls.adrs_length])
  have hPu : (P u₁).toList = (P u₂).toList ∧
      adrs CHAIN e₁.val i₁.val j₁.val = adrs CHAIN e₂.val i₂.val j₂.val :=
    List.append_inj hpref.1 (hP1.trans hP2.symm)
  have hu : u₁ = u₂ := hP.1 (word_of_toList_eq hPu.1)
  have hw : w₁ = w₂ := word_of_toList_eq hpref.2
  have hadrs := hPu.2
  unfold adrs at hadrs
  have h3 := List.append_inj hadrs (by simp [Spec.Calls.be_length])
  have hj_eq : j₁.val = j₂.val := be4_inj' (by have := j₁.isLt; omega) (by have := j₂.isLt; omega) h3.2
  have h2 := List.append_inj h3.1 (by simp [Spec.Calls.be_length])
  have hi_eq : i₁.val = i₂.val := be4_inj' (by have := i₁.isLt; simp only [V] at this; omega)
    (by have := i₂.isLt; simp only [V] at this; omega) h2.2
  have h1 := List.append_inj h2.1 (by simp [Spec.Calls.be_length])
  have he_eq : e₁.val = e₂.val := be4_inj' e₁.isLt e₂.isLt h1.2
  subst hu; subst hw
  have he : e₁ = e₂ := Fin.ext he_eq
  have hi : i₁ = i₂ := Fin.ext hi_eq
  have hj : j₁ = j₂ := Fin.ext hj_eq
  subst he; subst hi; subst hj; rfl

abbrev chainMidKey {n : ℕ} (π : Equiv.Perm (X × Z)) (P : Fin n → Word) :=
  polyMidKey (Upper := Upper928) π (chainInKey P)

abbrev chainFinKey {n : ℕ} (π : Equiv.Perm (X × Z)) (P : Fin n → Word) :=
  polyFinKey (Upper := Upper928) π (chainInKey P)

abbrev NoChainColl {n : ℕ} (π : Equiv.Perm (X × Z)) (P : Fin n → Word) :=
  PolyNoColl (Upper := Upper928) π (chainInKey P)

/-- The next word output by chain coordinate `s` (either `v (u, e, i, j+1).1` or `v3 u e i`). -/
def nextChainWord {n : ℕ} (v3 : Fin n → Idx → Fin V → Word) (v : ChainCoord n → ChainVal)
    (s : ChainCoord n) : Word :=
  if h : s.2.2.2.val + 1 < 3 then (v (s.1, s.2.1, s.2.2.1, ⟨s.2.2.2.val + 1, h⟩)).1
  else v3 s.1 s.2.1 s.2.2.1

/-- The `h`-value assigned to `chainFinKey π P s (v s)` so the sponge outputs `nextChainWord`. -/
noncomputable def chainHVal {n : ℕ} (π : Equiv.Perm (X × Z)) (P : Fin n → Word)
    (v3 : Fin n → Idx → Fin V → Word) (v : ChainCoord n → ChainVal) (s : ChainCoord n) : X :=
  rateSplitEquiv.symm (nextChainWord v3 v s, (v s).2.2.2) - chainMidKey π P s (v s)

noncomputable abbrev chainHw {n : ℕ} (π : Equiv.Perm (X × Z)) (P : Fin n → Word) :=
  polyChainHw (Ends := Fin n → Idx → Fin V → Word) π (chainInKey P) (chainHVal π P)

/-- Extract the WOTS start values `starts u e i = (v (u, e, i, 0)).1`. -/
def startsOf {n : ℕ} (v : ChainCoord n → ChainVal) : Fin n → Idx → Fin V → Word :=
  fun u e i ↦ (v (u, e, i, 0)).1

theorem chainHw_k_of_goodP {n : ℕ} (π : Equiv.Perm (X × Z)) {P : Fin n → Word} (hP : GoodP P)
    (v3 : Fin n → Idx → Fin V → Word) (v : ChainCoord n → ChainVal) (s : ChainCoord n) :
    (chainHw π P v3 v).2.1 (chainInKey P s (v s).1) = some (v s).2.1 := by
  dsimp only [chainHw, polyChainHw]
  have hex : ∃ s' : ChainCoord n, chainInKey P s' (v s').1 = chainInKey P s (v s).1 := ⟨s, rfl⟩
  rw [dite_eq_left hex]
  have hs : hex.choose = s :=
    congrArg Prod.fst (chainInKey_injective hP (a₁ := (hex.choose, (v hex.choose).1))
      (a₂ := (s, (v s).1)) hex.choose_spec)
  rw [hs]

theorem chainHw_k'_of_noColl {n : ℕ} {π : Equiv.Perm (X × Z)} {P : Fin n → Word}
    {v3 : Fin n → Idx → Fin V → Word} {v : ChainCoord n → ChainVal}
    (hc : NoChainColl π P v) (s : ChainCoord n) :
    (chainHw π P v3 v).2.2 (chainMidKey π P s (v s)) = some (v s).2.2.1 := by
  dsimp only [chainHw, polyChainHw]
  have hex : ∃ s' : ChainCoord n, chainMidKey π P s' (v s') = chainMidKey π P s (v s) := ⟨s, rfl⟩
  rw [dite_eq_left hex]
  have hs : hex.choose = s := hc.1 hex.choose_spec
  rw [hs]

theorem chainHw_h_of_noColl {n : ℕ} {π : Equiv.Perm (X × Z)} {P : Fin n → Word}
    {v3 : Fin n → Idx → Fin V → Word} {v : ChainCoord n → ChainVal}
    (hc : NoChainColl π P v) (s : ChainCoord n) :
    (chainHw π P v3 v).1 (chainFinKey π P s (v s)) = some (chainHVal π P v3 v s) := by
  dsimp only [chainHw, polyChainHw]
  have hex : ∃ s' : ChainCoord n, chainFinKey π P s' (v s') = chainFinKey π P s (v s) := ⟨s, rfl⟩
  rw [dite_eq_left hex]
  have hs : hex.choose = s := hc.2 hex.choose_spec
  rw [hs]

/-- Forward extraction map from `(starts, t)` to `(v3, v)`. -/
noncomputable def extractChain {n : ℕ} (π : Equiv.Perm (X × Z)) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (t : Triple X Z) :
    (Fin n → Idx → Fin V → Word) × (ChainCoord n → ChainVal) :=
  let φ := spongePerm t π
  (fun u e i ↦ chainVal φ (P u) (starts u) e i 3,
   fun s ↦
     let w := chainVal φ (P s.1) (starts s.1) s.2.1 s.2.2.1 s.2.2.2.val
     let x_in := chainInKey P s w
     let kv := t.2.1 x_in
     let p := π (x_in, kv)
     let k'v := t.2.2 p.1
     let out := spongeHash φ [x_in]
     (w, kv, k'v, (rateSplitEquiv out).2))

theorem chainVal_of_consistent_chainHw {n : ℕ} {π : Equiv.Perm (X × Z)} {P : Fin n → Word}
    (hP : GoodP P) {v3 : Fin n → Idx → Fin V → Word} {v : ChainCoord n → ChainVal}
    (hnc : NoChainColl π P v) {t : Triple X Z} (hcons : Consistent (chainHw π P v3 v) t)
    (u : Fin n) (e : Idx) (i : Fin V) :
    (∀ j : Fin 3, chainVal (spongePerm t π) (P u) (startsOf v u) e i j.val = (v (u, e, i, j)).1) ∧
    chainVal (spongePerm t π) (P u) (startsOf v u) e i 3 = v3 u e i := by
  rw [consistent_iff_forall] at hcons
  have hstep (j : Fin 3)
      (hj : chainVal (spongePerm t π) (P u) (startsOf v u) e i j.val = (v (u, e, i, j)).1) :
      chainVal (spongePerm t π) (P u) (startsOf v u) e i (j.val + 1) =
        nextChainWord v3 v (u, e, i, j) := by
    rw [chainVal_succ, hj]
    unfold chainStep H160
    rw [blocks_chainInput_eq P (u, e, i, j) (v (u, e, i, j)).1]
    have hk := hcons.2.1 _ _ (chainHw_k_of_goodP π hP v3 v (u, e, i, j))
    have hk' := hcons.2.2 _ _ (chainHw_k'_of_noColl hnc (u, e, i, j))
    have hh := hcons.1 _ _ (chainHw_h_of_noColl hnc (u, e, i, j))
    have hout : spongeHash (spongePerm t π) [chainInKey P (u, e, i, j) (v (u, e, i, j)).1] =
        rateSplitEquiv.symm (nextChainWord v3 v (u, e, i, j), (v (u, e, i, j)).2.2.2) := by
      simp only [spongeHash, absorb, List.foldl_cons, List.foldl_nil, absorbStep, zero_add]
      rw [spongePerm_apply π t.1 t.2.1 t.2.2, zero_add, hk]
      change chainMidKey π P (u, e, i, j) (v (u, e, i, j)) +
          t.1 ((π (chainInKey P (u, e, i, j) (v (u, e, i, j)).1, (v (u, e, i, j)).2.1)).2 +
            t.2.2 (chainMidKey π P (u, e, i, j) (v (u, e, i, j)))) = _
      rw [hk']
      change chainMidKey π P (u, e, i, j) (v (u, e, i, j)) +
          t.1 (chainFinKey π P (u, e, i, j) (v (u, e, i, j))) = _
      rw [hh, chainHVal, add_sub_cancel]
    rw [hout, ← rateSplitEquiv_fst, Equiv.apply_symm_apply]
  have h0 : chainVal (spongePerm t π) (P u) (startsOf v u) e i 0 = (v (u, e, i, 0)).1 := rfl
  have h1 : chainVal (spongePerm t π) (P u) (startsOf v u) e i 1 = (v (u, e, i, 1)).1 := by
    simpa [nextChainWord] using hstep 0 h0
  have h2 : chainVal (spongePerm t π) (P u) (startsOf v u) e i 2 = (v (u, e, i, 2)).1 := by
    simpa [nextChainWord] using hstep 1 h1
  have h3 : chainVal (spongePerm t π) (P u) (startsOf v u) e i 3 = v3 u e i := by
    simpa [nextChainWord] using hstep 2 h2
  refine ⟨fun j ↦ ?_, h3⟩
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

theorem extractChain_eq_iff {n : ℕ} {π : Equiv.Perm (X × Z)} {P : Fin n → Word} (hP : GoodP P)
    (v3 : Fin n → Idx → Fin V → Word) (v : ChainCoord n → ChainVal) (hnc : NoChainColl π P v)
    (starts : Fin n → Idx → Fin V → Word) (t : Triple X Z) :
    extractChain π P starts t = (v3, v) ↔ starts = startsOf v ∧ Consistent (chainHw π P v3 v) t := by
  constructor
  · intro heq
    have hv3 : (extractChain π P starts t).1 = v3 := congrArg Prod.fst heq
    have hv : (extractChain π P starts t).2 = v := congrArg Prod.snd heq
    have hst : starts = startsOf v := by
      funext u e i
      have h0 := congrArg Prod.fst (congrFun hv (u, e, i, 0))
      simpa [extractChain, startsOf, chainVal_zero] using h0
    refine ⟨hst, ?_⟩
    rw [consistent_iff_forall]
    have hs_eq (s : ChainCoord n) :
        chainVal (spongePerm t π) (P s.1) (starts s.1) s.2.1 s.2.2.1 s.2.2.2.val = (v s).1 ∧
        t.2.1 (chainInKey P s (v s).1) = (v s).2.1 ∧
        t.2.2 (chainMidKey π P s (v s)) = (v s).2.2.1 ∧
        (rateSplitEquiv (spongeHash (spongePerm t π) [chainInKey P s (v s).1])).2 = (v s).2.2.2 := by
      have h := congrFun hv s
      dsimp only [extractChain] at h
      have hw : chainVal (spongePerm t π) (P s.1) (starts s.1) s.2.1 s.2.2.1 s.2.2.2.val = (v s).1 :=
        congrArg Prod.fst h
      have hk : t.2.1 (chainInKey P s (v s).1) = (v s).2.1 := by
        have := congrArg (fun p ↦ p.2.1) h; rwa [hw] at this
      have hk' : t.2.2 (chainMidKey π P s (v s)) = (v s).2.2.1 := by
        have := congrArg (fun p ↦ p.2.2.1) h
        simpa only [hw, hk, chainMidKey, polyMidKey] using this
      have hup : (rateSplitEquiv (spongeHash (spongePerm t π) [chainInKey P s (v s).1])).2 = (v s).2.2.2 := by
        have := congrArg (fun p ↦ p.2.2.2) h; rwa [hw] at this
      exact ⟨hw, hk, hk', hup⟩
    refine ⟨fun z x hz ↦ ?_, fun x z' hx ↦ ?_, fun x z' hx ↦ ?_⟩
    · dsimp only [chainHw, polyChainHw] at hz
      split_ifs at hz with hex
      · simp only [Option.some.injEq] at hz
        subst hz
        set s := hex.choose
        have hzs : chainFinKey π P s (v s) = z := hex.choose_spec
        obtain ⟨hw, hk, hk', hup⟩ := hs_eq s
        have hfst : (rateSplitEquiv (spongeHash (spongePerm t π) [chainInKey P s (v s).1])).1 =
            nextChainWord v3 v s := by
          rw [rateSplitEquiv_fst]
          have hstep : wordOf160 (truncate160 (spongeHash (spongePerm t π) [chainInKey P s (v s).1])) =
              chainVal (spongePerm t π) (P s.1) (starts s.1) s.2.1 s.2.2.1 (s.2.2.2.val + 1) := by
            rw [chainVal_succ, hw]; unfold chainStep H160
            rw [blocks_chainInput_eq P s (v s).1]
          rw [hstep]
          unfold nextChainWord
          split_ifs with hj
          · exact (hs_eq (s.1, s.2.1, s.2.2.1, ⟨s.2.2.2.val + 1, hj⟩)).1
          · have h3 : s.2.2.2.val + 1 = 3 := by have := s.2.2.2.isLt; omega
            rw [h3]
            exact congrFun (congrFun (congrFun hv3 s.1) s.2.1) s.2.2.1
        have hsh : spongeHash (spongePerm t π) [chainInKey P s (v s).1] =
            rateSplitEquiv.symm (nextChainWord v3 v s, (v s).2.2.2) := by
          apply rateSplitEquiv.injective
          rw [Equiv.apply_symm_apply]
          exact Prod.ext hfst hup
        have hsh2 : spongeHash (spongePerm t π) [chainInKey P s (v s).1] =
            chainMidKey π P s (v s) + t.1 (chainFinKey π P s (v s)) := by
          simp only [spongeHash, absorb, List.foldl_cons, List.foldl_nil, absorbStep, zero_add]
          rw [spongePerm_apply π t.1 t.2.1 t.2.2, zero_add, hk]
          change chainMidKey π P s (v s) +
              t.1 ((π (chainInKey P s (v s).1, (v s).2.1)).2 + t.2.2 (chainMidKey π P s (v s))) = _
          rw [hk']; rfl
        rw [← hzs, chainHVal, ← hsh, hsh2, add_sub_cancel_left]
    · dsimp only [chainHw, polyChainHw] at hx
      split_ifs at hx with hex
      simp only [Option.some.injEq] at hx; subst hx
      set s := hex.choose
      have hspec : chainInKey P s (v s).1 = x := hex.choose_spec
      rw [← hspec]
      exact (hs_eq s).2.1
    · dsimp only [chainHw, polyChainHw] at hx
      split_ifs at hx with hex
      simp only [Option.some.injEq] at hx; subst hx
      set s := hex.choose
      have hspec : chainMidKey π P s (v s) = x := hex.choose_spec
      rw [← hspec]
      exact (hs_eq s).2.2.1
  · rintro ⟨rfl, hcons⟩
    have hcv := chainVal_of_consistent_chainHw hP hnc hcons
    rw [consistent_iff_forall] at hcons
    refine Prod.ext (funext fun u ↦ funext fun e ↦ funext fun i ↦ (hcv u e i).2) (funext fun s ↦ ?_)
    dsimp only [extractChain]
    have hw := (hcv s.1 s.2.1 s.2.2.1).1 s.2.2.2
    have hk := hcons.2.1 _ _ (chainHw_k_of_goodP π hP v3 v s)
    have hk' := hcons.2.2 _ _ (chainHw_k'_of_noColl hnc s)
    have hh := hcons.1 _ _ (chainHw_h_of_noColl hnc s)
    have hout : spongeHash (spongePerm t π) [chainInKey P s (v s).1] =
        rateSplitEquiv.symm (nextChainWord v3 v s, (v s).2.2.2) := by
      simp only [spongeHash, absorb, List.foldl_cons, List.foldl_nil, absorbStep, zero_add]
      rw [spongePerm_apply π t.1 t.2.1 t.2.2, zero_add, hk]
      change chainMidKey π P s (v s) +
          t.1 ((π (chainInKey P s (v s).1, (v s).2.1)).2 + t.2.2 (chainMidKey π P s (v s))) = _
      rw [hk']
      change chainMidKey π P s (v s) + t.1 (chainFinKey π P s (v s)) = _
      rw [hh, chainHVal, add_sub_cancel]
    rw [hw, hk]
    change ((v s).1, (v s).2.1, t.2.2 (chainMidKey π P s (v s)),
      (rateSplitEquiv (spongeHash (spongePerm t π) [chainInKey P s (v s).1])).2) = v s
    rw [hk', hout, Equiv.apply_symm_apply]

/-- **Keccak-256 Chain-Coupling + Public-Tree Conditioning Theorem** at pruning `b`. -/
theorem avg_starts_t_le_chain_pub (b : Fin (H + 1)) {n : ℕ} {π : Equiv.Perm (X × Z)}
    (hπ : PermGood π 18) {P : Fin n → Word} (hP : GoodP P) (surr : Fin n → Fin H → Word)
    (F : (Fin n → Idx → Fin V → Word) → Triple X Z → ℝ≥0∞) (hF : ∀ starts t, F starts t ≤ 1) :
    avg (fun starts : Fin n → Idx → Fin V → Word ↦ avg (fun t : Triple X Z ↦ F starts t)) ≤
      (19 * (n * 2 ^ H * V * 3) ^ 2 : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ +
      ((n * (14 * 2 ^ H) : ℕ) : ℝ≥0∞) * (2 ^ 160 : ℝ≥0∞)⁻¹ +
      (19 * (n * 2 ^ H * V * 3) * (n * (14 * 2 ^ H)) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ +
      avg (fun v3 : Fin n → Idx → Fin V → Word ↦
        ∑ W ∈ Finset.univ.image (pubHw b π P v3 surr),
          avg (fun t : Triple X Z ↦ flag (pubHw b π P v3 surr t = W)) *
          avg (fun v : ChainCoord n → ChainVal ↦
            flag (NoChainColl π P v ∧ DisjointHw W (chainHw π P v3 v)) *
            avg (fun t : ConsistentT X Z (unionHw W (chainHw π P v3 v)) ↦ F (startsOf v) t.val))) := by
  have h := avg_starts_t_le_polyChain_pub (G := 18) (B := n * (14 * 2 ^ H)) hπ rateSplitEquiv
    (chainInKey_injective hP) (chainHVal π P) startsOf (extractChain π P)
    (fun v3 v hnc starts t ↦ extractChain_eq_iff hP v3 v hnc starts t)
    (fun v3 ↦ pubTreeRun b π P v3 surr) F hF
  refine h.trans_eq ?_
  congr 1
  congr 1
  · congr 1
    · rw [card_chainCoord, card_keccakCapacity]; norm_cast
    · rw [card_word]; norm_cast
  · rw [card_chainCoord, card_keccakCapacity]; norm_cast

end KeccakChainCoupling

end leanXMSS.QuantumGame.Xmss.StaticTree

end
