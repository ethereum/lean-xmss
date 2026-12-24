module

public import Proof.Quantum.Xmss.WindowCuts
public import Proof.Quantum.Sponge.Oracle.Hardwired.ReadCost
public import Proof.Quantum.Sponge.Oracle.Hardwired.Reads

@[expose] public section

/-!
# Target event, port bounds, empty-cell / sublayer steps, and verification suffix

Supplies the four Run-2 building blocks consumed by `ParallelBound.lean`:

1. **XMSS short target event (`Target`)**:
   - `DistinctChains φ P starts` and `avg_not_distinctChains_le`: probability over uniform `t`
     that any WOTS chain `(u, e, i)` repeats a value among steps `0..3` is at most
     `n * 2^H * V * (6 / 2^160 + 6 * crossBound 3 / 2^512)`.
   - `recoverDigits`: deterministic zero-query digit recovery from an honest signature `sig_s`
     under `DistinctChains`.
   - `xmssTarget t₀ π P starts sm`: static short-tail target (`length ≤ 13`) covering all four
     Run-2 forgery classes (`TREE`, `WOTS_PK`, `CHAIN`, `DIGITS`).
   - `not_mem_targetBad7_treeHw`: `Good7 π W_tree.toDbs → W_tree.toDbs ∉ TargetBad7 ... (initSlotMemo n)`
     (zero initial mass).
   - `preSignGoodSet_targetBad7_subset`: zero mass jump across fresh signing transitions under
     `preSignGoodSet`.
   - `LogSlotAgree`: pathwise agreement between `logged` transcripts, `memoAbort` memos, and
     `evalRun` slot memos `sm`.

2. **Port bounds, empty-cell classical reads, and 6-sublayer quantum steps (`PortAndRead`)**:
   - `card_targetBad7_updateH_le_of_tgt` and `portBound_xmssTarget` (lifted through `W_tree` via
     `PortBound.lift`).
   - `sum_diagMass_readOptInst_{h,k,k'}_empty_le`: exact linear empty-cell `readOptInst` bound
     on `diagMass (liveEv W S)` (no `NoBot` required).
   - `rpow_diagMass_layerBlock_le`: 6-sublayer quantum `layerBlock` amplitude step via
     `Fresh.rpow_potential_hwPort_layerRead_le_split`, `CapacityOpCert.scalarFreshAt_{h,k,k'}Read`,
     `ShortLocal`, and `ShortOp`. Only the `h` lanes pay the digest rate: the induction
     `rpow_diagMass_mixR_layer_le` counts them with `hCount` and `hStep` and combines the sublayers
     by Cauchy–Schwarz, giving `√(48 m / 2^160)` per block of width `m`.

3. **Deterministic classical verification suffix (`VerSuffix`)**:
   - `verSuffix`: non-programming classical post-processor (`≤ 274` `mixSpongeHash` blocks)
     computing `verPred` (covering `Wins ∧ ¬UnopenedChainHit` under `DistinctChains`).
   - `NoBotState` invariance along `evalRun cfgUncut`.
   - `verSuffix_wt_le_target`: `hw_sandwich` + `ReadCost.potential_readKeep_le_sqrt` leaf bound.
   - `evalRun_uncut_verSuffix_le_target`: lifts `verSuffix_wt_le_target` across `evalRun cfgUncut`.
-/

open IPFunctor Matrix Finset MeasureTheory
open scoped ENNReal Kronecker ComplexOrder

namespace leanXMSS.QuantumGame.Xmss.VerifyBound

open Model Spec Keccak
open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Sponge.Short _root_.Quantum.QuantumRuntime
open _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly _root_.Quantum.Parallel
open leanXMSS.QuantumGame leanXMSS.QuantumGame.Parallel
open leanXMSS.QuantumGame.Parallel.Qrpm leanXMSS.QuantumGame.Parallel.Qrpm.Round
open leanXMSS.QuantumGame.Xmss leanXMSS.QuantumGame.Xmss.Schedule
open leanXMSS.QuantumGame.Xmss.MixBridge leanXMSS.QuantumGame.Xmss.CompileBridge
open leanXMSS.QuantumGame.Xmss.StaticTree leanXMSS.QuantumGame.Xmss.UnopenedBound
open leanXMSS.QuantumGame.Xmss.Window leanXMSS.QuantumGame.Xmss.WindowCut
open leanXMSS.QuantumGame.Xmss.WindowCuts QuantumBridge

/-! ## Section 1: XMSS short target event, `DistinctChains`, and `LogSlotAgree` -/

section Target

/-- The 160-bit word output map on a Keccak rate block. -/
def xmssOut (x : QuantumBridge.X) : Word :=
  wordOf160 (truncate160 x)

private theorem card_filter_congr_poly {α : Type} [Fintype α] {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ a, p a ↔ q a) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  congr 1; ext a; simp [h a]

theorem card_preimage_xmssOut (y : Word) :
    (Finset.univ.filter fun x : QuantumBridge.X ↦ xmssOut x = y).card = 2 ^ 928 := by
  rw [← card_preimage_h160 0 y]
  exact card_filter_congr_poly fun x ↦ by simp [xmssOut]

/-- Left inverse of `digitsOfWord` (`wordOfDigits (digitsOfWord w) = w`). -/
noncomputable def wordOfDigits (d : List ℕ) : Word :=
  letI := Classical.dec (∃ w : Word, digitsOfWord w = d)
  if h : ∃ w : Word, digitsOfWord w = d then h.choose else Vector.replicate N 0

theorem wordOfDigits_digitsOfWord (w : Word) : wordOfDigits (digitsOfWord w) = w := by
  classical
  unfold wordOfDigits
  have hex : ∃ w' : Word, digitsOfWord w' = digitsOfWord w := ⟨w, rfl⟩
  rw [dite_eq_left hex]
  exact digitsOfWord_injective hex.choose_spec

/-- Every active WOTS chain `(u, e, i)` (`e < 2^b`) has 4 distinct values across positions `0..3`. -/
def DistinctChains (b : Fin (H + 1)) {n : ℕ} (φ : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) : Prop :=
  ∀ (u : Fin n) (e : Idx), e.val < 2 ^ b.val → ∀ (i : Fin V) (a c : Fin 4),
    chainVal φ (P u) (starts u) e i a.val = chainVal φ (P u) (starts u) e i c.val → a = c

theorem distinctChains_of_consistent {b : Fin (H + 1)} {n : ℕ}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {P : Fin n → Word} {starts : Fin n → Idx → Fin V → Word} {surr : Fin n → Fin H → Word}
    {t₀ t : Triple QuantumBridge.X QuantumBridge.Z}
    (hc : Consistent (treeHw b π P starts surr t₀) t) :
    DistinctChains b (spongePerm t π) P starts ↔ DistinctChains b (spongePerm t₀ π) P starts := by
  constructor <;> intro h u e he i a c hac
  · have h1 := (treeHw_vals_eq hc u).1 e he i a
    have h2 := (treeHw_vals_eq hc u).1 e he i c
    exact h u e he i a c (h1.trans (hac.trans h2.symm))
  · have h1 := (treeHw_vals_eq hc u).1 e he i a
    have h2 := (treeHw_vals_eq hc u).1 e he i c
    exact h u e he i a c (h1.symm.trans (hac.trans h2))

/-- Deterministic zero-query recovery of the 80 two-bit digits from a signature `sig_s`
relative to `t₀`. -/
def recoverDigits {n : ℕ} (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word)
    (u : Fin n) (e : Idx) (sig_s : Bytes) : List ℕ :=
  let φ₀ := spongePerm t₀ π
  List.ofFn fun i : Fin V ↦
    let v := sigVals sig_s i
    if v = chainVal φ₀ (P u) (starts u) e i 0 then 0
    else if v = chainVal φ₀ (P u) (starts u) e i 1 then 1
    else if v = chainVal φ₀ (P u) (starts u) e i 2 then 2
    else 3

theorem sigVals_assembleSig (b : Fin (H + 1)) {n : ℕ} (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (u : Fin n) (e : Idx) (R : Word) (d : List ℕ) (i : Fin V) :
    sigVals (assembleSig b t₀ π P starts surr u e R.toList d) i =
      chainVal (spongePerm t₀ π) (P u) (starts u) e i (d.getD i.val 0) := by
  let ends : Fin V → Word := fun k ↦ chainVal (spongePerm t₀ π) (P u) (starts u) e k (d.getD k.val 0)
  have hbe : (be 4 e.val).length = 4 := Spec.Calls.be_length 4 e.val
  have hR : R.toList.length = N := Vector.length_toList
  have hends : (wordsBytes ends).length = V * N := wordsBytes_length ends
  have hdrop : ((assembleSig b t₀ π P starts surr u e R.toList d).drop (4 + N)).take (V * N) =
      wordsBytes ends := by
    unfold assembleSig
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc (be 4 e.val) R.toList]
    have hpre : (be 4 e.val ++ R.toList).length = 4 + N := by simp [hbe, hR]
    rw [List.drop_append_of_le_length (le_of_eq hpre.symm),
      List.drop_of_length_le (le_of_eq hpre), List.nil_append,
      List.take_append_of_le_length (le_of_eq hends.symm),
      List.take_of_length_le (le_of_eq hends)]
  have hget : ∀ (l : List Word) (k j : ℕ) (hk : k < l.length) (hj : j < N),
      (l.map Vector.toList).flatten.getD (N * k + j) 0 = (l[k]'hk)[j]'hj := fun l ↦ by
    induction l with
    | nil => intro _ _ hk; simp at hk
    | cons w ws ih =>
        intro k j hk hj
        cases k with
        | zero =>
            simp only [Nat.mul_zero, zero_add, List.map_cons, List.flatten_cons, List.getElem_cons_zero]
            rw [List.getD_eq_getElem _ _ (by simp [Vector.length_toList]; omega),
              List.getElem_append_left (by rw [Vector.length_toList]; exact hj), Vector.getElem_toList]
        | succ k =>
            simp only [List.map_cons, List.flatten_cons, List.getElem_cons_succ]
            have h1 : N * (k + 1) + j = N + (N * k + j) := by ring
            have hlt : N * k + j < (ws.map Vector.toList).flatten.length := by
              have hfl : (ws.map Vector.toList).flatten.length = ws.length * N := by
                clear ih hk h1
                induction ws with
                | nil => simp
                | cons a as iha => simp [iha, Vector.length_toList, Nat.add_mul, Nat.add_comm]
              rw [hfl]; simp only [List.length_cons] at hk
              have : (k + 1) * N ≤ ws.length * N := Nat.mul_le_mul_right N (by omega)
              nlinarith
            rw [h1, List.getD_eq_getElem _ _ (by rw [List.length_append, Vector.length_toList]; omega),
              List.getElem_append_right (by rw [Vector.length_toList]; omega)]
            have hsub : N + (N * k + j) - w.toList.length = N * k + j := by
              rw [Vector.length_toList]; omega
            simp only [hsub]
            have := ih k j (by simpa using hk) hj
            rwa [List.getD_eq_getElem _ _ hlt] at this
  have hfl_eq : wordsBytes ends = ((List.ofFn ends).map Vector.toList).flatten := by
    unfold wordsBytes; rw [List.map_ofFn]; rfl
  apply Vector.ext; intro j hj
  unfold sigVals
  rw [Vector.getElem_ofFn, hdrop, hfl_eq]
  have h1 := hget (List.ofFn ends) i.val j (by simp) hj
  simpa only [List.getElem_ofFn] using h1

theorem sigRand_assembleSig (b : Fin (H + 1)) {n : ℕ} (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (u : Fin n) (e : Idx) (R : Word) (d : List ℕ) :
    sigRand (assembleSig b t₀ π P starts surr u e R.toList d) = R := by
  have hbe : (be 4 e.val).length = 4 := Spec.Calls.be_length 4 e.val
  have hR : R.toList.length = N := Vector.length_toList
  have htake : ((assembleSig b t₀ π P starts surr u e R.toList d).drop 4).take N = R.toList := by
    unfold assembleSig
    rw [List.append_assoc, List.append_assoc,
      List.drop_append_of_le_length (le_of_eq hbe.symm),
      List.drop_of_length_le (le_of_eq hbe), List.nil_append,
      List.take_append_of_le_length (le_of_eq hR.symm),
      List.take_of_length_le (le_of_eq hR)]
  apply Vector.ext; intro j hj
  unfold sigRand
  rw [Vector.getElem_ofFn, htake,
    List.getD_eq_getElem _ _ (by rw [Vector.length_toList]; exact hj), Vector.getElem_toList]

theorem recoverDigits_assembleSig {b : Fin (H + 1)} {n : ℕ} {t₀ : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {P : Fin n → Word} {starts : Fin n → Idx → Fin V → Word} {surr : Fin n → Fin H → Word}
    (hDC : DistinctChains b (spongePerm t₀ π) P starts)
    (u : Fin n) (e : Idx) (he : e.val < 2 ^ b.val) (R : Word) (h : Word) :
    recoverDigits t₀ π P starts u e (assembleSig b t₀ π P starts surr u e R.toList (digitsOfWord h)) =
      digitsOfWord h := by
  apply List.ext_getElem
  · simp [recoverDigits, digitsOfWord_length]
  · intro i hi₁ hi₂
    have hiV : i < V := by simpa [recoverDigits] using hi₁
    have hidx : (recoverDigits t₀ π P starts u e
        (assembleSig b t₀ π P starts surr u e R.toList (digitsOfWord h)))[i]'hi₁ =
        let φ₀ := spongePerm t₀ π
        let v := sigVals (assembleSig b t₀ π P starts surr u e R.toList (digitsOfWord h)) ⟨i, hiV⟩
        if v = chainVal φ₀ (P u) (starts u) e ⟨i, hiV⟩ 0 then 0
        else if v = chainVal φ₀ (P u) (starts u) e ⟨i, hiV⟩ 1 then 1
        else if v = chainVal φ₀ (P u) (starts u) e ⟨i, hiV⟩ 2 then 2
        else 3 := by
      simp only [recoverDigits, List.getElem_ofFn]
    rw [hidx]
    dsimp only
    rw [sigVals_assembleSig]
    have hlt : (digitsOfWord h).getD i 0 < 4 := digitsOfWord_getD_lt h hiV
    have hget : (digitsOfWord h).getD i 0 = (digitsOfWord h)[i]'hi₂ :=
      List.getD_eq_getElem _ _ hi₂
    rw [hget]
    set di := (digitsOfWord h)[i]'hi₂
    have hdi : di < 4 := hget ▸ hlt
    have hinj := hDC u e he ⟨i, hiV⟩
    rcases show di = 0 ∨ di = 1 ∨ di = 2 ∨ di = 3 by omega with h0 | h1 | h2 | h3
    · rw [h0]; simp
    · rw [h1]
      have hne0 : chainVal (spongePerm t₀ π) (P u) (starts u) e ⟨i, hiV⟩ 1 ≠
          chainVal (spongePerm t₀ π) (P u) (starts u) e ⟨i, hiV⟩ 0 :=
        fun heq ↦ by have := hinj 1 0 heq; simp at this
      simp [hne0]
    · rw [h2]
      have hne0 : chainVal (spongePerm t₀ π) (P u) (starts u) e ⟨i, hiV⟩ 2 ≠
          chainVal (spongePerm t₀ π) (P u) (starts u) e ⟨i, hiV⟩ 0 :=
        fun heq ↦ by have := hinj 2 0 heq; simp at this
      have hne1 : chainVal (spongePerm t₀ π) (P u) (starts u) e ⟨i, hiV⟩ 2 ≠
          chainVal (spongePerm t₀ π) (P u) (starts u) e ⟨i, hiV⟩ 1 :=
        fun heq ↦ by have := hinj 2 1 heq; simp at this
      simp [hne0, hne1]
    · rw [h3]
      have hne0 : chainVal (spongePerm t₀ π) (P u) (starts u) e ⟨i, hiV⟩ 3 ≠
          chainVal (spongePerm t₀ π) (P u) (starts u) e ⟨i, hiV⟩ 0 :=
        fun heq ↦ by have := hinj 3 0 heq; simp at this
      have hne1 : chainVal (spongePerm t₀ π) (P u) (starts u) e ⟨i, hiV⟩ 3 ≠
          chainVal (spongePerm t₀ π) (P u) (starts u) e ⟨i, hiV⟩ 1 :=
        fun heq ↦ by have := hinj 3 1 heq; simp at this
      have hne2 : chainVal (spongePerm t₀ π) (P u) (starts u) e ⟨i, hiV⟩ 3 ≠
          chainVal (spongePerm t₀ π) (P u) (starts u) e ⟨i, hiV⟩ 2 :=
        fun heq ↦ by have := hinj 3 2 heq; simp at this
      simp [hne0, hne1, hne2]

/-! ### Bounding `¬DistinctChains` over uniform `t` -/

section DistinctChainsBound

private theorem card_preimage_finset_le_poly {X' Y' : Type} [Fintype X'] [DecidableEq X']
    [DecidableEq Y'] (f : X' → Y') (avoid : Finset Y') (F : ℕ)
    (hF : ∀ y, (Finset.univ.filter fun x : X' ↦ f x = y).card ≤ F) :
    (Finset.univ.filter fun x : X' ↦ f x ∈ avoid).card ≤ avoid.card * F := by
  have hsub : (Finset.univ.filter fun x : X' ↦ f x ∈ avoid) ⊆
      avoid.biUnion fun y ↦ Finset.univ.filter fun x : X' ↦ f x = y := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hx ⊢
    exact ⟨f x, hx, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum fun y _ ↦ hF y).trans (by simp)))

/-- Splitting `ConsistentT X Z W` by `t.val.1 z` when `W.1 z = none`. -/
private theorem avg_consistentT_splitH {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Nonempty X]
    [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z]
    (W : Hw X Z) {z : Z} (hz : W.1 z = none) (F : Triple X Z → ℝ≥0∞) :
    avg (fun t : ConsistentT X Z W ↦ F t.val) =
      avg (fun y : X ↦ avg (fun t : ConsistentT X Z (Function.update W.1 z (some y), W.2.1, W.2.2) ↦ F t.val)) := by
  classical
  let Wh (y : X) : Hw X Z := (Function.update W.1 z (some y), W.2.1, W.2.2)
  let e : ConsistentT X Z W ≃ Σ y : X, ConsistentT X Z (Wh y) :=
    { toFun := fun t ↦
        ⟨t.1.val z, (⟨t.1.val, fun a v hv ↦ by
          dsimp only [Wh] at hv
          by_cases haz : a = z
          · subst haz; simp only [Function.update_self, Option.some.injEq] at hv; exact hv
          · rw [Function.update_of_ne haz] at hv; exact t.1.property a v hv⟩, t.2.1, t.2.2)⟩
      invFun := fun ⟨y, t⟩ ↦
        (⟨t.1.val, fun a v hv ↦ by
          have hne : a ≠ z := fun h ↦ by subst h; simp [hz] at hv
          exact t.1.property a v (by dsimp only [Wh]; rw [Function.update_of_ne hne]; exact hv)⟩, t.2.1, t.2.2)
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨y, ⟨⟨h, hh⟩, k, k'⟩⟩ ↦ by
        have hhz : h z = y := hh z y (by dsimp only [Wh]; rw [Function.update_self])
        subst hhz; rfl }
  have hcard_y (y : X) : Fintype.card (ConsistentT X Z (Wh y)) * Fintype.card X =
      Fintype.card (ConsistentT X Z W) := by
    have h1 := card_consistentT_mul W
    have h2 := card_consistentT_mul (Wh y)
    have hdh : domCard (Function.update W.1 z (some y)) = domCard W.1 + 1 := by
      unfold domCard
      have hsub : (Finset.univ.filter fun a : Z ↦ (Function.update W.1 z (some y) a).isSome) =
          insert z (Finset.univ.filter fun a : Z ↦ (W.1 a).isSome) := by
        ext a; by_cases haz : a = z
        · subst haz; simp
        · simp [haz]
      have hnot : z ∉ Finset.univ.filter fun a : Z ↦ (W.1 a).isSome := by simp [hz]
      rw [hsub, Finset.card_insert_of_notMem hnot]
    simp only [Wh] at h2
    rw [hdh, pow_succ] at h2
    have hpos : 0 < Fintype.card X ^ domCard W.1 * Fintype.card Z ^ domCard W.2.1 *
        Fintype.card Z ^ domCard W.2.2 := by positivity
    nlinarith
  have hsum : (∑ t : ConsistentT X Z W, F t.val) =
      ∑ y : X, ∑ t : ConsistentT X Z (Wh y), F t.val := by
    rw [Fintype.sum_equiv e (fun t ↦ F t.val) (fun s : Σ y : X, ConsistentT X Z (Wh y) ↦ F s.2.val)
      (fun _ ↦ rfl), Fintype.sum_sigma]
  unfold avg
  rw [hsum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← mul_assoc]
  congr 1
  have hc : (Fintype.card (ConsistentT X Z W) : ℝ≥0∞) =
      (Fintype.card X : ℝ≥0∞) * (Fintype.card (ConsistentT X Z (Wh y)) : ℝ≥0∞) := by
    rw [← hcard_y y, Nat.cast_mul, mul_comm]
  rw [hc, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _))]

private theorem injective_fin4_of_ne {α : Type} {f : Fin 4 → α}
    (h10 : f 1 ≠ f 0) (h20 : f 2 ≠ f 0) (h21 : f 2 ≠ f 1)
    (h30 : f 3 ≠ f 0) (h31 : f 3 ≠ f 1) (h32 : f 3 ≠ f 2) : Function.Injective f := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first
    | rfl | exact absurd hab h10 | exact absurd hab.symm h10
    | exact absurd hab h20 | exact absurd hab.symm h20
    | exact absurd hab h21 | exact absurd hab.symm h21
    | exact absurd hab h30 | exact absurd hab.symm h30
    | exact absurd hab h31 | exact absurd hab.symm h31
    | exact absurd hab h32 | exact absurd hab.symm h32

/-- Polymorphic probability over uniform `t : ConsistentT X Z W` that a single fresh 1-block sponge
hash hits a finite set `avoid` (or breaks `Good7`), starting from `Good7 π W.toDbs` and
`hwGrade W ≤ N`. -/
private theorem stepLoss_singleBlock_hit_or_bad_poly {X Z Y : Type}
    [Fintype X] [DecidableEq X] [AddCommGroup X] [Nonempty X]
    [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z]
    [DecidableEq Y]
    {π : Equiv.Perm (X × Z)} (hπ : PermGood π 18) (hS : SparseLines π)
    (out : X → Y) {Fb : ℕ}
    (hF : ∀ p1 y, (Finset.univ.filter fun h : X ↦ out (p1 + h) = y).card ≤ Fb)
    (b : X) (avoid : Finset Y) (N : ℕ) (W : Hw X Z) (hN : hwGrade W ≤ N)
    (hG : Good7 π W.toDbs) (hb : W.2.1 b = none) :
    avg (fun t : ConsistentT X Z W ↦
      flag (¬Good7 π ((HwRun.step π (0, 0) b).run t.val W).1.toDbs ∨
        out ((HwRun.step π (0, 0) b).run t.val W).2.1 ∈ avoid)) ≤
      ((2 * crossBound (N + 1) : ℕ) : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ +
        (avoid.card : ℝ≥0∞) * (Fb : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ := by
  classical
  have hdb : dbGrade W ≤ N := hwGrade_eq_dbGrade W ▸ hN
  have hh_le : W.toDbs.h.size ≤ N := by simp only [dbGrade, max_le_iff] at hdb; exact hdb.1
  have hk_le : W.toDbs.k.size ≤ N := by simp only [dbGrade, max_le_iff] at hdb; exact hdb.2.1
  have hk'_le : W.toDbs.k'.size ≤ N := by simp only [dbGrade, max_le_iff] at hdb; exact hdb.2.2
  have hstep_run (t : Triple X Z) :
      ((HwRun.step π (0, 0) b).run t W) =
        let y := t.2.1 b
        let p := π (b, y)
        let y' := t.2.2 p.1
        let z := p.2 + y'
        let h := t.1 z
        ((Function.update W.1 z (some h),
          Function.update W.2.1 b (some y),
          Function.update W.2.2 p.1 (some y')),
         (p.1 + h, z)) := by
    simp [HwRun.step, addSpongeStepHw]
  rw [avg_consistentT_splitK W hb (fun t ↦
    flag (¬Good7 π ((HwRun.step π (0, 0) b).run t W).1.toDbs ∨
      out ((HwRun.step π (0, 0) b).run t W).2.1 ∈ avoid))]
  have hperY (y : Z) :
      avg (fun t : ConsistentT X Z (W.1, Function.update W.2.1 b (some y), W.2.2) ↦
        flag (¬Good7 π ((HwRun.step π (0, 0) b).run t.val W).1.toDbs ∨
          out ((HwRun.step π (0, 0) b).run t.val W).2.1 ∈ avoid)) ≤
        flag (y ∈ crossK π W.toDbs b) +
        (((crossBound (N + 1) : ℕ) : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ +
          (avoid.card : ℝ≥0∞) * (Fb : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹) := by
    by_cases hy : y ∈ crossK π W.toDbs b
    · rw [flag_true hy]
      exact ((avg_mono fun _ ↦ flag_le_one _).trans (by rw [avg_const])).trans le_self_add
    · rw [flag_false hy, zero_add]
      let W₁ : Hw X Z := (W.1, Function.update W.2.1 b (some y), W.2.2)
      have hG₁ : Good7 π W₁.toDbs := good7_update_k hG hb hy
      let p := π (b, y)
      have hp1_none : W₁.2.2 p.1 = none := by
        by_contra hne
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hne
        have hmem : y ∈ crossK π W.toDbs b := by
          refine Finset.mem_biUnion.2 ⟨0, mem_tail7Finset.2 ⟨[], tail7_nil⟩,
            Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2
              ⟨p.1, mem_domK'_of_eq hv, Finset.mem_filter.2 ⟨Finset.mem_univ y, by simp [p]⟩⟩))⟩
        exact hy hmem
      have h1k : W₁.toDbs.k.size ≤ N + 1 := by
        change Database.size (Function.update W.2.1 b (some y)) ≤ N + 1
        rw [← domCard_eq_size]
        exact (domCard_update_le W.2.1 b y).trans (by rw [domCard_eq_size]; exact Nat.add_le_add_right hk_le 1)
      have h1h : W₁.toDbs.h.size ≤ N + 1 := hh_le.trans (Nat.le_succ N)
      have h1k' : W₁.toDbs.k'.size ≤ N + 1 := hk'_le.trans (Nat.le_succ N)
      rw [avg_consistentT_splitK' W₁ hp1_none (fun t ↦
        flag (¬Good7 π ((HwRun.step π (0, 0) b).run t W).1.toDbs ∨
          out ((HwRun.step π (0, 0) b).run t W).2.1 ∈ avoid))]
      have hperY' (y' : Z) :
          avg (fun t : ConsistentT X Z (W₁.1, W₁.2.1, Function.update W₁.2.2 p.1 (some y')) ↦
            flag (¬Good7 π ((HwRun.step π (0, 0) b).run t.val W).1.toDbs ∨
              out ((HwRun.step π (0, 0) b).run t.val W).2.1 ∈ avoid)) ≤
            flag (y' ∈ crossK' π W₁.toDbs p.1) +
            (avoid.card : ℝ≥0∞) * (Fb : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ := by
        by_cases hy' : y' ∈ crossK' π W₁.toDbs p.1
        · rw [flag_true hy']
          exact ((avg_mono fun _ ↦ flag_le_one _).trans (by rw [avg_const])).trans le_self_add
        · rw [flag_false hy', zero_add]
          let W₂ : Hw X Z := (W₁.1, W₁.2.1, Function.update W₁.2.2 p.1 (some y'))
          have hip : p ∈ IP7 π W₁.toDbs :=
            ⟨[], 0, b, y, .nil, by simp, by simp [W₁, DbReg.toDbs], by simp [p]⟩
          have hex : ∃ ζ, (p.1, ζ) ∈ IP7 π W₁.toDbs := ⟨p.2, hip⟩
          have hch : hex.choose = p.2 := by
            have hEq := hG₁.2 _ hex.choose_spec _ hip rfl
            exact (Prod.mk.inj hEq).2
          have hy'at : y' ∉ crossAt π W₁.toDbs p.1 p.2 := by
            unfold crossK' at hy'
            rw [dite_eq_left hex, hch] at hy'
            exact hy'
          have hG₂ : Good7 π W₂.toDbs :=
            good7_update_k' hG₁ hp1_none .nil (by simp)
              (show W₁.toDbs.k b = some y by simp [W₁, DbReg.toDbs])
              (by simp [p]) hy'at
          let z := p.2 + y'
          have hz_none : W₂.1 z = none := (not_mem_crossAt hy'at).2.1
          rw [avg_consistentT_splitH W₂ hz_none (fun t ↦
            flag (¬Good7 π ((HwRun.step π (0, 0) b).run t W).1.toDbs ∨
              out ((HwRun.step π (0, 0) b).run t W).2.1 ∈ avoid))]
          have hperH (h : X) :
              avg (fun t : ConsistentT X Z (Function.update W₂.1 z (some h), W₂.2.1, W₂.2.2) ↦
                flag (¬Good7 π ((HwRun.step π (0, 0) b).run t.val W).1.toDbs ∨
                  out ((HwRun.step π (0, 0) b).run t.val W).2.1 ∈ avoid)) =
                flag (out (p.1 + h) ∈ avoid) := by
            have hcongr (t : ConsistentT X Z (Function.update W₂.1 z (some h), W₂.2.1, W₂.2.2)) :
                flag (¬Good7 π ((HwRun.step π (0, 0) b).run t.val W).1.toDbs ∨
                  out ((HwRun.step π (0, 0) b).run t.val W).2.1 ∈ avoid) =
                flag (out (p.1 + h) ∈ avoid) := by
              have hcons := (consistent_iff_forall _ _).1 t.consistent
              have htk : t.val.2.1 b = y := hcons.2.1 b y (by simp [W₂, W₁])
              have htk' : t.val.2.2 p.1 = y' := hcons.2.2 p.1 y' (by simp [W₂])
              have hth : t.val.1 z = h := hcons.1 z h (Function.update_self z (some h) W₂.1)
              have hrun := hstep_run t.val
              have hG3 : Good7 π (DbReg.toDbs (Function.update W.1 z (some h),
                  Function.update W.2.1 b (some y),
                  Function.update W.2.2 p.1 (some y'))) := by
                have hEq : DbReg.toDbs (Function.update W.1 z (some h),
                    Function.update W.2.1 b (some y),
                    Function.update W.2.2 p.1 (some y')) =
                    { W₂.toDbs with h := Function.update W₂.toDbs.h z (some h) } := rfl
                rw [hEq, good7_update_h_iff]
                exact hG₂
              have hrun' : (HwRun.step π (0, 0) b).run t.val W =
                  ((Function.update W.1 z (some h),
                    Function.update W.2.1 b (some y),
                    Function.update W.2.2 p.1 (some y')), p.1 + h, z) := by
                dsimp only at hrun
                rw [htk] at hrun
                change _ = ((Function.update W.1 (p.2 + t.val.2.2 p.1) (some (t.val.1 (p.2 + t.val.2.2 p.1))),
                  Function.update W.2.1 b (some y), Function.update W.2.2 p.1 (some (t.val.2.2 p.1))),
                  p.1 + t.val.1 (p.2 + t.val.2.2 p.1), p.2 + t.val.2.2 p.1) at hrun
                rw [htk'] at hrun
                change _ = ((Function.update W.1 z (some (t.val.1 z)),
                  Function.update W.2.1 b (some y), Function.update W.2.2 p.1 (some y')),
                  p.1 + t.val.1 z, z) at hrun
                rwa [hth] at hrun
              rw [hrun']
              simp [hG3]
            rw [avg_congr hcongr, avg_const]
          rw [avg_congr hperH]
          have hcard : (Finset.univ.filter fun h : X ↦ out (p.1 + h) ∈ avoid).card ≤ avoid.card * Fb :=
            card_preimage_finset_le_poly (fun h : X ↦ out (p.1 + h)) avoid Fb (fun w ↦ hF p.1 w)
          refine (avg_flag_le_of_card_filter_le hcard).trans ?_
          rw [Nat.cast_mul]
      refine (avg_mono hperY').trans ?_
      rw [avg_add, avg_const]
      refine add_le_add ?_ le_rfl
      have hcardK' : (Finset.univ.filter fun y' : Z ↦ y' ∈ crossK' π W₁.toDbs p.1).card ≤
          crossBound (N + 1) :=
        card_le_crossBound_updateK' hG₁ hπ hS h1h h1k h1k' fun _ h ↦ h
      exact avg_flag_le_of_card_filter_le hcardK'
  refine (avg_mono hperY).trans ?_
  rw [avg_add, avg_const]
  have hcardK : (Finset.univ.filter fun y : Z ↦ y ∈ crossK π W.toDbs b).card ≤
      crossBound (N + 1) :=
    (card_le_crossBound_updateK hG hπ hS hk_le hk'_le fun _ h ↦ h).trans (crossBound_mono (Nat.le_succ N))
  have hK := avg_flag_le_of_card_filter_le hcardK
  refine (add_le_add hK le_rfl).trans ?_
  rw [← add_assoc, ← add_mul, ← two_mul]
  push_cast; exact le_rfl

/-- Polymorphic 3-step chain distinctness bound over uniform `t : Triple X Z`. -/
private theorem avg_not_injective_threeSteps_poly {X Z Y : Type}
    [Fintype X] [DecidableEq X] [AddCommGroup X] [Nonempty X]
    [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z]
    [DecidableEq Y]
    {π : Equiv.Perm (X × Z)} (hπ : PermGood π 18) (hS : SparseLines π)
    (out : X → Y) {Fb : ℕ}
    (hF : ∀ p1 y, (Finset.univ.filter fun h : X ↦ out (p1 + h) = y).card ≤ Fb)
    (s0 : Y) (b0 : X) (mk1 mk2 : Y → X)
    (h10 : ∀ w, mk1 w ≠ b0) (h20 : ∀ w, mk2 w ≠ b0) (h21 : ∀ w₁ w₂, mk2 w₂ ≠ mk1 w₁)
    (f : Triple X Z → Fin 4 → Y)
    (hf0 : ∀ t, f t 0 = s0)
    (hf1 : ∀ t, f t 1 = out (spongeHash (spongePerm t π) [b0]))
    (hf2 : ∀ t, f t 2 = out (spongeHash (spongePerm t π) [mk1 (f t 1)]))
    (hf3 : ∀ t, f t 3 = out (spongeHash (spongePerm t π) [mk2 (f t 2)])) :
    avg (fun t : Triple X Z ↦ flag (¬Function.Injective (f t))) ≤
      (6 : ℝ≥0∞) * ((Fb : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹) +
        ((6 * crossBound 3 : ℕ) : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ := by
  classical
  let r0 : HwRun π (X × Z) 1 := HwRun.step π (0, 0) b0
  have hr0_val (t : Triple X Z) (W : Hw X Z) : out (r0.run t W).2.1 = f t 1 := by
    rw [hf1]; rfl
  rw [HwRun.avg_eq_sum_range r0]
  have hsum_le : ∀ W0 ∈ Finset.univ.image (fun t ↦ (r0.run t (hwEmpty X Z)).1),
      avg (fun t : ConsistentT X Z W0 ↦ flag (¬Function.Injective (f t.val))) ≤
      flag (¬Good7 π W0.toDbs ∨ ∃ t₀, (r0.run t₀ (hwEmpty X Z)).1 = W0 ∧
        out (r0.run t₀ (hwEmpty X Z)).2.1 ∈ ({s0} : Finset Y)) +
      (((4 * crossBound 3 : ℕ) : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ +
        (5 : ℝ≥0∞) * ((Fb : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹)) := by
    intro W0 hW0
    obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp hW0
    let w1 := out (r0.run t₀ (hwEmpty X Z)).2.1
    by_cases hbad0 : ¬Good7 π (r0.run t₀ (hwEmpty X Z)).1.toDbs ∨ w1 ∈ ({s0} : Finset Y)
    · have hex : ¬Good7 π (r0.run t₀ (hwEmpty X Z)).1.toDbs ∨
          ∃ t₁, (r0.run t₁ (hwEmpty X Z)).1 = (r0.run t₀ (hwEmpty X Z)).1 ∧
          out (r0.run t₁ (hwEmpty X Z)).2.1 ∈ ({s0} : Finset Y) :=
        hbad0.elim Or.inl fun h ↦ Or.inr ⟨t₀, rfl, h⟩
      rw [flag_true hex]
      exact ((avg_mono fun _ ↦ flag_le_one _).trans (by rw [avg_const])).trans le_self_add
    · push Not at hbad0
      obtain ⟨hG0, hw1_ne0⟩ := hbad0
      refine le_trans ?_ le_add_self
      set W0 := (r0.run t₀ (hwEmpty X Z)).1
      have hG0_le : hwGrade W0 ≤ 1 := by
        simpa [hwGrade_empty] using hwGrade_run_le r0 t₀ (hwEmpty X Z)
      let b1 := mk1 w1
      have hb1_none : W0.2.1 b1 = none := by
        simp [W0, r0, b1, HwRun.step, addSpongeStepHw, hwEmpty, Database.empty,
          Function.update_of_ne (h10 w1)]
      let r1 : HwRun π (X × Z) 1 := HwRun.step π (0, 0) b1
      rw [HwRun.avg_consistent_split r1 W0 (fun t ↦ flag (¬Function.Injective (f t)))]
      have hW0_c1 (t : ConsistentT X Z W0) : f t.val 1 = w1 := by
        have hsc := r0.selfCont t₀ t.val (hwEmpty X Z)
          (by simp [Consistent, overwrite, hwEmpty]) t.consistent
        rw [← hr0_val t.val (hwEmpty X Z), hsc]
      have hstep1 : ∀ W1 ∈ Finset.univ.image (fun t : ConsistentT X Z W0 ↦ (r1.run t.val W0).1),
          avg (fun t : ConsistentT X Z W1 ↦ flag (¬Function.Injective (f t.val))) ≤
          flag (¬Good7 π W1.toDbs ∨ ∃ t₁ : ConsistentT X Z W0,
            (r1.run t₁.val W0).1 = W1 ∧ out (r1.run t₁.val W0).2.1 ∈ ({s0, w1} : Finset Y)) +
          (((2 * crossBound 3 : ℕ) : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ +
            (3 : ℝ≥0∞) * ((Fb : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹)) := by
        intro W1 hW1
        obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hW1
        let w2 := out (r1.run t₁.val W0).2.1
        by_cases hbad1 : ¬Good7 π (r1.run t₁.val W0).1.toDbs ∨ w2 ∈ ({s0, w1} : Finset Y)
        · have hex : ¬Good7 π (r1.run t₁.val W0).1.toDbs ∨
              ∃ t₁' : ConsistentT X Z W0,
                (r1.run t₁'.val W0).1 = (r1.run t₁.val W0).1 ∧
                out (r1.run t₁'.val W0).2.1 ∈ ({s0, w1} : Finset Y) :=
            hbad1.elim Or.inl fun h ↦ Or.inr ⟨t₁, rfl, h⟩
          rw [flag_true hex]
          exact ((avg_mono fun _ ↦ flag_le_one _).trans (by rw [avg_const])).trans le_self_add
        · push Not at hbad1
          obtain ⟨hG1, hw2_ne⟩ := hbad1
          refine le_trans ?_ le_add_self
          let W1 := (r1.run t₁.val W0).1
          have hG1_le : hwGrade W1 ≤ 2 :=
            (hwGrade_run_le r1 t₁.val W0).trans (Nat.add_le_add_right hG0_le 1)
          let b2 := mk2 w2
          have hb2_none : W1.2.1 b2 = none := by
            simp [W1, r1, W0, r0, b2, b1, HwRun.step, addSpongeStepHw, hwEmpty, Database.empty,
              Function.update_of_ne (h21 w1 w2), Function.update_of_ne (h20 w2)]
          have hmono01 : SubHw W0 W1 := r1.mono t₁.val W0 t₁.consistent
          have hstep2 := stepLoss_singleBlock_hit_or_bad_poly hπ hS out hF b2 ({s0, w1, w2} : Finset Y)
            2 W1 hG1_le hG1 hb2_none
          refine (avg_mono fun t : ConsistentT X Z W1 ↦ ?_).trans (hstep2.trans ?_)
          · apply flag_mono
            intro hnot
            right
            have hcW0 : Consistent W0 t.val := consistent_of_subHw hmono01 t.consistent
            have h1eq : f t.val 1 = w1 := hW0_c1 ((consistentTEquiv W0).symm ⟨t.val, hcW0⟩)
            have h2eq : f t.val 2 = w2 := by
              have hsc := r1.selfCont t₁.val t.val W0 t₁.consistent t.consistent
              have hval : out (r1.run t.val W0).2.1 = f t.val 2 := by
                rw [hf2, h1eq]; rfl
              rw [← hval, hsc]
            have h3eq : out ((HwRun.step π (0, 0) b2).run t.val W1).2.1 = f t.val 3 := by
              rw [hf3, h2eq]; rfl
            rw [h3eq]
            by_contra hnotin
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotin hw2_ne hw1_ne0
            apply hnot
            refine injective_fin4_of_ne (f := f t.val) ?_ ?_ ?_ ?_ ?_ ?_
            · rw [h1eq, hf0]; exact hw1_ne0
            · rw [h2eq, hf0]; exact hw2_ne.1
            · rw [h2eq, h1eq]; exact hw2_ne.2
            · rw [hf0]; exact hnotin.1
            · rw [h1eq]; exact hnotin.2.1
            · rw [h2eq]; exact hnotin.2.2
          · have hcard3 : ({s0, w1, w2} : Finset Y).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_insert_le _ _).trans (by simp)) 1)
            rw [mul_assoc]
            have h3 : (({s0, w1, w2} : Finset Y).card : ℝ≥0∞) ≤ 3 := by exact_mod_cast hcard3
            gcongr
      calc ∑ W1 ∈ Finset.univ.image (fun t : ConsistentT X Z W0 ↦ (r1.run t.val W0).1),
              avg (fun t : ConsistentT X Z W0 ↦ flag ((r1.run t.val W0).1 = W1)) *
                avg (fun t : ConsistentT X Z W1 ↦ flag (¬Function.Injective (f t.val)))
          ≤ ∑ W1 ∈ Finset.univ.image (fun t : ConsistentT X Z W0 ↦ (r1.run t.val W0).1),
              avg (fun t : ConsistentT X Z W0 ↦ flag ((r1.run t.val W0).1 = W1)) *
                (flag (¬Good7 π W1.toDbs ∨ ∃ t₁ : ConsistentT X Z W0,
                    (r1.run t₁.val W0).1 = W1 ∧ out (r1.run t₁.val W0).2.1 ∈ ({s0, w1} : Finset Y)) +
                  (((2 * crossBound 3 : ℕ) : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ +
                    (3 : ℝ≥0∞) * ((Fb : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹))) :=
            Finset.sum_le_sum fun W1 hW1 ↦ mul_le_mul_right (hstep1 W1 hW1) _
        _ ≤ avg (fun t : ConsistentT X Z W0 ↦
              flag (¬Good7 π (r1.run t.val W0).1.toDbs ∨ out (r1.run t.val W0).2.1 ∈ ({s0, w1} : Finset Y))) +
            (((2 * crossBound 3 : ℕ) : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ +
              (3 : ℝ≥0∞) * ((Fb : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹)) := by
            rw [Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _, Finset.sum_add_distrib]
            refine add_le_add ?_ ?_
            · have hpart := HwRun.avg_consistent_split r1 W0 (fun t ↦
                flag (¬Good7 π (r1.run t W0).1.toDbs ∨ out (r1.run t W0).2.1 ∈ ({s0, w1} : Finset Y)))
              rw [hpart]
              refine (Finset.sum_congr rfl fun W1 hW1 ↦ ?_).le
              congr 1
              obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hW1
              have hcongr (t : ConsistentT X Z (r1.run t₁.val W0).1) :
                  flag (¬Good7 π (r1.run t.val W0).1.toDbs ∨ out (r1.run t.val W0).2.1 ∈ ({s0, w1} : Finset Y)) =
                  flag (¬Good7 π (r1.run t₁.val W0).1.toDbs ∨
                    ∃ t₁' : ConsistentT X Z W0, (r1.run t₁'.val W0).1 = (r1.run t₁.val W0).1 ∧
                      out (r1.run t₁'.val W0).2.1 ∈ ({s0, w1} : Finset Y)) := by
                have hsc := r1.selfCont t₁.val t.val W0 t₁.consistent t.consistent
                rw [hsc]
                have hiff : (¬Good7 π (r1.run t₁.val W0).1.toDbs ∨ out (r1.run t₁.val W0).2.1 ∈ ({s0, w1} : Finset Y)) ↔
                    (¬Good7 π (r1.run t₁.val W0).1.toDbs ∨
                      ∃ t₁' : ConsistentT X Z W0, (r1.run t₁'.val W0).1 = (r1.run t₁.val W0).1 ∧
                        out (r1.run t₁'.val W0).2.1 ∈ ({s0, w1} : Finset Y)) := by
                  constructor
                  · exact fun h ↦ h.elim Or.inl fun hm ↦ Or.inr ⟨t₁, rfl, hm⟩
                  · refine fun h ↦ h.elim Or.inl fun ⟨t₁', heq, hm⟩ ↦ Or.inr ?_
                    have hc1 : Consistent (r1.run t₁.val W0).1 t₁'.val := by
                      rw [← heq]; exact r1.cons t₁'.val W0 t₁'.consistent
                    have hsc' := r1.selfCont t₁.val t₁'.val W0 t₁.consistent hc1
                    rwa [hsc'] at hm
                by_cases hp : ¬Good7 π (r1.run t₁.val W0).1.toDbs ∨ out (r1.run t₁.val W0).2.1 ∈ ({s0, w1} : Finset Y)
                · rw [flag_true hp, flag_true (hiff.1 hp)]
                · rw [flag_false hp, flag_false (fun h ↦ hp (hiff.2 h))]
              rw [avg_congr hcongr, avg_const]
            · rw [← Finset.sum_mul]
              have hsum1 : (∑ W1 ∈ Finset.univ.image (fun t : ConsistentT X Z W0 ↦ (r1.run t.val W0).1),
                  avg (fun t : ConsistentT X Z W0 ↦ flag ((r1.run t.val W0).1 = W1))) = 1 := by
                rw [← avg_finset_sum]
                refine (avg_congr fun t ↦ ?_).trans (avg_const 1)
                rw [Finset.sum_eq_single (r1.run t.val W0).1
                  (fun W1 _ hne ↦ flag_false (Ne.symm hne))
                  (fun h ↦ absurd (Finset.mem_image_of_mem _ (Finset.mem_univ t)) h)]
                exact flag_true rfl
              rw [hsum1, one_mul]
        _ ≤ (((2 * crossBound 2 : ℕ) : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ +
              (({s0, w1} : Finset Y).card : ℝ≥0∞) * (Fb : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹) +
            (((2 * crossBound 3 : ℕ) : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ +
              (3 : ℝ≥0∞) * ((Fb : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹)) :=
            add_le_add (stepLoss_singleBlock_hit_or_bad_poly hπ hS out hF b1 {s0, w1} 1 W0 hG0_le hG0 hb1_none) le_rfl
        _ ≤ (((4 * crossBound 3 : ℕ) : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ +
              (5 : ℝ≥0∞) * ((Fb : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹)) := by
            have hcb : crossBound 2 ≤ crossBound 3 := crossBound_mono (by decide)
            have hcard2 : ({s0, w1} : Finset Y).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
            have h1 : ((2 * crossBound 2 : ℕ) : ℝ≥0∞) ≤ ((2 * crossBound 3 : ℕ) : ℝ≥0∞) := by
              exact_mod_cast Nat.mul_le_mul_left 2 hcb
            have h2 : (({s0, w1} : Finset Y).card : ℝ≥0∞) ≤ 2 := by exact_mod_cast hcard2
            rw [mul_assoc (({s0, w1} : Finset Y).card : ℝ≥0∞)]
            calc _ ≤ (((2 * crossBound 3 : ℕ) : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ +
                      2 * ((Fb : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹)) +
                    (((2 * crossBound 3 : ℕ) : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ +
                      3 * ((Fb : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹)) := by gcongr
              _ = _ := by
                  generalize (Fintype.card Z : ℝ≥0∞)⁻¹ = c1
                  generalize (Fb : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ = c2
                  push_cast; ring
  calc ∑ W0 ∈ Finset.univ.image (fun t ↦ (r0.run t (hwEmpty X Z)).1),
          avg (fun t ↦ flag ((r0.run t (hwEmpty X Z)).1 = W0)) *
            avg (fun t : ConsistentT X Z W0 ↦ flag (¬Function.Injective (f t.val)))
      ≤ ∑ W0 ∈ Finset.univ.image (fun t ↦ (r0.run t (hwEmpty X Z)).1),
          avg (fun t ↦ flag ((r0.run t (hwEmpty X Z)).1 = W0)) *
            (flag (¬Good7 π W0.toDbs ∨ ∃ t₀, (r0.run t₀ (hwEmpty X Z)).1 = W0 ∧
                out (r0.run t₀ (hwEmpty X Z)).2.1 ∈ ({s0} : Finset Y)) +
              (((4 * crossBound 3 : ℕ) : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ +
                (5 : ℝ≥0∞) * ((Fb : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹))) :=
        Finset.sum_le_sum fun W0 hW0 ↦ mul_le_mul_right (hsum_le W0 hW0) _
    _ ≤ avg (fun t : Triple X Z ↦
          flag (¬Good7 π (r0.run t (hwEmpty X Z)).1.toDbs ∨ out (r0.run t (hwEmpty X Z)).2.1 ∈ ({s0} : Finset Y))) +
        (((4 * crossBound 3 : ℕ) : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ +
          (5 : ℝ≥0∞) * ((Fb : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹)) := by
        rw [Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _, Finset.sum_add_distrib]
        refine add_le_add ?_ ?_
        · have hpart := HwRun.avg_eq_sum_range r0 (fun t ↦
            flag (¬Good7 π (r0.run t (hwEmpty X Z)).1.toDbs ∨ out (r0.run t (hwEmpty X Z)).2.1 ∈ ({s0} : Finset Y)))
          rw [hpart]
          refine (Finset.sum_congr rfl fun W0 hW0 ↦ ?_).le
          congr 1
          obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp hW0
          have hcongr (t : ConsistentT X Z (r0.run t₀ (hwEmpty X Z)).1) :
              flag (¬Good7 π (r0.run t.val (hwEmpty X Z)).1.toDbs ∨ out (r0.run t.val (hwEmpty X Z)).2.1 ∈ ({s0} : Finset Y)) =
              flag (¬Good7 π (r0.run t₀ (hwEmpty X Z)).1.toDbs ∨
                ∃ t₀', (r0.run t₀' (hwEmpty X Z)).1 = (r0.run t₀ (hwEmpty X Z)).1 ∧
                  out (r0.run t₀' (hwEmpty X Z)).2.1 ∈ ({s0} : Finset Y)) := by
            have hsc := r0.selfCont t₀ t.val (hwEmpty X Z) (by simp [Consistent, overwrite, hwEmpty]) t.consistent
            rw [hsc]
            have hiff : (¬Good7 π (r0.run t₀ (hwEmpty X Z)).1.toDbs ∨ out (r0.run t₀ (hwEmpty X Z)).2.1 ∈ ({s0} : Finset Y)) ↔
                (¬Good7 π (r0.run t₀ (hwEmpty X Z)).1.toDbs ∨
                  ∃ t₀', (r0.run t₀' (hwEmpty X Z)).1 = (r0.run t₀ (hwEmpty X Z)).1 ∧
                    out (r0.run t₀' (hwEmpty X Z)).2.1 ∈ ({s0} : Finset Y)) := by
              constructor
              · exact fun h ↦ h.elim Or.inl fun hm ↦ Or.inr ⟨t₀, rfl, hm⟩
              · refine fun h ↦ h.elim Or.inl fun ⟨t₀', heq, hm⟩ ↦ Or.inr ?_
                have hc0 : Consistent (r0.run t₀ (hwEmpty X Z)).1 t₀' := by
                  rw [← heq]; exact r0.cons t₀' _ (by simp [Consistent, overwrite, hwEmpty])
                have hsc' := r0.selfCont t₀ t₀' (hwEmpty X Z) (by simp [Consistent, overwrite, hwEmpty]) hc0
                rwa [hsc'] at hm
            by_cases hp : ¬Good7 π (r0.run t₀ (hwEmpty X Z)).1.toDbs ∨ out (r0.run t₀ (hwEmpty X Z)).2.1 ∈ ({s0} : Finset Y)
            · rw [flag_true hp, flag_true (hiff.1 hp)]
            · rw [flag_false hp, flag_false (fun h ↦ hp (hiff.2 h))]
          rw [avg_congr hcongr, avg_const]
        · rw [← Finset.sum_mul]
          have hsum1 : (∑ W0 ∈ Finset.univ.image (fun t ↦ (r0.run t (hwEmpty X Z)).1),
              avg (fun t ↦ flag ((r0.run t (hwEmpty X Z)).1 = W0))) = 1 := by
            rw [← avg_finset_sum]
            refine (avg_congr fun t ↦ ?_).trans (avg_const 1)
            rw [Finset.sum_eq_single (r0.run t (hwEmpty X Z)).1
              (fun W0 _ hne ↦ flag_false (Ne.symm hne))
              (fun h ↦ absurd (Finset.mem_image_of_mem _ (Finset.mem_univ t)) h)]
            exact flag_true rfl
          rw [hsum1, one_mul]
    _ ≤ (((2 * crossBound 1 : ℕ) : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ +
          (({s0} : Finset Y).card : ℝ≥0∞) * (Fb : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹) +
        (((4 * crossBound 3 : ℕ) : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ +
          (5 : ℝ≥0∞) * ((Fb : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹)) := by
        have hstep0 := stepLoss_singleBlock_hit_or_bad_poly hπ hS out hF b0 ({s0} : Finset Y) 0
          (hwEmpty X Z) (by rw [hwGrade_empty]) (good7_empty π) rfl
        let e : Triple X Z ≃ ConsistentT X Z (hwEmpty X Z) :=
          (Equiv.subtypeUnivEquiv fun t : Triple X Z ↦ by
            simp [Consistent, overwrite, hwEmpty]).symm.trans (consistentTEquiv (hwEmpty X Z)).symm
        have heq : avg (fun t : Triple X Z ↦
              flag (¬Good7 π (r0.run t (hwEmpty X Z)).1.toDbs ∨ out (r0.run t (hwEmpty X Z)).2.1 ∈ ({s0} : Finset Y))) =
            avg (fun t : ConsistentT X Z (hwEmpty X Z) ↦
              flag (¬Good7 π (r0.run t.val (hwEmpty X Z)).1.toDbs ∨ out (r0.run t.val (hwEmpty X Z)).2.1 ∈ ({s0} : Finset Y))) := by
          unfold avg; rw [Fintype.card_congr e]; congr 1
          exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
        rw [heq]
        exact add_le_add hstep0 le_rfl
    _ ≤ (6 : ℝ≥0∞) * ((Fb : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹) +
        ((6 * crossBound 3 : ℕ) : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ := by
        have hcb : crossBound 1 ≤ crossBound 3 := crossBound_mono (by decide)
        have h1 : ((2 * crossBound 1 : ℕ) : ℝ≥0∞) ≤ ((2 * crossBound 3 : ℕ) : ℝ≥0∞) := by
          exact_mod_cast Nat.mul_le_mul_left 2 hcb
        simp only [Finset.card_singleton, Nat.cast_one, one_mul]
        calc _ ≤ (((2 * crossBound 3 : ℕ) : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ +
                  (Fb : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹) +
                (((4 * crossBound 3 : ℕ) : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ +
                  (5 : ℝ≥0∞) * ((Fb : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹)) := by gcongr
          _ = _ := by
              generalize (Fintype.card Z : ℝ≥0∞)⁻¹ = c1
              generalize (Fb : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ = c2
              push_cast; ring

/-- For a single WOTS chain `(P, e, i, start)`, probability over uniform `t` that the 4 chain
values `0, 1, 2, 3` are not pairwise distinct is at most
`6 / 2^160 + 6 * crossBound 3 / 2^512`. -/
theorem avg_not_injective_singleChain {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    (hπ : PermGood π 18) (hS : SparseLines π) (P : Word) (starts : Idx → Fin V → Word)
    (e : Idx) (i : Fin V) :
    avg (fun t : Triple QuantumBridge.X QuantumBridge.Z ↦
      flag (¬Function.Injective fun a : Fin 4 ↦ chainVal (spongePerm t π) P starts e i a.val)) ≤
      (6 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ +
        ((6 * crossBound 3 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
  let mk (j : ℕ) (w : Word) : QuantumBridge.X :=
    (blocks (chainInput P e.val i.val j w.toList)).head (blocks_ne_nil _)
  have hblk (j : ℕ) (w : Word) : blocks (chainInput P e.val i.val j w.toList) = [mk j w] := by
    have hlen := blocks_chain_length P e.val i.val j (show w.toList.length = N from Vector.length_toList)
    rcases h : blocks (chainInput P e.val i.val j w.toList) with _ | ⟨x, xs⟩
    · rw [h] at hlen; simp at hlen
    · rw [h] at hlen; have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hnil; simp [mk, h]
  have hget41 (j : ℕ) (hj : j < 3) (w : Word) : (chainInput P e.val i.val j w.toList).getD 41 0 = j.toUInt8 := by
    unfold chainInput
    have hlenP : P.toList.length = 20 := Vector.length_toList
    have hlenW : w.toList.length = 20 := Vector.length_toList
    rw [List.append_assoc,
      List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_append, hlenP, Spec.Calls.adrs_length, hlenW]; decide),
      List.getElem_append_right (by omega),
      List.getElem_append_left (by rw [hlenP, Spec.Calls.adrs_length]; decide)]
    have hsub : 41 - P.toList.length = 21 := by omega
    simp only [hsub, adrs]
    have hlen18 : (be 1 0 ++ be 8 0 ++ be 1 CHAIN ++ be 4 e.val ++ be 4 i.val).length = 18 := by
      simp [Spec.Calls.be_length]
    rw [List.getElem_append_right (by omega)]
    have hsub2 : 21 - (be 1 0 ++ be 8 0 ++ be 1 CHAIN ++ be 4 e.val ++ be 4 i.val).length = 3 := by omega
    simp only [hsub2]
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl <;> rfl
  have hne_mk {j₁ j₂ : ℕ} (hj₁ : j₁ < 3) (hj₂ : j₂ < 3) (hneq : j₁ ≠ j₂) (w₁ w₂ : Word) :
      mk j₁ w₁ ≠ mk j₂ w₂ := by
    intro heq
    have h1 := blocks_injective_of_length_eq
      ((chainInput_length P e.val i.val j₁ Vector.length_toList).trans
        (chainInput_length P e.val i.val j₂ Vector.length_toList).symm)
      (by rw [hblk, hblk, heq])
    have hget := congrArg (fun l : Bytes ↦ l.getD 41 0) h1
    rw [hget41 j₁ hj₁ w₁, hget41 j₂ hj₂ w₂] at hget
    rcases show j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2 by omega with rfl | rfl | rfl <;>
    rcases show j₂ = 0 ∨ j₂ = 1 ∨ j₂ = 2 by omega with rfl | rfl | rfl <;>
      first | exact hneq rfl | exact absurd hget (by decide)
  have hpoly := avg_not_injective_threeSteps_poly hπ hS xmssOut (Fb := 2 ^ 928)
    (fun p1 w ↦ le_of_eq (card_preimage_h160 p1 w))
    (starts e i) (mk 0 (starts e i)) (mk 1) (mk 2)
    (fun w ↦ hne_mk (by omega) (by omega) (by omega) w (starts e i))
    (fun w ↦ hne_mk (by omega) (by omega) (by omega) w (starts e i))
    (fun w₁ w₂ ↦ hne_mk (by omega) (by omega) (by omega) w₂ w₁)
    (fun t a ↦ chainVal (spongePerm t π) P starts e i a.val)
    (fun _ ↦ rfl)
    (fun t ↦ by
      change chainVal (spongePerm t π) P starts e i 1 = _
      rw [chainVal_succ, chainVal_zero]; unfold chainStep H160 xmssOut; rw [hblk 0])
    (fun t ↦ by
      change chainVal (spongePerm t π) P starts e i 2 = _
      rw [chainVal_succ]; unfold chainStep H160 xmssOut; rw [hblk 1]; rfl)
    (fun t ↦ by
      change chainVal (spongePerm t π) P starts e i 3 = _
      rw [chainVal_succ]; unfold chainStep H160 xmssOut; rw [hblk 2]; rfl)
  refine hpoly.trans (le_of_eq ?_)
  rw [card_keccakRate, card_keccakCapacity, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  congr 1; congr 1
  rw [show (2 : ℝ≥0∞) ^ 1088 = 2 ^ 928 * 2 ^ 160 by rw [← pow_add],
    ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]

/-- Union bound over all `n * 2^H * V` WOTS chains: probability that `DistinctChains b` fails. -/
theorem avg_not_distinctChains_le (b : Fin (H + 1)) {n : ℕ}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    (hπ : PermGood π 18) (hS : SparseLines π) (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) :
    avg (fun t : Triple QuantumBridge.X QuantumBridge.Z ↦
      flag (¬DistinctChains b (spongePerm t π) P starts)) ≤
      ((n * 2 ^ H * V : ℕ) : ℝ≥0∞) *
        ((6 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ +
          ((6 * crossBound 3 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) := by
  classical
  have hpoint (t : Triple QuantumBridge.X QuantumBridge.Z) :
      flag (¬DistinctChains b (spongePerm t π) P starts) ≤
        ∑ p : Fin n × Idx × Fin V,
          flag (¬Function.Injective fun a : Fin 4 ↦ chainVal (spongePerm t π) (P p.1) (starts p.1) p.2.1 p.2.2 a.val) := by
    by_cases h : DistinctChains b (spongePerm t π) P starts
    · rw [flag_false (not_not.2 h)]; exact zero_le
    · rw [flag_true h]
      unfold DistinctChains at h
      push Not at h
      obtain ⟨u, e, _, i, a, c, hac, hne⟩ := h
      have hnot : ¬Function.Injective fun x : Fin 4 ↦ chainVal (spongePerm t π) (P u) (starts u) e i x.val :=
        fun hinj ↦ hne (hinj hac)
      rw [← flag_true hnot]
      exact Finset.single_le_sum (f := fun p : Fin n × Idx × Fin V ↦
        flag (¬Function.Injective fun a : Fin 4 ↦ chainVal (spongePerm t π) (P p.1) (starts p.1) p.2.1 p.2.2 a.val))
        (fun _ _ ↦ zero_le) (Finset.mem_univ (u, e, i))
  calc avg (fun t : Triple QuantumBridge.X QuantumBridge.Z ↦ flag (¬DistinctChains b (spongePerm t π) P starts))
      ≤ avg (fun t : Triple QuantumBridge.X QuantumBridge.Z ↦ ∑ p : Fin n × Idx × Fin V,
          flag (¬Function.Injective fun a : Fin 4 ↦ chainVal (spongePerm t π) (P p.1) (starts p.1) p.2.1 p.2.2 a.val)) :=
        avg_mono hpoint
    _ = ∑ p : Fin n × Idx × Fin V, avg (fun t : Triple QuantumBridge.X QuantumBridge.Z ↦
          flag (¬Function.Injective fun a : Fin 4 ↦ chainVal (spongePerm t π) (P p.1) (starts p.1) p.2.1 p.2.2 a.val)) :=
        avg_finset_sum _ _
    _ ≤ ∑ _p : Fin n × Idx × Fin V,
          ((6 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ + ((6 * crossBound 3 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) :=
        Finset.sum_le_sum fun p _ ↦ avg_not_injective_singleChain hπ hS (P p.1) (starts p.1) p.2.1 p.2.2
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring

end DistinctChainsBound

/-! ### The XMSS short target function `xmssTarget` -/

/-- The honest 13-block sponge tail of `WOTS_PK(P u, e, honestEnds)` under `spongePerm t₀ π`. -/
def honWotsPkTail {n : ℕ} (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word)
    (u : Fin n) (e : Idx) : List QuantumBridge.X :=
  let φ₀ := spongePerm t₀ π
  absorbTail φ₀ (blocks (wotsPkInput (P u) e.val (endsBytes fun i ↦ chainVal φ₀ (P u) (starts u) e i 3)))

theorem honWotsPkTail_length {n : ℕ} (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word)
    (u : Fin n) (e : Idx) :
    (honWotsPkTail t₀ π P starts u e).length = 13 := by
  unfold honWotsPkTail
  rw [length_absorbTail, blocks_wotsPk_length (P u) e.val (wordsBytes_length _)]

/-- Predicate recognizing a 1-block `TREE` input for `(P u, z+1, j, l, r)`. -/
def IsTreeBlock {n : ℕ} (P : Fin n → Word) (x : QuantumBridge.X)
    (u : Fin n) (z : Fin H) (j : Fin (2 ^ (H - (z.val + 1)))) (l r : Word) : Prop :=
  blocks (treeInput (P u) (z.val + 1) j.val (l.toList ++ r.toList)) = [x]

/-- Predicate recognizing a 1-block `CHAIN` input for `(P u, e, i, j, w)`. -/
def IsChainBlock {n : ℕ} (P : Fin n → Word) (x : QuantumBridge.X)
    (u : Fin n) (e : Idx) (i : Fin V) (j : Fin 3) (w : Word) : Prop :=
  blocks (chainInput (P u) e.val i.val j.val w.toList) = [x]

/-- Predicate recognizing a `WOTS_PK` entering block `x` for `(P u, e)`. -/
def IsWotsPkHead {n : ℕ} (P : Fin n → Word) (x : QuantumBridge.X)
    (u : Fin n) (e : Idx) : Prop :=
  ∃ ends : Fin V → Word,
    (blocks (wotsPkInput (P u) e.val (endsBytes ends))).head (blocks_ne_nil _) = x

/-- Helper: `be 4 a = be 4 b` for `a, b < 2^32` implies `a = b`. -/
private theorem be4_inj' {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : be 4 a = be 4 b) :
    a = b := by
  have hget : ∀ k < 4, (a / 256 ^ k) % 256 = (b / 256 ^ k) % 256 := fun k hk ↦ by
    have hi : 3 - k < (be 4 a).length := by rw [Spec.Calls.be_length]; omega
    have hj : 3 - k < (be 4 b).length := by rw [Spec.Calls.be_length]; omega
    have hidx : (be 4 a)[3 - k]'hi = (be 4 b)[3 - k]'hj := by simp [h]
    have hl : (be 4 a)[3 - k]'hi = (a / 256 ^ k).toUInt8 := by
      have : (List.range 4).reverse = [3, 2, 1, 0] := rfl
      simp only [be, this, List.getElem_map]
      rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl | rfl <;> rfl
    have hr : (be 4 b)[3 - k]'hj = (b / 256 ^ k).toUInt8 := by
      have : (List.range 4).reverse = [3, 2, 1, 0] := rfl
      simp only [be, this, List.getElem_map]
      rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl | rfl <;> rfl
    rw [hl, hr] at hidx
    have := congrArg UInt8.toNat hidx
    simpa [UInt8.toNat_ofNat] using this
  have h0 := hget 0 (by decide)
  have h1 := hget 1 (by decide)
  have h2 := hget 2 (by decide)
  have h3 := hget 3 (by decide)
  omega

private theorem adrs_getD_type' (t e i j : ℕ) : (adrs t e i j).getD 9 0 = t.toUInt8 := by
  unfold adrs
  have h1 : (be 1 0 ++ be 8 0).length = 9 := by simp [Spec.Calls.be_length]
  rw [show be 1 0 ++ be 8 0 ++ be 1 t ++ be 4 e ++ be 4 i ++ be 4 j =
      (be 1 0 ++ be 8 0) ++ (be 1 t ++ (be 4 e ++ be 4 i ++ be 4 j)) by simp [List.append_assoc],
    List.getD_eq_getElem _ _ (by simp [Spec.Calls.be_length]),
    List.getElem_append_right (by omega),
    List.getElem_append_left (by simp [h1, Spec.Calls.be_length])]
  simp [be]

private theorem byte_head_ge_136' {d : Bytes} (h : 136 ≤ d.length) (j : ℕ) (hj : j < 136) :
    byteOfRate ((blocks d).head (blocks_ne_nil d)) j hj = d.getD j 0 := by
  have heq : blocks d = blockOf (d.take 136) ::
      (blockBytes (d.length / 136 - 1) (d.drop 136)).map blockOf := by
    unfold blocks
    have hk : d.length / Keccak.rate = (d.length / 136 - 1) + 1 := by simp only [Keccak.rate]; omega
    rw [hk]; rfl
  have hhead : (blocks d).head (blocks_ne_nil d) = blockOf (d.take 136) := by
    simp only [heq, List.head_cons]
  rw [hhead, byteOfRate_blockOf, List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_take, List.getD_eq_getElem _ _ (by omega)]

private theorem adrs_inj {t₁ t₂ e₁ e₂ i₁ i₂ j₁ j₂ : ℕ}
    (he₁ : e₁ < 2 ^ 32) (he₂ : e₂ < 2 ^ 32) (hi₁ : i₁ < 2 ^ 32) (hi₂ : i₂ < 2 ^ 32)
    (hj₁ : j₁ < 2 ^ 32) (hj₂ : j₂ < 2 ^ 32) (ht₁ : t₁ < 256) (ht₂ : t₂ < 256)
    (h : adrs t₁ e₁ i₁ j₁ = adrs t₂ e₂ i₂ j₂) :
    t₁ = t₂ ∧ e₁ = e₂ ∧ i₁ = i₂ ∧ j₁ = j₂ := by
  have htype := congrArg (fun l : Bytes ↦ l.getD 9 0) h
  rw [adrs_getD_type', adrs_getD_type'] at htype
  have ht : t₁ = t₂ := by
    have := congrArg UInt8.toNat htype
    simpa [UInt8.toNat_ofNat', Nat.mod_eq_of_lt ht₁, Nat.mod_eq_of_lt ht₂] using this
  have hbe (off : ℕ) (a b : ℕ) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
      (heq : ((adrs t₁ e₁ i₁ j₁).drop off).take 4 = be 4 a)
      (heq' : ((adrs t₂ e₂ i₂ j₂).drop off).take 4 = be 4 b) : a = b :=
    be4_inj' ha hb (heq.symm.trans ((congrArg (fun l : Bytes ↦ (l.drop off).take 4) h).trans heq'))
  have hdrop10 (t e i j : ℕ) : ((adrs t e i j).drop 10).take 4 = be 4 e := by
    unfold adrs
    have h1 : (be 1 0 ++ be 8 0 ++ be 1 t).length = 10 := by simp [Spec.Calls.be_length]
    rw [show be 1 0 ++ be 8 0 ++ be 1 t ++ be 4 e ++ be 4 i ++ be 4 j =
        (be 1 0 ++ be 8 0 ++ be 1 t) ++ (be 4 e ++ (be 4 i ++ be 4 j)) by simp [List.append_assoc],
      List.drop_append_of_le_length (le_of_eq h1.symm), List.drop_of_length_le (le_of_eq h1),
      List.nil_append, List.take_append_of_le_length (by rw [Spec.Calls.be_length]),
      List.take_of_length_le (by rw [Spec.Calls.be_length])]
  have hdrop14 (t e i j : ℕ) : ((adrs t e i j).drop 14).take 4 = be 4 i := by
    unfold adrs
    have h1 : (be 1 0 ++ be 8 0 ++ be 1 t ++ be 4 e).length = 14 := by simp [Spec.Calls.be_length]
    rw [show be 1 0 ++ be 8 0 ++ be 1 t ++ be 4 e ++ be 4 i ++ be 4 j =
        (be 1 0 ++ be 8 0 ++ be 1 t ++ be 4 e) ++ (be 4 i ++ be 4 j) by simp [List.append_assoc],
      List.drop_append_of_le_length (le_of_eq h1.symm), List.drop_of_length_le (le_of_eq h1),
      List.nil_append, List.take_append_of_le_length (by rw [Spec.Calls.be_length]),
      List.take_of_length_le (by rw [Spec.Calls.be_length])]
  have hdrop18 (t e i j : ℕ) : ((adrs t e i j).drop 18).take 4 = be 4 j := by
    unfold adrs
    have h1 : (be 1 0 ++ be 8 0 ++ be 1 t ++ be 4 e ++ be 4 i).length = 18 := by simp [Spec.Calls.be_length]
    rw [List.drop_append_of_le_length (le_of_eq h1.symm), List.drop_of_length_le (le_of_eq h1),
      List.nil_append, List.take_of_length_le (by rw [Spec.Calls.be_length])]
  exact ⟨ht,
    hbe 10 e₁ e₂ he₁ he₂ (hdrop10 ..) (hdrop10 ..),
    hbe 14 i₁ i₂ hi₁ hi₂ (hdrop14 ..) (hdrop14 ..),
    hbe 18 j₁ j₂ hj₁ hj₂ (hdrop18 ..) (hdrop18 ..)⟩

private theorem isTreeBlock_inj {n : ℕ} {P : Fin n → Word} (hP : GoodP P) {x : QuantumBridge.X}
    {u₁ u₂ : Fin n} {z₁ z₂ : Fin H} {j₁ : Fin (2 ^ (H - (z₁.val + 1)))}
    {j₂ : Fin (2 ^ (H - (z₂.val + 1)))} {l₁ r₁ l₂ r₂ : Word}
    (h1 : IsTreeBlock P x u₁ z₁ j₁ l₁ r₁) (h2 : IsTreeBlock P x u₂ z₂ j₂ l₂ r₂) :
    u₁ = u₂ ∧ z₁ = z₂ ∧ j₁.val = j₂.val ∧ l₁ = l₂ ∧ r₁ = r₂ := by
  have heq := blocks_injective_of_length_eq
    (by rw [treeInput_length (P u₁) (z₁.val + 1) j₁.val (by simp [Vector.length_toList]; omega),
      treeInput_length (P u₂) (z₂.val + 1) j₂.val (by simp [Vector.length_toList]; omega)])
    (h1.trans h2.symm)
  unfold treeInput at heq
  have hlenP (u : Fin n) : (P u).toList.length = N := Vector.length_toList
  have hlenA (a b c d : ℕ) : (adrs a b c d).length = 22 := Spec.Calls.adrs_length a b c d
  have hPeq : (P u₁).toList = (P u₂).toList := by
    have := congrArg (fun l : Bytes ↦ l.take N) heq
    rw [List.append_assoc, List.append_assoc,
      List.take_append_of_le_length (by rw [hlenP]), List.take_of_length_le (by rw [hlenP]),
      List.take_append_of_le_length (by rw [hlenP]), List.take_of_length_le (by rw [hlenP])] at this
    exact this
  have hu : u₁ = u₂ := hP.1 (Vector.ext fun k hk ↦ by
    have := congrArg (fun l : Bytes ↦ l.getD k 0) hPeq
    rw [List.getD_eq_getElem _ _ (by rw [hlenP]; exact hk),
      List.getD_eq_getElem _ _ (by rw [hlenP]; exact hk),
      Vector.getElem_toList, Vector.getElem_toList] at this
    exact this)
  have hrest : adrs TREE 0 (z₁.val + 1) j₁.val ++ (l₁.toList ++ r₁.toList) =
      adrs TREE 0 (z₂.val + 1) j₂.val ++ (l₂.toList ++ r₂.toList) := by
    have := congrArg (fun l : Bytes ↦ l.drop N) heq
    rw [List.append_assoc, List.append_assoc,
      List.drop_append_of_le_length (by rw [hlenP]), List.drop_of_length_le (by rw [hlenP]),
      List.drop_append_of_le_length (by rw [hlenP]), List.drop_of_length_le (by rw [hlenP]),
      List.nil_append, List.nil_append] at this
    exact this
  have hadrs : adrs TREE 0 (z₁.val + 1) j₁.val = adrs TREE 0 (z₂.val + 1) j₂.val := by
    have := congrArg (fun l : Bytes ↦ l.take 22) hrest
    rw [List.take_append_of_le_length (by rw [hlenA]), List.take_of_length_le (by rw [hlenA]),
      List.take_append_of_le_length (by rw [hlenA]), List.take_of_length_le (by rw [hlenA])] at this
    exact this
  have hj1 : j₁.val < 2 ^ 32 := lt_of_lt_of_le j₁.isLt (Nat.pow_le_pow_right (by decide) (by simp [H]; omega))
  have hj2 : j₂.val < 2 ^ 32 := lt_of_lt_of_le j₂.isLt (Nat.pow_le_pow_right (by decide) (by simp [H]; omega))
  have ⟨_, _, hz, hj⟩ := adrs_inj (by decide) (by decide)
    (by have := z₁.isLt; simp [H] at this; omega) (by have := z₂.isLt; simp [H] at this; omega)
    hj1 hj2 (by decide) (by decide) hadrs
  have hlr : l₁.toList ++ r₁.toList = l₂.toList ++ r₂.toList := by
    have := congrArg (fun l : Bytes ↦ l.drop 22) hrest
    rw [List.drop_append_of_le_length (by rw [hlenA]), List.drop_of_length_le (by rw [hlenA]),
      List.drop_append_of_le_length (by rw [hlenA]), List.drop_of_length_le (by rw [hlenA]),
      List.nil_append, List.nil_append] at this
    exact this
  have hl : l₁ = l₂ := Vector.ext fun k hk ↦ by
    have := congrArg (fun l : Bytes ↦ l.getD k 0) hlr
    have hkl : k < l₁.toList.length := by rw [Vector.length_toList]; exact hk
    have hkl2 : k < l₂.toList.length := by rw [Vector.length_toList]; exact hk
    rw [List.getD_eq_getElem _ _ (by simp [Vector.length_toList]; omega),
      List.getD_eq_getElem _ _ (by simp [Vector.length_toList]; omega),
      List.getElem_append_left hkl, List.getElem_append_left hkl2,
      Vector.getElem_toList, Vector.getElem_toList] at this
    exact this
  have hr : r₁ = r₂ := Vector.ext fun k hk ↦ by
    have := congrArg (fun l : Bytes ↦ (l.drop N).getD k 0) hlr
    rw [List.drop_append_of_le_length (by rw [Vector.length_toList]),
      List.drop_of_length_le (by rw [Vector.length_toList]), List.nil_append,
      List.drop_append_of_le_length (by rw [Vector.length_toList]),
      List.drop_of_length_le (by rw [Vector.length_toList]), List.nil_append,
      List.getD_eq_getElem _ _ (by rw [Vector.length_toList]; exact hk),
      List.getD_eq_getElem _ _ (by rw [Vector.length_toList]; exact hk),
      Vector.getElem_toList, Vector.getElem_toList] at this
    exact this
  exact ⟨hu, Fin.ext (by omega), hj, hl, hr⟩

private theorem isChainBlock_inj {n : ℕ} {P : Fin n → Word} (hP : GoodP P) {x : QuantumBridge.X}
    {u₁ u₂ : Fin n} {e₁ e₂ : Idx} {i₁ i₂ : Fin V} {j₁ j₂ : Fin 3} {w₁ w₂ : Word}
    (h1 : IsChainBlock P x u₁ e₁ i₁ j₁ w₁) (h2 : IsChainBlock P x u₂ e₂ i₂ j₂ w₂) :
    u₁ = u₂ ∧ e₁ = e₂ ∧ i₁ = i₂ ∧ j₁ = j₂ ∧ w₁ = w₂ := by
  have heq := blocks_injective_of_length_eq
    (by rw [chainInput_length (P u₁) e₁.val i₁.val j₁.val Vector.length_toList,
      chainInput_length (P u₂) e₂.val i₂.val j₂.val Vector.length_toList])
    (h1.trans h2.symm)
  unfold chainInput at heq
  have hlenP (u : Fin n) : (P u).toList.length = N := Vector.length_toList
  have hlenA (a b c d : ℕ) : (adrs a b c d).length = 22 := Spec.Calls.adrs_length a b c d
  have hPeq : (P u₁).toList = (P u₂).toList := by
    have := congrArg (fun l : Bytes ↦ l.take N) heq
    rw [List.append_assoc, List.append_assoc,
      List.take_append_of_le_length (by rw [hlenP]), List.take_of_length_le (by rw [hlenP]),
      List.take_append_of_le_length (by rw [hlenP]), List.take_of_length_le (by rw [hlenP])] at this
    exact this
  have hu : u₁ = u₂ := hP.1 (Vector.ext fun k hk ↦ by
    have := congrArg (fun l : Bytes ↦ l.getD k 0) hPeq
    rw [List.getD_eq_getElem _ _ (by rw [hlenP]; exact hk),
      List.getD_eq_getElem _ _ (by rw [hlenP]; exact hk),
      Vector.getElem_toList, Vector.getElem_toList] at this
    exact this)
  have hrest : adrs CHAIN e₁.val i₁.val j₁.val ++ w₁.toList =
      adrs CHAIN e₂.val i₂.val j₂.val ++ w₂.toList := by
    have := congrArg (fun l : Bytes ↦ l.drop N) heq
    rw [List.append_assoc, List.append_assoc,
      List.drop_append_of_le_length (by rw [hlenP]), List.drop_of_length_le (by rw [hlenP]),
      List.drop_append_of_le_length (by rw [hlenP]), List.drop_of_length_le (by rw [hlenP]),
      List.nil_append, List.nil_append] at this
    exact this
  have hadrs : adrs CHAIN e₁.val i₁.val j₁.val = adrs CHAIN e₂.val i₂.val j₂.val := by
    have := congrArg (fun l : Bytes ↦ l.take 22) hrest
    rw [List.take_append_of_le_length (by rw [hlenA]), List.take_of_length_le (by rw [hlenA]),
      List.take_append_of_le_length (by rw [hlenA]), List.take_of_length_le (by rw [hlenA])] at this
    exact this
  have ⟨_, he, hi, hj⟩ := adrs_inj e₁.isLt e₂.isLt
    (by have := i₁.isLt; simp [V] at this; omega) (by have := i₂.isLt; simp [V] at this; omega)
    (by have := j₁.isLt; omega) (by have := j₂.isLt; omega) (by decide) (by decide) hadrs
  have hw : w₁ = w₂ := by
    have hwl : w₁.toList = w₂.toList := by
      have := congrArg (fun l : Bytes ↦ l.drop 22) hrest
      rw [List.drop_append_of_le_length (by rw [hlenA]), List.drop_of_length_le (by rw [hlenA]),
        List.drop_append_of_le_length (by rw [hlenA]), List.drop_of_length_le (by rw [hlenA]),
        List.nil_append, List.nil_append] at this
      exact this
    exact Vector.ext fun k hk ↦ by
      have := congrArg (fun l : Bytes ↦ l.getD k 0) hwl
      rw [List.getD_eq_getElem _ _ (by rw [Vector.length_toList]; exact hk),
        List.getD_eq_getElem _ _ (by rw [Vector.length_toList]; exact hk),
        Vector.getElem_toList, Vector.getElem_toList] at this
      exact this
  exact ⟨hu, Fin.ext he, Fin.ext hi, Fin.ext hj, hw⟩

private theorem isWotsPkHead_inj {n : ℕ} {P : Fin n → Word} (hP : GoodP P) {x : QuantumBridge.X}
    {u₁ u₂ : Fin n} {e₁ e₂ : Idx}
    (h1 : IsWotsPkHead P x u₁ e₁) (h2 : IsWotsPkHead P x u₂ e₂) :
    u₁ = u₂ ∧ e₁ = e₂ := by
  obtain ⟨ends₁, h1⟩ := h1
  obtain ⟨ends₂, h2⟩ := h2
  have hbyte (u : Fin n) (e : Idx) (ends : Fin V → Word) (k : ℕ) (hk : k < 42) :
      byteOfRate ((blocks (wotsPkInput (P u) e.val (endsBytes ends))).head (blocks_ne_nil _)) k (by omega) =
        (wotsPkInput (P u) e.val (endsBytes ends)).getD k 0 := by
    have hge : 136 ≤ (wotsPkInput (P u) e.val (endsBytes ends)).length := by
      rw [wotsPkInput_length (P u) e.val (wordsBytes_length _)]; decide
    exact byte_head_ge_136' hge k (by omega)
  have hPeq : P u₁ = P u₂ := Vector.ext fun k hk ↦ by
    have hb1 := hbyte u₁ e₁ ends₁ k (by simp [N] at hk; omega)
    have hb2 := hbyte u₂ e₂ ends₂ k (by simp [N] at hk; omega)
    rw [h1] at hb1; rw [h2] at hb2
    have h3 := hb1.symm.trans hb2
    unfold wotsPkInput at h3
    rw [List.append_assoc, List.append_assoc,
      List.getD_eq_getElem _ _ (by simp [Vector.length_toList]; omega),
      List.getD_eq_getElem _ _ (by simp [Vector.length_toList]; omega),
      List.getElem_append_left (by rw [Vector.length_toList]; exact hk),
      List.getElem_append_left (by rw [Vector.length_toList]; exact hk),
      Vector.getElem_toList, Vector.getElem_toList] at h3
    exact h3
  have hu : u₁ = u₂ := hP.1 hPeq
  have hbe : be 4 e₁.val = be 4 e₂.val := by
    apply List.ext_getElem (by rw [Spec.Calls.be_length, Spec.Calls.be_length])
    intro k hk₁ hk₂
    have hk4 : k < 4 := by rw [Spec.Calls.be_length] at hk₁; exact hk₁
    have hb1 := hbyte u₁ e₁ ends₁ (30 + k) (by omega)
    have hb2 := hbyte u₂ e₂ ends₂ (30 + k) (by omega)
    rw [h1] at hb1; rw [h2] at hb2
    have h3 := hb1.symm.trans hb2
    have hget30 (u : Fin n) (e : Idx) (ends : Fin V → Word) :
        (wotsPkInput (P u) e.val (endsBytes ends)).getD (30 + k) 0 = (be 4 e.val)[k]'(by rw [Spec.Calls.be_length]; exact hk4) := by
      have hget_adrs : (adrs WOTS_PK e.val 0 0).getD (10 + k) 0 = (be 4 e.val)[k]'(by rw [Spec.Calls.be_length]; exact hk4) := by
        unfold adrs
        have hlen10 : (be 1 0 ++ be 8 0 ++ be 1 WOTS_PK).length = 10 := by simp [Spec.Calls.be_length]
        have hlenBe : (be 4 e.val).length = 4 := Spec.Calls.be_length 4 e.val
        rw [show be 1 0 ++ be 8 0 ++ be 1 WOTS_PK ++ be 4 e.val ++ be 4 0 ++ be 4 0 =
            (be 1 0 ++ be 8 0 ++ be 1 WOTS_PK) ++ (be 4 e.val ++ (be 4 0 ++ be 4 0)) by simp [List.append_assoc],
          List.getD_eq_getElem _ _ (by simp [hlenBe, Spec.Calls.be_length]; omega),
          List.getElem_append_right (by omega),
          List.getElem_append_left (by omega)]
        congr 1; omega
      unfold wotsPkInput
      have hlenP : (P u).toList.length = N := Vector.length_toList
      have hlenA : (adrs WOTS_PK e.val 0 0).length = 22 := Spec.Calls.adrs_length WOTS_PK e.val 0 0
      rw [List.append_assoc,
        List.getD_eq_getElem _ _ (by simp [hlenA, wordsBytes_length, N, V]; omega),
        List.getElem_append_right (by rw [hlenP]; simp [N]; omega),
        List.getElem_append_left (by rw [hlenP, hlenA]; simp [N]; omega)]
      have hsub : 30 + k - (P u).toList.length = 10 + k := by rw [hlenP]; simp [N]; omega
      rw [← List.getD_eq_getElem _ 0 (by rw [hlenA]; omega), hsub]
      exact hget_adrs
    rw [hget30, hget30] at h3
    exact h3
  exact ⟨hu, Fin.ext (be4_inj' e₁.isLt e₂.isLt hbe)⟩

/-- **The XMSS short target function** (tail length `≤ 13`), parameterized by `(b, t₀, π, P, starts, surr, sm)`:
- `t = [x]` matching `TREE` at an active node with `(l, r) ≠ (honestL, honestR)`, OR at a surrogate
  node `IsSurrogateNode b (z+1) j` → `some (nodeVal b φ₀ (P u) (starts u) (surr u) (z+1) j)`.
- `t = [x]` matching `CHAIN` at an active leaf `e < 2^b` with `w ≠ honestW` → `some (chainVal ...)`.
- `t = [x]` matching `DIGITS` for a `.signed m₀ R₀ d₀ _` slot with `(m, R) ≠ (m₀, R₀)` → `some (wordOfDigits d₀)`.
- `t` of length 13 with `t[0]` matching `WOTS_PK(P u, e)` and either (`e < 2^b` and `t ≠ honWotsPkTail`)
  or (`b = 0 ∧ e = 1`, the level-0 surrogate) → `some (nodeVal b φ₀ (P u) (starts u) (surr u) 0 e)`. -/
noncomputable def xmssTarget (b : Fin (H + 1)) {n : ℕ} (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (sm : SlotMemo n) (t : List QuantumBridge.X) : Option Word := by
  classical
  let φ₀ := spongePerm t₀ π
  let roots : Fin n → Word := fun u ↦ rootVal b φ₀ (P u) (starts u) (surr u)
  exact
    if h1 : t.length = 1 then
      let x := t.head (List.ne_nil_of_length_pos (by omega))
      if hTree : ∃ (u : Fin n) (z : Fin H) (j : Fin (2 ^ (H - (z.val + 1)))) (l r : Word),
          IsTreeBlock P x u z j l r ∧
          ((IsActiveNode b (z.val + 1) j.val ∧
            (l, r) ≠ (nodeVal b φ₀ (P u) (starts u) (surr u) z.val (2 * j.val),
                      nodeVal b φ₀ (P u) (starts u) (surr u) z.val (2 * j.val + 1))) ∨
           IsSurrogateNode b (z.val + 1) j.val) then
        let u := hTree.choose
        let z := hTree.choose_spec.choose
        let j := hTree.choose_spec.choose_spec.choose
        some (nodeVal b φ₀ (P u) (starts u) (surr u) (z.val + 1) j.val)
      else if hChain : ∃ (u : Fin n) (e : Idx) (i : Fin V) (j : Fin 3) (w : Word),
          IsChainBlock P x u e i j w ∧ e.val < 2 ^ b.val ∧
          w ≠ chainVal φ₀ (P u) (starts u) e i j.val then
        let u := hChain.choose
        let e := hChain.choose_spec.choose
        let i := hChain.choose_spec.choose_spec.choose
        let j := hChain.choose_spec.choose_spec.choose_spec.choose
        some (chainVal φ₀ (P u) (starts u) e i (j.val + 1))
      else if hDig : ∃ (u : Fin n) (e : Idx) (m : Msg) (R : Word) (m₀ : Msg) (R₀ : Word)
          (d₀ : List ℕ) (reused : Bool),
          x = digitsBlock (P u) (roots u) e m R ∧
          sm (u, e) = .signed m₀ R₀ d₀ reused ∧
          (m, R) ≠ (m₀, R₀) then
        let d₀ := hDig.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
        some (wordOfDigits d₀)
      else none
    else if h13 : t.length = 13 then
      let x := t.head (List.ne_nil_of_length_pos (by omega))
      if hPk : ∃ (u : Fin n) (e : Idx),
          IsWotsPkHead P x u e ∧
          ((e.val < 2 ^ b.val ∧ t ≠ honWotsPkTail t₀ π P starts u e) ∨
           (b.val = 0 ∧ e.val = 1)) then
        let u := hPk.choose
        let e := hPk.choose_spec.choose
        some (nodeVal b φ₀ (P u) (starts u) (surr u) 0 e.val)
      else none
    else none

theorem xmssTarget_length_le {b : Fin (H + 1)} {n : ℕ} {t₀ : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {P : Fin n → Word} {starts : Fin n → Idx → Fin V → Word} {surr : Fin n → Fin H → Word}
    {sm : SlotMemo n} {t : List QuantumBridge.X} {y : Word}
    (h : xmssTarget b t₀ π P starts surr sm t = some y) : t.length ≤ 13 := by
  classical
  unfold xmssTarget at h
  by_cases h1 : t.length = 1
  · omega
  · rw [dite_eq_right h1] at h
    by_cases h13 : t.length = 13
    · omega
    · rw [dite_eq_right h13] at h; cases h

theorem xmssTarget_tree {b : Fin (H + 1)} {n : ℕ} {t₀ : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {P : Fin n → Word} (hP : GoodP P) {starts : Fin n → Idx → Fin V → Word} {surr : Fin n → Fin H → Word}
    (sm : SlotMemo n) {x : QuantumBridge.X} {u : Fin n} {z : Fin H}
    {j : Fin (2 ^ (H - (z.val + 1)))} {l r : Word}
    (hb : IsTreeBlock P x u z j l r)
    (ha : IsActiveNode b (z.val + 1) j.val)
    (hne : (l, r) ≠ (nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) z.val (2 * j.val),
                     nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) z.val (2 * j.val + 1))) :
    xmssTarget b t₀ π P starts surr sm [x] =
      some (nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) (z.val + 1) j.val) := by
  classical
  unfold xmssTarget
  rw [dite_eq_left (by simp)]
  have hex : ∃ (u' : Fin n) (z' : Fin H) (j' : Fin (2 ^ (H - (z'.val + 1)))) (l' r' : Word),
      IsTreeBlock P ([x].head (List.ne_nil_of_length_pos (by simp))) u' z' j' l' r' ∧
      ((IsActiveNode b (z'.val + 1) j'.val ∧
        (l', r') ≠ (nodeVal b (spongePerm t₀ π) (P u') (starts u') (surr u') z'.val (2 * j'.val),
                    nodeVal b (spongePerm t₀ π) (P u') (starts u') (surr u') z'.val (2 * j'.val + 1))) ∨
       IsSurrogateNode b (z'.val + 1) j'.val) :=
    ⟨u, z, j, l, r, hb, Or.inl ⟨ha, hne⟩⟩
  rw [dite_eq_left hex]
  obtain ⟨l', r', hb', _⟩ := hex.choose_spec.choose_spec.choose_spec
  obtain ⟨hu, hz, hj, _, _⟩ := isTreeBlock_inj hP hb' hb
  exact congrArg some (congr (congr (congr (congr (congrArg (nodeVal b (spongePerm t₀ π))
    (congrArg P hu)) (congrArg starts hu)) (congrArg surr hu)) (congrArg (·.val + 1) hz)) hj)

theorem xmssTarget_tree_surr {b : Fin (H + 1)} {n : ℕ} {t₀ : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {P : Fin n → Word} (hP : GoodP P) {starts : Fin n → Idx → Fin V → Word} {surr : Fin n → Fin H → Word}
    (sm : SlotMemo n) {x : QuantumBridge.X} {u : Fin n} {z : Fin H}
    {j : Fin (2 ^ (H - (z.val + 1)))} {l r : Word}
    (hb : IsTreeBlock P x u z j l r)
    (hs : IsSurrogateNode b (z.val + 1) j.val) :
    xmssTarget b t₀ π P starts surr sm [x] =
      some (surr u ⟨z.val + 1, hs.2.1⟩) := by
  classical
  unfold xmssTarget
  rw [dite_eq_left (by simp)]
  have hex : ∃ (u' : Fin n) (z' : Fin H) (j' : Fin (2 ^ (H - (z'.val + 1)))) (l' r' : Word),
      IsTreeBlock P ([x].head (List.ne_nil_of_length_pos (by simp))) u' z' j' l' r' ∧
      ((IsActiveNode b (z'.val + 1) j'.val ∧
        (l', r') ≠ (nodeVal b (spongePerm t₀ π) (P u') (starts u') (surr u') z'.val (2 * j'.val),
                    nodeVal b (spongePerm t₀ π) (P u') (starts u') (surr u') z'.val (2 * j'.val + 1))) ∨
       IsSurrogateNode b (z'.val + 1) j'.val) :=
    ⟨u, z, j, l, r, hb, Or.inr hs⟩
  rw [dite_eq_left hex]
  obtain ⟨l', r', hb', _⟩ := hex.choose_spec.choose_spec.choose_spec
  obtain ⟨hu, hz, hj, _, _⟩ := isTreeBlock_inj hP hb' hb
  have hnv : nodeVal b (spongePerm t₀ π) (P hex.choose) (starts hex.choose) (surr hex.choose)
      (hex.choose_spec.choose.val + 1) hex.choose_spec.choose_spec.choose.val =
      nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) (z.val + 1) j.val :=
    congr (congr (congr (congr (congrArg (nodeVal b (spongePerm t₀ π))
      (congrArg P hu)) (congrArg starts hu)) (congrArg surr hu)) (congrArg (·.val + 1) hz)) hj
  dsimp only
  obtain ⟨hbz, hzH, hj1⟩ := hs
  exact congrArg some ((hnv.trans (congrArg (nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) (z.val + 1)) hj1)).trans
    (nodeVal_surr (spongePerm t₀ π) (P u) (starts u) (surr u) hbz hzH))

theorem xmssTarget_chain {b : Fin (H + 1)} {n : ℕ} {t₀ : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {P : Fin n → Word} (hP : GoodP P) {starts : Fin n → Idx → Fin V → Word} {surr : Fin n → Fin H → Word}
    (sm : SlotMemo n) {x : QuantumBridge.X} {u : Fin n} {e : Idx} {i : Fin V} {j : Fin 3}
    {w : Word} (hb : IsChainBlock P x u e i j w) (he : e.val < 2 ^ b.val)
    (hne : w ≠ chainVal (spongePerm t₀ π) (P u) (starts u) e i j.val) :
    xmssTarget b t₀ π P starts surr sm [x] =
      some (chainVal (spongePerm t₀ π) (P u) (starts u) e i (j.val + 1)) := by
  classical
  unfold xmssTarget
  rw [dite_eq_left (by simp)]
  have hnoTree : ¬∃ (u' : Fin n) (z' : Fin H) (j' : Fin (2 ^ (H - (z'.val + 1)))) (l' r' : Word),
      IsTreeBlock P ([x].head (List.ne_nil_of_length_pos (by simp))) u' z' j' l' r' ∧
      ((IsActiveNode b (z'.val + 1) j'.val ∧
        (l', r') ≠ (nodeVal b (spongePerm t₀ π) (P u') (starts u') (surr u') z'.val (2 * j'.val),
                    nodeVal b (spongePerm t₀ π) (P u') (starts u') (surr u') z'.val (2 * j'.val + 1))) ∨
       IsSurrogateNode b (z'.val + 1) j'.val) := by
    rintro ⟨u', z', j', l', r', ht, _⟩
    have hlr : (l'.toList ++ r'.toList).length = 2 * N := by
      rw [List.length_append, Vector.length_toList, Vector.length_toList]; omega
    have hne_hd := chain_head_ne_tree_head (P u) (P u') e.val i.val j.val (z'.val + 1) j'.val
      (show w.toList.length = N from Vector.length_toList) hlr
    apply hne_hd
    have h1 : (blocks (chainInput (P u) e.val i.val j.val w.toList)).head (blocks_ne_nil _) = x := by
      simp [IsChainBlock] at hb; simp [hb]
    have h2 : (blocks (treeInput (P u') (z'.val + 1) j'.val (l'.toList ++ r'.toList))).head (blocks_ne_nil _) = x := by
      simp [IsTreeBlock] at ht; simp [ht]
    exact h1.trans h2.symm
  rw [dite_eq_right hnoTree]
  have hex : ∃ (u' : Fin n) (e' : Idx) (i' : Fin V) (j' : Fin 3) (w' : Word),
      IsChainBlock P ([x].head (List.ne_nil_of_length_pos (by simp))) u' e' i' j' w' ∧
      e'.val < 2 ^ b.val ∧
      w' ≠ chainVal (spongePerm t₀ π) (P u') (starts u') e' i' j'.val :=
    ⟨u, e, i, j, w, hb, he, hne⟩
  rw [dite_eq_left hex]
  obtain ⟨w', hb', _, _⟩ := hex.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨hu, he', hi, hj, _⟩ := isChainBlock_inj hP hb' hb
  exact congrArg some (congr (congr (congr (congr (congrArg (chainVal (spongePerm t₀ π)) (congrArg P hu))
    (congrArg starts hu)) he') hi) (congrArg (·.val + 1) hj))

theorem xmssTarget_digits {b : Fin (H + 1)} {n : ℕ} {t₀ : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {P : Fin n → Word} (hP : GoodP P) {starts : Fin n → Idx → Fin V → Word} {surr : Fin n → Fin H → Word}
    {sm : SlotMemo n} {u : Fin n} {e : Idx} {m m₀ : Msg} {R R₀ : Word} {d₀ : List ℕ}
    {reused : Bool}
    (hsm : sm (u, e) = .signed m₀ R₀ d₀ reused)
    (hne : (m, R) ≠ (m₀, R₀)) :
    let roots : Fin n → Word := fun u' ↦ rootVal b (spongePerm t₀ π) (P u') (starts u') (surr u')
    xmssTarget b t₀ π P starts surr sm [digitsBlock (P u) (roots u) e m R] = some (wordOfDigits d₀) := by
  classical
  intro roots
  let x := digitsBlock (P u) (roots u) e m R
  have hx_hd : (blocks (digitsInput R.toList (P u).toList (roots u).toList m.toList e.val)).head
      (blocks_ne_nil _) = x := by
    simp only [blocks_digitsInput_eq_singleton, List.head_cons, x]
  unfold xmssTarget
  rw [dite_eq_left (by simp)]
  have hnoTree : ¬∃ (u' : Fin n) (z' : Fin H) (j' : Fin (2 ^ (H - (z'.val + 1)))) (l' r' : Word),
      IsTreeBlock P ([x].head (List.ne_nil_of_length_pos (by simp))) u' z' j' l' r' ∧
      ((IsActiveNode b (z'.val + 1) j'.val ∧
        (l', r') ≠ (nodeVal b (spongePerm t₀ π) (P u') (starts u') (surr u') z'.val (2 * j'.val),
                    nodeVal b (spongePerm t₀ π) (P u') (starts u') (surr u') z'.val (2 * j'.val + 1))) ∨
       IsSurrogateNode b (z'.val + 1) j'.val) := by
    rintro ⟨u', z', j', l', r', ht, _⟩
    have hlr : (l'.toList ++ r'.toList).length = 2 * N := by
      rw [List.length_append, Vector.length_toList, Vector.length_toList]; omega
    apply tree_head_ne_digits_head (P u') (z'.val + 1) j'.val e.val hlr
      Vector.length_toList Vector.length_toList Vector.length_toList Vector.length_toList
    have h2 : (blocks (treeInput (P u') (z'.val + 1) j'.val (l'.toList ++ r'.toList))).head (blocks_ne_nil _) = x := by
      simp [IsTreeBlock] at ht; simp [ht]
    exact h2.trans hx_hd.symm
  have hnoChain : ¬∃ (u' : Fin n) (e' : Idx) (i' : Fin V) (j' : Fin 3) (w' : Word),
      IsChainBlock P ([x].head (List.ne_nil_of_length_pos (by simp))) u' e' i' j' w' ∧
      e'.val < 2 ^ b.val ∧
      w' ≠ chainVal (spongePerm t₀ π) (P u') (starts u') e' i' j'.val := by
    rintro ⟨u', e', i', j', w', hc, _, _⟩
    apply chain_head_ne_digits_head (P u') e'.val i'.val j'.val e.val
      Vector.length_toList Vector.length_toList Vector.length_toList Vector.length_toList Vector.length_toList
    have h2 : (blocks (chainInput (P u') e'.val i'.val j'.val w'.toList)).head (blocks_ne_nil _) = x := by
      simp [IsChainBlock] at hc; simp [hc]
    exact h2.trans hx_hd.symm
  rw [dite_eq_right hnoTree, dite_eq_right hnoChain]
  have hex : ∃ (u' : Fin n) (e' : Idx) (m' : Msg) (R' : Word) (m₀' : Msg) (R₀' : Word)
      (d₀' : List ℕ) (reused' : Bool),
      ([x].head (List.ne_nil_of_length_pos (by simp))) = digitsBlock (P u') (roots u') e' m' R' ∧
      sm (u', e') = .signed m₀' R₀' d₀' reused' ∧
      (m', R') ≠ (m₀', R₀') :=
    ⟨u, e, m, R, m₀, R₀, d₀, reused, rfl, hsm, hne⟩
  rw [dite_eq_left hex]
  obtain ⟨reused', hxe, hsm', _⟩ := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨hPu, _, he, _, _⟩ := digitsBlock_inj hxe
  have hu : u = hex.choose := hP.1 hPu
  dsimp only
  have hpair : (hex.choose, hex.choose_spec.choose) = (u, e) := Prod.ext hu.symm he.symm
  have hsm'' := ((congrArg sm hpair).symm.trans hsm').symm.trans hsm
  cases hsm''
  rfl

theorem xmssTarget_wotsPk {b : Fin (H + 1)} {n : ℕ} {t₀ : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {P : Fin n → Word} (hP : GoodP P) {starts : Fin n → Idx → Fin V → Word} {surr : Fin n → Fin H → Word}
    (sm : SlotMemo n) {t : List QuantumBridge.X} (hlen : t.length = 13)
    {u : Fin n} {e : Idx} (he : e.val < 2 ^ b.val)
    (hhd : IsWotsPkHead P (t.head (List.ne_nil_of_length_pos (by omega))) u e)
    (hne : t ≠ honWotsPkTail t₀ π P starts u e) :
    xmssTarget b t₀ π P starts surr sm t = some (leafVal (spongePerm t₀ π) (P u) (starts u) e) := by
  classical
  unfold xmssTarget
  rw [dite_eq_right (by omega), dite_eq_left hlen]
  have hex : ∃ (u' : Fin n) (e' : Idx),
      IsWotsPkHead P (t.head (List.ne_nil_of_length_pos (by omega))) u' e' ∧
      ((e'.val < 2 ^ b.val ∧ t ≠ honWotsPkTail t₀ π P starts u' e') ∨ (b.val = 0 ∧ e'.val = 1)) :=
    ⟨u, e, hhd, Or.inl ⟨he, hne⟩⟩
  rw [dite_eq_left hex]
  obtain ⟨hhd', _⟩ := hex.choose_spec.choose_spec
  obtain ⟨hu, he'⟩ := isWotsPkHead_inj hP hhd' hhd
  have hnv : nodeVal b (spongePerm t₀ π) (P hex.choose) (starts hex.choose) (surr hex.choose) 0
      hex.choose_spec.choose.val =
      nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) 0 e.val :=
    congr (congr (congr (congr (congrArg (nodeVal b (spongePerm t₀ π))
      (congrArg P hu)) (congrArg starts hu)) (congrArg surr hu)) rfl) (congrArg Fin.val he')
  dsimp only
  rw [hnv, nodeVal_zero, dite_eq_left he]

theorem xmssTarget_wotsPk_surr {b : Fin (H + 1)} {n : ℕ} {t₀ : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {P : Fin n → Word} (hP : GoodP P) {starts : Fin n → Idx → Fin V → Word} {surr : Fin n → Fin H → Word}
    (sm : SlotMemo n) {t : List QuantumBridge.X} (hlen : t.length = 13)
    {u : Fin n} {e : Idx} (hb0 : b.val = 0) (he1 : e.val = 1)
    (hhd : IsWotsPkHead P (t.head (List.ne_nil_of_length_pos (by omega))) u e) :
    xmssTarget b t₀ π P starts surr sm t = some (surr u ⟨0, by decide⟩) := by
  classical
  unfold xmssTarget
  rw [dite_eq_right (by omega), dite_eq_left hlen]
  have hex : ∃ (u' : Fin n) (e' : Idx),
      IsWotsPkHead P (t.head (List.ne_nil_of_length_pos (by omega))) u' e' ∧
      ((e'.val < 2 ^ b.val ∧ t ≠ honWotsPkTail t₀ π P starts u' e') ∨ (b.val = 0 ∧ e'.val = 1)) :=
    ⟨u, e, hhd, Or.inr ⟨hb0, he1⟩⟩
  rw [dite_eq_left hex]
  obtain ⟨hhd', _⟩ := hex.choose_spec.choose_spec
  obtain ⟨hu, he'⟩ := isWotsPkHead_inj hP hhd' hhd
  have hnv : nodeVal b (spongePerm t₀ π) (P hex.choose) (starts hex.choose) (surr hex.choose) 0
      hex.choose_spec.choose.val =
      nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) 0 e.val :=
    congr (congr (congr (congr (congrArg (nodeVal b (spongePerm t₀ π))
      (congrArg P hu)) (congrArg starts hu)) (congrArg surr hu)) rfl) (congrArg Fin.val he')
  dsimp only
  rw [hnv, he1, nodeVal_surr (spongePerm t₀ π) (P u) (starts u) (surr u) (by omega) (by decide)]

/-! ### Zero initial mass on `treeHw` (`Good7 π W_tree.toDbs → W_tree.toDbs ∉ TargetBad7`) -/

section InitialMass

/-- Every `z` written to `W.1` by `HwRun.absorb π (0, 0) bs` (with `bs.length ≤ 13`) has a
nonempty prefix of `absorbTail (spongePerm t π) bs` as a `Tail7` in the resulting `Hw`. -/
private theorem absorb_domH_tail7 {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]
    [Fintype Z] [DecidableEq Z] [AddCommGroup Z]
    (π : Equiv.Perm (X × Z)) (t : Triple X Z) :
    ∀ (pre bs : List X) (W : Hw X Z),
      Consistent W t →
      IsTail π W.toDbs (absorbTail (spongePerm t π) pre) (absorb (spongePerm t π) pre).2 →
      pre.length + bs.length ≤ 13 →
      ∀ z, ((HwRun.absorb π (absorb (spongePerm t π) pre) bs).run t W).1.1 z ≠ none →
        W.1 z ≠ none ∨
        ∃ k, 1 ≤ k ∧ k ≤ bs.length ∧
          Tail7 π ((HwRun.absorb π (absorb (spongePerm t π) pre) bs).run t W).1.toDbs
            (absorbTail (spongePerm t π) (pre ++ bs.take k)) z
  | pre, [], W, _, _, _, z, hz => Or.inl hz
  | pre, b :: bs, W, hcons, htail, hlen, z, hz => by
      let W1 := ((HwRun.step π (absorb (spongePerm t π) pre) b).run t W).1
      let s1 := ((HwRun.step π (absorb (spongePerm t π) pre) b).run t W).2
      have hs1 : s1 = absorb (spongePerm t π) (pre ++ [b]) := by
        rw [absorb_append_singleton]; rfl
      have hcons1 : Consistent W1 t := (HwRun.step π _ b).cons t W hcons
      have hmono01 : SubHw W W1 := (HwRun.step π _ b).mono t W hcons
      have hExt01 : Extends W1.toDbs W.toDbs :=
        ⟨fun x a hx ↦ hmono01.2.1 x a hx, fun x a hx ↦ hmono01.2.2 x a hx⟩
      have htail1 : IsTail π W1.toDbs (absorbTail (spongePerm t π) (pre ++ [b]))
          (absorb (spongePerm t π) (pre ++ [b])).2 := by
        rw [absorbTail_append_singleton, absorb_append_singleton]
        set s := absorb (spongePerm t π) pre
        set xp := s.1 + b
        set a := t.2.1 xp
        set p := π (xp, s.2 + a)
        set bv := t.2.2 p.1
        have hka : W1.toDbs.k xp = some a := by
          change (Function.update W.2.1 xp (some a)) xp = some a
          exact Function.update_self _ _ _
        have hkb : W1.toDbs.k' p.1 = some bv := by
          change (Function.update W.2.2 p.1 (some bv)) p.1 = some bv
          exact Function.update_self _ _ _
        have hstep_tail : IsTail π W1.toDbs (absorbTail (spongePerm t π) pre ++ [xp]) (p.2 + bv) :=
          IsTail.snoc (htail.mono hExt01) hka rfl hkb
        exact hstep_tail
      have hlen1 : (pre ++ [b]).length + bs.length ≤ 13 := by
        simp only [List.length_append, List.length_singleton]
        simp only [List.length_cons] at hlen; omega
      have hrec := absorb_domH_tail7 π t (pre ++ [b]) bs W1 hcons1 htail1
        hlen1 z (by simpa [HwRun.absorb, HwRun.castCost, HwRun.bind, W1, s1, hs1] using hz)
      have hmono12 : SubHw W1 ((HwRun.absorb π (absorb (spongePerm t π) (pre ++ [b])) bs).run t W1).1 :=
        (HwRun.absorb π _ bs).mono t W1 hcons1
      have hExt12 : Extends ((HwRun.absorb π (absorb (spongePerm t π) (pre ++ [b])) bs).run t W1).1.toDbs W1.toDbs :=
        ⟨fun x a hx ↦ hmono12.2.1 x a hx, fun x a hx ↦ hmono12.2.2 x a hx⟩
      rcases hrec with hW1 | ⟨k, hk1, hk2, htk⟩
      · by_cases hWz : W.1 z ≠ none
        · exact Or.inl hWz
        · right
          have hz_eq : z = (absorb (spongePerm t π) (pre ++ [b])).2 := by
            by_contra hne
            apply hW1
            simp only [W1, HwRun.step, addSpongeStepHw]
            rw [Function.update_of_ne (by simpa [absorb_append_singleton, absorbStep, spongePerm] using hne)]
            exact not_not.mp hWz
          refine ⟨1, le_rfl, by simp, ?_⟩
          rw [hz_eq]
          have htk1 : Tail7 π ((HwRun.absorb π (absorb (spongePerm t π) (pre ++ [b])) bs).run t W1).1.toDbs
              (absorbTail (spongePerm t π) (pre ++ [b])) (absorb (spongePerm t π) (pre ++ [b])).2 :=
            ⟨htail1.mono hExt12, by rw [length_absorbTail, List.length_append, List.length_singleton]; simp only [List.length_cons] at hlen; omega⟩
          simpa [HwRun.absorb, HwRun.castCost, HwRun.bind, W1, s1, hs1] using htk1
      · right
        refine ⟨k + 1, by omega, by simp; omega, ?_⟩
        have htake : pre ++ (b :: bs).take (k + 1) = (pre ++ [b]) ++ bs.take k := by
          simp [List.take_succ_cons, List.append_assoc]
        rw [htake]
        simpa [HwRun.absorb, HwRun.castCost, HwRun.bind, W1, s1, hs1] using htk

private theorem hashMap_domH_tail7 {X Z β : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]
    [Fintype Z] [DecidableEq Z] [AddCommGroup Z]
    (π : Equiv.Perm (X × Z)) (out : X → β) (t : Triple X Z) (bs : List X) (hbs : bs.length ≤ 13)
    (W : Hw X Z) (hcons : Consistent W t) (z : Z)
    (hz : ((HwRun.hashMap π out bs).run t W).1.1 z ≠ none) :
    W.1 z ≠ none ∨
    ∃ k, 1 ≤ k ∧ k ≤ bs.length ∧
      Tail7 π ((HwRun.hashMap π out bs).run t W).1.toDbs
        (absorbTail (spongePerm t π) (bs.take k)) z := by
  have h := absorb_domH_tail7 π t [] bs W hcons .nil (by simpa using hbs) z
    (by simpa [HwRun.hashMap, HwRun.castCost, HwRun.bind, HwRun.pure, absorb] using hz)
  simpa [HwRun.hashMap, HwRun.castCost, HwRun.bind, HwRun.pure, absorb] using h

/-- Predicate describing all honest tails (and their nonempty prefixes) inserted into `W_tree`
at pruning `b`. -/
private def IsHonestTreeTail (b : Fin (H + 1)) {n : ℕ} (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (tl : List QuantumBridge.X) : Prop :=
  let φ₀ := spongePerm t₀ π
  (∃ (u : Fin n) (e : Idx) (i : Fin V) (j : Fin 3),
    e.val < 2 ^ b.val ∧
    tl = blocks (chainInput (P u) e.val i.val j.val (chainVal φ₀ (P u) (starts u) e i j.val).toList)) ∨
  (∃ (u : Fin n) (e : Idx) (k : ℕ), e.val < 2 ^ b.val ∧ 1 ≤ k ∧ k ≤ 13 ∧
    tl = (honWotsPkTail t₀ π P starts u e).take k) ∨
  (∃ (u : Fin n) (z : Fin H) (j : Fin (2 ^ (H - (z.val + 1)))),
    IsActiveNode b (z.val + 1) j.val ∧
    tl = blocks (treeInput (P u) (z.val + 1) j.val
      ((nodeVal b φ₀ (P u) (starts u) (surr u) z.val (2 * j.val)).toList ++
       (nodeVal b φ₀ (P u) (starts u) (surr u) z.val (2 * j.val + 1)).toList)))

/-- Every `z ∈ dom W.1` has an honest `Tail7` relative to every triple `t` consistent with `W`. -/
private def DomHHasHonestTail (b : Fin (H + 1)) {n : ℕ} (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W : Hw QuantumBridge.X QuantumBridge.Z) : Prop :=
  ∀ t : Triple QuantumBridge.X QuantumBridge.Z, Consistent W t →
    ∀ z, W.1 z ≠ none →
      ∃ tl, IsHonestTreeTail b t π P starts surr tl ∧ Tail7 π W.toDbs tl z

/-- A zero-loss `StepLoss` bound holds deterministically for every consistent `t`. -/
private theorem stepLoss_zero_of_forall {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]
    [Nonempty X] [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z]
    {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ} {Bad : Hw X Z → Prop}
    {x : HwRun π α c} (N : ℕ)
    (h : ∀ (W : Hw X Z), hwGrade W ≤ N → ¬Bad W → ∀ t : Triple X Z, Consistent W t → ¬Bad (x.run t W).1) :
    StepLoss Bad x N 0 := by
  intro W hW hnb
  have h0 (t : ConsistentT X Z W) : flag (Bad (x.run t.val W).1) = 0 :=
    flag_false (h W hW hnb t.val t.consistent)
  rw [avg_congr h0, avg_const]

private theorem forall_of_stepLoss_zero {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]
    [Nonempty X] [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z]
    {π : Equiv.Perm (X × Z)} {α : Type} {c : ℕ} {Bad : Hw X Z → Prop}
    {x : HwRun π α c} {N : ℕ} (h : StepLoss Bad x N 0)
    {W : Hw X Z} (hW : hwGrade W ≤ N) (hnb : ¬Bad W)
    (t : Triple X Z) (hc : Consistent W t) : ¬Bad (x.run t W).1 := by
  have havg := le_antisymm (h W hW hnb) zero_le
  unfold avg at havg
  have hne : (Fintype.card (ConsistentT X Z W) : ℝ≥0∞)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hsum0 : (∑ s : ConsistentT X Z W, flag (Bad (x.run s.val W).1)) = 0 :=
    (mul_eq_zero.mp havg).resolve_left hne
  let s : ConsistentT X Z W := (consistentTEquiv W).symm ⟨t, hc⟩
  have hs0 : flag (Bad (x.run s.val W).1) = 0 :=
    (Finset.sum_eq_zero_iff.mp hsum0) s (Finset.mem_univ s)
  have hsval : s.val = t := rfl
  rw [hsval] at hs0
  intro hbad
  rw [flag_true hbad] at hs0
  exact one_ne_zero hs0

private theorem absorbTail_singleton {X Z : Type} [AddCommGroup X] [AddCommGroup Z]
    (φ : Equiv.Perm (X × Z)) (b : X) : absorbTail φ [b] = [b] := by
  have h := absorbTail_append_singleton φ [] b
  simpa [absorb] using h

private theorem absorbTail_take {X Z : Type} [AddCommGroup X] [AddCommGroup Z]
    (φ : Equiv.Perm (X × Z)) (bs : List X) (k : ℕ) :
    absorbTail φ (bs.take k) = (absorbTail φ bs).take k := by
  induction bs using List.reverseRecOn generalizing k with
  | nil => simp
  | append_singleton bs b ih =>
      rw [absorbTail_append_singleton]
      by_cases hk : k ≤ bs.length
      · rw [List.take_append_of_le_length hk,
          List.take_append_of_le_length (by rw [length_absorbTail]; exact hk)]
        exact ih k
      · have hge : (bs ++ [b]).length ≤ k := by simp; omega
        rw [List.take_of_length_le hge,
          List.take_of_length_le (by rw [List.length_append, length_absorbTail]; simpa using hge),
          absorbTail_append_singleton]

private theorem subHw_refl {X Z : Type} (W : Hw X Z) : SubHw W W :=
  ⟨fun _ _ h ↦ h, fun _ _ h ↦ h, fun _ _ h ↦ h⟩

private theorem subHw_trans {X Z : Type} {W₁ W₂ W₃ : Hw X Z} (h1 : SubHw W₁ W₂) (h2 : SubHw W₂ W₃) :
    SubHw W₁ W₃ :=
  ⟨fun z v hv ↦ h2.1 z v (h1.1 z v hv),
   fun x v hv ↦ h2.2.1 x v (h1.2.1 x v hv),
   fun x v hv ↦ h2.2.2 x v (h1.2.2 x v hv)⟩

/-- Generic `StepLoss ... 0` step for a single `HwRun.hashMap` keeping `SubHw W₀ W' ∧ DomHHasHonestTail`. -/
private theorem stepLoss_zero_sub_hashMap (b : Fin (H + 1)) {n : ℕ}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W₀ : Hw QuantumBridge.X QuantumBridge.Z) (bs : List QuantumBridge.X) (hlen : bs.length ≤ 13) (N : ℕ)
    (hp : ∀ t : Triple QuantumBridge.X QuantumBridge.Z, Consistent W₀ t →
      ∀ k, 1 ≤ k → k ≤ bs.length →
        IsHonestTreeTail b t π P starts surr (absorbTail (spongePerm t π) (bs.take k))) :
    StepLoss (fun W' ↦ ¬(SubHw W₀ W' ∧ DomHHasHonestTail b π P starts surr W'))
      (HwRun.hashMap π xmssOut bs) N 0 := by
  refine stepLoss_zero_of_forall N fun W _ hnb t₀ hc₀ ↦ ?_
  obtain ⟨hsub, hW⟩ := not_not.mp hnb
  have hmono0 : SubHw W ((HwRun.hashMap π xmssOut bs).run t₀ W).1 :=
    (HwRun.hashMap π xmssOut bs).mono t₀ W hc₀
  intro hnot; apply hnot
  refine ⟨subHw_trans hsub hmono0, fun t hc z hz ↦ ?_⟩
  have hcW : Consistent W t := consistent_of_subHw hmono0 hc
  have hcW0 : Consistent W₀ t := consistent_of_subHw hsub hcW
  have hsc := (HwRun.hashMap π xmssOut bs).selfCont t₀ t W hc₀ hc
  have hW1_eq : ((HwRun.hashMap π xmssOut bs).run t₀ W).1 = ((HwRun.hashMap π xmssOut bs).run t W).1 :=
    congrArg Prod.fst hsc.symm
  rw [hW1_eq] at hc hz ⊢
  have hmono : SubHw W ((HwRun.hashMap π xmssOut bs).run t W).1 :=
    (HwRun.hashMap π xmssOut bs).mono t W hcW
  have hExt : Extends ((HwRun.hashMap π xmssOut bs).run t W).1.toDbs W.toDbs :=
    ⟨fun x a hx ↦ hmono.2.1 x a hx, fun x a hx ↦ hmono.2.2 x a hx⟩
  rcases hashMap_domH_tail7 π xmssOut t bs hlen W hcW z hz with hWz | ⟨k, hk1, hk2, htk⟩
  · obtain ⟨tl, htl, ht⟩ := hW t hcW z hWz
    exact ⟨tl, htl, ht.mono hExt⟩
  · exact ⟨absorbTail (spongePerm t π) (bs.take k), hp t hcW0 k hk1 hk2, htk⟩

private theorem singleChainRun_domH_pres (b : Fin (H + 1)) {n : ℕ}
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (u : Fin n) (e : Idx) (he : e.val < 2 ^ b.val) (i : Fin V) :
    ∀ (W : Hw QuantumBridge.X QuantumBridge.Z), DomHHasHonestTail b π P starts surr W →
      ∀ t₀ : Triple QuantumBridge.X QuantumBridge.Z, Consistent W t₀ →
        DomHHasHonestTail b π P starts surr ((singleChainRun π (P u) e i (starts u e i)).run t₀ W).1 := by
  intro W hW t₀ hc₀
  have hstep (j : Fin 3) (W' : Hw QuantumBridge.X QuantumBridge.Z) (hW' : DomHHasHonestTail b π P starts surr W')
      (hc' : Consistent W' t₀) (w : Word)
      (hw : ∀ t, Consistent W' t → w = chainVal (spongePerm t π) (P u) (starts u) e i j.val) :
      DomHHasHonestTail b π P starts surr
        ((HwRun.hashMap π xmssOut (blocks (chainInput (P u) e.val i.val j.val w.toList))).run t₀ W').1 := by
    have hlen : (blocks (chainInput (P u) e.val i.val j.val w.toList)).length = 1 :=
      blocks_chain_length (P u) e.val i.val j.val Vector.length_toList
    have hsl := stepLoss_zero_sub_hashMap b P starts surr W'
      (blocks (chainInput (P u) e.val i.val j.val w.toList)) (by omega) (hwGrade W')
      fun t hc k hk1 hk2 ↦ by
        have hk : k = 1 := by omega
        subst hk
        rw [hw t hc]
        rcases hbs : blocks (chainInput (P u) e.val i.val j.val (chainVal (spongePerm t π) (P u) (starts u) e i j.val).toList) with _ | ⟨x, xs⟩
        · rw [hw t hc] at hlen; rw [hbs] at hlen; simp at hlen
        · rw [hw t hc] at hlen; rw [hbs] at hlen
          have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
          subst hnil
          simp only [List.take_succ_cons, List.take_zero, absorbTail_singleton]
          exact Or.inl ⟨u, e, i, j, he, hbs.symm⟩
    exact (not_not.mp (forall_of_stepLoss_zero hsl le_rfl (not_not.mpr ⟨subHw_refl W', hW'⟩) t₀ hc')).2
  let r0 := HwRun.hashMap π xmssOut (blocks (chainInput (P u) e.val i.val 0 (starts u e i).toList))
  let W1 := (r0.run t₀ W).1
  have hc1 : Consistent W1 t₀ := r0.cons t₀ W hc₀
  have hW1 : DomHHasHonestTail b π P starts surr W1 := hstep 0 W hW hc₀ (starts u e i) (fun _ _ ↦ rfl)
  let w1 := (r0.run t₀ W).2
  have hw1 : ∀ t, Consistent W1 t → w1 = chainVal (spongePerm t π) (P u) (starts u) e i 1 := fun t hc ↦ by
    have hsc := r0.selfCont t₀ t W hc₀ hc
    rw [show w1 = (r0.run t₀ W).2 from rfl, ← hsc, HwRun.hashMap_val]; rfl
  let r1 := HwRun.hashMap π xmssOut (blocks (chainInput (P u) e.val i.val 1 w1.toList))
  let W2 := (r1.run t₀ W1).1
  have hc2 : Consistent W2 t₀ := r1.cons t₀ W1 hc1
  have hW2 : DomHHasHonestTail b π P starts surr W2 := hstep 1 W1 hW1 hc1 w1 hw1
  let w2 := (r1.run t₀ W1).2
  have hw2 : ∀ t, Consistent W2 t → w2 = chainVal (spongePerm t π) (P u) (starts u) e i 2 := fun t hc ↦ by
    have hsc := r1.selfCont t₀ t W1 hc1 hc
    have hc1t : Consistent W1 t := consistent_of_subHw (r1.mono t₀ W1 hc1) hc
    rw [show w2 = (r1.run t₀ W1).2 from rfl, ← hsc, HwRun.hashMap_val]
    have h1 := hw1 t hc1t
    change xmssOut (spongeHash (spongePerm t π) (blocks (chainInput (P u) e.val i.val 1 w1.toList))) = _
    rw [h1]; rfl
  exact hstep 2 W2 hW2 hc2 w2 hw2

private theorem merkleLevelsRunRec_domH_pres (b : Fin (H + 1)) {n : ℕ}
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word) (u : Fin n)
    (leaves : Fin (2 ^ b.val) → Word) :
    ∀ (d : ℕ) (hd : d ≤ b.val) (W : Hw QuantumBridge.X QuantumBridge.Z),
      DomHHasHonestTail b π P starts surr W →
      (∀ t, Consistent W t → ∀ e : Fin (2 ^ b.val), leaves e = leafVal (spongePerm t π) (P u) (starts u) (prunedIdx b e)) →
      ∀ t₀ : Triple QuantumBridge.X QuantumBridge.Z, Consistent W t₀ →
        DomHHasHonestTail b π P starts surr ((merkleLevelsRunRec b π (P u) leaves d hd).run t₀ W).1
  | 0, _, W, hW, _, _, _ => hW
  | d + 1, hd, W, hW, hleaves, t₀, hc₀ => by
      let rPrev := merkleLevelsRunRec b π (P u) leaves d (by omega)
      let Wprev := (rPrev.run t₀ W).1
      have hWprev : DomHHasHonestTail b π P starts surr Wprev :=
        merkleLevelsRunRec_domH_pres b π P starts surr u leaves d (by omega) W hW hleaves t₀ hc₀
      have hcPrev : Consistent Wprev t₀ := rPrev.cons t₀ W hc₀
      let cur := (rPrev.run t₀ W).2 ⟨d, by omega⟩
      have hcur : ∀ t, Consistent Wprev t → ∀ j : Fin (2 ^ (b.val - d)),
          cur j = nodeVal b (spongePerm t π) (P u) (starts u) (surr u) d j.val := fun t hc j ↦ by
        have hsc := rPrev.selfCont t₀ t W hc₀ hc
        have hcW : Consistent W t := consistent_of_subHw (rPrev.mono t₀ W hc₀) hc
        have hlf_eq : leaves = fun e ↦ leafVal (spongePerm t π) (P u) (starts u) (prunedIdx b e) :=
          funext (hleaves t hcW)
        have h1 : cur j = (rPrev.run t W).2 ⟨d, by omega⟩ j := by
          change (rPrev.run t₀ W).2 ⟨d, by omega⟩ j = _; rw [hsc]
        rw [h1]
        change ((merkleLevelsRunRec b π (P u) leaves d (by omega)).run t W).2 ⟨d, by omega⟩ j = _
        rw [hlf_eq]
        exact merkleLevelsRunRec_val b π (P u) (starts u) (surr u) t d (by omega) W ⟨d, by omega⟩ j
      have hsl : StepLoss (fun W' ↦ ¬(SubHw Wprev W' ∧ DomHHasHonestTail b π P starts surr W'))
          (merkleLevelStepRec b π (P u) d (by omega) cur) (hwGrade Wprev) 0 := by
        have hpow : 2 ^ (b.val - d) = 2 * 2 ^ (b.val - (d + 1)) := by
          rw [← pow_succ', show b.val - (d + 1) + 1 = b.val - d by omega]
        unfold merkleLevelStepRec
        refine stepLoss_castCost _ ?_
        have hfor := stepLoss_forFinRec
          (Bad := fun W' ↦ ¬(SubHw Wprev W' ∧ DomHHasHonestTail b π P starts surr W'))
          (c := 1) (2 ^ (b.val - (d + 1))) (fun j ↦
            let lr := (cur ⟨2 * j.val, by change 2 * j.val < 2 ^ (b.val - d); omega⟩).toList ++
              (cur ⟨2 * j.val + 1, by change 2 * j.val + 1 < 2 ^ (b.val - d); omega⟩).toList
            (HwRun.hashMap π (fun x ↦ wordOf160 (truncate160 x))
              (blocks (treeInput (P u) (d + 1) j.val lr))).castCost
              (le_of_eq (blocks_tree_length (P u) (d + 1) j.val (lr := lr)
                (by dsimp only [lr]; rw [List.length_append, Vector.length_toList, Vector.length_toList]; omega))))
          (hwGrade Wprev) 0 fun j ↦ by
            have hlr_len : ((cur ⟨2 * j.val, by change 2 * j.val < 2 ^ (b.val - d); omega⟩).toList ++
               (cur ⟨2 * j.val + 1, by change 2 * j.val + 1 < 2 ^ (b.val - d); omega⟩).toList).length = 2 * N := by
              rw [List.length_append, Vector.length_toList, Vector.length_toList]; omega
            refine stepLoss_castCost _ (stepLoss_zero_sub_hashMap b P starts surr Wprev _
              (by rw [blocks_tree_length (P u) (d + 1) j.val hlr_len]; decide) _
              fun t hct k hk1 hk2 ↦ ?_)
            have hlen := blocks_tree_length (P u) (d + 1) j.val hlr_len
            have hk : k = 1 := by omega
            subst hk
            have hl := hcur t hct ⟨2 * j.val, by omega⟩
            have hr := hcur t hct ⟨2 * j.val + 1, by omega⟩
            rw [hl, hr]
            rcases hbs : blocks (treeInput (P u) (d + 1) j.val
                ((nodeVal b (spongePerm t π) (P u) (starts u) (surr u) d (2 * j.val)).toList ++
                 (nodeVal b (spongePerm t π) (P u) (starts u) (surr u) d (2 * j.val + 1)).toList)) with _ | ⟨x, xs⟩
            · rw [hl, hr] at hlen; rw [hbs] at hlen; simp at hlen
            · rw [hl, hr] at hlen; rw [hbs] at hlen
              have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
              subst hnil
              simp only [List.take_succ_cons, List.take_zero, absorbTail_singleton]
              have hdH : d < H := lt_of_lt_of_le (by omega) (Nat.le_of_lt_succ b.isLt)
              have hjH : j.val < 2 ^ (H - (d + 1)) :=
                lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by decide) (by omega))
              exact Or.inr (Or.inr ⟨u, ⟨d, hdH⟩, ⟨j.val, hjH⟩, Or.inl ⟨hd, j.isLt⟩, hbs.symm⟩)
        rw [mul_zero] at hfor; exact hfor
      exact (not_not.mp (forall_of_stepLoss_zero hsl le_rfl (not_not.mpr ⟨subHw_refl Wprev, hWprev⟩) t₀ hcPrev)).2

private theorem spineRunRec_domH_pres (b : Fin (H + 1)) {n : ℕ}
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word) (u : Fin n) :
    ∀ (k z : ℕ), b.val ≤ z → z + k = H →
      ∀ (top : Word) (W : Hw QuantumBridge.X QuantumBridge.Z),
        DomHHasHonestTail b π P starts surr W →
        (∀ t, Consistent W t → top = nodeVal b (spongePerm t π) (P u) (starts u) (surr u) z 0) →
        ∀ t₀ : Triple QuantumBridge.X QuantumBridge.Z, Consistent W t₀ →
          DomHHasHonestTail b π P starts surr ((spineRunRec π (P u) (surr u) k z top).run t₀ W).1
  | 0, _, _, _, _, W, hW, _, _, _ => hW
  | k + 1, z, hbz, hzk, top, W, hW, htop, t₀, hc₀ => by
      have hzH : z < H := by omega
      let s : Word := if h : z < H then surr u ⟨z, h⟩ else Vector.replicate N 0
      have hs_eq : s = surr u ⟨z, hzH⟩ := by simp [s, hzH]
      let r1 := (HwRun.hashMap π (fun x ↦ wordOf160 (truncate160 x))
        (blocks (treeInput (P u) (z + 1) 0 (top.toList ++ s.toList)))).castCost (c₂ := 1)
        (by rw [blocks_tree_length (P u) (z + 1) 0 (by simp [Vector.length_toList]; omega)])
      have hlr_len : (top.toList ++ s.toList).length = 2 * N := by
        rw [List.length_append, Vector.length_toList, Vector.length_toList]; omega
      have hsl1 : StepLoss (fun W' ↦ ¬(SubHw W W' ∧ DomHHasHonestTail b π P starts surr W'))
          r1 (hwGrade W) 0 := by
        refine stepLoss_castCost _ (stepLoss_zero_sub_hashMap b P starts surr W _
          (by rw [blocks_tree_length (P u) (z + 1) 0 hlr_len]; decide) _
          fun t hct j hj1 hj2 ↦ ?_)
        have hlen := blocks_tree_length (P u) (z + 1) 0 hlr_len
        have hj : j = 1 := by omega
        subst hj
        have htop_t := htop t hct
        have hsurr_t : s = nodeVal b (spongePerm t π) (P u) (starts u) (surr u) z 1 := by
          rw [hs_eq, nodeVal_surr (spongePerm t π) (P u) (starts u) (surr u) hbz hzH]
        rw [htop_t, hsurr_t]
        rcases hbs : blocks (treeInput (P u) (z + 1) 0
            ((nodeVal b (spongePerm t π) (P u) (starts u) (surr u) z 0).toList ++
             (nodeVal b (spongePerm t π) (P u) (starts u) (surr u) z 1).toList)) with _ | ⟨x, xs⟩
        · rw [htop_t, hsurr_t] at hlen; rw [hbs] at hlen; simp at hlen
        · rw [htop_t, hsurr_t] at hlen; rw [hbs] at hlen
          have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
          subst hnil
          simp only [List.take_succ_cons, List.take_zero, absorbTail_singleton]
          have hact : IsActiveNode b (z + 1) 0 := Or.inr ⟨by omega, by omega, rfl⟩
          exact Or.inr (Or.inr ⟨u, ⟨z, hzH⟩, ⟨0, Nat.two_pow_pos _⟩, hact, by simpa using hbs.symm⟩)
      let W1 := (r1.run t₀ W).1
      have hW1 : DomHHasHonestTail b π P starts surr W1 :=
        (not_not.mp (forall_of_stepLoss_zero hsl1 le_rfl (not_not.mpr ⟨subHw_refl W, hW⟩) t₀ hc₀)).2
      have hc1 : Consistent W1 t₀ := r1.cons t₀ W hc₀
      let up := (r1.run t₀ W).2
      have hup : ∀ t, Consistent W1 t → up = nodeVal b (spongePerm t π) (P u) (starts u) (surr u) (z + 1) 0 := by
        intro t hct
        have hcW : Consistent W t := consistent_of_subHw (r1.mono t₀ W hc₀) hct
        have hsc := r1.selfCont t₀ t W hc₀ hct
        have h1 : up = (r1.run t W).2 := congrArg Prod.snd hsc.symm
        have hval : (r1.run t W).2 = wordOf160 (truncate160 (spongeHash (spongePerm t π)
            (blocks (treeInput (P u) (z + 1) 0 (top.toList ++ s.toList))))) := by
          dsimp only [r1, HwRun.castCost]
          exact HwRun.hashMap_val π _ _ t W
        rw [h1, hval]
        have hact : IsActiveNode b (z + 1) 0 := Or.inr ⟨by omega, by omega, rfl⟩
        rw [nodeVal_succ_active (spongePerm t π) (P u) (starts u) (surr u) hact]
        rw [htop t hcW, hs_eq, ← nodeVal_surr (spongePerm t π) (P u) (starts u) (surr u) hbz hzH]
        rfl
      exact spineRunRec_domH_pres b π P starts surr u k (z + 1) (by omega) (by omega) up W1 hW1 hup t₀ hc1

private theorem treeHw_domH_has_honestTail (b : Fin (H + 1)) {n : ℕ}
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (z : QuantumBridge.Z) (hz : (treeHw b π P starts surr t₀).1 z ≠ none) :
    ∃ tl, IsHonestTreeTail b t₀ π P starts surr tl ∧ Tail7 π (treeHw b π P starts surr t₀).toDbs tl z := by
  have hleaf (u : Fin n) (e : Idx) (he : e.val < 2 ^ b.val) (N : ℕ) :
      StepLoss (fun W ↦ ¬DomHHasHonestTail b π P starts surr W) (userLeafFullRun π (P u) (starts u) e) N 0 := by
    refine stepLoss_castCost _ (stepLoss_zero_of_forall N fun W hWN hnb t₁ hc₁ ↦ ?_)
    have hW : DomHHasHonestTail b π P starts surr W := not_not.mp hnb
    let rCh := forFinRec V fun i ↦ singleChainRun π (P u) e i (starts u e i)
    have hslCh : StepLoss (fun W' ↦ ¬DomHHasHonestTail b π P starts surr W') rCh N 0 := by
      simpa only [mul_zero] using stepLoss_forFinRec (Bad := fun W' ↦ ¬DomHHasHonestTail b π P starts surr W')
        V (fun i ↦ singleChainRun π (P u) e i (starts u e i)) N 0 fun i ↦
          stepLoss_zero_of_forall _ fun W' _ hnb' t' hc' ↦
            not_not.mpr (singleChainRun_domH_pres b π P starts surr u e he i W' (not_not.mp hnb') t' hc')
    let Wch := (rCh.run t₁ W).1
    have hWch : DomHHasHonestTail b π P starts surr Wch := not_not.mp (forall_of_stepLoss_zero hslCh hWN hnb t₁ hc₁)
    have hcCh : Consistent Wch t₁ := rCh.cons t₁ W hc₁
    let ch := (rCh.run t₁ W).2
    have hch_eq : ∀ t, Consistent Wch t → (fun i ↦ ch i 3) = fun i ↦ chainVal (spongePerm t π) (P u) (starts u) e i 3 := fun t hct ↦ by
      have hsc := rCh.selfCont t₁ t W hc₁ hct
      funext i
      change (rCh.run t₁ W).2 i 3 = _
      rw [← hsc]
      have hv := forFinRec_val V (fun i' ↦ singleChainRun π (P u) e i' (starts u e i'))
        (fun i' t' j' ↦ chainVal (spongePerm t' π) (P u) (starts u) e i' j'.val)
        (fun i' t' W' ↦ funext fun j' ↦ singleChainRun_val π (P u) (starts u) e i' t' W' j') t W
      exact congrFun (congrFun hv i) 3
    let bs := blocks (wotsPkInput (P u) e.val (endsBytes fun i ↦ ch i 3))
    have hlen : bs.length = 13 := blocks_wotsPk_length (P u) e.val (wordsBytes_length _)
    have hslPk := stepLoss_zero_sub_hashMap b P starts surr Wch bs (by omega) (hwGrade Wch)
      fun t hct k hk1 hk2 ↦ by
        rw [absorbTail_take]
        have heq : bs = blocks (wotsPkInput (P u) e.val (endsBytes fun i ↦ chainVal (spongePerm t π) (P u) (starts u) e i 3)) := by
          simp only [bs, hch_eq t hct]
        rw [heq]
        exact Or.inr (Or.inl ⟨u, e, k, he, hk1, by omega, rfl⟩)
    exact not_not.mpr (not_not.mp (forall_of_stepLoss_zero hslPk le_rfl (not_not.mpr ⟨subHw_refl Wch, hWch⟩) t₁ hcCh)).2
  have huser (u : Fin n) (N : ℕ) :
      StepLoss (fun W ↦ ¬DomHHasHonestTail b π P starts surr W) (userTreeFullRun b π (P u) (starts u) (surr u)) N 0 := by
    refine stepLoss_castCost _ (stepLoss_zero_of_forall N fun W hWN hnb t₁ hc₁ ↦ ?_)
    let rL := userLeavesFullRun b π (P u) (starts u)
    have hslL : StepLoss (fun W' ↦ ¬DomHHasHonestTail b π P starts surr W') rL N 0 := by
      have h1 := stepLoss_forFinRec (Bad := fun W' ↦ ¬DomHHasHonestTail b π P starts surr W')
        (2 ^ b.val) (fun e ↦ userLeafFullRun π (P u) (starts u) (prunedIdx b e)) N 0 fun e ↦
          hleaf u (prunedIdx b e) e.isLt _
      rw [mul_zero] at h1
      exact h1
    let WL := (rL.run t₁ W).1
    have hWL : DomHHasHonestTail b π P starts surr WL := not_not.mp (forall_of_stepLoss_zero hslL hWN hnb t₁ hc₁)
    have hcL : Consistent WL t₁ := rL.cons t₁ W hc₁
    have hleaves : ∀ t, Consistent WL t → ∀ e : Fin (2 ^ b.val), ((rL.run t₁ W).2 e).2 = leafVal (spongePerm t π) (P u) (starts u) (prunedIdx b e) := fun t hct e ↦ by
      have hsc := rL.selfCont t₁ t W hc₁ hct
      have hlf := forFinRec_val (2 ^ b.val) (fun e' ↦ userLeafFullRun π (P u) (starts u) (prunedIdx b e'))
        (fun e' t' ↦ (fun i j ↦ chainVal (spongePerm t' π) (P u) (starts u) (prunedIdx b e') i j.val,
          leafVal (spongePerm t' π) (P u) (starts u) (prunedIdx b e')))
        (fun e' t' W' ↦ userLeafFullRun_val π (P u) (starts u) (prunedIdx b e') t' W') t W
      have h1 : (rL.run t₁ W).2 = (rL.run t W).2 := congrArg Prod.snd hsc.symm
      rw [h1]
      exact congrArg (fun f ↦ (f e).2) hlf
    let rM := merkleLevelsRunRec b π (P u) (fun e ↦ ((rL.run t₁ W).2 e).2) b.val le_rfl
    let WM := (rM.run t₁ WL).1
    have hWM : DomHHasHonestTail b π P starts surr WM :=
      merkleLevelsRunRec_domH_pres b π P starts surr u (fun e ↦ ((rL.run t₁ W).2 e).2) b.val le_rfl WL hWL hleaves t₁ hcL
    have hcM : Consistent WM t₁ := rM.cons t₁ WL hcL
    let top := (rM.run t₁ WL).2 ⟨b.val, Nat.lt_succ_self _⟩ ⟨0, by simp⟩
    have htop : ∀ t, Consistent WM t → top = nodeVal b (spongePerm t π) (P u) (starts u) (surr u) b.val 0 := by
      intro t hct
      have hcLt : Consistent WL t := consistent_of_subHw (rM.mono t₁ WL hcL) hct
      have hsc := rM.selfCont t₁ t WL hcL hct
      have hlf_eq : (fun e ↦ ((rL.run t₁ W).2 e).2) = fun e ↦ leafVal (spongePerm t π) (P u) (starts u) (prunedIdx b e) :=
        funext (hleaves t hcLt)
      have h1 : top = (rM.run t WL).2 ⟨b.val, Nat.lt_succ_self _⟩ ⟨0, by simp⟩ := by
        change (rM.run t₁ WL).2 _ _ = _; rw [hsc]
      rw [h1]
      change ((merkleLevelsRunRec b π (P u) (fun e ↦ ((rL.run t₁ W).2 e).2) b.val le_rfl).run t WL).2 _ _ = _
      rw [hlf_eq]
      exact merkleLevelsRunRec_val b π (P u) (starts u) (surr u) t b.val le_rfl WL ⟨b.val, Nat.lt_succ_self _⟩ ⟨0, by simp⟩
    have hsp := spineRunRec_domH_pres b π P starts surr u (H - b.val) b.val le_rfl
      (Nat.add_sub_of_le (Nat.le_of_lt_succ b.isLt)) top WM hWM htop t₁ hcM
    exact not_not.mpr hsp
  have hall : StepLoss (fun W ↦ ¬DomHHasHonestTail b π P starts surr W) (treeRun b π P starts surr) 0 0 := by
    have h1 := stepLoss_forFinRec (Bad := fun W' ↦ ¬DomHHasHonestTail b π P starts surr W')
      n (fun u ↦ userTreeFullRun b π (P u) (starts u) (surr u)) 0 0 fun u ↦ huser u _
    rw [mul_zero] at h1
    exact h1
  have hdom : DomHHasHonestTail b π P starts surr (treeHw b π P starts surr t₀) :=
    not_not.mp (forall_of_stepLoss_zero hall (by rw [hwGrade_empty])
      (not_not.mpr fun _ _ _ hz0 ↦ absurd rfl hz0) t₀ (by simp [Consistent, overwrite, hwEmpty]))
  have hc_tree : Consistent (treeHw b π P starts surr t₀) t₀ :=
    (treeRun b π P starts surr).cons t₀ (hwEmpty QuantumBridge.X QuantumBridge.Z) (by simp [Consistent, overwrite, hwEmpty])
  exact hdom t₀ hc_tree z hz

/-- **Zero initial mass**: if `Good7 π W_tree.toDbs`, then `W_tree.toDbs` is outside `TargetBad7`
for `xmssTarget b ... (initSlotMemo n)`. -/
theorem not_mem_targetBad7_treeHw {b : Fin (H + 1)} {n : ℕ}
    {t₀ : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {P : Fin n → Word} (hP : GoodP P) {starts : Fin n → Idx → Fin V → Word} {surr : Fin n → Fin H → Word}
    (hG : Good7 π (treeHw b π P starts surr t₀).toDbs) :
    (treeHw b π P starts surr t₀).toDbs ∉
      TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr (initSlotMemo n)) := by
  classical
  rintro (hnotG | ⟨tl, y, htgt, ⟨⟨z, xi, w, hht, hhw, _⟩, hlen⟩⟩)
  · exact hnotG hG
  · have hz_ne : (treeHw b π P starts surr t₀).1 z ≠ none := fun h ↦ by simp [DbReg.toDbs, h] at hhw
    obtain ⟨tl_h, hhon, ht_h⟩ := treeHw_domH_has_honestTail b t₀ π P starts surr z hz_ne
    have htl_eq : tl = tl_h := hG.1 z tl tl_h ⟨hht.isTail, hlen⟩ ht_h
    subst htl_eq
    unfold xmssTarget at htgt
    rcases hhon with ⟨u, e, i, j, he_act, rfl⟩ | ⟨u, e, k, he_act, hk1, hk13, rfl⟩ | ⟨u, zh, j, hact, rfl⟩
    · -- Honest `CHAIN` (length 1)
      have hlen1 : (blocks (chainInput (P u) e.val i.val j.val
          (chainVal (spongePerm t₀ π) (P u) (starts u) e i j.val).toList)).length = 1 :=
        blocks_chain_length (P u) e.val i.val j.val Vector.length_toList
      rw [dite_eq_left hlen1] at htgt
      dsimp only at htgt
      set x := (blocks (chainInput (P u) e.val i.val j.val
        (chainVal (spongePerm t₀ π) (P u) (starts u) e i j.val).toList)).head
        (List.ne_nil_of_length_pos (by omega))
      have hx_eq : blocks (chainInput (P u) e.val i.val j.val
          (chainVal (spongePerm t₀ π) (P u) (starts u) e i j.val).toList) = [x] := by
        rcases h : blocks (chainInput (P u) e.val i.val j.val
            (chainVal (spongePerm t₀ π) (P u) (starts u) e i j.val).toList) with _ | ⟨a, as⟩
        · rw [h] at hlen1; simp at hlen1
        · rw [h] at hlen1; have := List.eq_nil_of_length_eq_zero (by simpa using hlen1)
          subst this; simp [x, h]
      split_ifs at htgt with hTree hChain hDig
      · obtain ⟨u', z', j', l', r', htb, _⟩ := hTree
        have hlr : (l'.toList ++ r'.toList).length = 2 * N := by
          rw [List.length_append, Vector.length_toList, Vector.length_toList]; omega
        apply chain_head_ne_tree_head (P u) (P u') e.val i.val j.val (z'.val + 1) j'.val
          Vector.length_toList hlr
        have h1 : (blocks (chainInput (P u) e.val i.val j.val
            (chainVal (spongePerm t₀ π) (P u) (starts u) e i j.val).toList)).head (blocks_ne_nil _) = x := by
          simp [hx_eq]
        have h2 : (blocks (treeInput (P u') (z'.val + 1) j'.val (l'.toList ++ r'.toList))).head (blocks_ne_nil _) = x := by
          change blocks (treeInput (P u') (z'.val + 1) j'.val (l'.toList ++ r'.toList)) = [x] at htb
          simp [htb]
        exact h1.trans h2.symm
      · obtain ⟨u', e', i', j', w', hcb, _, hne⟩ := hChain
        obtain ⟨hu, he, hi, hj, hw⟩ := isChainBlock_inj hP hcb hx_eq
        exact hne (hw.trans (congr (congr (congr (congr (congrArg (chainVal (spongePerm t₀ π))
          (congrArg P hu.symm)) (congrArg starts hu.symm)) he.symm) hi.symm) (congrArg Fin.val hj.symm)))
      · obtain ⟨_, _, _, _, _, _, _, _, _, hsm, _⟩ := hDig
        simp [initSlotMemo] at hsm
    · -- Honest `WOTS_PK` prefix (length `1 ≤ k ≤ 13`)
      have hlen_k : ((honWotsPkTail t₀ π P starts u e).take k).length = k := by
        rw [List.length_take, honWotsPkTail_length]; omega
      have hhd_eq : ((honWotsPkTail t₀ π P starts u e).take k).head
            (List.ne_nil_of_length_pos (by omega)) =
          (blocks (wotsPkInput (P u) e.val (endsBytes fun i ↦
            chainVal (spongePerm t₀ π) (P u) (starts u) e i 3))).head (blocks_ne_nil _) := by
        have htail_cons : ∀ (φ : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (b : QuantumBridge.X) (l : List QuantumBridge.X),
            (absorbTail φ (b :: l)).head? = some b := fun φ b l ↦ by
          induction l using List.reverseRecOn with
          | nil => simp [absorbTail_singleton]
          | append_singleton l a ih =>
              rw [← List.cons_append, absorbTail_append_singleton, List.head?_append_of_ne_nil]
              · exact ih
              · intro h0; rw [h0] at ih; simp at ih
        have h1 : (honWotsPkTail t₀ π P starts u e).head? =
            (blocks (wotsPkInput (P u) e.val (endsBytes fun i ↦
              chainVal (spongePerm t₀ π) (P u) (starts u) e i 3))).head? := by
          unfold honWotsPkTail
          dsimp only
          set bs := blocks (wotsPkInput (P u) e.val (endsBytes fun i ↦
            chainVal (spongePerm t₀ π) (P u) (starts u) e i 3))
          have hne_bs : bs ≠ [] := blocks_ne_nil _
          rcases hbs : bs with _ | ⟨b0, rest⟩
          · exact absurd hbs hne_bs
          · rw [htail_cons]; rfl
        have h2 : ((honWotsPkTail t₀ π P starts u e).take k).head? =
            (honWotsPkTail t₀ π P starts u e).head? := by
          rw [List.head?_eq_getElem?, List.head?_eq_getElem?, List.getElem?_take_of_lt (by omega)]
        rw [List.head?_eq_some_head (List.ne_nil_of_length_pos (by omega))] at h2
        rw [List.head?_eq_some_head (blocks_ne_nil _)] at h1
        exact Option.some.inj (h2.trans h1)
      by_cases hk1_eq : k = 1
      · rw [dite_eq_left (by omega)] at htgt
        dsimp only at htgt
        split_ifs at htgt with hTree hChain hDig
        · obtain ⟨u', z', j', l', r', htb, _⟩ := hTree
          have hlr : (l'.toList ++ r'.toList).length = 2 * N := by
            rw [List.length_append, Vector.length_toList, Vector.length_toList]; omega
          apply tree_head_ne_wotsPk_head (P u') (P u) (z'.val + 1) j'.val e.val hlr (wordsBytes_length _)
          have h2 : (blocks (treeInput (P u') (z'.val + 1) j'.val (l'.toList ++ r'.toList))).head (blocks_ne_nil _) =
              ((honWotsPkTail t₀ π P starts u e).take k).head (List.ne_nil_of_length_pos (by omega)) := by
            simp [IsTreeBlock] at htb; simp [htb]
          exact h2.trans hhd_eq
        · obtain ⟨u', e', i', j', w', hcb, _, _⟩ := hChain
          apply chain_head_ne_wotsPk_head (P u') (P u) e'.val i'.val j'.val e.val
            Vector.length_toList (wordsBytes_length _)
          have h2 : (blocks (chainInput (P u') e'.val i'.val j'.val w'.toList)).head (blocks_ne_nil _) =
              ((honWotsPkTail t₀ π P starts u e).take k).head (List.ne_nil_of_length_pos (by omega)) := by
            simp [IsChainBlock] at hcb; simp [hcb]
          exact h2.trans hhd_eq
        · obtain ⟨_, _, _, _, _, _, _, _, _, hsm, _⟩ := hDig
          simp [initSlotMemo] at hsm
      · rw [dite_eq_right (by omega)] at htgt
        by_cases hk13_eq : k = 13
        · rw [dite_eq_left (by omega)] at htgt
          dsimp only at htgt
          split_ifs at htgt with hPk
          · obtain ⟨u', e', hhd', hcond⟩ := hPk
            have hhd_hon : IsWotsPkHead P (((honWotsPkTail t₀ π P starts u e).take k).head
                (List.ne_nil_of_length_pos (by omega))) u e :=
              ⟨fun i ↦ chainVal (spongePerm t₀ π) (P u) (starts u) e i 3, hhd_eq.symm⟩
            obtain ⟨hu, he⟩ := isWotsPkHead_inj hP hhd' hhd_hon
            subst hu; subst he
            rcases hcond with ⟨_, hne⟩ | ⟨hb0, he1⟩
            · apply hne
              rw [hk13_eq, ← honWotsPkTail_length t₀ π P starts u' e', List.take_length]
            · rw [hb0, pow_zero] at he_act
              omega
        · rw [dite_eq_right (by omega)] at htgt; cases htgt
    · -- Honest `TREE` (length 1)
      have hlr0 : ((nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) zh.val (2 * j.val)).toList ++
          (nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) zh.val (2 * j.val + 1)).toList).length = 2 * N := by
        rw [List.length_append, Vector.length_toList, Vector.length_toList]; omega
      have hlen1 : (blocks (treeInput (P u) (zh.val + 1) j.val
          ((nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) zh.val (2 * j.val)).toList ++
           (nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) zh.val (2 * j.val + 1)).toList))).length = 1 :=
        blocks_tree_length (P u) (zh.val + 1) j.val hlr0
      rw [dite_eq_left hlen1] at htgt
      dsimp only at htgt
      set x := (blocks (treeInput (P u) (zh.val + 1) j.val
          ((nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) zh.val (2 * j.val)).toList ++
           (nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) zh.val (2 * j.val + 1)).toList))).head
        (List.ne_nil_of_length_pos (by omega))
      have hx_eq : blocks (treeInput (P u) (zh.val + 1) j.val
          ((nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) zh.val (2 * j.val)).toList ++
           (nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) zh.val (2 * j.val + 1)).toList)) = [x] := by
        rcases h : blocks (treeInput (P u) (zh.val + 1) j.val
            ((nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) zh.val (2 * j.val)).toList ++
             (nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) zh.val (2 * j.val + 1)).toList)) with _ | ⟨a, as⟩
        · rw [h] at hlen1; simp at hlen1
        · rw [h] at hlen1; have := List.eq_nil_of_length_eq_zero (by simpa using hlen1)
          subst this; simp [x, h]
      split_ifs at htgt with hTree hChain hDig
      · obtain ⟨u', z', j', l', r', htb, hcond⟩ := hTree
        obtain ⟨hu, hz, hj, hl, hr⟩ := isTreeBlock_inj hP htb hx_eq
        rcases hcond with ⟨_, hne⟩ | hsurr
        · exact hne (Prod.ext
            (hl.trans (congr (congr (congr (congr (congrArg (nodeVal b (spongePerm t₀ π))
              (congrArg P hu.symm)) (congrArg starts hu.symm)) (congrArg surr hu.symm))
              (congrArg Fin.val hz.symm)) (congrArg (2 * ·) hj.symm)))
            (hr.trans (congr (congr (congr (congr (congrArg (nodeVal b (spongePerm t₀ π))
              (congrArg P hu.symm)) (congrArg starts hu.symm)) (congrArg surr hu.symm))
              (congrArg Fin.val hz.symm)) (congrArg (fun k ↦ 2 * k + 1) hj.symm))))
        · rw [hj, congrArg Fin.val hz] at hsurr
          exact isActiveNode_not_isSurrogateNode hact hsurr
      · obtain ⟨u', e', i', j', w', hcb, _, _⟩ := hChain
        apply chain_head_ne_tree_head (P u') (P u) e'.val i'.val j'.val (zh.val + 1) j.val
          Vector.length_toList hlr0
        have h1 : (blocks (chainInput (P u') e'.val i'.val j'.val w'.toList)).head (blocks_ne_nil _) = x := by
          change blocks (chainInput (P u') e'.val i'.val j'.val w'.toList) = [x] at hcb
          simp [hcb]
        have h2 : (blocks (treeInput (P u) (zh.val + 1) j.val
            ((nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) zh.val (2 * j.val)).toList ++
             (nodeVal b (spongePerm t₀ π) (P u) (starts u) (surr u) zh.val (2 * j.val + 1)).toList))).head (blocks_ne_nil _) = x := by
          simp [hx_eq]
        exact h1.trans h2.symm
      · obtain ⟨_, _, _, _, _, _, _, _, _, hsm, _⟩ := hDig
        simp [initSlotMemo] at hsm

end InitialMass

/-! ### Zero mass jump across signing transitions (`preSignGoodSet`) -/

theorem xmssTarget_updateSlotMemo_of_not_fresh (b : Fin (H + 1)) {n : ℕ}
    (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    {P : Fin n → Word} (hP : GoodP P) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (sm : SlotMemo n) (u : Fin n) (e : Idx) (msg : Msg)
    (res : Option (Bytes × List ℕ)) (hnf : sm (u, e) ≠ .fresh) :
    xmssTarget b t₀ π P starts surr (updateSlotMemo sm u e msg res) =
      xmssTarget b t₀ π P starts surr sm := by
  classical
  let roots : Fin n → Word := fun u' ↦ rootVal b (spongePerm t₀ π) (P u') (starts u') (surr u')
  have hiff : ∀ (u' : Fin n) (e' : Idx) (m₀ : Msg) (R₀ : Word) (d₀ : List ℕ),
      (∃ b, updateSlotMemo sm u e msg res (u', e') = .signed m₀ R₀ d₀ b) ↔
      (∃ b, sm (u', e') = .signed m₀ R₀ d₀ b) := by
    intro u' e' m₀ R₀ d₀
    unfold updateSlotMemo
    by_cases h : (u', e') = (u, e)
    · rw [h, Function.update_self]
      cases hsm : sm (u, e) with
      | fresh => exact absurd hsm hnf
      | signed m₁ R₁ d₁ b₁ =>
          constructor
          · rintro ⟨_, hEq⟩; cases hEq; exact ⟨b₁, rfl⟩
          · rintro ⟨_, hEq⟩; cases hEq; exact ⟨true, rfl⟩
      | aborted => simp
    · rw [Function.update_of_ne h]
  funext tl
  unfold xmssTarget
  by_cases h1 : tl.length = 1
  · rw [dite_eq_left h1, dite_eq_left h1]
    dsimp only
    let φ₀ := spongePerm t₀ π
    set x := tl.head (List.ne_nil_of_length_pos (by omega))
    by_cases hTree : ∃ (u' : Fin n) (z : Fin H) (j : Fin (2 ^ (H - (z.val + 1)))) (l r : Word),
        IsTreeBlock P x u' z j l r ∧
        ((IsActiveNode b (z.val + 1) j.val ∧
          (l, r) ≠ (nodeVal b φ₀ (P u') (starts u') (surr u') z.val (2 * j.val),
                    nodeVal b φ₀ (P u') (starts u') (surr u') z.val (2 * j.val + 1))) ∨
         IsSurrogateNode b (z.val + 1) j.val)
    · rw [dite_eq_left hTree, dite_eq_left hTree]
    · rw [dite_eq_right hTree, dite_eq_right hTree]
      by_cases hChain : ∃ (u' : Fin n) (e' : Idx) (i : Fin V) (j : Fin 3) (w : Word),
          IsChainBlock P x u' e' i j w ∧ e'.val < 2 ^ b.val ∧
          w ≠ chainVal φ₀ (P u') (starts u') e' i j.val
      · rw [dite_eq_left hChain, dite_eq_left hChain]
      · rw [dite_eq_right hChain, dite_eq_right hChain]
        by_cases hDig1 : ∃ (u' : Fin n) (e' : Idx) (m : Msg) (R : Word) (m₀ : Msg) (R₀ : Word)
            (d₀ : List ℕ) (reused : Bool),
            x = digitsBlock (P u') (roots u') e' m R ∧
            updateSlotMemo sm u e msg res (u', e') = .signed m₀ R₀ d₀ reused ∧
            (m, R) ≠ (m₀, R₀)
        · have hDig2 : ∃ (u' : Fin n) (e' : Idx) (m : Msg) (R : Word) (m₀ : Msg) (R₀ : Word)
              (d₀ : List ℕ) (reused : Bool),
              x = digitsBlock (P u') (roots u') e' m R ∧
              sm (u', e') = .signed m₀ R₀ d₀ reused ∧
              (m, R) ≠ (m₀, R₀) := by
            obtain ⟨u', e', m, R, m₀, R₀, d₀, b, h1', h2', h3'⟩ := hDig1
            obtain ⟨b', hb'⟩ := (hiff u' e' m₀ R₀ d₀).1 ⟨b, h2'⟩
            exact ⟨u', e', m, R, m₀, R₀, d₀, b', h1', hb', h3'⟩
          rw [dite_eq_left hDig1, dite_eq_left hDig2]
          obtain ⟨b1, hx1, hsm1, _⟩ := hDig1.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
          obtain ⟨b2, hx2, hsm2, _⟩ := hDig2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
          obtain ⟨hPu, _, he, _, _⟩ := digitsBlock_inj (hx1.symm.trans hx2)
          have hu : hDig1.choose = hDig2.choose := hP.1 hPu
          obtain ⟨b1', hsm1'⟩ := (hiff _ _ _ _ _).1 ⟨b1, hsm1⟩
          have hpair : (hDig1.choose, hDig1.choose_spec.choose) = (hDig2.choose, hDig2.choose_spec.choose) :=
            Prod.ext hu he
          have hsm1'' := ((congrArg sm hpair).symm.trans hsm1').symm.trans hsm2
          have hd_eq := (SlotState.signed.inj hsm1'').2.2.1
          exact congrArg (fun d ↦ some (wordOfDigits d)) hd_eq
        · have hDig2 : ¬∃ (u' : Fin n) (e' : Idx) (m : Msg) (R : Word) (m₀ : Msg) (R₀ : Word)
              (d₀ : List ℕ) (reused : Bool),
              x = digitsBlock (P u') (roots u') e' m R ∧
              sm (u', e') = .signed m₀ R₀ d₀ reused ∧
              (m, R) ≠ (m₀, R₀) := by
            rintro ⟨u', e', m, R, m₀, R₀, d₀, b, h1', h2', h3'⟩
            obtain ⟨b', hb'⟩ := (hiff u' e' m₀ R₀ d₀).2 ⟨b, h2'⟩
            exact hDig1 ⟨u', e', m, R, m₀, R₀, d₀, b', h1', hb', h3'⟩
          rw [dite_eq_right hDig1, dite_eq_right hDig2]
  · rw [dite_eq_right h1, dite_eq_right h1]

/-- **Zero mass jump on fresh signing transition**: when `sm (u, e) = .fresh` and `r` lies in
`preSignGoodSet π P roots W_tree u e x_c h`, updating `sm` with `(R_w, digitsOfWord h)` adds no
new member of `TargetBad7` on `union W_tree r.1`. -/
theorem preSignGoodSet_targetBad7_subset {b : Fin (H + 1)} {n : ℕ}
    {t₀ : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {P : Fin n → Word} (hP : GoodP P) {starts : Fin n → Idx → Fin V → Word} {surr : Fin n → Fin H → Word}
    {W_tree : Hw QuantumBridge.X QuantumBridge.Z} {sm : SlotMemo n}
    {u : Fin n} {e : Idx} {msg : Msg} {R_w h : Word}
    (hfresh : sm (u, e) = .fresh)
    {r : HwReg QuantumBridge.X QuantumBridge.Z M0}
    (hpre : r ∈ preSignGoodSet π P (fun u' ↦ rootVal b (spongePerm t₀ π) (P u') (starts u') (surr u'))
      W_tree u e (digitsBlock (P u) (rootVal b (spongePerm t₀ π) (P u) (starts u) (surr u)) e msg R_w) h)
    (hmem : liveEv W_tree (TargetBad7 π xmssOut
      (xmssTarget b t₀ π P starts surr (updateSlotMemo sm u e msg (some (R_w.toList, digitsOfWord h))))) r) :
    liveEv W_tree (TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr sm)) r := by
  classical
  let roots : Fin n → Word := fun u' ↦ rootVal b (spongePerm t₀ π) (P u') (starts u') (surr u')
  let sm' := updateSlotMemo sm u e msg (some (R_w.toList, digitsOfWord h))
  rcases hmem with hnotG | ⟨tl, y, htgt', hreach⟩
  · exact Or.inl hnotG
  · -- If `xmssTarget b ... sm tl = some y`, already in old `TargetBad7`!
    by_cases hold : xmssTarget b t₀ π P starts surr sm tl = some y
    · exact Or.inr ⟨tl, y, hold, hreach⟩
    · -- Otherwise `tl` MUST be a length-1 `DIGITS` target for the newly signed slot `(u, e)`.
      exfalso
      have hlen1 : tl.length = 1 := by
        unfold xmssTarget at htgt' hold
        by_cases h1 : tl.length = 1
        · exact h1
        · rw [dite_eq_right h1] at htgt' hold
          exact absurd htgt' hold
      set x' := tl.head (List.ne_nil_of_length_pos (by omega))
      have htl_eq : tl = [x'] := by
        rcases htl : tl with _ | ⟨a, as⟩
        · rw [htl] at hlen1; simp at hlen1
        · rw [htl] at hlen1; have := List.eq_nil_of_length_eq_zero (by simpa using hlen1)
          subst this; simp [x', htl]
      unfold xmssTarget at htgt' hold
      rw [dite_eq_left hlen1] at htgt' hold
      dsimp only at htgt' hold
      by_cases hTree : ∃ (u' : Fin n) (z : Fin H) (j : Fin (2 ^ (H - (z.val + 1)))) (l r : Word),
          IsTreeBlock P x' u' z j l r ∧
          ((IsActiveNode b (z.val + 1) j.val ∧
            (l, r) ≠ (nodeVal b (spongePerm t₀ π) (P u') (starts u') (surr u') z.val (2 * j.val),
                      nodeVal b (spongePerm t₀ π) (P u') (starts u') (surr u') z.val (2 * j.val + 1))) ∨
           IsSurrogateNode b (z.val + 1) j.val)
      · rw [dite_eq_left hTree] at htgt' hold; exact hold htgt'
      · rw [dite_eq_right hTree] at htgt' hold
        by_cases hChain : ∃ (u' : Fin n) (e' : Idx) (i : Fin V) (j : Fin 3) (w : Word),
            IsChainBlock P x' u' e' i j w ∧ e'.val < 2 ^ b.val ∧
            w ≠ chainVal (spongePerm t₀ π) (P u') (starts u') e' i j.val
        · rw [dite_eq_left hChain] at htgt' hold; exact hold htgt'
        · rw [dite_eq_right hChain] at htgt' hold
          by_cases hDig' : ∃ (u' : Fin n) (e' : Idx) (m' : Msg) (R' : Word) (m₀ : Msg) (R₀ : Word)
              (d₀ : List ℕ) (reused : Bool),
              x' = digitsBlock (P u') (roots u') e' m' R' ∧
              sm' (u', e') = .signed m₀ R₀ d₀ reused ∧ (m', R') ≠ (m₀, R₀)
          · rw [dite_eq_left hDig'] at htgt'
            have hdig_ex : ∃ (u' : Fin n) (e' : Idx) (m' : Msg) (R' : Word) (m₀ : Msg) (R₀ : Word)
                (d₀ : List ℕ) (reused : Bool),
                x' = digitsBlock (P u') (roots u') e' m' R' ∧
                sm' (u', e') = .signed m₀ R₀ d₀ reused ∧ (m', R') ≠ (m₀, R₀) ∧
                y = wordOfDigits d₀ := by
              obtain ⟨reused, hx', hsm', hne'⟩ :=
                hDig'.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
              exact ⟨_, _, _, _, _, _, _, reused, hx', hsm', hne', (Option.some.inj htgt').symm⟩
            obtain ⟨u', e', m', R', m₀, R₀, d₀, reused, hx', hsm', hne', hy_d0⟩ := hdig_ex
            have hue : (u', e') = (u, e) := by
              by_contra hne_ue
              have hsm_old : sm (u', e') = .signed m₀ R₀ d₀ reused :=
                (Function.update_of_ne hne_ue _ sm).symm.trans hsm'
              have hold_eq : xmssTarget b t₀ π P starts surr sm [x'] = some (wordOfDigits d₀) := by
                rw [hx']
                exact xmssTarget_digits (b := b) (t₀ := t₀) (π := π) (starts := starts) (surr := surr) hP hsm_old hne'
              rw [← htl_eq, ← hy_d0] at hold_eq
              have hdig_old : (if hDig : ∃ (u : Fin n) (e : Idx) (m : Msg) (R : Word) (m₀ : Msg)
                    (R₀ : Word) (d₀ : List ℕ) (reused : Bool),
                    x' = digitsBlock (P u) (roots u) e m R ∧
                    sm (u, e) = .signed m₀ R₀ d₀ reused ∧ (m, R) ≠ (m₀, R₀) then
                  some (wordOfDigits hDig.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose)
                else none) = some y := by
                unfold xmssTarget at hold_eq
                rw [dite_eq_left hlen1] at hold_eq
                dsimp only at hold_eq
                rw [dite_eq_right hTree, dite_eq_right hChain] at hold_eq
                exact hold_eq
              exact hold hdig_old
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hue
            have hsm'_val : sm' (u', e') = .signed msg R_w (digitsOfWord h) false := by
              have hlenR : R_w.toList.length = N := Vector.length_toList
              simp only [sm', updateSlotMemo, Function.update_self, hfresh, dite_eq_left hlenR]
              exact congrArg (fun v ↦ SlotState.signed msg v (digitsOfWord h) false)
                (Vector.ext fun k hk ↦ by simp [Vector.getElem_toList])
            have hsm_eq := hsm'.symm.trans hsm'_val
            obtain ⟨hm0_eq, hR0_eq, hd0_eq, _⟩ := SlotState.signed.inj hsm_eq
            have hy_eq : y = h := by rw [hy_d0, hd0_eq, wordOfDigits_digitsOfWord]
            have hx'_ne : x' ≠ digitsBlock (P u') (roots u') e' msg R_w := by
              intro heq
              obtain ⟨_, _, _, hm_eq, hR_eq⟩ := digitsBlock_inj (hx'.symm.trans heq)
              exact hne' (Prod.ext (hm_eq.trans hm0_eq.symm) (hR_eq.trans hR0_eq.symm))
            have hx'_ue : isDigitsUE P roots u' e' x' := ⟨m', R', hx'⟩
            -- Extract `hashOf1Block π (unionDbs W_tree r.1) x' = some h` from `hreach` on `[x']`!
            obtain ⟨⟨z, xi, w, ⟨t0, zp, xp, a, zi, b, htl_snoc, ht0, hka, hπp, hkb, hzeq⟩, hhw, hyw⟩, _⟩ := hreach
            rw [htl_eq] at htl_snoc
            have ht0_nil : t0 = [] := by
              have hlen0 := congrArg List.length htl_snoc
              simp at hlen0
              exact hlen0
            subst ht0_nil
            simp only [List.nil_append, List.cons.injEq, and_true] at htl_snoc
            have hxp_eq : xp = x' := htl_snoc.symm
            subst hxp_eq
            have hzp0 : zp = 0 := isTail_nil_iff.1 ht0
            subst hzp0
            simp only [zero_add] at hπp
            have hhash : hashOf1Block π (unionDbs W_tree r.1) x' = some h := by
              unfold hashOf1Block
              have hk_eq : (unionDbs W_tree r.1).2.1 x' = some a := by
                have h : (unionDbs W_tree r.1).2.1 x' = (union W_tree r.1).k x' := by
                  unfold unionDbs union hwView DbReg.toDbs; dsimp only
                  cases W_tree.2.1 x' <;> rfl
                exact h.trans hka
              have hk'_eq : (unionDbs W_tree r.1).2.2 (π (x', a)).1 = some b := by
                have h : (unionDbs W_tree r.1).2.2 (π (x', a)).1 = (union W_tree r.1).k' (π (x', a)).1 := by
                  unfold unionDbs union hwView DbReg.toDbs; dsimp only
                  cases W_tree.2.2 (π (x', a)).1 <;> rfl
                rw [h, hπp]; exact hkb
              have hh_eq : (unionDbs W_tree r.1).1 ((π (x', a)).2 + b) = some w := by
                have h : (unionDbs W_tree r.1).1 ((π (x', a)).2 + b) = (union W_tree r.1).h ((π (x', a)).2 + b) := by
                  unfold unionDbs union hwView DbReg.toDbs; dsimp only
                  cases W_tree.1 ((π (x', a)).2 + b) <;> rfl
                rw [h, hπp, ← hzeq]; exact hhw
              rw [hk_eq]
              dsimp only
              rw [hk'_eq]
              dsimp only
              rw [hh_eq]
              dsimp only
              simp only [Option.some.injEq]
              rw [hπp, ← hy_eq, hyw]; rfl
            exact hpre x' hx'_ne hx'_ue hhash
          · rw [dite_eq_right hDig'] at htgt'; cases htgt'

/-- Pathwise agreement between the logged transcript `log`, the `memoAbort` memo `memo`,
and `evalRun`'s slot memo `sm`. -/
def LogSlotAgree (b : Fin (H + 1)) {n : ℕ} (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (log : Log n) (memo : SigMemo n) (sm : SlotMemo n) : Prop :=
  (∀ u e msg sig, memo (u, e, msg) = some sig →
    ∃ entry ∈ log, entry.1.1 = u ∧ entry.1.2.1 = e) ∧
  (∀ u e, (¬∃ entry ∈ log, entry.1.1 = u ∧ entry.1.2.1 = e) → sm (u, e) = .fresh) ∧
  (∀ u e, NoTargetIndexReused u log →
    ∀ entry ∈ log, entry.1.1 = u → entry.1.2.1 = e → ∀ sig_s, entry.2 = some sig_s →
      e.val < 2 ^ b.val ∧
      ∃ (R_s h_s : Word) (reused : Bool),
        sm (u, e) = .signed entry.1.2.2 R_s (digitsOfWord h_s) reused ∧
        sig_s = assembleSig b t₀ π P starts surr u e R_s.toList (digitsOfWord h_s))

theorem logSlotAgree_init (b : Fin (H + 1)) {n : ℕ} (t₀ : Triple QuantumBridge.X QuantumBridge.Z)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word) :
    LogSlotAgree b t₀ π P starts surr [] (fun _ ↦ none) (initSlotMemo n) :=
  ⟨(fun _ _ _ _ h ↦ nomatch h), (fun _ _ _ ↦ rfl), (fun _ _ _ _ h ↦ nomatch h)⟩

theorem logSlotAgree_repeat {b : Fin (H + 1)} {n : ℕ} {t₀ : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {P : Fin n → Word} {starts : Fin n → Idx → Fin V → Word} {surr : Fin n → Fin H → Word}
    {log : Log n} {memo : SigMemo n} {sm : SlotMemo n}
    (h : LogSlotAgree b t₀ π P starts surr log memo sm)
    {u : Fin n} {r : Req} {sig : Bytes} (hm : memo (u, r.1, r.2) = some sig) :
    LogSlotAgree b t₀ π P starts surr (log ++ [((u, r), some sig)]) memo sm := by
  refine ⟨fun u' e' msg' sig' h' ↦ ?_, fun u' e' hnot ↦ ?_, fun u' e' hnd entry hent hu' he' sig_s hsig ↦ ?_⟩
  · obtain ⟨entry, hent, hu', he'⟩ := h.1 u' e' msg' sig' h'
    exact ⟨entry, List.mem_append_left _ hent, hu', he'⟩
  · exact h.2.1 u' e' fun ⟨entry, hent, hu', he'⟩ ↦ hnot ⟨entry, List.mem_append_left _ hent, hu', he'⟩
  · by_cases hu_eq : u' = u
    · subst hu_eq
      -- `NoTargetIndexReused u' (log ++ [((u', r), some sig)])` is impossible since `(u', r.1)` is already in `log`!
      exfalso
      obtain ⟨e0, he0_mem, he0_u, he0_e⟩ := h.1 u' r.1 r.2 sig hm
      unfold NoTargetIndexReused at hnd
      rw [List.filter_append, List.map_append, List.nodup_append] at hnd
      have h1 : r.1 ∈ (log.filter fun entry ↦ entry.1.1 = u').map fun entry ↦ entry.1.2.1 :=
        List.mem_map.mpr ⟨e0, List.mem_filter.mpr ⟨he0_mem, by simp [he0_u]⟩, he0_e⟩
      have h2 : r.1 ∈ ([((u', r), some sig)].filter fun entry ↦ entry.1.1 = u').map fun entry ↦ entry.1.2.1 := by
        simp
      exact hnd.2.2 r.1 h1 r.1 h2 rfl
    · have hent_old : entry ∈ log := by
        rcases List.mem_append.1 hent with h1 | h2
        · exact h1
        · simp only [List.mem_singleton] at h2
          subst h2; exact absurd hu' (Ne.symm hu_eq)
      have hnd_old : NoTargetIndexReused u' log := by
        unfold NoTargetIndexReused at hnd ⊢
        rw [List.filter_append, List.map_append, List.nodup_append] at hnd
        exact hnd.1
      exact h.2.2 u' e' hnd_old entry hent_old hu' he' sig_s hsig

theorem logSlotAgree_fresh {b : Fin (H + 1)} {n : ℕ} {t₀ : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    {P : Fin n → Word} {starts : Fin n → Idx → Fin V → Word} {surr : Fin n → Fin H → Word}
    {log : Log n} {memo : SigMemo n} {sm : SlotMemo n}
    (h : LogSlotAgree b t₀ π P starts surr log memo sm)
    (u : Fin n) (r : Req) (he_r : r.1.val < 2 ^ b.val) (R_w h_w : Word) :
    let sig := assembleSig b t₀ π P starts surr u r.1 R_w.toList (digitsOfWord h_w)
    LogSlotAgree b t₀ π P starts surr (log ++ [((u, r), some sig)])
      (Function.update memo (u, r.1, r.2) (some sig))
      (updateSlotMemo sm u r.1 r.2 (some (R_w.toList, digitsOfWord h_w))) := by
  intro sig
  let sm' := updateSlotMemo sm u r.1 r.2 (some (R_w.toList, digitsOfWord h_w))
  refine ⟨fun u' e' msg' sig' h' ↦ ?_, fun u' e' hnot ↦ ?_, fun u' e' hnd entry hent hu' he' sig_s hsig ↦ ?_⟩
  · by_cases heq : (u', e', msg') = (u, r.1, r.2)
    · have hu_eq : u' = u := congrArg Prod.fst heq
      have he_eq : e' = r.1 := congrArg (fun p ↦ p.2.1) heq
      exact ⟨((u, r), some sig), List.mem_append_right _ (List.mem_singleton_self _), hu_eq.symm, he_eq.symm⟩
    · rw [Function.update_of_ne heq] at h'
      obtain ⟨entry, hent, hu', he'⟩ := h.1 u' e' msg' sig' h'
      exact ⟨entry, List.mem_append_left _ hent, hu', he'⟩
  · have hne : (u', e') ≠ (u, r.1) := fun heq ↦
      hnot ⟨((u, r), some sig), List.mem_append_right _ (List.mem_singleton_self _),
        (congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩
    have hupd : updateSlotMemo sm u r.1 r.2 (some (R_w.toList, digitsOfWord h_w)) (u', e') = sm (u', e') := by
      simp [updateSlotMemo, Function.update_of_ne hne]
    rw [hupd]
    exact h.2.1 u' e' fun ⟨entry, hent, hu', he'⟩ ↦ hnot ⟨entry, List.mem_append_left _ hent, hu', he'⟩
  · have hnd_old : NoTargetIndexReused u' log := by
      unfold NoTargetIndexReused at hnd ⊢
      rw [List.filter_append, List.map_append, List.nodup_append] at hnd
      exact hnd.1
    by_cases hue : (u', e') = (u, r.1)
    · have hu_eq : u' = u := congrArg Prod.fst hue
      have he_eq : e' = r.1 := congrArg Prod.snd hue
      subst hu_eq
      have hnot_old : ¬∃ e0 ∈ log, e0.1.1 = u' ∧ e0.1.2.1 = e' := by
        rintro ⟨e0, he0, he0u, he0e⟩
        unfold NoTargetIndexReused at hnd
        rw [List.filter_append, List.map_append, List.nodup_append] at hnd
        have h1 : e' ∈ (log.filter fun x ↦ x.1.1 = u').map fun x ↦ x.1.2.1 :=
          List.mem_map.mpr ⟨e0, List.mem_filter.mpr ⟨he0, by simp [he0u]⟩, he0e⟩
        have h2 : e' ∈ ([((u', r), some sig)].filter fun x ↦ x.1.1 = u').map fun x ↦ x.1.2.1 := by
          simp [he_eq]
        exact hnd.2.2 e' h1 e' h2 rfl
      have hent_new : entry = ((u', r), some sig) := by
        rcases List.mem_append.1 hent with h1 | h2
        · exact absurd ⟨entry, h1, hu', he'⟩ hnot_old
        · exact List.mem_singleton.mp h2
      subst hent_new
      have hsig_eq : sig_s = sig := Option.some.inj hsig.symm
      subst hsig_eq
      have hfr : sm (u', r.1) = .fresh := by rw [← he_eq]; exact h.2.1 u' e' hnot_old
      have hsm'_val : updateSlotMemo sm u' r.1 r.2 (some (R_w.toList, digitsOfWord h_w)) (u', e') =
          .signed r.2 R_w (digitsOfWord h_w) false := by
        have hlenR : R_w.toList.length = N := Vector.length_toList
        rw [he_eq]
        simp only [updateSlotMemo, Function.update_self, hfr, dite_eq_left hlenR]
        exact congrArg (fun v ↦ SlotState.signed r.2 v (digitsOfWord h_w) false)
          (Vector.ext fun k hk ↦ by simp [Vector.getElem_toList])
      exact ⟨he_eq ▸ he_r, R_w, h_w, false, hsm'_val, by rw [he_eq]⟩
    · have hent_old : entry ∈ log := by
        rcases List.mem_append.1 hent with h1 | h2
        · exact h1
        · simp only [List.mem_singleton] at h2
          subst h2
          exact absurd (Prod.ext hu'.symm he'.symm) hue
      have hupd : updateSlotMemo sm u r.1 r.2 (some (R_w.toList, digitsOfWord h_w)) (u', e') = sm (u', e') := by
        simp [updateSlotMemo, Function.update_of_ne hue]
      rw [hupd]
      exact h.2.2 u' e' hnd_old entry hent_old hu' he' sig_s hsig

end Target

/-! ## Section 2: Port bounds, empty-cell classical reads, and 6-sublayer quantum steps -/

section PortAndRead

section GenericPort

variable {X Z Y : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {π : Equiv.Perm (X × Z)} {out : X → Y}

omit [Fintype Z] [DecidableEq X] in
open scoped Classical in
/-- **A fresh `h` row of a short target event** (length `≤ 13`): outside the event, the flipping
answers of an empty `h` cell lie in one translate of the fiber of the unique short tail's target. -/
theorem card_targetBad7_updateH_le_of_tgt [DecidableEq Y] {tgt : List X → Option Y} {Fb : ℕ}
    (hF : ∀ t y, tgt t = some y → (Finset.univ.filter fun x ↦ out x = y).card ≤ Fb) {D : Dbs X Z}
    (hD : D ∉ TargetBad7 π out tgt) {z : Z} (hz : D.h z = none) :
    (Finset.univ.filter fun u : X ↦
      ({ D with h := Function.update D.h z (some u) } : Dbs X Z) ∈ TargetBad7 π out tgt).card ≤ Fb := by
  obtain ⟨hG, hT⟩ := not_mem_targetBad7_iff.1 hD
  have key : ∀ u, ({ D with h := Function.update D.h z (some u) } : Dbs X Z) ∈
      TargetBad7 π out tgt →
      ∃ s xi y, IsHeadTail π D s z xi ∧ s.length ≤ 13 ∧ tgt s = some y ∧ y = out (xi + u) := by
    rintro u (h | ⟨s, y, hs, hr, hl⟩)
    · exact absurd ((good7_update_h_iff _).2 hG) h
    rcases (reaches_updateH_iff hz).1 hr with hr | ⟨xi, hi, he⟩
    · exact absurd ⟨hr, hl⟩ (hT s y hs)
    · exact ⟨s, xi, y, hi, hl, hs, he⟩
  rcases (Finset.univ.filter fun u : X ↦ ({ D with h := Function.update D.h z (some u) } : Dbs X Z) ∈
      TargetBad7 π out tgt).eq_empty_or_nonempty with he | ⟨u0, hu0⟩
  · simp [he]
  obtain ⟨s0, xi0, y0, hi0, hl0, hs0, -⟩ := key u0 (Finset.mem_filter.1 hu0).2
  have hsub : ∀ u ∈ (Finset.univ.filter fun u : X ↦
      ({ D with h := Function.update D.h z (some u) } : Dbs X Z) ∈ TargetBad7 π out tgt),
      out (xi0 + u) = y0 := by
    intro u hu
    obtain ⟨s, xi, y, hi, hl, hs, he⟩ := key u (Finset.mem_filter.1 hu).2
    obtain rfl := hG.tail7_unique ⟨hi.isTail, hl⟩ ⟨hi0.isTail, hl0⟩
    obtain rfl := (hi.unique hi0).2
    obtain rfl := Option.some_injective _ (hs.symm.trans hs0)
    exact he.symm
  exact (Finset.card_le_card_of_injOn (xi0 + ·) (fun u hu ↦ by simp [hsub u hu])
    fun _ _ _ _ he ↦ add_left_cancel he).trans (hF s0 y0 hs0)

open scoped Classical in
/-- **Port bound of a single short target event** below `t` entries per table. -/
theorem portBound_targetBad7 [DecidableEq Y] {tgt : List X → Option Y}
    (hπ : PermGood π 18) (hS : SparseLines π) {Fb : ℕ}
    (hF : ∀ tl y, tgt tl = some y → (Finset.univ.filter fun x ↦ out x = y).card ≤ Fb) (t : ℕ) :
    PortBound (TargetBad7 π out tgt) t
      ((Fb : ℝ≥0∞) / Fintype.card X)
      ((crossBound t : ℝ≥0∞) / Fintype.card Z)
      ((crossBound t : ℝ≥0∞) / Fintype.card Z) where
  h D hD _ _ _ z hz := by
    refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
    exact (Finset.card_le_card fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu).trans
      (card_targetBad7_updateH_le_of_tgt hF hD hz)
  k D hD _ hk hk' x hx := by
    refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
    exact (Finset.card_le_card fun y hy ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy).trans
      (card_targetBad7_updateK_le hπ hS hD hk.le hk'.le hx)
  k' D hD hh hk hk' x hx := by
    refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
    exact (Finset.card_le_card fun y hy ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy).trans
      (card_targetBad7_updateK'_le hπ hS hD hh.le hk.le hk'.le hx)

end GenericPort

open scoped Classical in
/-- Concrete `PortBound` for `TargetBad7 π xmssOut (xmssTarget b ... sm)` below `T` entries. -/
theorem portBound_xmssTarget (b : Fin (H + 1)) {n : ℕ}
    {t₀ : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    (hπ : PermGood π 18) (hS : SparseLines π)
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word) (sm : SlotMemo n) (T : ℕ) :
    PortBound (TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr sm)) T
      ((2 : ℝ≥0∞) ^ 160)⁻¹
      ((crossBound T : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹)
      ((crossBound T : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹) := by
  have hpb := portBound_targetBad7 (π := π) (out := xmssOut)
    (tgt := xmssTarget b t₀ π P starts surr sm) hπ hS (Fb := 2 ^ 928)
    (fun _ y _ ↦ le_of_eq ((card_filter_congr_poly fun _ ↦ Iff.rfl).trans (card_preimage_xmssOut y))) T
  have hh : ((2 ^ 928 : ℕ) : ℝ≥0∞) / (Fintype.card QuantumBridge.X : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
    rw [card_keccakRate, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv,
      show (2 : ℝ≥0∞) ^ 1088 = 2 ^ 928 * 2 ^ 160 by rw [← pow_add],
      ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]
  have hk : (crossBound T : ℝ≥0∞) / (Fintype.card QuantumBridge.Z : ℝ≥0∞) =
      (crossBound T : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
    rw [card_keccakCapacity, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
  rw [hh, hk] at hpb
  exact hpb

/-! ### Polymorphic empty-cell classical read bound on `diagMass` -/

/-- Polymorphic lift of a predicate/set on `HwReg X Z M0` to `A × HwReg X Z M0`. -/
def liftHw {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {A : QReg} (S : Set (HwReg X Z M0)) :
    Set (QReg.of (A × QReg.of (HwReg X Z M0))) :=
  {p | p.2 ∈ S}

private theorem upClosed_throughUnion {X Z : Type} [DecidableEq X] [DecidableEq Z]
    (W : Hw X Z) {S : Set (Dbs X Z)} (hS : UpClosed S) : UpClosed (throughUnion W S) where
  h D hD z u hz := by
    change union W (Function.update D.h z (some u), D.k, D.k') ∈ S
    by_cases hWz : W.1 z = none
    · have hEq : union W (Function.update D.h z (some u), D.k, D.k') =
          { union W (D.h, D.k, D.k') with h := Function.update (union W (D.h, D.k, D.k')).h z (some u) } := by
        cases D
        refine Dbs.mk.injEq .. |>.mpr ⟨funext fun a ↦ ?_, rfl, rfl⟩
        by_cases ha : a = z
        · subst ha; simp [union, hwView, DbReg.toDbs, hWz]
        · simp [union, hwView, DbReg.toDbs, ha]
      rw [hEq]
      exact hS.h _ hD z u (by simp [union, hwView, DbReg.toDbs, hWz, hz])
    · have hEq : union W (Function.update D.h z (some u), D.k, D.k') = union W (D.h, D.k, D.k') := by
        cases D
        refine Dbs.mk.injEq .. |>.mpr ⟨funext fun a ↦ ?_, rfl, rfl⟩
        by_cases ha : a = z
        · subst ha; obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hWz; simp [hwView, hv]
        · simp [hwView, ha]
      rw [hEq]; exact hD
  k D hD x u hx := by
    change union W (D.h, Function.update D.k x (some u), D.k') ∈ S
    by_cases hWx : W.2.1 x = none
    · have hEq : union W (D.h, Function.update D.k x (some u), D.k') =
          { union W (D.h, D.k, D.k') with k := Function.update (union W (D.h, D.k, D.k')).k x (some u) } := by
        cases D
        refine Dbs.mk.injEq .. |>.mpr ⟨rfl, funext fun a ↦ ?_, rfl⟩
        by_cases ha : a = x
        · subst ha; simp [union, hwView, DbReg.toDbs, hWx]
        · simp [union, hwView, DbReg.toDbs, ha]
      rw [hEq]
      exact hS.k _ hD x u (by simp [union, hwView, DbReg.toDbs, hWx, hx])
    · have hEq : union W (D.h, Function.update D.k x (some u), D.k') = union W (D.h, D.k, D.k') := by
        cases D
        refine Dbs.mk.injEq .. |>.mpr ⟨rfl, funext fun a ↦ ?_, rfl⟩
        by_cases ha : a = x
        · subst ha; obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hWx; simp [hwView, hv]
        · simp [hwView, ha]
      rw [hEq]; exact hD
  k' D hD x u hx := by
    change union W (D.h, D.k, Function.update D.k' x (some u)) ∈ S
    by_cases hWx : W.2.2 x = none
    · have hEq : union W (D.h, D.k, Function.update D.k' x (some u)) =
          { union W (D.h, D.k, D.k') with k' := Function.update (union W (D.h, D.k, D.k')).k' x (some u) } := by
        cases D
        refine Dbs.mk.injEq .. |>.mpr ⟨rfl, rfl, funext fun a ↦ ?_⟩
        by_cases ha : a = x
        · subst ha; simp [union, hwView, DbReg.toDbs, hWx]
        · simp [union, hwView, DbReg.toDbs, ha]
      rw [hEq]
      exact hS.k' _ hD x u (by simp [union, hwView, DbReg.toDbs, hWx, hx])
    · have hEq : union W (D.h, D.k, Function.update D.k' x (some u)) = union W (D.h, D.k, D.k') := by
        cases D
        refine Dbs.mk.injEq .. |>.mpr ⟨rfl, rfl, funext fun a ↦ ?_⟩
        by_cases ha : a = x
        · subst ha; obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hWx; simp [hwView, hv]
        · simp [hwView, ha]
      rw [hEq]; exact hD

section PolyEmptyRead

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Nonempty X]
  [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z]

instance instFintypeHwReadOptResult (c : HwRead X Z M0) : Fintype (hwReadOptResult c) :=
  match c with
  | .readH _ _ => inferInstanceAs (Fintype (Option X))
  | .readK _ _ => inferInstanceAs (Fintype (Option Z))
  | .readK' _ _ => inferInstanceAs (Fintype (Option Z))

/-- Exact diagonal-mass growth of `cellRead w a` on a state supported on `D a = none` (and `w a = none`),
with no `NoBot` assumption required. -/
private theorem sum_cellRead_empty_le {A Y : Type} [Fintype A] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (a : A) (B : Database A Y → Prop) [DecidablePred B]
    (D : Database A Y) (hD : D a = none)
    {M : ℕ} (hcard : ¬B D → (Finset.univ.filter fun y : Y ↦ B (Function.update D a (some y))).card ≤ M) :
    ∑ o : Option Y, ∑ D' : Database A Y,
        (if B D' then (1 : ℝ) else 0) * ((cellRead Database.empty a o D' D).re * (cellRead Database.empty a o D' D).re +
          (cellRead Database.empty a o D' D).im * (cellRead Database.empty a o D' D).im) ≤
      (if B D then 1 else 0) + (M : ℝ) / Fintype.card Y := by
  classical
  have hreal (o : Option Y) (D' : Database A Y) :
      cellRead (Database.empty : Database A Y) a o D' D =
        if (∀ a', a' ≠ a → D' a' = D a') then ((cr (D' a) o * cr o (D a) : ℝ) : ℂ) else 0 := by
    have hmul : cellRead (Database.empty : Database A Y) a o D' D =
        ∑ u : Database A Y, (compressAt Y a D' u * (if u a = o then (1 : ℂ) else 0)) * compressAt Y a u D := by
      unfold cellRead
      simp only [Database.empty]
      rw [Matrix.mul_apply]
      simp only [mul_diagonal]
    rw [hmul]
    have hc (u v : Database A Y) :
        compressAt Y a u v =
          if (∀ a', a' ≠ a → u a' = v a') then ((cr (u a) (v a) : ℝ) : ℂ) else 0 := by
      rw [compressAt_apply' a u v]
      split_ifs
      · rw [cellCompress_eq_cr]
      · rfl
    by_cases hrest : ∀ a', a' ≠ a → D' a' = D a'
    · rw [ite_eq_left hrest]
      rw [Finset.sum_eq_single (Function.update D a o)]
      · have h1 : ∀ a', a' ≠ a → D' a' = Function.update D a o a' := fun a' ha' ↦ by
          rw [Function.update_of_ne ha']; exact hrest a' ha'
        have h2 : ∀ a', a' ≠ a → Function.update D a o a' = D a' := fun a' ha' ↦ by
          rw [Function.update_of_ne ha']
        rw [hc D' _, hc _ D, ite_eq_left h1, ite_eq_left h2]
        simp [Complex.ofReal_mul]
      · intro u _ hu
        by_cases hu_o : u a = o
        · have hne : ∃ a', a' ≠ a ∧ u a' ≠ D a' := by
            by_contra hall; push Not at hall
            apply hu; funext a'
            by_cases ha' : a' = a
            · subst ha'; rw [Function.update_self, hu_o]
            · rw [Function.update_of_ne ha']; exact hall a' ha'
          have h2 : ¬(∀ a', a' ≠ a → u a' = D a') := fun hh ↦ let ⟨a', ha', hne'⟩ := hne; hne' (hh a' ha')
          rw [hc u D, ite_eq_right h2, mul_zero]
        · simp [hu_o]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hrest]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases h2 : ∀ a', a' ≠ a → u a' = D a'
      · have h1 : ¬(∀ a', a' ≠ a → D' a' = u a') := fun hh ↦ hrest fun a' ha' ↦ (hh a' ha').trans (h2 a' ha')
        rw [hc D' u, ite_eq_right h1, zero_mul, zero_mul]
      · rw [hc u D, ite_eq_right h2, mul_zero]
  have hnorm (o : Option Y) (D' : Database A Y) :
      (cellRead (Database.empty : Database A Y) a o D' D).re * (cellRead Database.empty a o D' D).re +
        (cellRead Database.empty a o D' D).im * (cellRead Database.empty a o D' D).im =
      if (∀ a', a' ≠ a → D' a' = D a') then (cr (D' a) o * cr o (D a)) ^ 2 else 0 := by
    rw [hreal o D']
    split_ifs <;> simp [sq]
  simp_rw [hnorm]
  by_cases hBD : B D
  · rw [ite_eq_left hBD]
    have hle1 : ∑ o : Option Y, ∑ D' : Database A Y,
        (if B D' then (1 : ℝ) else 0) * (if ∀ a', a' ≠ a → D' a' = D a' then (cr (D' a) o * cr o (D a)) ^ 2 else 0) ≤
        ∑ o : Option Y, ∑ D' : Database A Y,
          (if ∀ a', a' ≠ a → D' a' = D a' then (cr (D' a) o * cr o (D a)) ^ 2 else 0) :=
      Finset.sum_le_sum fun o _ ↦ Finset.sum_le_sum fun D' _ ↦ by
        split_ifs <;> nlinarith [sq_nonneg (cr (D' a) o * cr o (D a))]
    have heq1 : (∑ o : Option Y, ∑ D' : Database A Y,
        if ∀ a', a' ≠ a → D' a' = D a' then (cr (D' a) o * cr o (D a)) ^ 2 else 0) = 1 := by
      have hunit := congrFun (congrFun (sum_conjTranspose_cellRead_mul_self (Database.empty : Database A Y) a) D) D
      have hre := congrArg Complex.re hunit
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq,
        Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr rfl fun D' _ ↦ ?_
      rw [← hnorm o D']
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    exact hle1.trans (by rw [heq1]; exact le_add_of_nonneg_right (by positivity))
  · rw [ite_eq_right hBD, zero_add]
    -- Reindex `D'` with `∀ a' ≠ a, D' a' = D a'` by `v : Option Y` via `Function.update D a v`!
    have hsumD (o : Option Y) :
        (∑ D' : Database A Y,
          (if B D' then (1 : ℝ) else 0) * (if ∀ a', a' ≠ a → D' a' = D a' then (cr (D' a) o * cr o (D a)) ^ 2 else 0)) =
        ∑ v : Option Y, (if B (Function.update D a v) then (1 : ℝ) else 0) * (cr v o * cr o none) ^ 2 := by
      have hfilter : (∑ D' : Database A Y,
          (if B D' then (1 : ℝ) else 0) * (if ∀ a', a' ≠ a → D' a' = D a' then (cr (D' a) o * cr o (D a)) ^ 2 else 0)) =
        ∑ D' ∈ Finset.univ.filter (fun D' : Database A Y ↦ ∀ a', a' ≠ a → D' a' = D a'),
          (if B D' then (1 : ℝ) else 0) * (cr (D' a) o * cr o none) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun D' _ ↦ ?_
        by_cases h : ∀ a', a' ≠ a → D' a' = D a'
        · rw [ite_eq_left h, ite_eq_left h, hD]
        · rw [ite_eq_right h, ite_eq_right h, mul_zero]
      rw [hfilter]
      refine (Finset.sum_bij (fun (D' : Database A Y) _ ↦ D' a) (fun _ _ ↦ Finset.mem_univ _)
        (fun D₁ h1 D₂ h2 heq ↦ by
          funext a'
          by_cases ha' : a' = a
          · subst ha'; exact heq
          · exact ((Finset.mem_filter.1 h1).2 a' ha').trans ((Finset.mem_filter.1 h2).2 a' ha').symm)
        (fun v _ ↦ ⟨Function.update D a v, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a' ha' ↦ Function.update_of_ne ha' _ _⟩,
          Function.update_self a v D⟩)
        (fun D' h1 ↦ by
          have heq : Function.update D a (D' a) = D' := by
            funext a'
            by_cases ha' : a' = a
            · subst ha'; exact Function.update_self _ _ D
            · rw [Function.update_of_ne ha']; exact ((Finset.mem_filter.1 h1).2 a' ha').symm
          rw [heq]))
    simp_rw [hsumD]
    rw [Finset.sum_comm]
    rw [Fintype.sum_option]
    have hnone_upd : Function.update D a none = D := by
      funext a'; by_cases ha' : a' = a
      · subst ha'; rw [Function.update_self, hD]
      · rw [Function.update_of_ne ha']
    rw [hnone_upd, ite_eq_right hBD, Finset.sum_eq_zero (fun _ _ ↦ zero_mul _), zero_add]
    have hperY (y : Y) : (∑ o : Option Y, (cr (some y) o * cr o none) ^ 2) ≤ (Fintype.card Y : ℝ)⁻¹ := by
      rw [Fintype.sum_option]
      simp only [cr, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
      set N : ℝ := (Fintype.card Y : ℝ)
      have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
      have hsq (x : Y) : (((if y = x then (1 : ℝ) else 0) - N⁻¹) * (Real.sqrt N)⁻¹) ^ 2 =
          ((if y = x then (1 : ℝ) else 0) - 2 * (if y = x then N⁻¹ else 0) + N⁻¹ ^ 2) * N⁻¹ := by
        rw [mul_pow, inv_pow, Real.sq_sqrt hNpos.le]
        split_ifs <;> ring
      simp_rw [hsq]
      rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hNN : N * N⁻¹ ^ 2 = N⁻¹ := by rw [sq, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
      rw [hNN]
      have hsub : (1 - 2 * N⁻¹ + N⁻¹) * N⁻¹ = N⁻¹ - N⁻¹ ^ 2 := by ring
      rw [hsub]
      nlinarith [sq_nonneg N⁻¹]
    calc ∑ y : Y, ∑ o : Option Y, (if B (Function.update D a (some y)) then (1 : ℝ) else 0) * (cr (some y) o * cr o none) ^ 2
        = ∑ y : Y, (if B (Function.update D a (some y)) then (1 : ℝ) else 0) * ∑ o : Option Y, (cr (some y) o * cr o none) ^ 2 :=
          Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ y : Y, (if B (Function.update D a (some y)) then (1 : ℝ) else 0) * (Fintype.card Y : ℝ)⁻¹ :=
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hperY y) (by split_ifs <;> norm_num)
      _ = ((Finset.univ.filter fun y : Y ↦ B (Function.update D a (some y))).card : ℝ) * (Fintype.card Y : ℝ)⁻¹ := by
          rw [← Finset.sum_mul, Finset.card_filter, Nat.cast_sum]
          congr 1; exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
      _ ≤ (M : ℝ) / Fintype.card Y := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard hBD) (by positivity)

/-- Exact diagonal-mass growth of `readOptInst` on a state supported on empty `D` and `W` at the
read cell, with a `PortBound` on `throughUnion W S`. -/
theorem sum_diagMass_readOptInst_empty_le {A : QReg} (W : Hw X Z) (S : Set (Dbs X Z))
    [DecidablePred (· ∈ S)] {G : ℕ} {εh εk εk' : ℝ≥0∞}
    (hpb : PortBound S (dbGrade W + G + 1) εh εk εk')
    (c : HwRead X Z M0)
    (hupd : match c with
      | .readH _ upd => upd = fun m _ ↦ m
      | .readK _ upd => upd = fun m _ ↦ m
      | .readK' _ upd => upd = fun m _ ↦ m)
    {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (hsupp : SupportedW W G ρ)
    (hempty : ∀ p q, ρ.matrix p q ≠ 0 →
      match c with
      | .readH z _ => W.1 z = none ∧ p.2.1.1 z = none ∧ q.2.1.1 z = none
      | .readK x _ => W.2.1 x = none ∧ p.2.1.2.1 x = none ∧ q.2.1.2.1 x = none
      | .readK' x _ => W.2.2 x = none ∧ p.2.1.2.2 x = none ∧ q.2.1.2.2 x = none) :
    let ε := match c with | .readH _ _ => εh | .readK _ _ => εk | .readK' _ _ => εk'
    ∑ o : hwReadOptResult c, diagMass (liftHw (A := A) {s | liveEv W S s})
        ((readOptInst A c).post ρ o).matrix ≤
      diagMass (liftHw (A := A) {s | liveEv W S s}) ρ.matrix + ε * wt ρ := by
  classical
  intro ε
  let B : Set (HwReg X Z M0) := {s | liveEv W S s}
  -- Express LHS via `ofReal` of trace with `diagonal (r ∈ B)`
  have hterm (o : hwReadOptResult c) :
      diagMass (liftHw (A := A) B) ((readOptInst A c).post ρ o).matrix =
        ENNReal.ofReal (∑ p : A × HwReg X Z M0, if p.2 ∈ B then
          (((readOptInst A c).post ρ o).matrix p p).re else 0) := by
    unfold diagMass
    rw [ENNReal.ofReal_sum_of_nonneg fun p _ ↦ by
      split_ifs
      · exact (Complex.nonneg_iff.mp ((readOptInst A c).post ρ o).posSemidef.diag_nonneg).1
      · exact le_rfl]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p.2 ∈ B
    · simp [liftHw, hp, Set.indicator_of_mem]
    · simp [liftHw, hp, Set.indicator_of_notMem]
  have hsum_lhs : (∑ o : hwReadOptResult c, diagMass (liftHw (A := A) B) ((readOptInst A c).post ρ o).matrix) =
      ENNReal.ofReal (∑ p : A × HwReg X Z M0,
        (∑ o : hwReadOptResult c, ∑ s' : HwReg X Z M0,
          (if s' ∈ B then (1 : ℝ) else 0) *
            ((hwReadMat c (hwReadPair c o m0) s' p.2).re * (hwReadMat c (hwReadPair c o m0) s' p.2).re +
             (hwReadMat c (hwReadPair c o m0) s' p.2).im * (hwReadMat c (hwReadPair c o m0) s' p.2).im)) *
        (ρ.matrix p p).re) := by
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun o _ ↦ Finset.sum_nonneg fun p _ ↦ by
      split_ifs
      · exact (Complex.nonneg_iff.mp ((readOptInst A c).post ρ o).posSemidef.diag_nonneg).1
      · exact le_rfl]
    congr 1
    -- For each `o`, compute diagonal of `((readOptInst A c).post ρ o).matrix`:
    -- since `ρ` is supported on `m0` and on empty cell `a`, `hwReadMat` sends each `p` to a state
    -- with the SAME rest and `m0`, so cross terms `q₁ ≠ q₂` vanish!
    have hdiag (o : hwReadOptResult c) (p' : A × HwReg X Z M0) :
        (((readOptInst A c).post ρ o).matrix p' p').re =
          ∑ q : A × HwReg X Z M0,
            if q.1 = p'.1 then
              ((hwReadMat c (hwReadPair c o m0) p'.2 q.2).re * (hwReadMat c (hwReadPair c o m0) p'.2 q.2).re +
               (hwReadMat c (hwReadPair c o m0) p'.2 q.2).im * (hwReadMat c (hwReadPair c o m0) p'.2 q.2).im) *
              (ρ.matrix q q).re
            else 0 := by
      have hm0_supp : QuerySupportedOn (fun p : A × HwReg X Z M0 ↦ p.2.2.2) {m0} ρ.matrix :=
        fun p q hpq ↦ ⟨(hsupp p q hpq).1.2.1, (hsupp p q hpq).2.2.1⟩
      rw [matrix_post_readOptInst_of_m0 A c hupd hm0_supp o, matrix_post_readInst]
      simp only [MatrixMap.conj_apply, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply,
        Matrix.one_apply]
      -- Simplify `q₁.1 = p'.1` and `q₂.1 = p'.1`; moreover `hwReadMat c ... p'.2 q₁.2 ≠ 0` and
      -- `ρ.matrix q₁ q₂ ≠ 0` force `q₁.2 = q₂.2` (same rest, same `W`, same `m0`, both empty at cell `a`)!
      have hsingle : ∀ q₁ q₂ : A × HwReg X Z M0,
          (if p'.1 = q₁.1 then (1 : ℂ) else 0) * hwReadMat c (hwReadPair c o m0) p'.2 q₁.2 *
            ρ.matrix q₁ q₂ *
            star ((if p'.1 = q₂.1 then (1 : ℂ) else 0) * hwReadMat c (hwReadPair c o m0) p'.2 q₂.2) ≠ 0 →
          q₁ = q₂ ∧ q₁.1 = p'.1 := by
        intro q₁ q₂ hne
        have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
        have h2 := star_ne_zero.mp (right_ne_zero_of_mul hne)
        have hρ0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
        have hq1a : p'.1 = q₁.1 := by by_contra h; simp [h] at h1
        have hq2a : p'.1 = q₂.1 := by by_contra h; simp [h] at h2
        have hk1 : hwReadMat c (hwReadPair c o m0) p'.2 q₁.2 ≠ 0 := right_ne_zero_of_mul h1
        have hk2 : hwReadMat c (hwReadPair c o m0) p'.2 q₂.2 ≠ 0 := right_ne_zero_of_mul h2
        obtain ⟨hW1, hm1, _⟩ := (hsupp q₁ q₂ hρ0).1
        obtain ⟨hW2, hm2, _⟩ := (hsupp q₁ q₂ hρ0).2
        have hdb : q₁.2.1 = q₂.2.1 := by
          cases c with
          | readH z upd =>
              obtain ⟨_, he1, he2⟩ := hempty q₁ q₂ hρ0
              have h1k := readKrausH_keeps_dk_dk' z upd (o, m0) hk1
              have h2k := readKrausH_keeps_dk_dk' z upd (o, m0) hk2
              refine Prod.ext (funext fun z' ↦ ?_) (h1k.1.symm.trans h2k.1)
              by_cases hz : z' = z
              · subst hz; exact he1.trans he2.symm
              · exact (readKrausH_keeps_dh_ne z upd (o, m0) hk1 hz).symm.trans
                  (readKrausH_keeps_dh_ne z upd (o, m0) hk2 hz)
          | readK x upd =>
              obtain ⟨_, he1, he2⟩ := hempty q₁ q₂ hρ0
              have h1k := readKrausK_keeps_dh_dk'_ne x upd (o, m0) hk1
              have h2k := readKrausK_keeps_dh_dk'_ne x upd (o, m0) hk2
              refine Prod.ext (h1k.1.symm.trans h2k.1) (Prod.ext (funext fun x' ↦ ?_) (h1k.2.1.symm.trans h2k.2.1))
              by_cases hx : x' = x
              · subst hx; exact he1.trans he2.symm
              · exact (h1k.2.2.2 x' hx).symm.trans (h2k.2.2.2 x' hx)
          | readK' x upd =>
              obtain ⟨_, he1, he2⟩ := hempty q₁ q₂ hρ0
              have h1k := readKrausK'_keeps_dh_dk_ne x upd (o, m0) hk1
              have h2k := readKrausK'_keeps_dh_dk_ne x upd (o, m0) hk2
              refine Prod.ext (h1k.1.symm.trans h2k.1) (Prod.ext (h1k.2.1.symm.trans h2k.2.1) (funext fun x' ↦ ?_))
              by_cases hx : x' = x
              · subst hx; exact he1.trans he2.symm
              · exact (h1k.2.2.2 x' hx).symm.trans (h2k.2.2.2 x' hx)
        have hr_eq : q₁.2 = q₂.2 := Prod.ext hdb (Prod.ext (hW1.trans hW2.symm) (hm1.trans hm2.symm))
        exact ⟨Prod.ext (hq1a.symm.trans hq2a) hr_eq, hq1a.symm⟩
      simp_rw [Finset.sum_mul]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
      rw [Complex.re_sum, Finset.sum_eq_single q₂]
      · by_cases ha : q₂.1 = p'.1
        · rw [ite_eq_left ha, ite_eq_left ha.symm, one_mul]
          have him : (ρ.matrix q₂ q₂).im = 0 := (Complex.nonneg_iff.mp ρ.posSemidef.diag_nonneg).2.symm
          simp [Complex.mul_re, Complex.mul_im, him]; ring
        · rw [ite_eq_right ha, ite_eq_right (Ne.symm ha)]; simp
      · intro q₁ _ hne
        by_contra h0
        have hnz : (if p'.1 = q₁.1 then (1 : ℂ) else 0) * hwReadMat c (hwReadPair c o m0) p'.2 q₁.2 *
            ρ.matrix q₁ q₂ *
            star ((if p'.1 = q₂.1 then (1 : ℂ) else 0) * hwReadMat c (hwReadPair c o m0) p'.2 q₂.2) ≠ 0 := by
          intro hzero; rw [hzero, Complex.zero_re] at h0; exact h0 rfl
        exact hne (hsingle q₁ q₂ hnz).1
      · intro h; exact absurd (Finset.mem_univ q₂) h
    calc ∑ o : hwReadOptResult c, ∑ p' : A × HwReg X Z M0,
            (if p'.2 ∈ B then (((readOptInst A c).post ρ o).matrix p' p').re else 0)
        = ∑ o : hwReadOptResult c, ∑ p' : A × HwReg X Z M0, ∑ q : A × HwReg X Z M0,
            (if p'.2 ∈ B ∧ q.1 = p'.1 then
              ((hwReadMat c (hwReadPair c o m0) p'.2 q.2).re * (hwReadMat c (hwReadPair c o m0) p'.2 q.2).re +
               (hwReadMat c (hwReadPair c o m0) p'.2 q.2).im * (hwReadMat c (hwReadPair c o m0) p'.2 q.2).im) *
              (ρ.matrix q q).re else 0) := by
          refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr rfl fun p' _ ↦ ?_
          by_cases hp' : p'.2 ∈ B
          · rw [ite_eq_left hp', hdiag o p']
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            by_cases hq : q.1 = p'.1 <;> simp [hp', hq]
          · rw [ite_eq_right hp']
            symm; exact Finset.sum_eq_zero fun q _ ↦ by simp [hp']
      _ = ∑ q : A × HwReg X Z M0, ∑ o : hwReadOptResult c, ∑ p' : A × HwReg X Z M0,
            (if p'.2 ∈ B ∧ q.1 = p'.1 then
              ((hwReadMat c (hwReadPair c o m0) p'.2 q.2).re * (hwReadMat c (hwReadPair c o m0) p'.2 q.2).re +
               (hwReadMat c (hwReadPair c o m0) p'.2 q.2).im * (hwReadMat c (hwReadPair c o m0) p'.2 q.2).im) *
              (ρ.matrix q q).re else 0) := by
          trans (∑ o : hwReadOptResult c, ∑ q : A × HwReg X Z M0, ∑ p' : A × HwReg X Z M0,
            (if p'.2 ∈ B ∧ q.1 = p'.1 then
              ((hwReadMat c (hwReadPair c o m0) p'.2 q.2).re * (hwReadMat c (hwReadPair c o m0) p'.2 q.2).re +
               (hwReadMat c (hwReadPair c o m0) p'.2 q.2).im * (hwReadMat c (hwReadPair c o m0) p'.2 q.2).im) *
              (ρ.matrix q q).re else 0))
          · exact Finset.sum_congr rfl fun o _ ↦ Finset.sum_comm
          · exact Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun o _ ↦ ?_
          rw [Finset.sum_mul, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single q.1]
          · refine Finset.sum_congr rfl fun s' _ ↦ ?_
            by_cases hs' : s' ∈ B <;> simp [hs']
          · intro a _ ha
            exact Finset.sum_eq_zero fun s' _ ↦ by simp [Ne.symm ha]
          · intro h; exact absurd (Finset.mem_univ q.1) h
  -- Now bound each `q`-term pointwise in `ℝ≥0∞`!
  rw [hsum_lhs]
  have hnonneg : ∀ q : A × HwReg X Z M0,
      0 ≤ (∑ o : hwReadOptResult c, ∑ s' : HwReg X Z M0,
        (if s' ∈ B then (1 : ℝ) else 0) *
          ((hwReadMat c (hwReadPair c o m0) s' q.2).re * (hwReadMat c (hwReadPair c o m0) s' q.2).re +
           (hwReadMat c (hwReadPair c o m0) s' q.2).im * (hwReadMat c (hwReadPair c o m0) s' q.2).im)) *
      (ρ.matrix q q).re := fun q ↦
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (by split_ifs <;> norm_num) (by nlinarith))
      (Complex.nonneg_iff.mp ρ.posSemidef.diag_nonneg).1
  rw [ENNReal.ofReal_sum_of_nonneg fun q _ ↦ hnonneg q]
  have hwt_sum : wt ρ = ∑ q : A × HwReg X Z M0, ENNReal.ofReal (ρ.matrix q q).re := by
    unfold wt
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    rw [ENNReal.ofReal_sum_of_nonneg fun q _ ↦ (Complex.nonneg_iff.mp ρ.posSemidef.diag_nonneg).1]
  have hdiag_sum : diagMass (liftHw (A := A) B) ρ.matrix =
      ∑ q : A × HwReg X Z M0, (if q.2 ∈ B then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (ρ.matrix q q).re := by
    unfold diagMass
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q.2 ∈ B <;> simp [liftHw, hq, Set.indicator_of_mem, Set.indicator_of_notMem]
  rw [hwt_sum, hdiag_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  by_cases hρ0 : ρ.matrix q q = 0
  · simp [hρ0]
  have hq_re_nonneg : 0 ≤ (ρ.matrix q q).re := (Complex.nonneg_iff.mp ρ.posSemidef.diag_nonneg).1
  obtain ⟨hWq, hmq, hGq⟩ := (hsupp q q hρ0).1
  have hpb_lift : PortBound (throughUnion W S) (G + 1) εh εk εk' :=
    hpb.lift le_rfl
  rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (by split_ifs <;> norm_num) (by nlinarith)), ← add_mul]
  gcongr
  -- Bound the scalar coefficient for `q.2` using `sum_cellRead_empty_le` + `hpb_lift`!
  have hcell_to_ennreal {A' Y' : Type} [Fintype A'] [DecidableEq A']
      [Fintype Y'] [DecidableEq Y'] [Nonempty Y']
      (a : A') (B' : Database A' Y' → Prop) [DecidablePred B']
      (D : Database A' Y') (hD : D a = none) {ε' : ℝ≥0∞}
      (hpb' : ¬B' D → ((Finset.univ.filter fun u : Y' ↦ B' (Function.update D a (some u))).card : ℝ≥0∞) / Fintype.card Y' ≤ ε') :
      ENNReal.ofReal (∑ o : Option Y', ∑ D' : Database A' Y',
          (if B' D' then (1 : ℝ) else 0) *
            ((cellRead Database.empty a o D' D).re * (cellRead Database.empty a o D' D).re +
             (cellRead Database.empty a o D' D).im * (cellRead Database.empty a o D' D).im)) ≤
        (if B' D then (1 : ℝ≥0∞) else 0) + ε' := by
    by_cases hBD : B' D
    · simp only [hBD, ↓reduceIte]
      have hsum_le1 : (∑ o : Option Y', ∑ D' : Database A' Y',
          (if B' D' then (1 : ℝ) else 0) *
            ((cellRead Database.empty a o D' D).re * (cellRead Database.empty a o D' D).re +
             (cellRead Database.empty a o D' D).im * (cellRead Database.empty a o D' D).im)) ≤ 1 := by
        have hunit := congrFun (congrFun (sum_conjTranspose_cellRead_mul_self (Database.empty : Database A' Y') a) D) D
        have hre := congrArg Complex.re hunit
        simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq,
          Complex.re_sum, Complex.one_re] at hre
        rw [← hre]
        refine Finset.sum_le_sum fun o _ ↦ Finset.sum_le_sum fun D' _ ↦ ?_
        have heq : (star (cellRead (Database.empty : Database A' Y') a o D' D) *
            cellRead (Database.empty : Database A' Y') a o D' D).re =
            (cellRead (Database.empty : Database A' Y') a o D' D).re * (cellRead (Database.empty : Database A' Y') a o D' D).re +
            (cellRead (Database.empty : Database A' Y') a o D' D).im * (cellRead (Database.empty : Database A' Y') a o D' D).im := by
          simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        rw [heq]
        split_ifs <;> nlinarith
      exact ((ENNReal.ofReal_le_ofReal hsum_le1).trans (by simp)).trans le_self_add
    · simp only [hBD, ↓reduceIte, zero_add]
      let M := (Finset.univ.filter fun u : Y' ↦ B' (Function.update D a (some u))).card
      have h1 := sum_cellRead_empty_le a B' D hD (M := M) (fun _ ↦ le_rfl)
      rw [ite_eq_right hBD, zero_add] at h1
      refine (ENNReal.ofReal_le_ofReal h1).trans ?_
      rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      exact hpb' hBD
  have hcell_eq_empty {A' Y' : Type} [Fintype A'] [DecidableEq A']
      [Fintype Y'] [DecidableEq Y'] (w : Database A' Y') (a : A') (hw : w a = none) :
      ∀ o, cellRead w a o = cellRead Database.empty a o := fun o ↦ by
    unfold cellRead; rw [hw]; rfl
  cases c with
  | readH z upd =>
      subst hupd
      obtain ⟨hWz, hqz, _⟩ := hempty q q hρ0
      let B_h (dh : Database Z X) : Prop := (⟨dh, q.2.1.2.1, q.2.1.2.2⟩ : Dbs X Z) ∈ throughUnion W S
      have hsum_eq : (∑ o : Option X, ∑ s' : HwReg X Z M0,
          (if s' ∈ B then (1 : ℝ) else 0) *
            ((readKrausH z (fun m _ ↦ m) (o, m0) s' q.2).re * (readKrausH z (fun m _ ↦ m) (o, m0) s' q.2).re +
             (readKrausH z (fun m _ ↦ m) (o, m0) s' q.2).im * (readKrausH z (fun m _ ↦ m) (o, m0) s' q.2).im)) =
          ∑ o : Option X, ∑ dh' : Database Z X,
            (if B_h dh' then (1 : ℝ) else 0) *
              ((cellRead Database.empty z o dh' q.2.1.1).re * (cellRead Database.empty z o dh' q.2.1.1).re +
               (cellRead Database.empty z o dh' q.2.1.1).im * (cellRead Database.empty z o dh' q.2.1.1).im) := by
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single q.2.2]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun dh' _ ↦ ?_
          rw [Finset.sum_eq_single q.2.1.2]
          · have hkr : readKrausH z (fun m _ ↦ m) (o, m0) ((dh', q.2.1.2), q.2.2) q.2 =
                cellRead Database.empty z o dh' q.2.1.1 := by
              have hwm_q : q.2.2 = (W, m0) := Prod.ext hWq hmq
              simp only [readKrausH, clsKraus, of_apply, hwm_q, kroneckerMap_apply,
                Matrix.one_apply_eq, mul_one, and_self, ↓reduceIte]
              exact congrFun (congrFun (hcell_eq_empty W.1 z hWz o) dh') q.2.1.1
            rw [hkr]
            rfl
          · intro d2 _ hd2
            have h0 : readKrausH z (fun m _ ↦ m) (o, m0) ((dh', d2), q.2.2) q.2 = 0 := by
              simp [readKrausH, clsKraus, of_apply, kroneckerMap_apply, Matrix.one_apply, hd2]
            simp [h0]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro wm _ hwm
          exact Finset.sum_eq_zero fun d' _ ↦ by
            have h0 : readKrausH z (fun m _ ↦ m) (o, m0) (d', wm) q.2 = 0 := by
              have hne : wm ≠ (q.2.2.1, m0) := fun h ↦ hwm (h.trans (Prod.ext rfl hmq.symm))
              simp [readKrausH, clsKraus, of_apply, hne]
            simp [h0]
        · intro h; exact absurd (Finset.mem_univ _) h
      dsimp only [hwReadMat, hwReadPair, ε]
      rw [hsum_eq]
      refine hcell_to_ennreal z B_h q.2.1.1 hqz fun hnot ↦ ?_
      have h1 := hpb_lift.h q.2.1.toDbs hnot
        ((le_max_left _ _).trans hGq |> Nat.lt_succ_of_le)
        (((le_max_left _ _).trans (le_max_right _ _)).trans hGq |> Nat.lt_succ_of_le)
        (((le_max_right _ _).trans (le_max_right _ _)).trans hGq |> Nat.lt_succ_of_le) z hqz
      convert h1 using 2; congr 1
  | readK x upd =>
      subst hupd
      obtain ⟨hWx, hqx, _⟩ := hempty q q hρ0
      let B_k (dk : Database X Z) : Prop := (⟨q.2.1.1, dk, q.2.1.2.2⟩ : Dbs X Z) ∈ throughUnion W S
      have hsum_eq : (∑ o : Option Z, ∑ s' : HwReg X Z M0,
          (if s' ∈ B then (1 : ℝ) else 0) *
            ((readKrausK x (fun m _ ↦ m) (o, m0) s' q.2).re * (readKrausK x (fun m _ ↦ m) (o, m0) s' q.2).re +
             (readKrausK x (fun m _ ↦ m) (o, m0) s' q.2).im * (readKrausK x (fun m _ ↦ m) (o, m0) s' q.2).im)) =
          ∑ o : Option Z, ∑ dk' : Database X Z,
            (if B_k dk' then (1 : ℝ) else 0) *
              ((cellRead Database.empty x o dk' q.2.1.2.1).re * (cellRead Database.empty x o dk' q.2.1.2.1).re +
               (cellRead Database.empty x o dk' q.2.1.2.1).im * (cellRead Database.empty x o dk' q.2.1.2.1).im) := by
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single q.2.2]
        · rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single q.2.1.1]
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun dk' _ ↦ ?_
            rw [Finset.sum_eq_single q.2.1.2.2]
            · have hkr : readKrausK x (fun m _ ↦ m) (o, m0) ((q.2.1.1, dk', q.2.1.2.2), q.2.2) q.2 =
                  cellRead Database.empty x o dk' q.2.1.2.1 := by
                have hwm_q : q.2.2 = (W, m0) := Prod.ext hWq hmq
                simp only [readKrausK, clsKraus, of_apply, hwm_q, kroneckerMap_apply,
                  Matrix.one_apply_eq, one_mul, mul_one, and_self, ↓reduceIte]
                exact congrFun (congrFun (hcell_eq_empty W.2.1 x hWx o) dk') q.2.1.2.1
              rw [hkr]; rfl
            · intro dk'' _ hdk''
              have h0 : readKrausK x (fun m _ ↦ m) (o, m0) ((q.2.1.1, dk', dk''), q.2.2) q.2 = 0 := by
                simp [readKrausK, clsKraus, of_apply, kroneckerMap_apply, Matrix.one_apply, hdk'']
              simp [h0]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro dh' _ hdh'
            exact Finset.sum_eq_zero fun d2 _ ↦ by
              have h0 : readKrausK x (fun m _ ↦ m) (o, m0) ((dh', d2), q.2.2) q.2 = 0 := by
                simp [readKrausK, clsKraus, of_apply, kroneckerMap_apply, Matrix.one_apply, hdh']
              simp [h0]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro wm _ hwm
          exact Finset.sum_eq_zero fun d' _ ↦ by
            have h0 : readKrausK x (fun m _ ↦ m) (o, m0) (d', wm) q.2 = 0 := by
              have hne : wm ≠ (q.2.2.1, m0) := fun h ↦ hwm (h.trans (Prod.ext rfl hmq.symm))
              simp [readKrausK, clsKraus, of_apply, hne]
            simp [h0]
        · intro h; exact absurd (Finset.mem_univ _) h
      dsimp only [hwReadMat, hwReadPair, ε]
      rw [hsum_eq]
      refine hcell_to_ennreal x B_k q.2.1.2.1 hqx fun hnot ↦ ?_
      have h1 := hpb_lift.k q.2.1.toDbs hnot
        ((le_max_left _ _).trans hGq |> Nat.lt_succ_of_le)
        (((le_max_left _ _).trans (le_max_right _ _)).trans hGq |> Nat.lt_succ_of_le)
        (((le_max_right _ _).trans (le_max_right _ _)).trans hGq |> Nat.lt_succ_of_le) x hqx
      convert h1 using 2; congr 1
  | readK' x upd =>
      subst hupd
      obtain ⟨hWx, hqx, _⟩ := hempty q q hρ0
      let B_k' (dk' : Database X Z) : Prop := (⟨q.2.1.1, q.2.1.2.1, dk'⟩ : Dbs X Z) ∈ throughUnion W S
      have hsum_eq : (∑ o : Option Z, ∑ s' : HwReg X Z M0,
          (if s' ∈ B then (1 : ℝ) else 0) *
            ((readKrausK' x (fun m _ ↦ m) (o, m0) s' q.2).re * (readKrausK' x (fun m _ ↦ m) (o, m0) s' q.2).re +
             (readKrausK' x (fun m _ ↦ m) (o, m0) s' q.2).im * (readKrausK' x (fun m _ ↦ m) (o, m0) s' q.2).im)) =
          ∑ o : Option Z, ∑ dk'' : Database X Z,
            (if B_k' dk'' then (1 : ℝ) else 0) *
              ((cellRead Database.empty x o dk'' q.2.1.2.2).re * (cellRead Database.empty x o dk'' q.2.1.2.2).re +
               (cellRead Database.empty x o dk'' q.2.1.2.2).im * (cellRead Database.empty x o dk'' q.2.1.2.2).im) := by
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single q.2.2]
        · rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single q.2.1.1]
          · rw [Fintype.sum_prod_type]
            rw [Finset.sum_eq_single q.2.1.2.1]
            · refine Finset.sum_congr rfl fun dk'' _ ↦ ?_
              have hkr : readKrausK' x (fun m _ ↦ m) (o, m0) ((q.2.1.1, q.2.1.2.1, dk''), q.2.2) q.2 =
                  cellRead Database.empty x o dk'' q.2.1.2.2 := by
                have hwm_q : q.2.2 = (W, m0) := Prod.ext hWq hmq
                simp only [readKrausK', clsKraus, of_apply, hwm_q, kroneckerMap_apply,
                  Matrix.one_apply_eq, one_mul, and_self, ↓reduceIte]
                exact congrFun (congrFun (hcell_eq_empty W.2.2 x hWx o) dk'') q.2.1.2.2
              rw [hkr]; rfl
            · intro dk' _ hdk'
              exact Finset.sum_eq_zero fun dk'' _ ↦ by
                have h0 : readKrausK' x (fun m _ ↦ m) (o, m0) ((q.2.1.1, dk', dk''), q.2.2) q.2 = 0 := by
                  simp [readKrausK', clsKraus, of_apply, kroneckerMap_apply, Matrix.one_apply, hdk']
                simp [h0]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro dh' _ hdh'
            exact Finset.sum_eq_zero fun d2 _ ↦ by
              have h0 : readKrausK' x (fun m _ ↦ m) (o, m0) ((dh', d2), q.2.2) q.2 = 0 := by
                simp [readKrausK', clsKraus, of_apply, kroneckerMap_apply, Matrix.one_apply, hdh']
              simp [h0]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro wm _ hwm
          exact Finset.sum_eq_zero fun d' _ ↦ by
            have h0 : readKrausK' x (fun m _ ↦ m) (o, m0) (d', wm) q.2 = 0 := by
              have hne : wm ≠ (q.2.2.1, m0) := fun h ↦ hwm (h.trans (Prod.ext rfl hmq.symm))
              simp [readKrausK', clsKraus, of_apply, hne]
            simp [h0]
        · intro h; exact absurd (Finset.mem_univ _) h
      dsimp only [hwReadMat, hwReadPair, ε]
      rw [hsum_eq]
      refine hcell_to_ennreal x B_k' q.2.1.2.2 hqx fun hnot ↦ ?_
      have h1 := hpb_lift.k' q.2.1.toDbs hnot
        ((le_max_left _ _).trans hGq |> Nat.lt_succ_of_le)
        (((le_max_left _ _).trans (le_max_right _ _)).trans hGq |> Nat.lt_succ_of_le)
        (((le_max_right _ _).trans (le_max_right _ _)).trans hGq |> Nat.lt_succ_of_le) x hqx
      convert h1 using 2; congr 1

end PolyEmptyRead

/-! ### Polymorphic 6-sublayer quantum `layerBlock` step on `diagMass (liveEv W (TargetBad7 ...))` -/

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

section PolyLayerStep

variable {X Z Y : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Nonempty X]
  [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z]

private theorem diagMass_eq_potential_hwProjector_of_psd {A : Type} [Fintype A] [DecidableEq A]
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

private theorem diagMass_eq_potential_hwProjector {A : QReg} (S : Set (HwReg X Z M0))
    [DecidablePred (· ∈ S)] (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))) :
    diagMass (liftHw (A := A) S) ρ.matrix =
      QuantumRuntime.potential (hwProjector S) ρ.matrix :=
  diagMass_eq_potential_hwProjector_of_psd S ρ.posSemidef

private theorem diagMass_frame_le {A : QReg} {Ω : Type} {nextO : Ω → QReg}
    (S : Set (HwReg X Z M0)) [DecidablePred (· ∈ S)]
    (ins : DSubInstrument A Ω (fun ω ↦ (nextO ω).carrier))
    (ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))) :
    ∑' ω : Ω, diagMass (liftHw (A := nextO ω) S)
        ((ins.frame (QReg.of (HwReg X Z M0))).post ρ ω).matrix ≤
      diagMass (liftHw (A := A) S) ρ.matrix := by
  rw [diagMass_eq_potential_hwProjector]
  refine (tsum_congr fun ω ↦ diagMass_eq_potential_hwProjector_of_psd S
    ((ins.frame (QReg.of (HwReg X Z M0))).post ρ ω).posSemidef).trans_le ?_
  exact tsum_potential_frame_le (hwProjector S) ins ρ.posSemidef

/-- The amplitude of one sublayer call `b`: its `h` lanes at the digest rate `6 εh`, all its
`m` lanes at the capacity rate `208 (6 εk) + 208 (6 εk')`. -/
noncomputable def callAmp (m : ℕ) (b : Fin m → SpongePort) (εh εk εk' : ℝ≥0∞) : ℝ≥0∞ :=
  ((hLanes b : ℝ≥0∞) * (6 * εh)) ^ (2⁻¹ : ℝ) +
    ((m : ℝ≥0∞) * (208 * (6 * εk) + 208 * (6 * εk'))) ^ (2⁻¹ : ℝ)

/-- The amplitude of a program with at most `k` sublayer calls, `K₁` `h` lanes and `K₂` calls
with an `h` lane: `√(K₁ K₂ · 6 εh)` for the digest, `k` capacity terms. -/
noncomputable def layerAmp (m k K₁ K₂ : ℕ) (εh εk εk' : ℝ≥0∞) : ℝ≥0∞ :=
  (((K₁ * K₂ : ℕ) : ℝ≥0∞) * (6 * εh)) ^ (2⁻¹ : ℝ) +
    (k : ℝ≥0∞) * ((m : ℝ≥0∞) * (208 * (6 * εk) + 208 * (6 * εk'))) ^ (2⁻¹ : ℝ)

private theorem ofReal_sqrt_eq_rpow {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal √x = ENNReal.ofReal x ^ (2⁻¹ : ℝ) := by
  rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hx (by norm_num)]
  norm_num

private theorem sq_rpow_inv_two' (a : ℝ≥0∞) : (a ^ 2) ^ (2⁻¹ : ℝ) = a := by
  rw [← ENNReal.rpow_natCast a 2, ← ENNReal.rpow_mul]
  norm_num

theorem ofReal_amp_eq_callAmp {m : ℕ} (b : Fin m → SpongePort) {εh εk εk' : ℝ≥0∞}
    (hh : εh ≠ ⊤) (hk : εk ≠ ⊤) (hk' : εk' ≠ ⊤) :
    ENNReal.ofReal (√(cnt b .h * (6 * εh.toReal)) +
        √(m * (208 * (6 * εk.toReal) + 208 * (6 * εk'.toReal)))) = callAmp m b εh εk εk' := by
  have hcnt : cnt b .h = hLanes b := by simp [cnt, hLanes, Fintype.card_subtype]
  unfold callAmp
  rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    ofReal_sqrt_eq_rpow (by positivity), ofReal_sqrt_eq_rpow (by positivity)]
  congr 2
  · rw [hcnt, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hh]
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hk,
      ENNReal.ofReal_toReal hk']

/-- Cauchy–Schwarz for one call and the rest of the program: a call with `c` `h` lanes uses one
of the `K₂` calls with an `h` lane, if `c > 0`. -/
private theorem natSqrt_step {c z K₁ K₂ : ℕ} (hc : c ≤ K₁) (hz : z ≤ K₂) (hcz : 0 < c → z = 1) :
    (c : ℝ≥0∞) ^ (2⁻¹ : ℝ) + (((K₁ - c) * (K₂ - z) : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤
      ((K₁ * K₂ : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) := by
  have hreal : √(c : ℝ) + √(((K₁ - c) * (K₂ - z) : ℕ) : ℝ) ≤ √((K₁ * K₂ : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · simp only [Nat.cast_zero, Real.sqrt_zero, zero_add, Nat.sub_zero]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    · have hz1 := hcz hpos
      subst hz1
      have hcs := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin 2))
        (f := ![(c : ℝ), ((K₁ - c : ℕ) : ℝ)]) (g := ![(1 : ℝ), ((K₂ - 1 : ℕ) : ℝ)])
        (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp)
      have hd : (c : ℝ) + ((K₁ - c : ℕ) : ℝ) = K₁ := by exact_mod_cast Nat.add_sub_of_le hc
      have hw : (1 : ℝ) + ((K₂ - 1 : ℕ) : ℝ) = K₂ := by exact_mod_cast Nat.add_sub_of_le hz
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sqrt_one,
        mul_one, hd, hw] at hcs
      rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (Nat.cast_nonneg _)] at hcs
      simpa only [Nat.cast_mul] using hcs
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simpa only [← ENNReal.toReal_rpow, ENNReal.toReal_natCast, Real.sqrt_eq_rpow, one_div]
    using hreal

private theorem callAmp_add_layerAmp_le {m k K₁ K₂ : ℕ} (b : Fin m → SpongePort)
    {εh εk εk' : ℝ≥0∞} (hk : 1 ≤ k) (h1 : hLanes b ≤ K₁)
    (h2 : (if 0 < hLanes b then 1 else 0) ≤ K₂) :
    callAmp m b εh εk εk' +
        layerAmp m (k - 1) (K₁ - hLanes b) (K₂ - if 0 < hLanes b then 1 else 0) εh εk εk' ≤
      layerAmp m k K₁ K₂ εh εk εk' := by
  set C := ((m : ℝ≥0∞) * (208 * (6 * εk) + 208 * (6 * εk'))) ^ (2⁻¹ : ℝ)
  have hs := natSqrt_step (c := hLanes b) (z := if 0 < hLanes b then 1 else 0) h1 h2
    (fun hp ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hp h))
  have hdig : ((hLanes b : ℝ≥0∞) * (6 * εh)) ^ (2⁻¹ : ℝ) +
      ((((K₁ - hLanes b) * (K₂ - if 0 < hLanes b then 1 else 0) : ℕ) : ℝ≥0∞) * (6 * εh)) ^ (2⁻¹ : ℝ) ≤
      (((K₁ * K₂ : ℕ) : ℝ≥0∞) * (6 * εh)) ^ (2⁻¹ : ℝ) := by
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    rw [← add_mul]
    exact mul_le_mul_left hs _
  have hk' : (k : ℝ≥0∞) = 1 + ((k - 1 : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_of_le hk]
  unfold callAmp layerAmp
  rw [hk', add_mul, one_mul]
  calc _ = (((hLanes b : ℝ≥0∞) * (6 * εh)) ^ (2⁻¹ : ℝ) +
          ((((K₁ - hLanes b) * (K₂ - if 0 < hLanes b then 1 else 0) : ℕ) : ℝ≥0∞) *
            (6 * εh)) ^ (2⁻¹ : ℝ)) + (C + ((k - 1 : ℕ) : ℝ≥0∞) * C) := by ring
    _ ≤ _ := add_le_add hdig le_rfl

open scoped Classical in
/-- Single mixed parallel sublayer `.inr b` step on `diagMass (liveEv W (TargetBad7 π out tgt))`. -/
theorem rpow_diagMass_queryStep_layer_le {m : ℕ} (π : Equiv.Perm (X × Z)) (out : X → Y)
    (tgt : List X → Option Y) (W : Hw X Z) (h2 : ∀ z : Z, z + z = 0)
    {G : ℕ} {εh εk εk' : ℝ≥0∞}
    (hpb : PortBound (TargetBad7 π out tgt) (dbGrade W + G + m + 1) εh εk εk')
    (hεh_top : εh ≠ ⊤) (hεk_top : εk ≠ ⊤) (hεk'_top : εk' ≠ ⊤)
    (b : Fin m → SpongePort) (E : QReg) {A : QReg}
    (ℓ : A ≃ (mixSpec X Z Unit Unit).In (.inr ⟨m, b⟩) × E)
    {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
    (hsupp : SupportedW W G ρ) :
    let B : Set (HwReg X Z M0) := {s | liveEv W (TargetBad7 π out tgt) s}
    diagMass (liftHw (A := QReg.of ((mixSpec X Z Unit Unit).Out (.inr ⟨m, b⟩) × E)) B)
        (((mixR X Z m0).queryStep (.inr ⟨m, b⟩) E ℓ).post ρ ()).matrix ^ (2⁻¹ : ℝ) ≤
      diagMass (liftHw (A := A) B) ρ.matrix ^ (2⁻¹ : ℝ) +
        (callAmp m b εh εk εk' ^ 2 * wt ρ) ^ (2⁻¹ : ℝ) := by
  classical
  intro B
  let S7 := TargetBad7 π out tgt
  have hup_slice : ∀ (W' : Hw X Z) (m' : M0), UpClosed (slice B W' m') := fun _ _ ↦
    upClosed_throughUnion W (upClosed_targetBad7 (π := π) (out := out) (tgt := tgt))
  have hpb_slice : ∀ (W' : Hw X Z) (m' : M0),
      PortBound (slice B W' m') (G + m + 1) εh εk εk' := fun W' m' ↦ by
    have hEq : slice B W' m' = throughUnion W S7 := rfl
    have hpb' : PortBound S7 (dbGrade W + (G + m + 1)) εh εk εk' := by
      simpa only [Nat.add_assoc] using hpb
    exact (hpb'.lift (t := G + m + 1) le_rfl).congr hEq
  have hsh := scalarFreshAt_hRead B hup_slice hpb_slice hεh_top
  have hsk := scalarFreshAt_kRead B hup_slice hpb_slice hεk_top
  have hsk' := scalarFreshAt_k'Read B hup_slice hpb_slice hεk'_top
  have hB_iff : ∀ s : HwReg X Z M0, s ∈ B ↔ ∃ z, liveCell W (cell7 π out tgt) z s :=
    liveEv_iff_exists_liveCell hCells_targetBad7 W
  have hloc : CellLocal (compressReg X Z M0) hRead (liveCell W (cell7 π out tgt)) :=
    cellLocal_liveCell hCells_targetBad7 W
  have hwk : PortWitness (compressReg X Z M0) kRead (· ∈ B)
      (fun s ↦ kWit7 π out tgt (union W s.1)) :=
    fun q q' s s' hne hs' ↦ portWitness_live_k kWit_targetBad7 W q q' s s' hne hs'
  have hwk' : PortWitness (compressReg X Z M0) k'Read (· ∈ B)
      (fun s ↦ k'Wit7 π out tgt (union W s.1)) :=
    fun q q' s s' hne hs' ↦ portWitness_live_k' k'Wit_targetBad7 W q q' s s' hne hs'
  have hread_eq : read2 (X := X) (Z := Z) (M := M0) =
      fun p ↦ match p with | .h => hRead | .k => kRead | .k' => k'Read := by
    funext p; cases p <;> rfl
  have hA_eq := ofReal_amp_eq_callAmp b hεh_top hεk_top hεk'_top
  -- Slice `ρ` over `e : E`, apply `rpow_potential_hwPort_layerRead_le_split` on each slice, then sum!
  let sliceE (e : E) : Matrix (Round.Lane X Z b × HwReg X Z M0) (Round.Lane X Z b × HwReg X Z M0) ℂ :=
    ρ.matrix.submatrix (fun p ↦ (ℓ.symm (p.1, e), p.2)) (fun p ↦ (ℓ.symm (p.1, e), p.2))
  have hslice_psd (e : E) : (sliceE e).PosSemidef := ρ.posSemidef.submatrix _
  have hslice_supp (e : E) :
      QuerySupportedOn (fun ω : Round.Lane X Z b × HwReg X Z M0 ↦ dbGrade ω.2.1) (Set.Iic G) (sliceE e) :=
    fun p q hpq ↦ ⟨(hsupp _ _ hpq).1.2.2, (hsupp _ _ hpq).2.2.2⟩
  have hperE (e : E) :
      QuantumRuntime.potential (hwProjector B)
          (MatrixMap.conj (hwPort (layerRead (read2 (X := X) (Z := Z) (M := M0)) b)) (sliceE e)) ^ (2⁻¹ : ℝ) ≤
        QuantumRuntime.potential (hwProjector B) (sliceE e) ^ (2⁻¹ : ℝ) +
          (callAmp m b εh εk εk' ^ 2 * ENNReal.ofReal (sliceE e).trace.re) ^ (2⁻¹ : ℝ) := by
    have h := rpow_potential_hwPort_layerRead_le_split b (read2 (X := X) (Z := Z) (M := M0)) B
      (fun s : HwReg X Z M0 ↦ dbGrade s.1) G growsBy_dbGrade_hwPort_read2 h2
      (liveCell W (cell7 π out tgt)) hB_iff hloc
      (by positivity) (by positivity) (by positivity) le_rfl
      hsh hsk hsk'
      hwk (fun s ↦ card_kWit7_le (union W s.1))
      hwk' (fun s ↦ card_k'Wit7_le (union W s.1))
      (hslice_psd e) (hslice_supp e)
    rw [hA_eq] at h
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹), sq_rpow_inv_two']
  have hpost_eq : diagMass (liftHw (A := QReg.of ((mixSpec X Z Unit Unit).Out (.inr ⟨m, b⟩) × E)) B)
      (((mixR X Z m0).queryStep (.inr ⟨m, b⟩) E ℓ).post ρ ()).matrix =
      ∑ e : E, QuantumRuntime.potential (hwProjector B)
        (MatrixMap.conj (hwPort (layerRead (read2 (X := X) (Z := Z) (M := M0)) b)) (sliceE e)) := by
    have hpot_s (e : E) :
        QuantumRuntime.potential (hwProjector B)
          (MatrixMap.conj (hwPort (layerRead (read2 (X := X) (Z := Z) (M := M0)) b)) (sliceE e)) =
        diagMass (liftHw (A := QReg.of (Round.Lane X Z b)) B)
          (MatrixMap.conj (hwPort (layerRead (read2 (X := X) (Z := Z) (M := M0)) b)) (sliceE e)) :=
      (diagMass_eq_potential_hwProjector_of_psd B (posSemidef_conj _ (hslice_psd e))).symm
    simp_rw [hpot_s]
    unfold diagMass
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    have hqs := branch_queryStep_apply (mixR X Z m0) (.inr ⟨m, b⟩) E ℓ () ρ.matrix l l e e s s
    have hmb : ((mixR (S := Unit) (M' := Unit) X Z m0).step (.inr ⟨m, b⟩)).branch () =
        MatrixMap.conj (hwPort (layerRead (read2 (X := X) (Z := Z) (M := M0)) b)) :=
      mixR_branch (X := X) (Z := Z) (S := Unit) (M' := Unit) m0 (.inr ⟨m, b⟩) ()
    change Set.indicator _ (fun x ↦ ENNReal.ofReal ((((mixR X Z m0).queryStep (.inr ⟨m, b⟩) E ℓ).branch () ρ.matrix) x x).re) ((l, e), s) = _
    have hmem1 : ((l, e), s) ∈ liftHw (A := QReg.of ((mixSpec X Z Unit Unit).Out (.inr ⟨m, b⟩) × E)) B ↔ s ∈ B := Iff.rfl
    have hmem2 : (l, s) ∈ liftHw (A := QReg.of (Round.Lane X Z b)) B ↔ s ∈ B := Iff.rfl
    by_cases hs : s ∈ B
    · erw [Set.indicator_of_mem (hmem1.2 hs), Set.indicator_of_mem (hmem2.2 hs)]
      dsimp only
      erw [hqs, hmb]; rfl
    · erw [Set.indicator_of_notMem (mt hmem1.1 hs), Set.indicator_of_notMem (mt hmem2.1 hs)]
  have hpre_eq : diagMass (liftHw (A := A) B) ρ.matrix =
      ∑ e : E, QuantumRuntime.potential (hwProjector B) (sliceE e) := by
    have hpot_s (e : E) :
        QuantumRuntime.potential (hwProjector B) (sliceE e) =
        diagMass (liftHw (A := QReg.of (Round.Lane X Z b)) B) (sliceE e) :=
      (diagMass_eq_potential_hwProjector_of_psd B (hslice_psd e)).symm
    simp_rw [hpot_s]
    unfold diagMass
    let eEq : A × HwReg X Z M0 ≃ (Round.Lane X Z b × E) × HwReg X Z M0 := ℓ.prodCongr (Equiv.refl _)
    rw [← Fintype.sum_equiv eEq.symm
      (fun p ↦ Set.indicator (liftHw (A := A) B) (fun x ↦ ENNReal.ofReal (ρ.matrix x x).re) (eEq.symm p))
      (fun q ↦ Set.indicator (liftHw (A := A) B) (fun x ↦ ENNReal.ofReal (ρ.matrix x x).re) q) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    have hmem1 : eEq.symm ((l, e), s) ∈ liftHw (A := A) B ↔ s ∈ B := Iff.rfl
    have hmem2 : (l, s) ∈ liftHw (A := QReg.of (Round.Lane X Z b)) B ↔ s ∈ B := Iff.rfl
    by_cases hs : s ∈ B
    · rw [Set.indicator_of_mem (hmem1.2 hs), Set.indicator_of_mem (hmem2.2 hs)]
      rfl
    · rw [Set.indicator_of_notMem (mt hmem1.1 hs), Set.indicator_of_notMem (mt hmem2.1 hs)]
  have hwt_eq : wt ρ = ∑ e : E, ENNReal.ofReal (sliceE e).trace.re := by
    unfold wt
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ (hslice_psd e).trace_re_nonneg]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    let eEq : A × HwReg X Z M0 ≃ (Round.Lane X Z b × E) × HwReg X Z M0 := ℓ.prodCongr (Equiv.refl _)
    rw [← Fintype.sum_equiv eEq.symm (fun p ↦ (ρ.matrix (eEq.symm p) (eEq.symm p)).re)
      (fun q ↦ (ρ.matrix q q).re) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Fintype.sum_prod_type (f := fun p : Round.Lane X Z b × HwReg X Z M0 ↦ (sliceE e p p).re)]
    rfl
  rw [hpost_eq, hpre_eq, hwt_eq, Finset.mul_sum]
  exact rpow_inv_two_sum_le_of_le_add hperE

open scoped Classical in
/-- Multi-sublayer `mixR` induction for any `LayerOnlyPort` program with at most `k` sublayer
calls, `K₁` `h` lanes in total and `K₂` calls that have an `h` lane. Only `h` lanes pay the digest
rate; Cauchy–Schwarz over the calls gives `√(K₁ K₂ · 6 εh)` (`natSqrt_step`). Every lane of each
call pays the capacity rate. -/
theorem rpow_diagMass_mixR_layer_le {m : ℕ} (π : Equiv.Perm (X × Z)) (out : X → Y)
    (tgt : List X → Option Y) (W : Hw X Z) (h2 : ∀ z : Z, z + z = 0)
    {Y' : QReg → Type} :
    ∀ {A : QReg} (x : QuantumComp LocalSig.instruments.{0} (mixSpec X Z Unit Unit) Y' A)
      {k K₁ K₂ G : ℕ} {εh εk εk' : ℝ≥0∞}
      (_ : OnlyPorts (LayerOnlyPort (X := X) (Z := Z) (m := m)) x)
      (_ : IFreeM.IsChargeBound x (portCharge (layerClock (X := X) (Z := Z))) k)
      (_ : IFreeM.IsChargeBound x (portCharge (hCount X Z Unit Unit)) K₁)
      (_ : IFreeM.IsChargeBound x (portCharge (hStep X Z Unit Unit)) K₂)
      (_ : PortBound (TargetBad7 π out tgt) (dbGrade W + G + k * m + 1) εh εk εk')
      (_ : εh ≠ ⊤) (_ : εk ≠ ⊤) (_ : εk' ≠ ⊤)
      {ρ : SubState (QReg.of (A × QReg.of (HwReg X Z M0)))}
      (_ : SupportedW W G ρ),
      let B : Set (HwReg X Z M0) := {s | liveEv W (TargetBad7 π out tgt) s}
      (∑' y : Σ u, Y' u, diagMass (liftHw (A := y.1) B)
          (((mixR X Z m0).run .instruments x).post ρ y).matrix) ^ (2⁻¹ : ℝ) ≤
        diagMass (liftHw (A := A) B) ρ.matrix ^ (2⁻¹ : ℝ) +
          layerAmp m k K₁ K₂ εh εk εk' * wt ρ ^ (2⁻¹ : ℝ)
  | A, x, k, K₁, K₂, G, εh, εk, εk', hports, hchg, hc1, hc2, hpb, hεh, hεk, hεk', ρ, hsupp => by
      classical
      let B : Set (HwReg X Z M0) := {s | liveEv W (TargetBad7 π out tgt) s}
      induction x using QuantumComp.inductionOn generalizing k K₁ K₂ G with
      | pure C v =>
          dsimp only
          rw [tsum_eq_single ⟨C, v⟩]
          · change diagMass (liftHw (A := C) B) (((mixR X Z m0).run LocalSig.Interp.instruments.{0}
              (QuantumComp.pure (L := LocalSig.instruments.{0}) v)).branch ⟨C, v⟩ ρ.matrix) ^ (2⁻¹ : ℝ) ≤ _
            erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_self, LinearMap.id_apply]
            exact le_self_add
          · intro y hy
            change diagMass (liftHw (A := y.1) B) (((mixR X Z m0).run LocalSig.Interp.instruments.{0}
              (QuantumComp.pure (L := LocalSig.instruments.{0}) v)).branch y ρ.matrix) = 0
            erw [QuantumRuntime.run_pure, DSubInstrument.branch_ret_of_ne _ hy, LinearMap.zero_apply]
            unfold diagMass
            exact Finset.sum_eq_zero fun p _ ↦ by
              by_cases hp : p ∈ liftHw (A := y.1) B
              · rw [Set.indicator_of_mem hp]
                change ENNReal.ofReal ((0 : Matrix _ _ ℂ) p p).re = 0
                simp
              · rw [Set.indicator_of_notMem hp]
      | primBind C o next ih =>
          dsimp only
          rcases o with ⟨Ω, nextO, ins⟩
          have hchg' := (isChargeBound_portCharge_primBind_iff _ _ _ _).1 hchg
          have hc1' := (isChargeBound_portCharge_primBind_iff _ _ _ _).1 hc1
          have hc2' := (isChargeBound_portCharge_primBind_iff _ _ _ _).1 hc2
          have hbranch (y : Σ u, Y' u) :
              diagMass (liftHw (A := y.1) B) (((mixR X Z m0).run .instruments
                (QuantumComp.primBind (L := LocalSig.instruments) ⟨Ω, nextO, ins⟩ next)).post ρ y).matrix =
              ∑' ω : Ω, diagMass (liftHw (A := y.1) B) (((mixR X Z m0).run .instruments (next ω)).post
                ((ins.frame (mixR X Z m0).D).post ρ ω) y).matrix := by
            let M (ω : Ω) : Matrix (y.1 × HwReg X Z M0) (y.1 × HwReg X Z M0) ℂ :=
              ((mixR X Z m0).run .instruments (next ω)).branch y
                ((ins.frame (mixR X Z m0).D).branch ω ρ.matrix)
            have hsum : Summable M :=
              ((ins.frame (mixR X Z m0).D).isCPTNIFamily.comp_eval
                (fun ω ↦ ((mixR X Z m0).run .instruments (next ω)).isCPTNIFamily) y).summable_apply ρ.matrix
            have heq_M : (((mixR X Z m0).run .instruments
                (QuantumComp.primBind (L := LocalSig.instruments) ⟨Ω, nextO, ins⟩ next)).post ρ y).matrix =
                ∑' ω : Ω, M ω := by
              change ((mixR X Z m0).run .instruments
                (QuantumComp.primBind (L := LocalSig.instruments) ⟨Ω, nextO, ins⟩ next)).branch y ρ.matrix = _
              erw [QuantumRuntime.run_primBind, DSubInstrument.branch_bind_apply]
              rfl
            rw [heq_M]
            unfold diagMass
            rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            by_cases hp : p ∈ liftHw (A := y.1) B
            · simp only [Set.indicator_of_mem hp]
              have hentry : ((∑' ω : Ω, M ω) p p).re = ∑' ω : Ω, (M ω p p).re :=
                (Complex.reCLM.hasSum ((Pi.hasSum.mp (Pi.hasSum.mp hsum.hasSum p)) p)).tsum_eq.symm
              rw [hentry]
              exact ENNReal.ofReal_tsum_of_nonneg
                (fun ω ↦ (Complex.nonneg_iff.mp (((mixR X Z m0).run .instruments (next ω)).post
                  ((ins.frame (mixR X Z m0).D).post ρ ω) y).posSemidef.diag_nonneg).1)
                (Complex.reCLM.hasSum ((Pi.hasSum.mp (Pi.hasSum.mp hsum.hasSum p)) p)).summable
            · simp [Set.indicator_of_notMem hp]
          rw [tsum_congr hbranch, tsum_comm]
          set Γ := layerAmp m k K₁ K₂ εh εk εk'
          have hΓ : ∀ w : ℝ≥0∞, Γ * w ^ (2⁻¹ : ℝ) = (Γ ^ 2 * w) ^ (2⁻¹ : ℝ) := fun w ↦ by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹), sq_rpow_inv_two']
          have hstep (ω : Ω) := ih ω k K₁ K₂ G (hports ⟨ω⟩) (hchg' ω) (hc1' ω) (hc2' ω) hpb
            ((ins.frame (QReg.of (HwReg X Z M0))).post ρ ω) (supportedW_frame ins hsupp ω)
          have hcomb := rpow_inv_two_tsum_le_of_le_add (b := fun ω ↦ Γ ^ 2 *
              wt (A := QReg.of (nextO ω × QReg.of (HwReg X Z M0))) ((ins.frame (QReg.of (HwReg X Z M0))).post ρ ω))
            fun ω ↦ (hstep ω).trans (add_le_add le_rfl (le_of_eq (hΓ _)))
          refine hcomb.trans (add_le_add (ENNReal.rpow_le_rpow (diagMass_frame_le B ins ρ) (by norm_num)) ?_)
          rw [ENNReal.tsum_mul_left, hΓ]
          have hts : ∑' ω : Ω, wt (A := QReg.of (nextO ω × QReg.of (HwReg X Z M0)))
              ((ins.frame (QReg.of (HwReg X Z M0))).post ρ ω) ≤ wt ρ :=
            (ins.frame (QReg.of (HwReg X Z M0))).isCPTNIFamily.tsum_ofReal_trace_re_le ρ.posSemidef
          exact ENNReal.rpow_le_rpow (mul_le_mul_right hts _) (by norm_num)
      | queryBind C i E ℓ next ih =>
          dsimp only
          cases i with
          | inl i => exact hports.1.elim
          | inr batch =>
              obtain ⟨width, b⟩ := batch
              have he : width = m := hports.1
              subst width
              have hchg' := (isChargeBound_portCharge_queryBind_iff _ _ _ _ _ _).1 hchg
              have hc1' := (isChargeBound_portCharge_queryBind_iff _ _ _ _ _ _).1 hc1
              have hc2' := (isChargeBound_portCharge_queryBind_iff _ _ _ _ _ _).1 hc2
              have hk1 : 1 ≤ k := hchg'.1
              have hpost (y : Σ u, Y' u) :
                  (((mixR X Z m0).run .instruments
                    (QuantumComp.queryBind (L := LocalSig.instruments) (.inr ⟨m, b⟩) E ℓ next)).post ρ y).matrix =
                  (((mixR X Z m0).run .instruments (next ())).post
                    (((mixR X Z m0).queryStep (.inr ⟨m, b⟩) E ℓ).post ρ ()) y).matrix := by
                change ((mixR X Z m0).run .instruments
                  (QuantumComp.queryBind (L := LocalSig.instruments) (.inr ⟨m, b⟩) E ℓ next)).branch y ρ.matrix = _
                erw [QuantumRuntime.run_queryBind, DSubInstrument.branch_bind_apply]
                change (∑' r' : Unit, _) = _
                rw [tsum_eq_single () (fun r' hr' ↦ absurd (Subsingleton.elim r' ()) hr')]
                rfl
              rw [tsum_congr fun y ↦ congrArg (diagMass (liftHw (A := y.1) B)) (hpost y)]
              have hsupp1 : SupportedW W (G + m)
                  (A := QReg.of ((mixSpec X Z Unit Unit).Out (.inr ⟨m, b⟩) × E))
                  (((mixR X Z m0).queryStep (.inr ⟨m, b⟩) E ℓ).post ρ ()) :=
                queryStep_layer_preserves_hwLab_m0 b E ℓ hsupp
              have hEq_k : dbGrade W + (G + m) + (k - 1) * m + 1 = dbGrade W + G + k * m + 1 := by
                have hk : k = k - 1 + 1 := (Nat.sub_add_cancel hk1).symm
                conv_rhs => rw [hk]
                rw [Nat.add_mul, Nat.one_mul]; omega
              have hpb1 : PortBound (TargetBad7 π out tgt) (dbGrade W + (G + m) + (k - 1) * m + 1) εh εk εk' :=
                hEq_k ▸ hpb
              have hpb0 : PortBound (TargetBad7 π out tgt) (dbGrade W + G + m + 1) εh εk εk' :=
                hpb.mono (by
                  have h1m : 1 * m ≤ k * m := Nat.mul_le_mul_right m hk1
                  omega) le_rfl le_rfl le_rfl
              have hrec := ih () (k - 1) (K₁ - hLanes b) (K₂ - if 0 < hLanes b then 1 else 0)
                (G + m) (hports.2 ⟨()⟩) (hchg'.2 ()) (hc1'.2 ()) (hc2'.2 ()) hpb1
                (((mixR X Z m0).queryStep (.inr ⟨m, b⟩) E ℓ).post ρ ()) hsupp1
              have hstep0 := rpow_diagMass_queryStep_layer_le π out tgt W h2 hpb0 hεh hεk hεk' b E ℓ hsupp
              have hwt : wt (A := QReg.of (QReg.of (((mixSpec X Z Unit Unit).Out (.inr ⟨m, b⟩)) × E) × QReg.of (HwReg X Z M0)))
                  (((mixR X Z m0).queryStep (.inr ⟨m, b⟩) E ℓ).post ρ ()) ≤ wt ρ := by
                have htw := ((mixR X Z m0).queryStep (.inr ⟨m, b⟩) E ℓ).isCPTNIFamily.tsum_ofReal_trace_re_le ρ.posSemidef
                change (∑' r' : Unit, ENNReal.ofReal ((((mixR X Z m0).queryStep (.inr ⟨m, b⟩) E ℓ).branch r' ρ.matrix)).trace.re) ≤ _ at htw
                rw [tsum_eq_single () (fun r' hr' ↦ absurd (Subsingleton.elim r' ()) hr')] at htw
                exact htw
              have hamp := callAmp_add_layerAmp_le (εh := εh) (εk := εk) (εk' := εk') b hk1 hc1'.1 hc2'.1
              refine hrec.trans ((add_le_add hstep0
                (mul_le_mul_right (ENNReal.rpow_le_rpow hwt (by norm_num)) _)).trans ?_)
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹), sq_rpow_inv_two',
                add_assoc, ← add_mul]
              exact add_le_add le_rfl (mul_le_mul_left hamp _)

end PolyLayerStep

/-- Concrete 6-sublayer `layerBlock` amplitude bound on `diagMass (liveEv W_tree (TargetBad7 ... sm))`.
Each of the `m` lanes reads `h` in two of the six sublayers, and at most four sublayers have an
`h` lane (`sum_hCount_sched`, `sum_hStep_sched_le`), so the digest term is `√(2m · 4 · 6 / 2^160)`.
Every lane of all six sublayers pays the capacity rate `2496 · crossBound T / 2^512`. -/
theorem rpow_diagMass_layerBlock_le (b : Fin (H + 1)) {n m : ℕ}
    {t₀ : Triple QuantumBridge.X QuantumBridge.Z}
    {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)}
    (hπ : PermGood π 18) (hS : SparseLines π)
    (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (W_tree : Hw QuantumBridge.X QuantumBridge.Z) (sm : SlotMemo n)
    (d : Fin m → Bool) (E : QReg) {A : QReg}
    (ℓ : A ≃ reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E)
    {G : ℕ} {ρ : SubState (QReg.of (A × QReg.of (HwReg QuantumBridge.X QuantumBridge.Z M0)))}
    (hsupp : SupportedW W_tree G ρ) :
    let T := dbGrade W_tree + G + 6 * m + 1
    let B : Set (HwReg QuantumBridge.X QuantumBridge.Z M0) :=
      {s | liveEv W_tree (TargetBad7 π xmssOut (xmssTarget b t₀ π P starts surr sm)) s}
    diagMass (liftHw (A := QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E)) B)
        (((mixR QuantumBridge.X QuantumBridge.Z m0).run .instruments
          (layerBlock Unit Unit π d E ℓ)).post
          ρ ⟨QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E), ⟨rfl, ()⟩⟩).matrix ^ (2⁻¹ : ℝ) ≤
      diagMass (liftHw (A := A) B) ρ.matrix ^ (2⁻¹ : ℝ) +
        (((m : ℝ≥0∞) * (48 * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ) +
          6 * ((m : ℝ≥0∞) * (2496 * ((crossBound T : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹))) ^ (2⁻¹ : ℝ)) *
          wt ρ ^ (2⁻¹ : ℝ) := by
  classical
  intro T B
  have hports : OnlyPorts (LayerOnlyPort (X := QuantumBridge.X) (Z := QuantumBridge.Z) (m := m))
      (layerBlock Unit Unit π d E ℓ) :=
    onlyPorts_frameBlock (LazyMix.onlyPorts_layerCore_of_inr (fun _ ↦ rfl) π d) E ℓ
  have hchg : IFreeM.IsChargeBound (layerBlock Unit Unit π d E ℓ)
      (portCharge (layerClock (X := QuantumBridge.X) (Z := QuantumBridge.Z))) 6 := by
    simpa only [mul_one] using
      layerBlock_charge (S := Unit) (M' := Unit)
        (κ := layerClock (X := QuantumBridge.X) (Z := QuantumBridge.Z))
        (c₀ := 1) (fun _ ↦ le_rfl) π d E ℓ
  have hc1 : IFreeM.IsChargeBound (layerBlock Unit Unit π d E ℓ)
      (portCharge (hCount QuantumBridge.X QuantumBridge.Z Unit Unit)) (2 * m) := by
    have h := layerBlock_charge_sched (S := Unit) (M' := Unit)
      (κ := hCount QuantumBridge.X QuantumBridge.Z Unit Unit) π d E ℓ
    rwa [sum_hCount_sched] at h
  have hc2 : IFreeM.IsChargeBound (layerBlock Unit Unit π d E ℓ)
      (portCharge (hStep QuantumBridge.X QuantumBridge.Z Unit Unit)) 4 :=
    (layerBlock_charge_sched (S := Unit) (M' := Unit)
      (κ := hStep QuantumBridge.X QuantumBridge.Z Unit Unit) π d E ℓ).mono (sum_hStep_sched_le d)
  have h2 : ∀ z : QuantumBridge.Z, z + z = 0 := fun z ↦ by
    funext i; exact CharTwo.add_self_eq_zero (z i)
  have hpb := portBound_xmssTarget b (t₀ := t₀) hπ hS P starts surr sm T
  have hεh_top : ((2 : ℝ≥0∞) ^ 160)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
  have hεk_top : (crossBound T : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr (by positivity))
  have hrec := rpow_diagMass_mixR_layer_le π xmssOut (xmssTarget b t₀ π P starts surr sm) W_tree h2
    (layerBlock Unit Unit π d E ℓ) hports hchg hc1 hc2 hpb hεh_top hεk_top hεk_top hsupp
  have hle : diagMass (liftHw (A := QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E)) B)
      (((mixR QuantumBridge.X QuantumBridge.Z m0).run .instruments
        (layerBlock Unit Unit π d E ℓ)).post
        ρ ⟨QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E), ⟨rfl, ()⟩⟩).matrix ≤
      ∑' y, diagMass (liftHw (A := y.1) B)
        (((mixR QuantumBridge.X QuantumBridge.Z m0).run .instruments
          (layerBlock Unit Unit π d E ℓ)).post ρ y).matrix :=
    le_tsum (f := fun y : Σ u, QuantumComp₂.Leaf (QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E)) Unit u ↦
      diagMass (liftHw (A := y.1) B)
        (((mixR QuantumBridge.X QuantumBridge.Z m0).run .instruments
          (layerBlock Unit Unit π d E ℓ)).post ρ y).matrix)
      ⟨QReg.of (reg m (rpmReg (QuantumBridge.X × QuantumBridge.Z)) d × E), ⟨rfl, ()⟩⟩
  refine (ENNReal.rpow_le_rpow hle (by norm_num)).trans (hrec.trans (le_of_eq ?_))
  unfold layerAmp
  generalize ((2 : ℝ≥0∞) ^ 160)⁻¹ = u
  generalize (crossBound T : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ = e
  congr 3
  · push_cast; congr 1; ring
  · push_cast; congr 2; ring

end PortAndRead

end leanXMSS.QuantumGame.Xmss.VerifyBound

