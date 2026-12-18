module

public import Proof.Quantum.Xmss.Detached

@[expose] public section

/-!
# P1 decoupling: `SHAKE256` and `PRF` switching

Replaces the coupled random-permutation XMSS world (`permHonest`) by the fully detached world
(`detachedHonest`) conditioned on `GoodP P`, in two applications of `Compare.reprogram`:

1. **Hop 1 (`hop1_shake`)**: decouples all `KEYS` (`n` calls) and `WOTS_PRF` (`n · 2^H · 12` calls)
   `SHAKE256` queries across all `n` users simultaneously, leaving independent uniform `(P, prf, starts)`
   (`MidKey n`, `midHonest n`).
2. **Hop 2 (`hop2_prf`)**: for fixed `(P, starts)`, decouples all `PRF` (`R0`) `keccak256` queries
   (`n · 2^H · 2^320` calls), leaving independent uniform `(P, starts, R0)` (`DetachedKey n`,
   `detachedHonest n`).
3. **`GoodP` conditioning (`rpmWin_le_detached`)**: excludes public-parameter collisions and
   `WOTS_PK` block-0 prefix collisions via `avg_not_goodP`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanXMSS.QuantumGame.Xmss

open Model Spec Keccak Compare Parallel

/-! ## Generic helper lemmas for `reprogram` bounds -/

private theorem card_keccakState : Fintype.card KeccakState = 2 ^ 1600 := by
  rw [Fintype.card_congr Lanes.stateEquiv, Transfer.card_kState]

private theorem card_vector_pow {m k : ℕ} (h : 8 * m = k) :
    Fintype.card (Vector UInt8 m) = 2 ^ k := by
  rw [Transfer.card_vector_uInt8]
  have h256 : (256 : ℕ) = 2 ^ 8 := rfl
  exact (congrArg (· ^ m) h256).trans ((pow_mul 2 8 m).symm.trans (congrArg (2 ^ ·) h))

private theorem card_cap : Fintype.card Cap = 2 ^ 512 :=
  card_vector_pow (m := 64) (by decide)

private theorem card_tail : Fintype.card Tail = 2 ^ 1440 :=
  card_vector_pow (m := 180) (by decide)

private theorem card_seed : Fintype.card Seed = 2 ^ 256 :=
  card_vector_pow (m := 32) (by decide)

private theorem card_msg : Fintype.card Msg = 2 ^ 320 :=
  card_vector_pow (m := MSG_LEN) (by decide)

private theorem avg_fst {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α → ℝ≥0∞) : avg (fun p : α × β ↦ f p.1) = avg f := by
  rw [avg_prod]
  exact avg_congr fun a ↦ avg_const (f a)

private theorem avg_snd {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (g : β → ℝ≥0∞) : avg (fun p : α × β ↦ g p.2) = avg g := by
  rw [avg_prod, avg_comm]
  exact avg_congr fun b ↦ avg_const (g b)

private theorem card_idx : Fintype.card Idx = 2 ^ 32 := by
  change Fintype.card (Fin (2 ^ H)) = 2 ^ 32
  rw [Fintype.card_fin]; rfl

private theorem getD_append_left {α : Type} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi,
    List.getElem_append_left hi]

private theorem getD_append_right {α : Type} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) (hi₂ : i - l₁.length < l₂.length) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi₂,
    List.getElem_append_right hi]

private theorem honest_ext {n : ℕ} {h₁ h₂ : Honest n}
    (hpk : h₁.pk = h₂.pk) (hsign : h₁.sign = h₂.sign) (hver : h₁.verify = h₂.verify) :
    h₁ = h₂ := by
  cases h₁; cases h₂; cases hpk; cases hsign; cases hver; rfl

/-- Averaging `flag (f i = c)` over a uniform function `f : ι → α` gives `(card α)⁻¹`. -/
private theorem avg_fun_apply_eq {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (i : ι) (c : α) :
    avg (fun f : ι → α ↦ flag (f i = c)) = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  let split : (ι → α) ≃ α × ({j : ι // j ≠ i} → α) :=
    { toFun := fun f ↦ (f i, fun j ↦ f j.1)
      invFun := fun p j ↦ if h : j = i then p.1 else p.2 ⟨j, h⟩
      left_inv := fun f ↦ funext fun j ↦ by dsimp only; split_ifs with h <;> simp [h]
      right_inv := fun ⟨a, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj]) }
  rw [← avg_equiv split.symm, avg_prod]
  have hc (a : α) : avg (fun g : {j : ι // j ≠ i} → α ↦
      flag (split.symm (a, g) i = c)) = flag (a = c) := by
    simp [split, avg_const]
  rw [avg_congr hc, avg_eq_val c]

/-- Probability that some coordinate of `f : ι → α` equals `c` is at most `card ι / card α`. -/
private theorem avg_exists_fun_apply_eq {ι α : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (c : α) :
    avg (fun f : ι → α ↦ flag (∃ i : ι, f i = c)) ≤
      (Fintype.card ι : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  calc avg (fun f : ι → α ↦ flag (∃ i : ι, f i = c))
      ≤ avg (fun f : ι → α ↦ ∑ i : ι, flag (f i = c)) := avg_mono fun f ↦ by
          by_cases hex : ∃ i : ι, f i = c
          · obtain ⟨i, hi⟩ := hex
            rw [flag_true ⟨i, hi⟩, ← flag_true hi]
            exact Finset.single_le_sum (f := fun i : ι ↦ flag (f i = c))
              (fun _ _ ↦ zero_le) (Finset.mem_univ i)
          · rw [flag_false hex]; exact zero_le
    _ = ∑ i : ι, avg (fun f : ι → α ↦ flag (f i = c)) := avg_finset_sum _ _
    _ = (Fintype.card ι : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
          simp [avg_fun_apply_eq]

private theorem swapAt_forward {K J A B : Type} [Fintype J] [DecidableEq J]
    (e : KeccakState ≃ A × B) (u : K → (J → KeccakState) → J → KeccakState)
    (r : J → A) (π : Equiv.Perm KeccakState) (θ : K × (J → B)) (x : KeccakState)
    (hne : basisAnswer π (false, x) ≠ basisAnswer (swapAt e u r π θ) (false, x)) :
    (∃ j, u θ.1 (reassemble e r θ.2) j = x) ∨ (∃ j, reassemble e r θ.2 j = π x) :=
  force_forward (u θ.1 (reassemble e r θ.2)) (reassemble e r θ.2) π x hne

private theorem swapAt_inverse {K J A B : Type} [Fintype J] [DecidableEq J]
    (e : KeccakState ≃ A × B) (u : K → (J → KeccakState) → J → KeccakState)
    (r : J → A) (π : Equiv.Perm KeccakState) (θ : K × (J → B)) (y : KeccakState)
    (hne : basisAnswer π (true, y) ≠ basisAnswer (swapAt e u r π θ) (true, y)) :
    (∃ j, u θ.1 (reassemble e r θ.2) j = π.symm y) ∨ (∃ j, reassemble e r θ.2 j = y) :=
  force_inverse (u θ.1 (reassemble e r θ.2)) (reassemble e r θ.2) π y hne

private theorem runFixed_mapM_map {α β γ : Type} (σ : Equiv.Perm KeccakState)
    (l : List α) (g : α → β) (f : β → Perm γ) :
    Spec.runFixed σ ((l.map g).mapM f) = Spec.runFixed σ (l.mapM (fun a ↦ f (g a))) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.map_cons, List.mapM_cons, Spec.runFixed_bind, Spec.runFixed_pure]
      rw [ih]

private theorem be4_inj {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : be 4 a = be 4 b) :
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

/-- Extract a 32-byte slice starting at offset `off` from `Keccak.rateBytes x`. -/
def sliceSeed (x : KeccakState) (off : ℕ) : Seed :=
  Vector.ofFn fun i : Fin 32 ↦ (Keccak.rateBytes x).toList.getD (off + i.val) 0

/-! ## Hop 1: `SHAKE256` (`KEYS` + `WOTS_PRF`) decoupling -/

/-- Index set of all `SHAKE256` permutation calls across `n` users: `KEYS` (`none`) plus the 12
blocks of `WOTS_PRF` for every leaf `e : Fin (2 ^ H)`. -/
abbrev ShakeIdx (n : ℕ) := Fin n × Option (Idx × Fin 12)

private theorem card_shakeIdx (n : ℕ) : Fintype.card (ShakeIdx n) = n * (1 + 12 * 2 ^ H) := by
  simp only [ShakeIdx, Idx, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
  ring

/-- `KEYS` input bytes (length 74 < 136). -/
def keysInput (S : Seed) : Bytes :=
  TAG ++ List.replicate 4 0 ++ be 4 0 ++ be 4 (2 ^ H - 1) ++ adrs KEYS ++ S.toList

/-- `WOTS_PRF` input bytes (length 74 < 136). -/
def wotsPrfInput (P : Word) (S : Seed) (e : Idx) : Bytes :=
  P.toList ++ adrs WOTS_PRF e.val ++ S.toList

theorem keysInput_length (S : Seed) : (keysInput S).length = 74 := by
  unfold keysInput
  have hS : S.toList.length = 32 := Vector.length_toList
  simp [Spec.Calls.TAG_length, Spec.Calls.be_length, Spec.Calls.adrs_length, hS]

theorem wotsPrfInput_length (P : Word) (S : Seed) (e : Idx) :
    (wotsPrfInput P S e).length = 74 := by
  unfold wotsPrfInput
  have hP : P.toList.length = N := Vector.length_toList
  have hS : S.toList.length = 32 := Vector.length_toList
  rw [List.length_append, List.length_append, hP, Spec.Calls.adrs_length, hS]
  rfl

private theorem adrs_byte9 (typ kp w2 w3 : ℕ) :
    (adrs typ kp w2 w3).getD 9 0 = typ.toUInt8 := by
  unfold adrs
  have h1 : (be 1 0 ++ be 8 0).length = 9 := by simp [Spec.Calls.be_length]
  rw [show be 1 0 ++ be 8 0 ++ be 1 typ ++ be 4 kp ++ be 4 w2 ++ be 4 w3 =
      (be 1 0 ++ be 8 0) ++ (be 1 typ ++ (be 4 kp ++ be 4 w2 ++ be 4 w3)) by simp [List.append_assoc]]
  rw [getD_append_right _ _ _ (by omega) (by simp [Spec.Calls.be_length])]
  rw [h1, Nat.sub_self, getD_append_left _ _ _ (by rw [Spec.Calls.be_length]; decide)]
  simp [be]

private theorem adrs_byte_kp (typ kp w2 w3 : ℕ) (k : Fin 4) :
    (adrs typ kp w2 w3).getD (10 + k.val) 0 = (be 4 kp).getD k.val 0 := by
  unfold adrs
  have h1 : (be 1 0 ++ be 8 0 ++ be 1 typ).length = 10 := by simp [Spec.Calls.be_length]
  rw [show be 1 0 ++ be 8 0 ++ be 1 typ ++ be 4 kp ++ be 4 w2 ++ be 4 w3 =
      (be 1 0 ++ be 8 0 ++ be 1 typ) ++ (be 4 kp ++ (be 4 w2 ++ be 4 w3)) by simp [List.append_assoc]]
  rw [getD_append_right _ _ _ (by omega) (by simp [Spec.Calls.be_length]; omega)]
  rw [h1, Nat.add_sub_cancel_left, getD_append_left _ _ _ (by rw [Spec.Calls.be_length]; exact k.isLt)]

theorem keysInput_byte29 (S : Seed) : (keysInput S).getD 29 0 = (KEYS : ℕ).toUInt8 := by
  unfold keysInput
  have h1 : (TAG ++ List.replicate 4 0 ++ be 4 0 ++ be 4 (2 ^ H - 1)).length = 20 := by
    simp [Spec.Calls.TAG_length, Spec.Calls.be_length]
  rw [getD_append_left _ _ _ (by rw [List.length_append, h1, Spec.Calls.adrs_length]; decide)]
  rw [getD_append_right _ _ _ (by omega) (by rw [Spec.Calls.adrs_length]; omega)]
  rw [h1]
  exact adrs_byte9 KEYS 0 0 0

theorem wotsPrfInput_byte29 (P : Word) (S : Seed) (e : Idx) :
    (wotsPrfInput P S e).getD 29 0 = (WOTS_PRF : ℕ).toUInt8 := by
  unfold wotsPrfInput
  have hP : P.toList.length = 20 := Vector.length_toList
  rw [getD_append_left _ _ _ (by simp [hP, Spec.Calls.adrs_length])]
  rw [getD_append_right _ _ _ (by omega) (by rw [Spec.Calls.adrs_length]; omega)]
  rw [hP]
  exact adrs_byte9 WOTS_PRF e.val 0 0

theorem wotsPrfInput_byte_e (P : Word) (S : Seed) (e : Idx) (k : Fin 4) :
    (wotsPrfInput P S e).getD (30 + k.val) 0 = (be 4 e.val).getD k.val 0 := by
  unfold wotsPrfInput
  have hP : P.toList.length = 20 := Vector.length_toList
  rw [getD_append_left _ _ _ (by simp [hP, Spec.Calls.adrs_length]; omega)]
  rw [getD_append_right _ _ _ (by omega) (by rw [Spec.Calls.adrs_length]; omega)]
  rw [hP, show 30 + k.val - 20 = 10 + k.val by omega]
  exact adrs_byte_kp WOTS_PRF e.val 0 0 k

theorem keysInput_seed (S : Seed) (i : Fin 32) :
    (keysInput S).getD (42 + i.val) 0 = S[i.val] := by
  unfold keysInput
  have hpre : (TAG ++ List.replicate 4 0 ++ be 4 0 ++ be 4 (2 ^ H - 1) ++ adrs KEYS).length = 42 := by
    simp [Spec.Calls.TAG_length, Spec.Calls.be_length, Spec.Calls.adrs_length]
  have hS : S.toList.length = 32 := Vector.length_toList
  rw [getD_append_right _ _ _ (by omega) (by rw [hpre, hS]; omega)]
  rw [hpre, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by rw [hS]; exact i.isLt)]
  rfl

theorem wotsPrfInput_seed (P : Word) (S : Seed) (e : Idx) (i : Fin 32) :
    (wotsPrfInput P S e).getD (42 + i.val) 0 = S[i.val] := by
  unfold wotsPrfInput
  have hpre : (P.toList ++ adrs WOTS_PRF e.val).length = 42 := by
    have hP : P.toList.length = 20 := Vector.length_toList
    simp [hP, Spec.Calls.adrs_length]
  have hS : S.toList.length = 32 := Vector.length_toList
  rw [getD_append_right _ _ _ (by omega) (by rw [hpre, hS]; omega)]
  rw [hpre, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by rw [hS]; exact i.isLt)]
  rfl

theorem sliceSeed_keysInput (S : Seed) :
    sliceSeed (firstBlock shakePadFirst (keysInput S)) 42 = S := by
  apply Vector.ext; intro i hi
  simp only [sliceSeed, Vector.getElem_ofFn]
  rw [rateBytes_firstBlock_getD shakePadFirst (keysInput S) (by rw [keysInput_length]; decide)
    (42 + i) (by rw [keysInput_length]; omega)]
  exact keysInput_seed S ⟨i, hi⟩

theorem sliceSeed_wotsPrfInput (P : Word) (S : Seed) (e : Idx) :
    sliceSeed (firstBlock shakePadFirst (wotsPrfInput P S e)) 42 = S := by
  apply Vector.ext; intro i hi
  simp only [sliceSeed, Vector.getElem_ofFn]
  rw [rateBytes_firstBlock_getD shakePadFirst (wotsPrfInput P S e)
    (by rw [wotsPrfInput_length]; decide) (42 + i) (by rw [wotsPrfInput_length]; omega)]
  exact wotsPrfInput_seed P S e ⟨i, hi⟩

/-- Source map for Hop 1 (`KEYS` and `WOTS_PRF` permutation inputs). -/
def shakeSource {n : ℕ} (S : Fin n → Seed) (v : ShakeIdx n → KeccakState) :
    ShakeIdx n → KeccakState
  | (u, none) => firstBlock shakePadFirst (keysInput (S u))
  | (u, some (e, ⟨0, _⟩)) =>
      firstBlock shakePadFirst (wotsPrfInput (keyP (rateEquiv (v (u, none))).1) (S u) e)
  | (u, some (e, ⟨k + 1, hk⟩)) => v (u, some (e, ⟨k, by omega⟩))

/-- Extract `(P, prf, starts)` from the `SHAKE256` output rates. -/
def extractMid {n : ℕ} (r : ShakeIdx n → Rate) : MidKey n :=
  (fun u ↦ keyP (r (u, none)),
    fun u ↦ keyPrf (r (u, none)),
    fun u e ↦ extractStarts (fun k ↦ r (u, some (e, k))))

theorem shakeSource_uniqueFit {n : ℕ} (S : Fin n → Seed) : UniqueFit (shakeSource S) := by
  intro v₁ v₂ π h₁ h₂
  have hnone (u : Fin n) : v₁ (u, none) = v₂ (u, none) := by
    rw [← h₁ (u, none), ← h₂ (u, none)]; rfl
  funext j
  rcases j with ⟨u, _ | ⟨e, ⟨k, hk⟩⟩⟩
  · exact hnone u
  · induction k with
    | zero =>
        rw [← h₁ (u, some (e, ⟨0, hk⟩)), ← h₂ (u, some (e, ⟨0, hk⟩))]
        simp only [shakeSource, hnone u]
    | succ k ih =>
        rw [← h₁ (u, some (e, ⟨k + 1, hk⟩)), ← h₂ (u, some (e, ⟨k + 1, hk⟩))]
        simp only [shakeSource, ih (by omega)]

private theorem runFixed_bind_congr {α β : Type} (σ : Equiv.Perm KeccakState)
    (x : Perm α) {f g : α → Perm β} (h : ∀ a, Spec.runFixed σ (f a) = Spec.runFixed σ (g a)) :
    Spec.runFixed σ (x >>= f) = Spec.runFixed σ (x >>= g) := by
  rw [Spec.runFixed_bind, Spec.runFixed_bind]
  exact h _

private theorem sign_eq_midSign (π : Equiv.Perm KeccakState) (S P prf root : Bytes)
    (upper : List (List Bytes)) (starts : Idx → Fin V → Word) (e : Idx) (m : Msg)
    (hwots : Spec.runFixed π (Spec.wotsSecrets P S e.val) =
      List.ofFn fun i : Fin V ↦ (starts e i).toList)
    (hpath : Spec.runFixed π (Spec.path ⟨S, P, prf, root, H, upper⟩ e.val) =
      Spec.runFixed π (pathFromStarts P upper starts e.val)) :
    Spec.runFixed π (Spec.sign ⟨S, P, prf, root, H, upper⟩ e.val m.toList) =
      Spec.runFixed π (midSign P prf root upper starts e m) := by
  unfold Spec.sign midSign
  have hm : ¬(m.toList.length ≠ MSG_LEN ∨ 2 ^ H ≤ e.val) := by
    have h1 : m.toList.length = MSG_LEN := Vector.length_toList
    have h2 : e.val < 2 ^ H := e.isLt
    omega
  simp only [hm, ↓reduceIte]
  refine runFixed_bind_congr π _ fun o ↦ runFixed_bind_congr π _ fun r ↦ ?_
  rcases r with _ | ⟨R, x⟩
  · rfl
  · rw [Spec.runFixed_bind, hwots]
    refine runFixed_bind_congr π _ fun vals ↦ ?_
    rw [Spec.runFixed_bind, Spec.runFixed_bind, hpath]

private theorem runFixed_merkle_top_eq (π : Equiv.Perm KeccakState)
    (node : ℕ → ℕ → Bytes → Spec.Perm Bytes) (first : ℕ) (leaves : List Bytes) :
    ∀ height : ℕ,
      let kept := Spec.runFixed π (Spec.merkle node first height leaves)
      kept.length = height + 1 ∧ kept.getLastD [] = kept.getD height [] ∧
        (kept.getD height []).length = leaves.length / 2 ^ height
  | 0 => by
      simp [Spec.merkle, Spec.runFixed_pure]
  | height + 1 => by
      have ih := runFixed_merkle_top_eq π node first leaves height
      have hlen_mapM : ∀ {α β : Type} (l : List α) (f : α → Spec.Perm β),
          (Spec.runFixed π (l.mapM f)).length = l.length := by
        intro α β l f
        induction l with
        | nil => rfl
        | cons a rest ihr =>
            simp only [List.mapM_cons, Spec.runFixed_bind, Spec.runFixed_pure, List.length_cons, ihr]
      simp only [Spec.merkle, Spec.runFixed_bind, Spec.runFixed_pure]
      set levels := Spec.runFixed π (Spec.merkle node first height leaves)
      set high := Spec.runFixed π ((List.range ((levels.getLastD []).length / 2)).mapM fun j ↦
        node (height + 1) (first / 2 ^ (height + 1) + j)
          ((levels.getLastD []).getD (2 * j) [] ++ (levels.getLastD []).getD (2 * j + 1) []))
      have hget : (levels ++ [high]).getD (height + 1) [] = high := by
        rw [List.getD_eq_getElem _ _ (by simp [ih.1]),
          List.getElem_append_right (by omega)]
        simp [ih.1]
      have hlast : (levels ++ [high]).getLastD [] = high := by
        cases levels <;> simp [List.getLastD]
      refine ⟨by simp [ih.1], by rw [hlast, hget], ?_⟩
      rw [hget, hlen_mapM, List.length_range, ih.2.1, ih.2.2, Nat.div_div_eq_div_mul, ← pow_succ]

private theorem dropLast_append_top_eq {n : ℕ} (kept : List (List Bytes))
    (hlen : kept.length = n + 1) (htop : (kept.getD n []).length = 1) :
    kept.dropLast ++ [[(kept.getD n []).getD 0 []]] = kept := by
  have hne : kept ≠ [] := by intro h; simp [h] at hlen
  have hlast : kept.getLast hne = kept.getD n [] := by
    rw [List.getLast_eq_getElem, List.getD_eq_getElem _ _ (by omega)]
    congr 1; omega
  have hsing : kept.getD n [] = [(kept.getD n []).getD 0 []] := by
    generalize h : kept.getD n [] = top at htop ⊢
    rcases top with _ | ⟨x, xs⟩
    · simp at htop
    · cases xs with
      | nil => rfl
      | cons _ _ => simp at htop
  rw [← hsing, ← hlast, List.dropLast_append_getLast hne]

private theorem keygen_eq_treeFromStarts (π : Equiv.Perm KeccakState) (S P prf : Bytes)
    (starts : Idx → Fin V → Word)
    (hkeys : let o := Spec.runFixed π (Spec.shake256 (TAG ++ List.replicate 4 0 ++ be 4 0 ++
        be 4 (2 ^ H - 1) ++ adrs KEYS ++ S) (N + 32))
      o.take N = P ∧ o.drop N = prf)
    (hwotsPk : ∀ e : Idx,
      Spec.runFixed π (Spec.wotsPk P S e.val) =
        Spec.runFixed π (wotsPkFromStarts P (starts e) e.val)) :
    Spec.runFixed π (Spec.keygen S H) =
      let t := Spec.runFixed π (treeFromStarts P starts)
      (P ++ t.1, ⟨S, P, prf, t.1, H, t.2⟩) := by
  have hleaves : Spec.runFixed π ((List.range (2 ^ H)).mapM fun e ↦ Spec.wotsPk P S e) =
      Spec.runFixed π ((List.finRange (2 ^ H)).mapM fun e : Idx ↦
        wotsPkFromStarts P (starts e) e.val) := by
    have hrange : List.range (2 ^ H) = (List.finRange (2 ^ H)).map Fin.val := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂; simp
    rw [hrange, runFixed_mapM_map]
    have hmap : ∀ l : List Idx,
        Spec.runFixed π (l.mapM fun e ↦ Spec.wotsPk P S e.val) =
        Spec.runFixed π (l.mapM fun e ↦ wotsPkFromStarts P (starts e) e.val) := fun l ↦ by
      induction l with
      | nil => rfl
      | cons a rest ih =>
          simp only [List.mapM_cons, Spec.runFixed_bind, Spec.runFixed_pure, hwotsPk a, ih]
    exact hmap _
  have hleaves_len : (Spec.runFixed π ((List.finRange (2 ^ H)).mapM fun e : Idx ↦
      wotsPkFromStarts P (starts e) e.val)).length = 2 ^ H := by
    have hlen_mapM : ∀ {α β : Type} (l : List α) (f : α → Spec.Perm β),
        (Spec.runFixed π (l.mapM f)).length = l.length := by
      intro α β l f
      induction l with
      | nil => rfl
      | cons a rest ih =>
          simp only [List.mapM_cons, Spec.runFixed_bind, Spec.runFixed_pure, List.length_cons, ih]
    rw [hlen_mapM, List.length_finRange]
  unfold Spec.keygen treeFromStarts
  rw [Spec.runFixed_bind]
  dsimp only
  rw [hkeys.1, hkeys.2, Spec.runFixed_bind, Spec.runFixed_bind, hleaves]
  set ls := Spec.runFixed π ((List.finRange (2 ^ H)).mapM fun e : Idx ↦
    wotsPkFromStarts P (starts e) e.val)
  rw [Spec.runFixed_bind, Spec.runFixed_bind]
  set kept := Spec.runFixed π (Spec.merkle (Spec.treeNode P) 0 H ls)
  have htop := runFixed_merkle_top_eq π (Spec.treeNode P) 0 ls H
  have hlevels : kept.dropLast ++ [[(kept.getD H []).getD 0 []]] = kept :=
    dropLast_append_top_eq kept htop.1 (by rw [htop.2.2, hleaves_len, Nat.div_self (by positivity)])
  have hsub : H - H = 0 := Nat.sub_self H
  have hmin : min CACHED H = CACHED := by decide
  rw [hsub, Spec.spine, Spec.runFixed_bind, Spec.runFixed_pure, Spec.runFixed_pure,
    Spec.runFixed_pure]
  dsimp only
  rw [hlevels, hmin]

private theorem path_eq_pathFromStarts (π : Equiv.Perm KeccakState) (S P prf root : Bytes)
    (upper : List (List Bytes)) (starts : Idx → Fin V → Word) (e : Idx)
    (hwotsPk : ∀ e' : Idx,
      Spec.runFixed π (Spec.wotsPk P S e'.val) =
        Spec.runFixed π (wotsPkFromStarts P (starts e') e'.val)) :
    Spec.runFixed π (Spec.path ⟨S, P, prf, root, H, upper⟩ e.val) =
      Spec.runFixed π (pathFromStarts P upper starts e.val) := by
  have hmap : ∀ l : List ℕ, (∀ j ∈ l, e.val / 2 ^ CACHED * 2 ^ CACHED + j < 2 ^ H) →
      Spec.runFixed π (l.mapM fun j ↦
        Spec.wotsPk P S (e.val / 2 ^ CACHED * 2 ^ CACHED + j)) =
      Spec.runFixed π (l.mapM fun j ↦
        if h : e.val / 2 ^ CACHED * 2 ^ CACHED + j < 2 ^ H then
          wotsPkFromStarts P (starts ⟨e.val / 2 ^ CACHED * 2 ^ CACHED + j, h⟩)
            (e.val / 2 ^ CACHED * 2 ^ CACHED + j)
        else pure (List.replicate N 0)) := fun l ↦ by
    induction l with
    | nil => intro _; rfl
    | cons j rest ih =>
        intro hlt
        have hj := hlt j List.mem_cons_self
        simp only [List.mapM_cons, Spec.runFixed_bind, Spec.runFixed_pure, hj, ↓reduceDIte]
        rw [hwotsPk ⟨e.val / 2 ^ CACHED * 2 ^ CACHED + j, hj⟩,
          ih fun j' hj' ↦ hlt j' (List.mem_cons_of_mem _ hj')]
  have hl := hmap (List.range (2 ^ CACHED)) fun j hj ↦ by
    rw [List.mem_range] at hj
    have he : e.val < 2 ^ H := e.isLt
    have hdiv : 2 ^ H = 2 ^ 22 * 2 ^ CACHED := by
      rw [show H = 22 + CACHED by rfl, pow_add]
    have hq : e.val / 2 ^ CACHED < 2 ^ 22 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      exact hdiv ▸ he
    have hq1 : e.val / 2 ^ CACHED + 1 ≤ 2 ^ 22 := hq
    calc e.val / 2 ^ CACHED * 2 ^ CACHED + j
        < e.val / 2 ^ CACHED * 2 ^ CACHED + 2 ^ CACHED := Nat.add_lt_add_left hj _
      _ = (e.val / 2 ^ CACHED + 1) * 2 ^ CACHED := by ring
      _ ≤ 2 ^ 22 * 2 ^ CACHED := Nat.mul_le_mul_right _ hq1
      _ = 2 ^ H := hdiv.symm
  unfold Spec.path pathFromStarts
  dsimp only
  rw [show min CACHED H = CACHED by decide,
    Spec.runFixed_bind, Spec.runFixed_bind, hl, Spec.runFixed_bind, Spec.runFixed_bind]

/-- Agreement of `permHonest` with `midHonest ∘ extractMid` under `Fits (shakeSource S v) v π`. -/
theorem shakeSource_agree {n : ℕ} (S : Fin n → Seed) (v : ShakeIdx n → KeccakState)
    (π : Equiv.Perm KeccakState) (hfit : Fits (shakeSource S v) v π) :
    permHonest n (π, S) = midHonest n (extractMid (project rateEquiv v)) π := by
  have hkeys (u : Fin n) :
      let o := Spec.runFixed π (Spec.shake256 (keysInput (S u)) (N + 32))
      o.take N = (keyP (project rateEquiv v (u, none))).toList ∧
      o.drop N = (keyPrf (project rateEquiv v (u, none))).toList := by
    have habs : Spec.runFixed π (absorbWith queryPermutation shakePadFirst
        ((keysInput (S u)).length / rate) (Vector.replicate 25 0) (keysInput (S u))) =
        v (u, none) := by
      rw [absorbWith_zero_fixed π shakePadFirst (keysInput (S u))
        (by rw [keysInput_length]; decide)]
      exact hfit (u, none)
    have hr : (Spec.runFixed π (Spec.shake256 (keysInput (S u)) (N + 32))) =
        (Keccak.rateBytes (v (u, none))).toList.take (N + 32) := by
      simp only [Spec.shake256, Spec.runFixed_map, Keccak.shake256With, Spec.runFixed_bind,
        Spec.runFixed_pure]
      rw [habs]
      change (Vector.ofFn fun j : Fin 52 ↦
        ([Keccak.rateBytes (v (u, none))].flatMap Vector.toList).getD j.val 0).toList =
        (Keccak.rateBytes (v (u, none))).toList.take 52
      apply List.ext_getElem
      · simp
      · intro j hj₁ hj₂
        have hj : j < 52 := by simpa using hj₁
        rw [Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_take]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact List.getD_eq_getElem _ _ (by simp; omega)
    rw [hr, keyP_toList, keyPrf_toList, project, rateEquiv_fst]
    refine ⟨?_, rfl⟩
    rw [List.take_take]
    rfl
  have hwots (u : Fin n) (e : Idx) :
      Spec.runFixed π (Spec.wotsSecrets (keyP (project rateEquiv v (u, none))).toList
        (S u).toList e.val) =
      List.ofFn fun i : Fin V ↦
        (extractStarts (fun k ↦ project rateEquiv v (u, some (e, k))) i).toList := by
    set P := keyP (project rateEquiv v (u, none))
    have habs : Spec.runFixed π (absorbWith queryPermutation shakePadFirst
        ((wotsPrfInput P (S u) e).length / rate) (Vector.replicate 25 0)
        (wotsPrfInput P (S u) e)) = v (u, some (e, ⟨0, by decide⟩)) := by
      rw [absorbWith_zero_fixed π shakePadFirst (wotsPrfInput P (S u) e)
        (by rw [wotsPrfInput_length]; decide)]
      exact hfit (u, some (e, ⟨0, by decide⟩))
    have hstep_k (k : ℕ) (hk : k + 1 < 12) :
        π (v (u, some (e, ⟨k, by omega⟩))) = v (u, some (e, ⟨k + 1, hk⟩)) :=
      hfit (u, some (e, ⟨k + 1, hk⟩))
    have hsq : ∀ (m : ℕ) (hm : m < 12),
        Spec.runFixed π (squeezeWith queryPermutation m (v (u, some (e, ⟨11 - m, by omega⟩)))) =
        List.ofFn fun j : Fin (m + 1) ↦
          Keccak.rateBytes (v (u, some (e, ⟨11 - m + j.val, by omega⟩))) := fun m ↦ by
      induction m with
      | zero =>
          intro _
          simp [squeezeWith, Spec.runFixed_pure]
      | succ m ih =>
          intro hm
          simp only [squeezeWith, Spec.runFixed_bind, Spec.runFixed_pure,
            Spec.runFixed_queryPermutation]
          have hstep : π (v (u, some (e, ⟨11 - (m + 1), by omega⟩))) =
              v (u, some (e, ⟨11 - m, by omega⟩)) := by
            have hs := hstep_k (11 - (m + 1)) (by omega)
            have hidx : 11 - (m + 1) + 1 = 11 - m := by omega
            simpa only [hidx] using hs
          rw [hstep, ih (by omega)]
          apply List.ext_getElem
          · simp
          · intro j hj₁ hj₂
            cases j with
            | zero => simp
            | succ j =>
                have hjlt : j < m + 1 := by
                  rw [List.length_ofFn] at hj₂; omega
                simp only [List.getElem_cons_succ, List.getElem_ofFn]
                have heq : (⟨11 - m + j, by omega⟩ : Fin 12) =
                    ⟨11 - (m + 1) + (j + 1), by omega⟩ := by ext; dsimp only; omega
                rw [heq]
    have hsq11 : Spec.runFixed π (squeezeWith queryPermutation 11
        (v (u, some (e, ⟨0, by decide⟩)))) =
        List.ofFn fun k : Fin 12 ↦ project rateEquiv v (u, some (e, k)) := by
      have h := hsq 11 (by decide)
      simpa [project, rateEquiv_fst] using h
    change Spec.runFixed π ((chunks · N) <$> Spec.shake256 (wotsPrfInput P (S u) e) (V * N)) = _
    simp only [Spec.shake256, Spec.runFixed_map, Keccak.shake256With, Spec.runFixed_bind,
      Spec.runFixed_pure]
    rw [habs]
    change chunks (Vector.ofFn fun j : Fin (V * N) ↦
      ((Spec.runFixed π (squeezeWith queryPermutation 11 (v (u, some (e, ⟨0, by decide⟩))))).flatMap
        Vector.toList).getD j.val 0).toList N = _
    rw [hsq11]
    exact wotsSecrets_eq_extractStarts _
  have hwotsPk (u : Fin n) (e : Idx) :
      Spec.runFixed π (Spec.wotsPk (keyP (project rateEquiv v (u, none))).toList
        (S u).toList e.val) =
      Spec.runFixed π (wotsPkFromStarts (keyP (project rateEquiv v (u, none))).toList
        (extractStarts (fun k ↦ project rateEquiv v (u, some (e, k)))) e.val) := by
    unfold Spec.wotsPk wotsPkFromStarts
    simp only [Spec.runFixed_bind, hwots u e]
  have hkeygen (u : Fin n) :
      Spec.runFixed π (Spec.keygen (S u).toList H) =
      let k := extractMid (project rateEquiv v)
      let t := Spec.runFixed π (treeFromStarts (k.1 u).toList (k.2.2 u))
      ((k.1 u).toList ++ t.1, ⟨(S u).toList, (k.1 u).toList, (k.2.1 u).toList, t.1, H, t.2⟩) :=
    keygen_eq_treeFromStarts π (S u).toList
      (keyP (project rateEquiv v (u, none))).toList
      (keyPrf (project rateEquiv v (u, none))).toList
      (fun e ↦ extractStarts (fun k ↦ project rateEquiv v (u, some (e, k))))
      (hkeys u) (hwotsPk u)
  refine honest_ext ?_ ?_ ?_
  · funext u
    simp only [permHonest, midHonest, Spec.scheme, Fin.val_last, hkeygen u]
  · funext u ⟨e, m⟩
    simp only [permHonest, midHonest, Spec.scheme, Fin.val_last, hkeygen u]
    exact sign_eq_midSign π (S u).toList
      ((extractMid (project rateEquiv v)).1 u).toList
      ((extractMid (project rateEquiv v)).2.1 u).toList
      (Spec.runFixed π (treeFromStarts ((extractMid (project rateEquiv v)).1 u).toList
        ((extractMid (project rateEquiv v)).2.2 u))).1
      (Spec.runFixed π (treeFromStarts ((extractMid (project rateEquiv v)).1 u).toList
        ((extractMid (project rateEquiv v)).2.2 u))).2
      ((extractMid (project rateEquiv v)).2.2 u) e m
      (hwots u e)
      (path_eq_pathFromStarts π (S u).toList
        ((extractMid (project rateEquiv v)).1 u).toList
        ((extractMid (project rateEquiv v)).2.1 u).toList
        (Spec.runFixed π (treeFromStarts ((extractMid (project rateEquiv v)).1 u).toList
          ((extractMid (project rateEquiv v)).2.2 u))).1
        (Spec.runFixed π (treeFromStarts ((extractMid (project rateEquiv v)).1 u).toList
          ((extractMid (project rateEquiv v)).2.2 u))).2
        ((extractMid (project rateEquiv v)).2.2 u) e (hwotsPk u))
  · funext u m sig
    simp only [permHonest, midHonest, Spec.scheme, Fin.val_last, hkeygen u]

/-- Collision bound `β₁` for Hop 1 (`SHAKE256`). -/
noncomputable def shakeCollBound (n : ℕ) : ℝ≥0∞ :=
  (n.choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
    (((n * (1 + 12 * 2 ^ H)).choose 2 + (n * (1 + 12 * 2 ^ H)) ^ 2 : ℕ) : ℝ≥0∞) *
      (2 ^ 1600 : ℝ≥0∞)⁻¹

/-- Support bound `δ₁` for Hop 1 (`SHAKE256`). -/
noncomputable def shakeSupportBound (n : ℕ) : ℝ≥0∞ :=
  (n : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
    (2 * (n * (1 + 12 * 2 ^ H)) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹

private def isFirstBlock {n : ℕ} : ShakeIdx n → Bool
  | (_, none) => true
  | (_, some (_, ⟨0, _⟩)) => true
  | (_, some (_, ⟨_ + 1, _⟩)) => false

private theorem shakeSource_first_inj {n : ℕ} {S : Fin n → Seed} (hS : Function.Injective S)
    (v : ShakeIdx n → KeccakState) {j₁ j₂ : ShakeIdx n}
    (hf₁ : isFirstBlock j₁ = true) (hf₂ : isFirstBlock j₂ = true)
    (heq : shakeSource S v j₁ = shakeSource S v j₂) : j₁ = j₂ := by
  have huser : j₁.1 = j₂.1 := by
    apply hS
    have h1 : sliceSeed (shakeSource S v j₁) 42 = S j₁.1 := by
      rcases j₁ with ⟨u, _ | ⟨e, ⟨_ | k, hk⟩⟩⟩
      · exact sliceSeed_keysInput (S u)
      · exact sliceSeed_wotsPrfInput _ (S u) e
      · simp [isFirstBlock] at hf₁
    have h2 : sliceSeed (shakeSource S v j₂) 42 = S j₂.1 := by
      rcases j₂ with ⟨u, _ | ⟨e, ⟨_ | k, hk⟩⟩⟩
      · exact sliceSeed_keysInput (S u)
      · exact sliceSeed_wotsPrfInput _ (S u) e
      · simp [isFirstBlock] at hf₂
    rw [← h1, ← h2, heq]
  rcases j₁ with ⟨u₁, o₁⟩
  rcases j₂ with ⟨u₂, o₂⟩
  dsimp only at huser
  subst huser
  rcases o₁ with _ | ⟨e₁, ⟨_ | k₁, hk₁⟩⟩ <;> rcases o₂ with _ | ⟨e₂, ⟨_ | k₂, hk₂⟩⟩
  · rfl
  · exfalso
    have hb := firstBlock_eq_imp_bytes (by rw [keysInput_length]; decide)
      (by rw [wotsPrfInput_length]; decide) heq 29
      (by rw [keysInput_length]; decide) (by rw [wotsPrfInput_length]; decide)
    rw [keysInput_byte29, wotsPrfInput_byte29] at hb
    exact absurd hb (by decide)
  · simp [isFirstBlock] at hf₂
  · exfalso
    have hb := firstBlock_eq_imp_bytes (by rw [wotsPrfInput_length]; decide)
      (by rw [keysInput_length]; decide) heq 29
      (by rw [wotsPrfInput_length]; decide) (by rw [keysInput_length]; decide)
    rw [wotsPrfInput_byte29, keysInput_byte29] at hb
    exact absurd hb (by decide)
  · have he : e₁ = e₂ := by
      apply Fin.ext
      apply be4_inj e₁.isLt e₂.isLt
      apply List.ext_getElem
      · simp [Spec.Calls.be_length]
      · intro k hk₁' hk₂'
        have hk4 : k < 4 := by rwa [Spec.Calls.be_length] at hk₁'
        have hb := firstBlock_eq_imp_bytes (by rw [wotsPrfInput_length]; decide)
          (by rw [wotsPrfInput_length]; decide) heq (30 + k)
          (by rw [wotsPrfInput_length]; omega) (by rw [wotsPrfInput_length]; omega)
        rw [wotsPrfInput_byte_e _ _ _ ⟨k, hk4⟩, wotsPrfInput_byte_e _ _ _ ⟨k, hk4⟩,
          List.getD_eq_getElem _ _ hk₁', List.getD_eq_getElem _ _ hk₂'] at hb
        exact hb
    subst he; rfl
  · simp [isFirstBlock] at hf₂
  · simp [isFirstBlock] at hf₁
  · simp [isFirstBlock] at hf₁
  · simp [isFirstBlock] at hf₁

theorem shakeSource_collision {n : ℕ} :
    avg (fun S : Fin n → Seed ↦ avg fun v : ShakeIdx n → KeccakState ↦
      flag (¬Good (shakeSource S v) v)) ≤ shakeCollBound n := by
  let prev : {j : ShakeIdx n // isFirstBlock j = false} → ShakeIdx n := fun ⟨j, hj⟩ ↦
    match j, hj with
    | (u, some (e, ⟨k + 1, hk⟩)), _ => (u, some (e, ⟨k, by omega⟩))
  have hprev_eq (j : {j : ShakeIdx n // isFirstBlock j = false}) (S : Fin n → Seed)
      (v : ShakeIdx n → KeccakState) : shakeSource S v j.1 = v (prev j) := by
    rcases j with ⟨⟨u, _ | ⟨e, ⟨_ | k, hk⟩⟩⟩, hj⟩
    · simp [isFirstBlock] at hj
    · simp [isFirstBlock] at hj
    · rfl
  have hprev_inj : Function.Injective prev := by
    rintro ⟨⟨u₁, o₁⟩, h₁⟩ ⟨⟨u₂, o₂⟩, h₂⟩ heq
    rcases o₁ with _ | ⟨e₁, ⟨_ | k₁, hk₁⟩⟩ <;> rcases o₂ with _ | ⟨e₂, ⟨_ | k₂, hk₂⟩⟩
    · simp [isFirstBlock] at h₁
    · simp [isFirstBlock] at h₁
    · simp [isFirstBlock] at h₁
    · simp [isFirstBlock] at h₁
    · simp [isFirstBlock] at h₁
    · simp [isFirstBlock] at h₁
    · simp [isFirstBlock] at h₂
    · simp [isFirstBlock] at h₂
    · simp only [prev, Prod.mk.injEq, Option.some.injEq, Fin.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      rfl
  have hpoint (S : Fin n → Seed) (v : ShakeIdx n → KeccakState) :
      flag (¬Good (shakeSource S v) v) ≤
        flag (¬Function.Injective S) + flag (¬Function.Injective v) +
        ∑ jf : {j : ShakeIdx n // isFirstBlock j = true},
          ∑ js : {j : ShakeIdx n // isFirstBlock j = false},
            flag (v (prev js) = shakeSource S v jf.1) := by
    by_cases hgood : Good (shakeSource S v) v
    · rw [flag_false (not_not.2 hgood)]; exact zero_le
    · rw [flag_true hgood]
      by_cases hS : Function.Injective S
      · by_cases hv : Function.Injective v
        · have hnotu : ¬Function.Injective (shakeSource S v) := fun hu ↦ hgood ⟨hu, hv⟩
          have hex : ∃ j₁ j₂, j₁ ≠ j₂ ∧ shakeSource S v j₁ = shakeSource S v j₂ := by
            by_contra h
            push Not at h
            exact hnotu fun a b hab ↦ by_contra fun hne ↦ h a b hne hab
          obtain ⟨j₁, j₂, hne, heq⟩ := hex
          cases hf₁ : isFirstBlock j₁ <;> cases hf₂ : isFirstBlock j₂
          · exfalso
            have h1 := hprev_eq ⟨j₁, hf₁⟩ S v
            have h2 := hprev_eq ⟨j₂, hf₂⟩ S v
            rw [h1, h2] at heq
            have hp : (⟨j₁, hf₁⟩ : {j : ShakeIdx n // isFirstBlock j = false}) = ⟨j₂, hf₂⟩ :=
              hprev_inj (hv heq)
            exact hne (congrArg Subtype.val hp)
          · have heq' : v (prev ⟨j₁, hf₁⟩) = shakeSource S v j₂ := by
              rw [← hprev_eq ⟨j₁, hf₁⟩ S v, heq]
            refine (flag_true heq').symm.trans_le ?_
            refine le_trans ?_ le_add_self
            have h1 : flag (v (prev ⟨j₁, hf₁⟩) = shakeSource S v j₂) ≤
                ∑ js : {j : ShakeIdx n // isFirstBlock j = false},
                  flag (v (prev js) = shakeSource S v j₂) :=
              Finset.single_le_sum
                (f := fun js : {j : ShakeIdx n // isFirstBlock j = false} ↦
                  flag (v (prev js) = shakeSource S v j₂))
                (fun _ _ ↦ zero_le) (Finset.mem_univ ⟨j₁, hf₁⟩)
            have h2 : (∑ js : {j : ShakeIdx n // isFirstBlock j = false},
                  flag (v (prev js) = shakeSource S v j₂)) ≤
                ∑ jf : {j : ShakeIdx n // isFirstBlock j = true},
                  ∑ js : {j : ShakeIdx n // isFirstBlock j = false},
                    flag (v (prev js) = shakeSource S v jf.1) :=
              Finset.single_le_sum
                (f := fun jf : {j : ShakeIdx n // isFirstBlock j = true} ↦
                  ∑ js : {j : ShakeIdx n // isFirstBlock j = false},
                    flag (v (prev js) = shakeSource S v jf.1))
                (fun _ _ ↦ zero_le) (Finset.mem_univ ⟨j₂, hf₂⟩)
            exact h1.trans h2
          · have heq' : v (prev ⟨j₂, hf₂⟩) = shakeSource S v j₁ := by
              rw [← hprev_eq ⟨j₂, hf₂⟩ S v, heq.symm]
            refine (flag_true heq').symm.trans_le ?_
            refine le_trans ?_ le_add_self
            have h1 : flag (v (prev ⟨j₂, hf₂⟩) = shakeSource S v j₁) ≤
                ∑ js : {j : ShakeIdx n // isFirstBlock j = false},
                  flag (v (prev js) = shakeSource S v j₁) :=
              Finset.single_le_sum
                (f := fun js : {j : ShakeIdx n // isFirstBlock j = false} ↦
                  flag (v (prev js) = shakeSource S v j₁))
                (fun _ _ ↦ zero_le) (Finset.mem_univ ⟨j₂, hf₂⟩)
            have h2 : (∑ js : {j : ShakeIdx n // isFirstBlock j = false},
                  flag (v (prev js) = shakeSource S v j₁)) ≤
                ∑ jf : {j : ShakeIdx n // isFirstBlock j = true},
                  ∑ js : {j : ShakeIdx n // isFirstBlock j = false},
                    flag (v (prev js) = shakeSource S v jf.1) :=
              Finset.single_le_sum
                (f := fun jf : {j : ShakeIdx n // isFirstBlock j = true} ↦
                  ∑ js : {j : ShakeIdx n // isFirstBlock j = false},
                    flag (v (prev js) = shakeSource S v jf.1))
                (fun _ _ ↦ zero_le) (Finset.mem_univ ⟨j₁, hf₁⟩)
            exact h1.trans h2
          · exact absurd (shakeSource_first_inj hS v hf₁ hf₂ heq) hne
        · rw [flag_true hv]; exact le_add_self.trans le_self_add
      · rw [flag_true hS]; exact le_self_add.trans le_self_add
  have hcross (S : Fin n → Seed) (jf : {j : ShakeIdx n // isFirstBlock j = true})
      (js : {j : ShakeIdx n // isFirstBlock j = false}) :
      avg (fun v : ShakeIdx n → KeccakState ↦ flag (v (prev js) = shakeSource S v jf.1)) =
        (2 ^ 1600 : ℝ≥0∞)⁻¹ := by
    have hnot_none : prev js ≠ (jf.1.1, none) := by
      rcases js with ⟨⟨u, _ | ⟨e, ⟨_ | k, hk⟩⟩⟩, hjs⟩
      · simp [isFirstBlock] at hjs
      · simp [isFirstBlock] at hjs
      · intro h; simp [prev] at h
    let split : (ShakeIdx n → KeccakState) ≃
        KeccakState × ({j : ShakeIdx n // j ≠ prev js} → KeccakState) :=
      { toFun := fun v ↦ (v (prev js), fun j ↦ v j.1)
        invFun := fun p j ↦ if h : j = prev js then p.1 else p.2 ⟨j, h⟩
        left_inv := fun v ↦ funext fun j ↦ by dsimp only; split_ifs with h <;> simp [h]
        right_inv := fun ⟨a, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj]) }
    let targetVal (g : {j : ShakeIdx n // j ≠ prev js} → KeccakState) : KeccakState :=
      match jf with
      | ⟨(u, none), _⟩ => firstBlock shakePadFirst (keysInput (S u))
      | ⟨(u, some (e, ⟨0, _⟩)), _⟩ =>
          firstBlock shakePadFirst
            (wotsPrfInput (keyP (rateEquiv (g ⟨(u, none), hnot_none.symm⟩)).1) (S u) e)
      | ⟨(_, some (_, ⟨_ + 1, _⟩)), hjf⟩ => absurd hjf (by simp [isFirstBlock])
    have hindep (a : KeccakState) (g : {j : ShakeIdx n // j ≠ prev js} → KeccakState) :
        shakeSource S (split.symm (a, g)) jf.1 = targetVal g := by
      rcases jf with ⟨⟨u, _ | ⟨e, ⟨_ | k, hk⟩⟩⟩, hjf⟩
      · rfl
      · change firstBlock shakePadFirst
          (wotsPrfInput (keyP (rateEquiv (if h : (u, none) = prev js then a else g ⟨(u, none), h⟩)).1) (S u) e) = _
        have hne : (u, none) ≠ prev js := hnot_none.symm
        simp only [hne, ↓reduceDIte]
        rfl
      · simp [isFirstBlock] at hjf
    rw [← avg_equiv split.symm, avg_prod, avg_comm]
    have hinner (g : {j : ShakeIdx n // j ≠ prev js} → KeccakState) :
        avg (fun a : KeccakState ↦
          flag (split.symm (a, g) (prev js) = shakeSource S (split.symm (a, g)) jf.1)) =
        (2 ^ 1600 : ℝ≥0∞)⁻¹ := by
      have hcongr (a : KeccakState) :
          flag (split.symm (a, g) (prev js) = shakeSource S (split.symm (a, g)) jf.1) =
            flag (a = targetVal g) := by
        have h1 : split.symm (a, g) (prev js) = a := by simp [split]
        rw [h1, hindep a g]
      rw [avg_congr hcongr, avg_eq_val (targetVal g), card_keccakState, Nat.cast_pow, Nat.cast_ofNat]
    rw [avg_congr hinner, avg_const]
  calc avg (fun S : Fin n → Seed ↦ avg fun v : ShakeIdx n → KeccakState ↦
        flag (¬Good (shakeSource S v) v))
      ≤ avg (fun S ↦ avg fun v ↦
          flag (¬Function.Injective S) + flag (¬Function.Injective v) +
          ∑ jf : {j : ShakeIdx n // isFirstBlock j = true},
            ∑ js : {j : ShakeIdx n // isFirstBlock j = false},
              flag (v (prev js) = shakeSource S v jf.1)) :=
        avg_mono fun S ↦ avg_mono fun v ↦ hpoint S v
    _ = avg (fun S : Fin n → Seed ↦ flag (¬Function.Injective S)) +
        avg (fun v : ShakeIdx n → KeccakState ↦ flag (¬Function.Injective v)) +
        (Fintype.card {j : ShakeIdx n // isFirstBlock j = true} *
          Fintype.card {j : ShakeIdx n // isFirstBlock j = false} : ℕ) *
          (2 ^ 1600 : ℝ≥0∞)⁻¹ := by
        have hinner (S : Fin n → Seed) :
            avg (fun v : ShakeIdx n → KeccakState ↦
              flag (¬Function.Injective S) + flag (¬Function.Injective v) +
              ∑ jf : {j : ShakeIdx n // isFirstBlock j = true},
                ∑ js : {j : ShakeIdx n // isFirstBlock j = false},
                  flag (v (prev js) = shakeSource S v jf.1)) =
            flag (¬Function.Injective S) +
              avg (fun v : ShakeIdx n → KeccakState ↦ flag (¬Function.Injective v)) +
              (Fintype.card {j : ShakeIdx n // isFirstBlock j = true} *
                Fintype.card {j : ShakeIdx n // isFirstBlock j = false} : ℕ) *
                (2 ^ 1600 : ℝ≥0∞)⁻¹ := by
          rw [avg_add, avg_add, avg_const, avg_finset_sum]
          congr 1
          simp only [avg_finset_sum, hcross, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Nat.cast_mul, mul_assoc]
        rw [avg_congr hinner, avg_add, avg_add, avg_const, avg_const]
    _ ≤ shakeCollBound n := by
        unfold shakeCollBound
        have hS := avg_not_injective_pairs (S := Seed) n
        rw [card_seed, Nat.cast_pow, Nat.cast_ofNat] at hS
        have hv := avg_not_injective_pairs (S := KeccakState) (Fintype.card (ShakeIdx n))
        have hv' : avg (fun v : ShakeIdx n → KeccakState ↦ flag (¬Function.Injective v)) ≤
            ((Fintype.card (ShakeIdx n)).choose 2 : ℝ≥0∞) * (2 ^ 1600 : ℝ≥0∞)⁻¹ := by
          let eFin := Equiv.arrowCongr (Fintype.equivFin (ShakeIdx n)).symm (Equiv.refl KeccakState)
          rw [← avg_equiv eFin]
          have heq (f : Fin (Fintype.card (ShakeIdx n)) → KeccakState) :
              flag (¬Function.Injective (eFin f)) = flag (¬Function.Injective f) := by
            congr 1; apply propext; constructor <;> intro h hinj
            · exact h (hinj.comp (Fintype.equivFin _).injective)
            · exact h (fun a b hab ↦ (Fintype.equivFin _).symm.injective
                (hinj (by simpa [eFin] using hab)))
          rw [avg_congr heq]
          rw [card_keccakState, Nat.cast_pow, Nat.cast_ofNat] at hv
          exact hv
        have hcf : Fintype.card {j : ShakeIdx n // isFirstBlock j = true} ≤
            Fintype.card (ShakeIdx n) := Fintype.card_subtype_le _
        have hcs : Fintype.card {j : ShakeIdx n // isFirstBlock j = false} ≤
            Fintype.card (ShakeIdx n) := Fintype.card_subtype_le _
        have hprod : Fintype.card {j : ShakeIdx n // isFirstBlock j = true} *
            Fintype.card {j : ShakeIdx n // isFirstBlock j = false} ≤
            (n * (1 + 12 * 2 ^ H)) ^ 2 := by
          rw [pow_two, ← card_shakeIdx n]
          exact Nat.mul_le_mul hcf hcs
        rw [card_shakeIdx n] at hv'
        rw [add_assoc]
        refine add_le_add hS ?_
        rw [Nat.cast_add, add_mul]
        refine add_le_add hv' ?_
        exact mul_le_mul_left (Nat.cast_le.mpr hprod) _

private theorem reassemble_snd {J A B : Type} (e : KeccakState ≃ A × B)
    (r : J → A) (z : J → B) (j : J) : (e (reassemble e r z j)).2 = z j := by
  rw [reassemble, Equiv.apply_symm_apply]

theorem shakeSource_support {n : ℕ} (r : ShakeIdx n → Rate) (π : Equiv.Perm KeccakState)
    (t : BasisQuery) :
    avg (fun θ : (Fin n → Seed) × (ShakeIdx n → Cap) ↦
      flag (basisAnswer π t ≠ basisAnswer (swapAt rateEquiv shakeSource r π θ) t)) ≤
      shakeSupportBound n := by
  have hhit_u (x : KeccakState) :
      avg (fun θ : (Fin n → Seed) × (ShakeIdx n → Cap) ↦
        flag (∃ j, shakeSource θ.1 (reassemble rateEquiv r θ.2) j = x)) ≤
        (n : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
          (n * (1 + 12 * 2 ^ H) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ := by
    have hpt (θ : (Fin n → Seed) × (ShakeIdx n → Cap)) :
        flag (∃ j, shakeSource θ.1 (reassemble rateEquiv r θ.2) j = x) ≤
          flag (∃ u : Fin n, θ.1 u = sliceSeed x 42) +
          flag (∃ j : ShakeIdx n, θ.2 j = (rateEquiv x).2) := by
      by_cases hex : ∃ j, shakeSource θ.1 (reassemble rateEquiv r θ.2) j = x
      · rw [flag_true hex]
        obtain ⟨j, hj⟩ := hex
        rcases j with ⟨u, _ | ⟨e, ⟨_ | k, hk⟩⟩⟩
        · have hu : θ.1 u = sliceSeed x 42 := by
            rw [← hj]; exact (sliceSeed_keysInput (θ.1 u)).symm
          rw [flag_true ⟨u, hu⟩]; exact le_self_add
        · have hu : θ.1 u = sliceSeed x 42 := by
            rw [← hj]; exact (sliceSeed_wotsPrfInput _ (θ.1 u) e).symm
          rw [flag_true ⟨u, hu⟩]; exact le_self_add
        · have hc : θ.2 (u, some (e, ⟨k, by omega⟩)) = (rateEquiv x).2 := by
            rw [← hj]; exact (reassemble_snd rateEquiv r θ.2 (u, some (e, ⟨k, by omega⟩))).symm
          have hfl : flag (∃ j : ShakeIdx n, θ.2 j = (rateEquiv x).2) = 1 :=
            flag_true ⟨(u, some (e, ⟨k, by omega⟩)), hc⟩
          rw [hfl]; exact le_add_self
      · rw [flag_false hex]; exact zero_le
    calc avg (fun θ : (Fin n → Seed) × (ShakeIdx n → Cap) ↦
          flag (∃ j, shakeSource θ.1 (reassemble rateEquiv r θ.2) j = x))
        ≤ avg (fun θ : (Fin n → Seed) × (ShakeIdx n → Cap) ↦
            flag (∃ u : Fin n, θ.1 u = sliceSeed x 42) +
            flag (∃ j : ShakeIdx n, θ.2 j = (rateEquiv x).2)) := avg_mono hpt
      _ = avg (fun S : Fin n → Seed ↦ flag (∃ u : Fin n, S u = sliceSeed x 42)) +
          avg (fun z : ShakeIdx n → Cap ↦ flag (∃ j : ShakeIdx n, z j = (rateEquiv x).2)) := by
          rw [avg_add, avg_fst (fun S : Fin n → Seed ↦ flag (∃ u : Fin n, S u = sliceSeed x 42)),
            avg_snd (fun z : ShakeIdx n → Cap ↦ flag (∃ j : ShakeIdx n, z j = (rateEquiv x).2))]
      _ ≤ (n : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
          (n * (1 + 12 * 2 ^ H) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ := by
          refine add_le_add ?_ ?_
          · have h := avg_exists_fun_apply_eq (ι := Fin n) (sliceSeed x 42)
            rw [Fintype.card_fin, card_seed, Nat.cast_pow, Nat.cast_ofNat] at h
            exact h
          · have h := avg_exists_fun_apply_eq (ι := ShakeIdx n) (rateEquiv x).2
            rw [card_shakeIdx n, card_cap, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
              Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
            exact h
  have hhit_v (y : KeccakState) :
      avg (fun θ : (Fin n → Seed) × (ShakeIdx n → Cap) ↦
        flag (∃ j, reassemble rateEquiv r θ.2 j = y)) ≤
        (n * (1 + 12 * 2 ^ H) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ := by
    calc avg (fun θ : (Fin n → Seed) × (ShakeIdx n → Cap) ↦
          flag (∃ j, reassemble rateEquiv r θ.2 j = y))
        ≤ avg (fun θ : (Fin n → Seed) × (ShakeIdx n → Cap) ↦
            flag (∃ j : ShakeIdx n, θ.2 j = (rateEquiv y).2)) := avg_mono fun θ ↦ by
          by_cases hex : ∃ j, reassemble rateEquiv r θ.2 j = y
          · obtain ⟨j, hj⟩ := hex
            rw [flag_true ⟨j, hj⟩, flag_true ⟨j, by rw [← hj]; exact (reassemble_snd rateEquiv r θ.2 j).symm⟩]
          · rw [flag_false hex]; exact zero_le
      _ = avg (fun z : ShakeIdx n → Cap ↦ flag (∃ j : ShakeIdx n, z j = (rateEquiv y).2)) :=
          avg_snd (fun z : ShakeIdx n → Cap ↦ flag (∃ j : ShakeIdx n, z j = (rateEquiv y).2))
      _ ≤ (n * (1 + 12 * 2 ^ H) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ := by
          have h := avg_exists_fun_apply_eq (ι := ShakeIdx n) (rateEquiv y).2
          rw [card_shakeIdx n, card_cap, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
            Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
          exact h
  have hcomb (t' : BasisQuery) (x y : KeccakState)
      (himp : ∀ θ, basisAnswer π t' ≠ basisAnswer (swapAt rateEquiv shakeSource r π θ) t' →
        (∃ j, shakeSource θ.1 (reassemble rateEquiv r θ.2) j = x) ∨
        (∃ j, reassemble rateEquiv r θ.2 j = y)) :
      avg (fun θ ↦ flag (basisAnswer π t' ≠ basisAnswer (swapAt rateEquiv shakeSource r π θ) t')) ≤
        shakeSupportBound n := by
    calc avg (fun θ ↦ flag (basisAnswer π t' ≠ basisAnswer (swapAt rateEquiv shakeSource r π θ) t'))
        ≤ avg (fun θ ↦ flag (∃ j, shakeSource θ.1 (reassemble rateEquiv r θ.2) j = x) +
            flag (∃ j, reassemble rateEquiv r θ.2 j = y)) := avg_mono fun θ ↦ by
          by_cases hne : basisAnswer π t' ≠ basisAnswer (swapAt rateEquiv shakeSource r π θ) t'
          · rw [flag_true hne]
            rcases himp θ hne with h1 | h2
            · rw [flag_true h1]; exact le_self_add
            · rw [flag_true h2]; exact le_add_self
          · rw [flag_false hne]; exact zero_le
      _ = avg (fun θ : (Fin n → Seed) × (ShakeIdx n → Cap) ↦
            flag (∃ j, shakeSource θ.1 (reassemble rateEquiv r θ.2) j = x)) +
          avg (fun θ : (Fin n → Seed) × (ShakeIdx n → Cap) ↦
            flag (∃ j, reassemble rateEquiv r θ.2 j = y)) := by
          rw [avg_add]
      _ ≤ ((n : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
            (n * (1 + 12 * 2 ^ H) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹) +
          (n * (1 + 12 * 2 ^ H) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ :=
          add_le_add (hhit_u x) (hhit_v y)
      _ = shakeSupportBound n := by
          unfold shakeSupportBound
          rw [add_assoc, ← add_mul, ← two_mul]
  rcases t with ⟨inv, x⟩
  cases inv
  · exact hcomb (false, x) x (π x) fun θ hne ↦ swapAt_forward rateEquiv shakeSource r π θ x hne
  · exact hcomb (true, x) (π.symm x) x fun θ hne ↦ swapAt_inverse rateEquiv shakeSource r π θ x hne

/-- Reindex uniform `r : ShakeIdx n → Rate` into uniform `MidKey n` by integrating out the unused
84 `KEYS` rate bytes and 32 `WOTS_PRF` tail bytes per leaf. -/
theorem avg_extractMid {n : ℕ} (f : MidKey n → ℝ≥0∞) :
    (avg fun r : ShakeIdx n → Rate ↦ f (extractMid r)) = avg f := by
  let split1 : (ShakeIdx n → Rate) ≃ (Fin n → Rate) × (Fin n → Idx → Fin 12 → Rate) :=
    { toFun := fun r ↦ (fun u ↦ r (u, none), fun u e k ↦ r (u, some (e, k)))
      invFun := fun p j ↦ match j with
        | (u, none) => p.1 u
        | (u, some (e, k)) => p.2 u e k
      left_inv := fun r ↦ funext fun ⟨u, o⟩ ↦ by cases o <;> rfl
      right_inv := fun ⟨a, b⟩ ↦ rfl }
  let splitK : (Fin n → Rate) ≃ ((Fin n → Word) × (Fin n → Seed)) × (Fin n → Vector UInt8 84) :=
    (Equiv.piCongrRight fun _ ↦ keyRateEquiv).trans
      ((Equiv.arrowProdEquivProdArrow _ _ _).trans
        ((Equiv.arrowProdEquivProdArrow _ _ _).prodCongr (Equiv.refl _)))
  let splitW : (Fin n → Idx → Fin 12 → Rate) ≃
      (Fin n → Idx → Fin V → Word) × (Fin n → Idx → Vector UInt8 32) :=
    (Equiv.piCongrRight fun _ ↦ (Equiv.piCongrRight fun _ ↦ wotsRatesEquiv).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)
  let totalEquiv : (ShakeIdx n → Rate) ≃
      MidKey n × ((Fin n → Vector UInt8 84) × (Fin n → Idx → Vector UInt8 32)) :=
    split1.trans ((splitK.prodCongr splitW).trans
      { toFun := fun ⟨⟨⟨P, prf⟩, zK⟩, ⟨starts, zW⟩⟩ ↦ ((P, prf, starts), (zK, zW))
        invFun := fun ⟨⟨P, prf, starts⟩, ⟨zK, zW⟩⟩ ↦ (((P, prf), zK), (starts, zW))
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ ↦ rfl })
  have hcomp (r : ShakeIdx n → Rate) : extractMid r = (totalEquiv r).1 := rfl
  rw [avg_congr fun r ↦ congrArg f (hcomp r), ← avg_equiv totalEquiv.symm, avg_prod]
  have hinner (k : MidKey n) :
      avg (fun z : (Fin n → Vector UInt8 84) × (Fin n → Idx → Vector UInt8 32) ↦
        f (totalEquiv (totalEquiv.symm (k, z))).1) = f k := by
    rw [avg_congr fun z ↦ by rw [Equiv.apply_symm_apply]]
    exact avg_const (f k)
  exact avg_congr hinner

/-- **Hop 1 (`SHAKE256` decoupling)**: replaces coupled `permHonest` by uniform `MidKey n` and
independent `π`. -/
theorem hop1_shake {n m q s : ℕ} {a : Adversary (Rpm m) n} (ha : Bounded a q s) :
    rpmWin n m a ^ (2⁻¹ : ℝ) ≤
      (avg fun k : MidKey n ↦ avg fun π ↦
        winOf (unitaryOracle (rpmPAct m π)) (midHonest n k π) a) ^ (2⁻¹ : ℝ) +
      switchCost m q s (n * treeCalls) signCalls verifyCalls (shakeSupportBound n) +
      (shakeCollBound n) ^ (2⁻¹ : ℝ) := by
  have h := Compare.reprogram (e := rateEquiv) (u := shakeSource)
    (f := fun S π ↦ permHonest n (π, S)) (g := fun r π ↦ midHonest n (extractMid r) π) ha
    (fun S ↦ shakeSource_uniqueFit S)
    (fun S v π hfit ↦ shakeSource_agree S v π hfit)
    shakeSource_collision
    (fun r π t ↦ shakeSource_support r π t)
    (fun r π ↦ midHistories (extractMid r) π)
  rw [avg_extractMid (fun k ↦ avg fun π ↦ winOf (unitaryOracle (rpmPAct m π)) (midHonest n k π) a)] at h
  have hrpm : rpmWin n m a =
      avg (fun S : Fin n → Seed ↦ avg fun π ↦
        winOf (unitaryOracle (rpmPAct m π)) (permHonest n (π, S)) a) := by
    unfold rpmWin PermWorld
    rw [avg_prod, avg_comm]
  rw [hrpm]
  exact h

/-! ## Hop 2: `PRF` (`R0`) decoupling -/

/-- Index set of all `PRF` (`R0`) queries across `n` users. -/
abbrev PrfIdx (n : ℕ) := Fin n × Idx × Msg

private theorem card_prfIdx (n : ℕ) : Fintype.card (PrfIdx n) = n * 2 ^ 352 := by
  simp only [PrfIdx, Fintype.card_prod, Fintype.card_fin, card_msg]
  rw [show H = 32 by rfl, ← pow_add]

/-- `PRF` input bytes (length 116 < 136). -/
def prfInput (prf : Seed) (P : Word) (e : Idx) (m : Msg) : Bytes :=
  prf.toList ++ P.toList ++ FRAME ++ m.toList ++ be 4 e.val

theorem prfInput_length (prf : Seed) (P : Word) (e : Idx) (m : Msg) :
    (prfInput prf P e m).length = 116 := by
  unfold prfInput
  have h1 : prf.toList.length = 32 := Vector.length_toList
  have h2 : P.toList.length = N := Vector.length_toList
  have h3 : m.toList.length = MSG_LEN := Vector.length_toList
  rw [List.length_append, List.length_append, List.length_append, List.length_append,
    h1, h2, Spec.Calls.FRAME_length, h3, Spec.Calls.be_length]
  rfl

theorem sliceSeed_prfInput (prf : Seed) (P : Word) (e : Idx) (m : Msg) :
    sliceSeed (firstBlock padFirst (prfInput prf P e m)) 0 = prf := by
  apply Vector.ext; intro i hi
  simp only [sliceSeed, Vector.getElem_ofFn, zero_add]
  rw [rateBytes_firstBlock_getD padFirst (prfInput prf P e m)
    (by rw [prfInput_length]; decide) i (by rw [prfInput_length]; omega)]
  unfold prfInput
  have hprf : prf.toList.length = 32 := Vector.length_toList
  rw [show prf.toList ++ P.toList ++ FRAME ++ m.toList ++ be 4 e.val =
      prf.toList ++ (P.toList ++ FRAME ++ m.toList ++ be 4 e.val) by simp [List.append_assoc]]
  rw [getD_append_left _ _ _ (by rw [hprf]; exact hi),
    List.getD_eq_getElem _ _ (by rw [hprf]; exact hi)]
  rfl

theorem prfInput_msg (prf : Seed) (P : Word) (e : Idx) (m : Msg) (i : Fin MSG_LEN) :
    (prfInput prf P e m).getD (72 + i.val) 0 = m[i.val] := by
  unfold prfInput
  have hpre : (prf.toList ++ P.toList ++ FRAME).length = 72 := by
    have h1 : prf.toList.length = 32 := Vector.length_toList
    have h2 : P.toList.length = 20 := Vector.length_toList
    simp [h1, h2, Spec.Calls.FRAME_length]
  have hm : m.toList.length = MSG_LEN := Vector.length_toList
  have hi : i.val < MSG_LEN := i.isLt
  rw [getD_append_left _ _ _ (by rw [List.length_append, hpre, hm]; omega)]
  rw [getD_append_right _ _ _ (by omega) (by rw [hpre, hm]; omega)]
  rw [hpre, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by rw [hm]; exact hi)]
  rfl

theorem prfInput_idx (prf : Seed) (P : Word) (e : Idx) (k : Fin 4) (m : Msg) :
    (prfInput prf P e m).getD (112 + k.val) 0 = (be 4 e.val).getD k.val 0 := by
  unfold prfInput
  have hpre : (prf.toList ++ P.toList ++ FRAME ++ m.toList).length = 112 := by
    have h1 : prf.toList.length = 32 := Vector.length_toList
    have h2 : P.toList.length = 20 := Vector.length_toList
    have h3 : m.toList.length = 40 := Vector.length_toList
    simp [h1, h2, h3, Spec.Calls.FRAME_length]
  rw [getD_append_right _ _ _ (by omega) (by rw [hpre, Spec.Calls.be_length]; omega)]
  rw [hpre, Nat.add_sub_cancel_left]

/-- Source map for Hop 2 (`PRF` inputs, independent of `v`). -/
def prfSource {n : ℕ} (P : Fin n → Word) (prf : Fin n → Seed) (_ : PrfIdx n → KeccakState)
    (j : PrfIdx n) : KeccakState :=
  firstBlock padFirst (prfInput (prf j.1) (P j.1) j.2.1 j.2.2)

theorem prfSource_uniqueFit {n : ℕ} (P : Fin n → Word) (prf : Fin n → Seed) :
    UniqueFit (prfSource P prf) := by
  intro v₁ v₂ π h₁ h₂
  funext j
  rw [← h₁ j, ← h₂ j]
  rfl

/-- Curry `PrfIdx n → Word` into `Fin n → Idx → Msg → Word`. -/
def curryR0 {n : ℕ} (r : PrfIdx n → Word) : Fin n → Idx → Msg → Word :=
  fun u e m ↦ r (u, e, m)

theorem prfSource_agree {n : ℕ} (P : Fin n → Word) (starts : Fin n → Idx → Fin V → Word)
    (prf : Fin n → Seed) (v : PrfIdx n → KeccakState) (π : Equiv.Perm KeccakState)
    (hfit : Fits (prfSource P prf v) v π) :
    midHonest n (P, prf, starts) π =
      detachedHonest n (P, starts, curryR0 (project headEquiv v)) π := by
  refine honest_ext rfl ?_ rfl
  funext u ⟨e, m⟩
  simp only [midHonest, detachedHonest]
  unfold midSign detachedSign
  simp only [Spec.runFixed_bind]
  have htake : (Spec.runFixed π (keccak256 (prfInput (prf u) (P u) e m))).take N =
      (curryR0 (project headEquiv v) u e m).toList := by
    rw [keccak256_take_N π _ (by rw [prfInput_length]; decide)]
    have hf := hfit (u, e, m)
    change (takeWord (Keccak.rateBytes (π (prfSource P prf v (u, e, m))))).toList = _
    rw [hf, curryR0, project, headEquiv_fst]
  have hinput : (prf u).toList ++ (P u).toList ++ FRAME ++ m.toList ++ be 4 e.val =
      prfInput (prf u) (P u) e m := rfl
  rw [hinput, htake]

/-- Collision bound `β₂` for Hop 2 (`PRF`). -/
noncomputable def prfCollBound (n : ℕ) : ℝ≥0∞ :=
  (n.choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
    ((n * 2 ^ 352).choose 2 : ℝ≥0∞) * (2 ^ 1600 : ℝ≥0∞)⁻¹

/-- Support bound `δ₂` for Hop 2 (`PRF`). -/
noncomputable def prfSupportBound (n : ℕ) : ℝ≥0∞ :=
  (n : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ + (n * 2 ^ 352 : ℝ≥0∞) * (2 ^ 1440 : ℝ≥0∞)⁻¹

theorem prfSource_inj {n : ℕ} (P : Fin n → Word) {prf : Fin n → Seed}
    (hprf : Function.Injective prf) (v : PrfIdx n → KeccakState) :
    Function.Injective (prfSource P prf v) := by
  rintro ⟨u₁, e₁, m₁⟩ ⟨u₂, e₂, m₂⟩ heq
  have hu : u₁ = u₂ := by
    apply hprf
    have h1 := sliceSeed_prfInput (prf u₁) (P u₁) e₁ m₁
    have h2 := sliceSeed_prfInput (prf u₂) (P u₂) e₂ m₂
    rw [← h1, ← h2]
    exact congrArg (sliceSeed · 0) heq
  subst hu
  have hm : m₁ = m₂ := by
    apply Vector.ext; intro i hi
    have hb := firstBlock_eq_imp_bytes (by rw [prfInput_length]; decide)
      (by rw [prfInput_length]; decide) heq (72 + i)
      (by rw [prfInput_length]; simp only [MSG_LEN] at hi; omega)
      (by rw [prfInput_length]; simp only [MSG_LEN] at hi; omega)
    rw [prfInput_msg _ _ _ _ ⟨i, hi⟩, prfInput_msg _ _ _ _ ⟨i, hi⟩] at hb
    exact hb
  have he : e₁ = e₂ := by
    apply Fin.ext
    apply be4_inj e₁.isLt e₂.isLt
    apply List.ext_getElem
    · simp [Spec.Calls.be_length]
    · intro k hk₁ hk₂
      have hk4 : k < 4 := by rwa [Spec.Calls.be_length] at hk₁
      have hb := firstBlock_eq_imp_bytes (by rw [prfInput_length]; decide)
        (by rw [prfInput_length]; decide) heq (112 + k)
        (by rw [prfInput_length]; omega) (by rw [prfInput_length]; omega)
      rw [prfInput_idx _ _ _ ⟨k, hk4⟩, prfInput_idx _ _ _ ⟨k, hk4⟩,
        List.getD_eq_getElem _ _ hk₁, List.getD_eq_getElem _ _ hk₂] at hb
      exact hb
  subst hm; subst he; rfl

theorem prfSource_collision {n : ℕ} (P : Fin n → Word) :
    avg (fun prf : Fin n → Seed ↦ avg fun v : PrfIdx n → KeccakState ↦
      flag (¬Good (prfSource P prf v) v)) ≤ prfCollBound n := by
  have hpt (prf : Fin n → Seed) (v : PrfIdx n → KeccakState) :
      flag (¬Good (prfSource P prf v) v) ≤
        flag (¬Function.Injective prf) + flag (¬Function.Injective v) := by
    by_cases hgood : Good (prfSource P prf v) v
    · rw [flag_false (not_not.2 hgood)]; exact zero_le
    · rw [flag_true hgood]
      by_cases hp : Function.Injective prf
      · have hnv : ¬Function.Injective v := fun hv ↦ hgood ⟨prfSource_inj P hp v, hv⟩
        rw [flag_true hnv]; exact le_add_self
      · rw [flag_true hp]; exact le_self_add
  calc avg (fun prf : Fin n → Seed ↦ avg fun v : PrfIdx n → KeccakState ↦
        flag (¬Good (prfSource P prf v) v))
      ≤ avg (fun prf ↦ avg fun v ↦
          flag (¬Function.Injective prf) + flag (¬Function.Injective v)) :=
        avg_mono fun prf ↦ avg_mono fun v ↦ hpt prf v
    _ = avg (fun prf : Fin n → Seed ↦ flag (¬Function.Injective prf)) +
        avg (fun v : PrfIdx n → KeccakState ↦ flag (¬Function.Injective v)) := by
        rw [avg_congr fun prf ↦ by rw [avg_add, avg_const], avg_add, avg_const]
    _ ≤ prfCollBound n := by
        unfold prfCollBound
        have hp := avg_not_injective_pairs (S := Seed) n
        rw [card_seed, Nat.cast_pow, Nat.cast_ofNat] at hp
        have hv := avg_not_injective_pairs (S := KeccakState) (Fintype.card (PrfIdx n))
        have hv' : avg (fun v : PrfIdx n → KeccakState ↦ flag (¬Function.Injective v)) ≤
            ((n * 2 ^ 352).choose 2 : ℝ≥0∞) * (2 ^ 1600 : ℝ≥0∞)⁻¹ := by
          let eFin := Equiv.arrowCongr (Fintype.equivFin (PrfIdx n)).symm (Equiv.refl KeccakState)
          rw [← avg_equiv eFin]
          have heq (f : Fin (Fintype.card (PrfIdx n)) → KeccakState) :
              flag (¬Function.Injective (eFin f)) = flag (¬Function.Injective f) := by
            congr 1; apply propext; constructor <;> intro h hinj
            · exact h (hinj.comp (Fintype.equivFin _).injective)
            · exact h (fun a b hab ↦ (Fintype.equivFin _).symm.injective
                (hinj (by simpa [eFin] using hab)))
          rw [avg_congr heq]
          have hcard : ((Fintype.card (PrfIdx n)).choose 2 : ℝ≥0∞) *
              (Fintype.card KeccakState : ℝ≥0∞)⁻¹ =
              ((n * 2 ^ 352).choose 2 : ℝ≥0∞) * (2 ^ 1600 : ℝ≥0∞)⁻¹ := by
            rw [card_prfIdx n, card_keccakState, Nat.cast_pow, Nat.cast_ofNat]
          exact hv.trans_eq hcard
        exact add_le_add hp hv'

theorem prfSource_support {n : ℕ} (P : Fin n → Word) (r : PrfIdx n → Word)
    (π : Equiv.Perm KeccakState) (t : BasisQuery) :
    avg (fun θ : (Fin n → Seed) × (PrfIdx n → Tail) ↦
      flag (basisAnswer π t ≠ basisAnswer (swapAt headEquiv (prfSource P) r π θ) t)) ≤
      prfSupportBound n := by
  have hhit_u (x : KeccakState) :
      avg (fun θ : (Fin n → Seed) × (PrfIdx n → Tail) ↦
        flag (∃ j, prfSource P θ.1 (reassemble headEquiv r θ.2) j = x)) ≤
        (n : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
    calc avg (fun θ : (Fin n → Seed) × (PrfIdx n → Tail) ↦
          flag (∃ j, prfSource P θ.1 (reassemble headEquiv r θ.2) j = x))
        ≤ avg (fun θ : (Fin n → Seed) × (PrfIdx n → Tail) ↦
            flag (∃ u : Fin n, θ.1 u = sliceSeed x 0)) := avg_mono fun θ ↦ by
          by_cases hex : ∃ j, prfSource P θ.1 (reassemble headEquiv r θ.2) j = x
          · obtain ⟨j, hj⟩ := hex
            rw [flag_true ⟨j, hj⟩, flag_true ⟨j.1, by
              rw [← hj]; exact (sliceSeed_prfInput (θ.1 j.1) (P j.1) j.2.1 j.2.2).symm⟩]
          · rw [flag_false hex]; exact zero_le
      _ = avg (fun prf : Fin n → Seed ↦ flag (∃ u : Fin n, prf u = sliceSeed x 0)) :=
          avg_fst (fun prf : Fin n → Seed ↦ flag (∃ u : Fin n, prf u = sliceSeed x 0))
      _ ≤ (n : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
          have h := avg_exists_fun_apply_eq (ι := Fin n) (sliceSeed x 0)
          rw [Fintype.card_fin, card_seed, Nat.cast_pow, Nat.cast_ofNat] at h
          exact h
  have hhit_v (y : KeccakState) :
      avg (fun θ : (Fin n → Seed) × (PrfIdx n → Tail) ↦
        flag (∃ j, reassemble headEquiv r θ.2 j = y)) ≤
        (n * 2 ^ 352 : ℝ≥0∞) * (2 ^ 1440 : ℝ≥0∞)⁻¹ := by
    calc avg (fun θ : (Fin n → Seed) × (PrfIdx n → Tail) ↦
          flag (∃ j, reassemble headEquiv r θ.2 j = y))
        ≤ avg (fun θ : (Fin n → Seed) × (PrfIdx n → Tail) ↦
            flag (∃ j : PrfIdx n, θ.2 j = (headEquiv y).2)) := avg_mono fun θ ↦ by
          by_cases hex : ∃ j, reassemble headEquiv r θ.2 j = y
          · obtain ⟨j, hj⟩ := hex
            rw [flag_true ⟨j, hj⟩, flag_true ⟨j, by rw [← hj]; exact (reassemble_snd headEquiv r θ.2 j).symm⟩]
          · rw [flag_false hex]; exact zero_le
      _ = avg (fun z : PrfIdx n → Tail ↦ flag (∃ j : PrfIdx n, z j = (headEquiv y).2)) :=
          avg_snd (fun z : PrfIdx n → Tail ↦ flag (∃ j : PrfIdx n, z j = (headEquiv y).2))
      _ ≤ (n * 2 ^ 352 : ℝ≥0∞) * (2 ^ 1440 : ℝ≥0∞)⁻¹ := by
          have h := avg_exists_fun_apply_eq (ι := PrfIdx n) (headEquiv y).2
          rw [card_prfIdx n, card_tail, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
            Nat.cast_ofNat] at h
          exact h
  have hcomb (t' : BasisQuery) (x y : KeccakState)
      (himp : ∀ θ, basisAnswer π t' ≠ basisAnswer (swapAt headEquiv (prfSource P) r π θ) t' →
        (∃ j, prfSource P θ.1 (reassemble headEquiv r θ.2) j = x) ∨
        (∃ j, reassemble headEquiv r θ.2 j = y)) :
      avg (fun θ ↦ flag (basisAnswer π t' ≠ basisAnswer (swapAt headEquiv (prfSource P) r π θ) t')) ≤
        prfSupportBound n := by
    calc avg (fun θ ↦ flag (basisAnswer π t' ≠ basisAnswer (swapAt headEquiv (prfSource P) r π θ) t'))
        ≤ avg (fun θ ↦ flag (∃ j, prfSource P θ.1 (reassemble headEquiv r θ.2) j = x) +
            flag (∃ j, reassemble headEquiv r θ.2 j = y)) := avg_mono fun θ ↦ by
          by_cases hne : basisAnswer π t' ≠ basisAnswer (swapAt headEquiv (prfSource P) r π θ) t'
          · rw [flag_true hne]
            rcases himp θ hne with h1 | h2
            · rw [flag_true h1]; exact le_self_add
            · rw [flag_true h2]; exact le_add_self
          · rw [flag_false hne]; exact zero_le
      _ = avg (fun θ : (Fin n → Seed) × (PrfIdx n → Tail) ↦
            flag (∃ j, prfSource P θ.1 (reassemble headEquiv r θ.2) j = x)) +
          avg (fun θ : (Fin n → Seed) × (PrfIdx n → Tail) ↦
            flag (∃ j, reassemble headEquiv r θ.2 j = y)) := by
          rw [avg_add]
      _ ≤ prfSupportBound n := add_le_add (hhit_u x) (hhit_v y)
  rcases t with ⟨inv, x⟩
  cases inv
  · exact hcomb (false, x) x (π x) fun θ hne ↦ swapAt_forward headEquiv (prfSource P) r π θ x hne
  · exact hcomb (true, x) (π.symm x) x fun θ hne ↦ swapAt_inverse headEquiv (prfSource P) r π θ x hne

/-- **Hop 2 (`PRF` decoupling)**: replaces `midHonest` by uniform `DetachedKey n` and
independent `π`. -/
theorem hop2_prf {n m q s : ℕ} {a : Adversary (Rpm m) n} (ha : Bounded a q s) :
    (avg fun k : MidKey n ↦ avg fun π ↦
        winOf (unitaryOracle (rpmPAct m π)) (midHonest n k π) a) ^ (2⁻¹ : ℝ) ≤
      (avg fun k : DetachedKey n ↦ avg fun π ↦
        winOf (unitaryOracle (rpmPAct m π)) (detachedHonest n k π) a) ^ (2⁻¹ : ℝ) +
      switchCost m q s (n * treeCalls) signCalls verifyCalls (prfSupportBound n) +
      (prfCollBound n) ^ (2⁻¹ : ℝ) := by
  let reMid : MidKey n ≃ ((Fin n → Word) × (Fin n → Idx → Fin V → Word)) × (Fin n → Seed) :=
    { toFun := fun ⟨P, prf, starts⟩ ↦ ((P, starts), prf)
      invFun := fun ⟨⟨P, starts⟩, prf⟩ ↦ (P, prf, starts)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let reDet : DetachedKey n ≃ ((Fin n → Word) × (Fin n → Idx → Fin V → Word)) × (PrfIdx n → Word) :=
    { toFun := fun ⟨P, starts, R0⟩ ↦ ((P, starts), fun ⟨u, e, m⟩ ↦ R0 u e m)
      invFun := fun ⟨⟨P, starts⟩, r⟩ ↦ (P, starts, curryR0 r)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hL : (avg fun k : MidKey n ↦ avg fun π ↦
        winOf (unitaryOracle (rpmPAct m π)) (midHonest n k π) a) =
      avg fun ps : (Fin n → Word) × (Fin n → Idx → Fin V → Word) ↦
        avg fun prf : Fin n → Seed ↦ avg fun π ↦
          winOf (unitaryOracle (rpmPAct m π)) (midHonest n (ps.1, prf, ps.2) π) a := by
    rw [← avg_equiv reMid.symm]
    exact avg_prod (fun x : ((Fin n → Word) × (Fin n → Idx → Fin V → Word)) × (Fin n → Seed) ↦
      avg fun π ↦ winOf (unitaryOracle (rpmPAct m π)) (midHonest n (reMid.symm x) π) a)
  have hR : (avg fun k : DetachedKey n ↦ avg fun π ↦
        winOf (unitaryOracle (rpmPAct m π)) (detachedHonest n k π) a) =
      avg fun ps : (Fin n → Word) × (Fin n → Idx → Fin V → Word) ↦
        avg fun r : PrfIdx n → Word ↦ avg fun π ↦
          winOf (unitaryOracle (rpmPAct m π)) (detachedHonest n (ps.1, ps.2, curryR0 r) π) a := by
    rw [← avg_equiv reDet.symm]
    exact avg_prod (fun x : ((Fin n → Word) × (Fin n → Idx → Fin V → Word)) × (PrfIdx n → Word) ↦
      avg fun π ↦ winOf (unitaryOracle (rpmPAct m π)) (detachedHonest n (reDet.symm x) π) a)
  rw [hL, hR, add_assoc]
  refine avg_shift _ _ _ fun ⟨P, starts⟩ ↦ ?_
  rw [← add_assoc]
  exact Compare.reprogram (e := headEquiv) (u := prfSource P)
    (f := fun prf π ↦ midHonest n (P, prf, starts) π)
    (g := fun r π ↦ detachedHonest n (P, starts, curryR0 r) π) ha
    (fun prf ↦ prfSource_uniqueFit P prf)
    (fun prf v π hfit ↦ prfSource_agree P starts prf v π hfit)
    (prfSource_collision P)
    (fun r π t ↦ prfSource_support P r π t)
    (fun r π ↦ detachedHistories (P, starts, curryR0 r) π)

/-! ## Combined P1 decoupling theorem -/

/-- Detached winning probability restricted to `GoodP P`. -/
noncomputable def detachedWinGood (n m : ℕ) (a : Adversary (Rpm m) n) : ℝ≥0∞ :=
  avg fun w : DetachedWorld n ↦
    flag (GoodP w.2.1) * winOf (unitaryOracle (rpmPAct m w.1)) (detachedHonest n w.2 w.1) a

/-- Total amplitude loss of P1 (`SHAKE256` decoupling + `PRF` decoupling + `GoodP` conditioning). -/
noncomputable def p1Loss (n m q s : ℕ) : ℝ≥0∞ :=
  switchCost m q s (n * treeCalls) signCalls verifyCalls (shakeSupportBound n) +
    (shakeCollBound n) ^ (2⁻¹ : ℝ) +
  switchCost m q s (n * treeCalls) signCalls verifyCalls (prfSupportBound n) +
    (prfCollBound n) ^ (2⁻¹ : ℝ) +
  ((n.choose 2 : ℝ≥0∞) * (2 ^ 160 : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ)

/-- **P1 Decoupling Theorem**: bounds the coupled RPM winning amplitude by the detached `GoodP`
winning amplitude plus `p1Loss n m q s`. -/
theorem rpmWin_le_detached {n m q s : ℕ} {a : Adversary (Rpm m) n} (ha : Bounded a q s) :
    rpmWin n m a ^ (2⁻¹ : ℝ) ≤ detachedWinGood n m a ^ (2⁻¹ : ℝ) + p1Loss n m q s := by
  have hgood :
      (avg fun k : DetachedKey n ↦ avg fun π ↦
        winOf (unitaryOracle (rpmPAct m π)) (detachedHonest n k π) a) ^ (2⁻¹ : ℝ) ≤
      detachedWinGood n m a ^ (2⁻¹ : ℝ) +
        ((n.choose 2 : ℝ≥0∞) * (2 ^ 160 : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ) := by
    have hsplit : (avg fun k : DetachedKey n ↦ avg fun π ↦
          winOf (unitaryOracle (rpmPAct m π)) (detachedHonest n k π) a) ≤
        detachedWinGood n m a + avg (fun P : Fin n → Word ↦ flag (¬GoodP P)) := by
      have hdw : detachedWinGood n m a =
          avg fun k : DetachedKey n ↦ avg fun π ↦
            flag (GoodP k.1) * winOf (unitaryOracle (rpmPAct m π)) (detachedHonest n k π) a := by
        unfold detachedWinGood DetachedWorld
        rw [avg_prod, avg_comm]
      have hbad : avg (fun P : Fin n → Word ↦ flag (¬GoodP P)) =
          avg fun k : DetachedKey n ↦ avg fun _ : Equiv.Perm KeccakState ↦ flag (¬GoodP k.1) := by
        unfold DetachedKey
        rw [avg_prod]
        refine avg_congr fun P ↦ ?_
        rw [avg_congr fun _ ↦ avg_const (flag (¬GoodP P))]
        exact (avg_const (flag (¬GoodP P))).symm
      rw [hdw, hbad, ← avg_add]
      refine avg_mono fun k ↦ ?_
      rw [← avg_add]
      refine avg_mono fun π ↦ ?_
      by_cases hg : GoodP k.1
      · rw [flag_true hg, one_mul, flag_false (not_not.2 hg), add_zero]
      · rw [flag_false hg, zero_mul, zero_add, flag_true hg]
        exact winOf_le_one ..
    exact (root_add hsplit).trans (add_le_add le_rfl (root_mono (avg_not_goodP n)))
  calc rpmWin n m a ^ (2⁻¹ : ℝ)
      ≤ (avg fun k : MidKey n ↦ avg fun π ↦
          winOf (unitaryOracle (rpmPAct m π)) (midHonest n k π) a) ^ (2⁻¹ : ℝ) +
        switchCost m q s (n * treeCalls) signCalls verifyCalls (shakeSupportBound n) +
        (shakeCollBound n) ^ (2⁻¹ : ℝ) := hop1_shake ha
    _ ≤ ((avg fun k : DetachedKey n ↦ avg fun π ↦
          winOf (unitaryOracle (rpmPAct m π)) (detachedHonest n k π) a) ^ (2⁻¹ : ℝ) +
        switchCost m q s (n * treeCalls) signCalls verifyCalls (prfSupportBound n) +
        (prfCollBound n) ^ (2⁻¹ : ℝ)) +
        switchCost m q s (n * treeCalls) signCalls verifyCalls (shakeSupportBound n) +
        (shakeCollBound n) ^ (2⁻¹ : ℝ) := by
        gcongr
        exact hop2_prf ha
    _ ≤ (detachedWinGood n m a ^ (2⁻¹ : ℝ) +
          ((n.choose 2 : ℝ≥0∞) * (2 ^ 160 : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ)) +
        switchCost m q s (n * treeCalls) signCalls verifyCalls (prfSupportBound n) +
        (prfCollBound n) ^ (2⁻¹ : ℝ) +
        switchCost m q s (n * treeCalls) signCalls verifyCalls (shakeSupportBound n) +
        (shakeCollBound n) ^ (2⁻¹ : ℝ) := by
        gcongr
    _ = detachedWinGood n m a ^ (2⁻¹ : ℝ) + p1Loss n m q s := by
        unfold p1Loss
        ac_rfl

end leanXMSS.QuantumGame.Xmss
