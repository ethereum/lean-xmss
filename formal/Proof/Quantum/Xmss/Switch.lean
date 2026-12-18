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

/-! ## Hop 1: `SHAKE256` (`KEYS` + `WOTS_PRF` + `SURROGATE`) decoupling -/

/-- Index set of all `SHAKE256` permutation calls across `n` users at pruning `b`: `KEYS` (`none`),
the 12 blocks of `WOTS_PRF` for every kept leaf `e : Fin (2 ^ b)`, and the `H - b` `SURROGATE`
blocks for levels `b .. H - 1`. -/
abbrev ShakeIdx (b : Fin (H + 1)) (n : ℕ) :=
  Fin n × Option ((Fin (2 ^ b.val) × Fin 12) ⊕ Fin (H - b.val))

private theorem card_shakeIdx (b : Fin (H + 1)) (n : ℕ) :
    Fintype.card (ShakeIdx b n) = n * (1 + (12 * 2 ^ b.val + (H - b.val))) := by
  simp only [ShakeIdx, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_sum]
  ring

private theorem card_shakeIdx_le (b : Fin (H + 1)) (n : ℕ) :
    Fintype.card (ShakeIdx b n) ≤ n * (1 + 12 * 2 ^ H) := by
  rw [card_shakeIdx]
  refine Nat.mul_le_mul_left n ?_
  have hle : b.val ≤ H := Nat.le_of_lt_succ b.isLt
  generalize b.val = k at hle ⊢
  rcases Nat.lt_or_eq_of_le hle with hlt | rfl
  · change 1 + (12 * 2 ^ k + (32 - k)) ≤ 1 + 12 * 2 ^ 32
    have hlt32 : k < 32 := hlt
    have h2 : 2 ^ k * 2 ≤ 2 ^ 32 := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) hlt32
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  · simp

/-- `KEYS` input bytes at pruning `b` (length 74 < 136). -/
def keysInput (b : Fin (H + 1)) (S : Seed) : Bytes :=
  TAG ++ List.replicate 4 0 ++ be 4 0 ++ be 4 (2 ^ b.val - 1) ++ adrs KEYS ++ S.toList

/-- `WOTS_PRF` input bytes (length 74 < 136). -/
def wotsPrfInput (P : Word) (S : Seed) (e : ℕ) : Bytes :=
  P.toList ++ adrs WOTS_PRF e ++ S.toList

/-- `SURROGATE` input bytes at level `z` (length 74 < 136). -/
def surrogateInput (P : Word) (S : Seed) (z : ℕ) : Bytes :=
  P.toList ++ adrs SURROGATE 0 z 1 ++ S.toList

theorem keysInput_length (b : Fin (H + 1)) (S : Seed) : (keysInput b S).length = 74 := by
  unfold keysInput
  have hS : S.toList.length = 32 := Vector.length_toList
  simp [Spec.Calls.TAG_length, Spec.Calls.be_length, Spec.Calls.adrs_length, hS]

theorem wotsPrfInput_length (P : Word) (S : Seed) (e : ℕ) :
    (wotsPrfInput P S e).length = 74 := by
  unfold wotsPrfInput
  have hP : P.toList.length = N := Vector.length_toList
  have hS : S.toList.length = 32 := Vector.length_toList
  rw [List.length_append, List.length_append, hP, Spec.Calls.adrs_length, hS]
  rfl

theorem surrogateInput_length (P : Word) (S : Seed) (z : ℕ) :
    (surrogateInput P S z).length = 74 := by
  unfold surrogateInput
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

private theorem adrs_byte_w2 (typ kp w2 w3 : ℕ) (k : Fin 4) :
    (adrs typ kp w2 w3).getD (14 + k.val) 0 = (be 4 w2).getD k.val 0 := by
  unfold adrs
  have h1 : (be 1 0 ++ be 8 0 ++ be 1 typ ++ be 4 kp).length = 14 := by simp [Spec.Calls.be_length]
  rw [show be 1 0 ++ be 8 0 ++ be 1 typ ++ be 4 kp ++ be 4 w2 ++ be 4 w3 =
      (be 1 0 ++ be 8 0 ++ be 1 typ ++ be 4 kp) ++ (be 4 w2 ++ be 4 w3) by simp [List.append_assoc]]
  rw [getD_append_right _ _ _ (by omega) (by simp [Spec.Calls.be_length]; omega)]
  rw [h1, Nat.add_sub_cancel_left, getD_append_left _ _ _ (by rw [Spec.Calls.be_length]; exact k.isLt)]

theorem keysInput_byte29 (b : Fin (H + 1)) (S : Seed) :
    (keysInput b S).getD 29 0 = (KEYS : ℕ).toUInt8 := by
  unfold keysInput
  have h1 : (TAG ++ List.replicate 4 0 ++ be 4 0 ++ be 4 (2 ^ b.val - 1)).length = 20 := by
    simp [Spec.Calls.TAG_length, Spec.Calls.be_length]
  rw [getD_append_left _ _ _ (by rw [List.length_append, h1, Spec.Calls.adrs_length]; decide)]
  rw [getD_append_right _ _ _ (by omega) (by rw [Spec.Calls.adrs_length]; omega)]
  rw [h1]
  exact adrs_byte9 KEYS 0 0 0

theorem wotsPrfInput_byte29 (P : Word) (S : Seed) (e : ℕ) :
    (wotsPrfInput P S e).getD 29 0 = (WOTS_PRF : ℕ).toUInt8 := by
  unfold wotsPrfInput
  have hP : P.toList.length = 20 := Vector.length_toList
  rw [getD_append_left _ _ _ (by simp [hP, Spec.Calls.adrs_length])]
  rw [getD_append_right _ _ _ (by omega) (by rw [Spec.Calls.adrs_length]; omega)]
  rw [hP]
  exact adrs_byte9 WOTS_PRF e 0 0

theorem surrogateInput_byte29 (P : Word) (S : Seed) (z : ℕ) :
    (surrogateInput P S z).getD 29 0 = (SURROGATE : ℕ).toUInt8 := by
  unfold surrogateInput
  have hP : P.toList.length = 20 := Vector.length_toList
  rw [getD_append_left _ _ _ (by simp [hP, Spec.Calls.adrs_length])]
  rw [getD_append_right _ _ _ (by omega) (by rw [Spec.Calls.adrs_length]; omega)]
  rw [hP]
  exact adrs_byte9 SURROGATE 0 z 1

theorem wotsPrfInput_byte_e (P : Word) (S : Seed) (e : ℕ) (k : Fin 4) :
    (wotsPrfInput P S e).getD (30 + k.val) 0 = (be 4 e).getD k.val 0 := by
  unfold wotsPrfInput
  have hP : P.toList.length = 20 := Vector.length_toList
  rw [getD_append_left _ _ _ (by simp [hP, Spec.Calls.adrs_length]; omega)]
  rw [getD_append_right _ _ _ (by omega) (by rw [Spec.Calls.adrs_length]; omega)]
  rw [hP, show 30 + k.val - 20 = 10 + k.val by omega]
  exact adrs_byte_kp WOTS_PRF e 0 0 k

theorem surrogateInput_byte_z (P : Word) (S : Seed) (z : ℕ) (k : Fin 4) :
    (surrogateInput P S z).getD (34 + k.val) 0 = (be 4 z).getD k.val 0 := by
  unfold surrogateInput
  have hP : P.toList.length = 20 := Vector.length_toList
  rw [getD_append_left _ _ _ (by simp [hP, Spec.Calls.adrs_length]; omega)]
  rw [getD_append_right _ _ _ (by omega) (by rw [Spec.Calls.adrs_length]; omega)]
  rw [hP, show 34 + k.val - 20 = 14 + k.val by omega]
  exact adrs_byte_w2 SURROGATE 0 z 1 k

theorem keysInput_seed (b : Fin (H + 1)) (S : Seed) (i : Fin 32) :
    (keysInput b S).getD (42 + i.val) 0 = S[i.val] := by
  unfold keysInput
  have hpre : (TAG ++ List.replicate 4 0 ++ be 4 0 ++ be 4 (2 ^ b.val - 1) ++ adrs KEYS).length = 42 := by
    simp [Spec.Calls.TAG_length, Spec.Calls.be_length, Spec.Calls.adrs_length]
  have hS : S.toList.length = 32 := Vector.length_toList
  rw [getD_append_right _ _ _ (by omega) (by rw [hpre, hS]; omega)]
  rw [hpre, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by rw [hS]; exact i.isLt)]
  rfl

theorem wotsPrfInput_seed (P : Word) (S : Seed) (e : ℕ) (i : Fin 32) :
    (wotsPrfInput P S e).getD (42 + i.val) 0 = S[i.val] := by
  unfold wotsPrfInput
  have hpre : (P.toList ++ adrs WOTS_PRF e).length = 42 := by
    have hP : P.toList.length = 20 := Vector.length_toList
    simp [hP, Spec.Calls.adrs_length]
  have hS : S.toList.length = 32 := Vector.length_toList
  rw [getD_append_right _ _ _ (by omega) (by rw [hpre, hS]; omega)]
  rw [hpre, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by rw [hS]; exact i.isLt)]
  rfl

theorem surrogateInput_seed (P : Word) (S : Seed) (z : ℕ) (i : Fin 32) :
    (surrogateInput P S z).getD (42 + i.val) 0 = S[i.val] := by
  unfold surrogateInput
  have hpre : (P.toList ++ adrs SURROGATE 0 z 1).length = 42 := by
    have hP : P.toList.length = 20 := Vector.length_toList
    simp [hP, Spec.Calls.adrs_length]
  have hS : S.toList.length = 32 := Vector.length_toList
  rw [getD_append_right _ _ _ (by omega) (by rw [hpre, hS]; omega)]
  rw [hpre, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by rw [hS]; exact i.isLt)]
  rfl

theorem sliceSeed_keysInput (b : Fin (H + 1)) (S : Seed) :
    sliceSeed (firstBlock shakePadFirst (keysInput b S)) 42 = S := by
  apply Vector.ext; intro i hi
  simp only [sliceSeed, Vector.getElem_ofFn]
  rw [rateBytes_firstBlock_getD shakePadFirst (keysInput b S) (by rw [keysInput_length]; decide)
    (42 + i) (by rw [keysInput_length]; omega)]
  exact keysInput_seed b S ⟨i, hi⟩

theorem sliceSeed_wotsPrfInput (P : Word) (S : Seed) (e : ℕ) :
    sliceSeed (firstBlock shakePadFirst (wotsPrfInput P S e)) 42 = S := by
  apply Vector.ext; intro i hi
  simp only [sliceSeed, Vector.getElem_ofFn]
  rw [rateBytes_firstBlock_getD shakePadFirst (wotsPrfInput P S e)
    (by rw [wotsPrfInput_length]; decide) (42 + i) (by rw [wotsPrfInput_length]; omega)]
  exact wotsPrfInput_seed P S e ⟨i, hi⟩

theorem sliceSeed_surrogateInput (P : Word) (S : Seed) (z : ℕ) :
    sliceSeed (firstBlock shakePadFirst (surrogateInput P S z)) 42 = S := by
  apply Vector.ext; intro i hi
  simp only [sliceSeed, Vector.getElem_ofFn]
  rw [rateBytes_firstBlock_getD shakePadFirst (surrogateInput P S z)
    (by rw [surrogateInput_length]; decide) (42 + i) (by rw [surrogateInput_length]; omega)]
  exact surrogateInput_seed P S z ⟨i, hi⟩

/-- Source map for Hop 1 (`KEYS`, `WOTS_PRF`, and `SURROGATE` permutation inputs) at pruning `b`. -/
def shakeSource (b : Fin (H + 1)) {n : ℕ} (S : Fin n → Seed) (v : ShakeIdx b n → KeccakState) :
    ShakeIdx b n → KeccakState
  | (u, none) => firstBlock shakePadFirst (keysInput b (S u))
  | (u, some (Sum.inl (e, ⟨0, _⟩))) =>
      firstBlock shakePadFirst (wotsPrfInput (keyP (rateEquiv (v (u, none))).1) (S u) e.val)
  | (u, some (Sum.inl (e, ⟨k + 1, hk⟩))) => v (u, some (Sum.inl (e, ⟨k, by omega⟩)))
  | (u, some (Sum.inr z)) =>
      firstBlock shakePadFirst (surrogateInput (keyP (rateEquiv (v (u, none))).1) (S u) (b.val + z.val))

/-- Extract `(P, prf, starts, surr)` from the `SHAKE256` output rates at pruning `b`
(padding unused leaf indices `e ≥ 2^b` and unused surrogate levels `z < b` with zero words). -/
def extractMid (b : Fin (H + 1)) {n : ℕ} (r : ShakeIdx b n → Rate) : MidKey n :=
  (fun u ↦ keyP (r (u, none)),
    fun u ↦ keyPrf (r (u, none)),
    fun u e ↦ if h : e.val < 2 ^ b.val then extractStarts (fun k ↦ r (u, some (Sum.inl (⟨e.val, h⟩, k))))
              else fun _ ↦ Vector.replicate N 0,
    fun u z ↦ if h : b.val ≤ z.val then takeWord (r (u, some (Sum.inr ⟨z.val - b.val, by omega⟩)))
              else Vector.replicate N 0)

theorem shakeSource_uniqueFit (b : Fin (H + 1)) {n : ℕ} (S : Fin n → Seed) :
    UniqueFit (shakeSource b S) := by
  intro v₁ v₂ π h₁ h₂
  have hnone (u : Fin n) : v₁ (u, none) = v₂ (u, none) := by
    rw [← h₁ (u, none), ← h₂ (u, none)]; rfl
  funext j
  rcases j with ⟨u, _ | (⟨e, ⟨k, hk⟩⟩ | z)⟩
  · exact hnone u
  · induction k with
    | zero =>
        rw [← h₁ (u, some (Sum.inl (e, ⟨0, hk⟩))), ← h₂ (u, some (Sum.inl (e, ⟨0, hk⟩)))]
        simp only [shakeSource, hnone u]
    | succ k ih =>
        rw [← h₁ (u, some (Sum.inl (e, ⟨k + 1, hk⟩))), ← h₂ (u, some (Sum.inl (e, ⟨k + 1, hk⟩)))]
        simp only [shakeSource, ih (by omega)]
  · rw [← h₁ (u, some (Sum.inr z)), ← h₂ (u, some (Sum.inr z))]
    simp only [shakeSource, hnone u]

private theorem runFixed_bind_congr {α β : Type} (σ : Equiv.Perm KeccakState)
    (x : Perm α) {f g : α → Perm β} (h : ∀ a, Spec.runFixed σ (f a) = Spec.runFixed σ (g a)) :
    Spec.runFixed σ (x >>= f) = Spec.runFixed σ (x >>= g) := by
  rw [Spec.runFixed_bind, Spec.runFixed_bind]
  exact h _

private theorem sign_eq_midSign (b : Fin (H + 1)) (π : Equiv.Perm KeccakState) (S P prf root : Bytes)
    (upper : List (List Bytes)) (starts : Idx → Fin V → Word) (e : Idx) (m : Msg)
    (hwots : e.val < 2 ^ b.val → Spec.runFixed π (Spec.wotsSecrets P S e.val) =
      List.ofFn fun i : Fin V ↦ (starts e i).toList)
    (hpath : e.val < 2 ^ b.val → Spec.runFixed π (Spec.path ⟨S, P, prf, root, b.val, upper⟩ e.val) =
      Spec.runFixed π (pathFromStarts b P upper starts e.val)) :
    Spec.runFixed π (Spec.sign ⟨S, P, prf, root, b.val, upper⟩ e.val m.toList) =
      Spec.runFixed π (midSign b P prf root upper starts e m) := by
  unfold Spec.sign midSign
  by_cases hge : 2 ^ b.val ≤ e.val
  · simp [hge]
  · have hlt : e.val < 2 ^ b.val := Nat.lt_of_not_le hge
    have hm : m.toList.length = MSG_LEN := Vector.length_toList
    simp only [hm, hge, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
    refine runFixed_bind_congr π _ fun o ↦ runFixed_bind_congr π _ fun r ↦ ?_
    rcases r with _ | ⟨R, x⟩
    · rfl
    · rw [Spec.runFixed_bind, hwots hlt]
      refine runFixed_bind_congr π _ fun vals ↦ ?_
      rw [Spec.runFixed_bind, Spec.runFixed_bind, hpath hlt]

private theorem spine_eq_spineFromSurr (π : Equiv.Perm KeccakState) (S P : Bytes)
    (surr : Fin H → Word)
    (hsurr : ∀ (z : ℕ) (hz : z < H),
      Spec.runFixed π (Spec.surrogate P S z) = (surr ⟨z, hz⟩).toList) :
    ∀ (k z : ℕ) (top : Bytes), z + k ≤ H →
      Spec.runFixed π (Spec.spine P S z top k) =
        Spec.runFixed π (spineFromSurr P surr z top k)
  | 0, _, _, _ => rfl
  | k + 1, z, top, hzk => by
      have hz : z < H := by omega
      unfold Spec.spine spineFromSurr
      simp only [Spec.runFixed_bind, hsurr z hz, hz, ↓reduceDIte]
      rw [spine_eq_spineFromSurr π S P surr hsurr k (z + 1) _ (by omega)]

private theorem keygen_eq_treeFromStarts (b : Fin (H + 1)) (π : Equiv.Perm KeccakState)
    (S P prf : Bytes) (starts : Idx → Fin V → Word) (surr : Fin H → Word)
    (hkeys : let o := Spec.runFixed π (Spec.shake256 (TAG ++ List.replicate 4 0 ++ be 4 0 ++
        be 4 (2 ^ b.val - 1) ++ adrs KEYS ++ S) (N + 32))
      o.take N = P ∧ o.drop N = prf)
    (hwotsPk : ∀ e : Fin (2 ^ b.val),
      Spec.runFixed π (Spec.wotsPk P S e.val) =
        Spec.runFixed π (wotsPkFromStarts P (starts (prunedIdx b e)) e.val))
    (hsurr : ∀ (z : ℕ) (hz : z < H), b.val ≤ z →
      Spec.runFixed π (Spec.surrogate P S z) = (surr ⟨z, hz⟩).toList) :
    Spec.runFixed π (Spec.keygen S b.val) =
      let t := Spec.runFixed π (treeFromStarts b P starts surr)
      (P ++ t.1, ⟨S, P, prf, t.1, b.val, t.2⟩) := by
  have hleaves : Spec.runFixed π ((List.range (2 ^ b.val)).mapM fun e ↦ Spec.wotsPk P S e) =
      Spec.runFixed π ((List.finRange (2 ^ b.val)).mapM fun e : Fin (2 ^ b.val) ↦
        wotsPkFromStarts P (starts (prunedIdx b e)) e.val) := by
    have hrange : List.range (2 ^ b.val) = (List.finRange (2 ^ b.val)).map Fin.val := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂; simp
    rw [hrange, runFixed_mapM_map]
    have hmap : ∀ l : List (Fin (2 ^ b.val)),
        Spec.runFixed π (l.mapM fun e ↦ Spec.wotsPk P S e.val) =
        Spec.runFixed π (l.mapM fun e ↦ wotsPkFromStarts P (starts (prunedIdx b e)) e.val) := fun l ↦ by
      induction l with
      | nil => rfl
      | cons a rest ih =>
          simp only [List.mapM_cons, Spec.runFixed_bind, Spec.runFixed_pure, hwotsPk a, ih]
    exact hmap _
  have hspine : ∀ (k z : ℕ) (top : Bytes), b.val ≤ z → z + k ≤ H →
      Spec.runFixed π (Spec.spine P S z top k) =
        Spec.runFixed π (spineFromSurr P surr z top k) := by
    intro k
    induction k with
    | zero => intro _ _ _ _; rfl
    | succ k ih =>
        intro z top hbz hzk
        have hz : z < H := by omega
        unfold Spec.spine spineFromSurr
        simp only [Spec.runFixed_bind, hsurr z hz hbz, hz, ↓reduceDIte]
        rw [ih (z + 1) _ (by omega) (by omega)]
  unfold Spec.keygen treeFromStarts
  rw [Spec.runFixed_bind]
  dsimp only
  rw [hkeys.1, hkeys.2, Spec.runFixed_bind, Spec.runFixed_bind, hleaves]
  rw [Spec.runFixed_bind, Spec.runFixed_bind]
  rw [Spec.runFixed_bind, Spec.runFixed_bind, hspine (H - b.val) b.val _ le_rfl (by have := b.isLt; omega)]
  rw [Spec.runFixed_pure, Spec.runFixed_pure]

private theorem path_eq_pathFromStarts (b : Fin (H + 1)) (π : Equiv.Perm KeccakState)
    (S P prf root : Bytes) (upper : List (List Bytes)) (starts : Idx → Fin V → Word) (e : Idx)
    (he_lt : e.val < 2 ^ b.val)
    (hwotsPk : ∀ e' : Fin (2 ^ b.val),
      Spec.runFixed π (Spec.wotsPk P S e'.val) =
        Spec.runFixed π (wotsPkFromStarts P (starts (prunedIdx b e')) e'.val)) :
    Spec.runFixed π (Spec.path ⟨S, P, prf, root, b.val, upper⟩ e.val) =
      Spec.runFixed π (pathFromStarts b P upper starts e.val) := by
  set c := min CACHED b.val
  have hcb : c ≤ b.val := min_le_right _ _
  have h2b : 2 ^ b.val ≤ 2 ^ H := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ b.isLt)
  have hmap : ∀ l : List ℕ, (∀ j ∈ l, e.val / 2 ^ c * 2 ^ c + j < 2 ^ b.val) →
      Spec.runFixed π (l.mapM fun j ↦
        Spec.wotsPk P S (e.val / 2 ^ c * 2 ^ c + j)) =
      Spec.runFixed π (l.mapM fun j ↦
        if h : e.val / 2 ^ c * 2 ^ c + j < 2 ^ H then
          wotsPkFromStarts P (starts ⟨e.val / 2 ^ c * 2 ^ c + j, h⟩)
            (e.val / 2 ^ c * 2 ^ c + j)
        else pure (List.replicate N 0)) := fun l ↦ by
    induction l with
    | nil => intro _; rfl
    | cons j rest ih =>
        intro hlt
        have hj := hlt j List.mem_cons_self
        have hjH : e.val / 2 ^ c * 2 ^ c + j < 2 ^ H := lt_of_lt_of_le hj h2b
        simp only [List.mapM_cons, Spec.runFixed_bind, Spec.runFixed_pure, hjH, ↓reduceDIte]
        have hstep := hwotsPk ⟨e.val / 2 ^ c * 2 ^ c + j, hj⟩
        dsimp only [prunedIdx] at hstep
        rw [hstep, ih fun j' hj' ↦ hlt j' (List.mem_cons_of_mem _ hj')]
  have hl := hmap (List.range (2 ^ c)) fun j hj ↦ by
    rw [List.mem_range] at hj
    have hdiv : 2 ^ b.val = 2 ^ (b.val - c) * 2 ^ c := by
      rw [← pow_add, Nat.sub_add_cancel hcb]
    have hq : e.val / 2 ^ c < 2 ^ (b.val - c) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      exact hdiv ▸ he_lt
    have hq1 : e.val / 2 ^ c + 1 ≤ 2 ^ (b.val - c) := hq
    calc e.val / 2 ^ c * 2 ^ c + j
        < e.val / 2 ^ c * 2 ^ c + 2 ^ c := Nat.add_lt_add_left hj _
      _ = (e.val / 2 ^ c + 1) * 2 ^ c := by ring
      _ ≤ 2 ^ (b.val - c) * 2 ^ c := Nat.mul_le_mul_right _ hq1
      _ = 2 ^ b.val := hdiv.symm
  unfold Spec.path pathFromStarts
  dsimp only
  rw [Spec.runFixed_bind, Spec.runFixed_bind, hl, Spec.runFixed_bind, Spec.runFixed_bind]

/-- Agreement of `permHonest b` with `midHonest b ∘ extractMid b` under `Fits (shakeSource b S v) v π`. -/
theorem shakeSource_agree (b : Fin (H + 1)) {n : ℕ} (S : Fin n → Seed)
    (v : ShakeIdx b n → KeccakState) (π : Equiv.Perm KeccakState)
    (hfit : Fits (shakeSource b S v) v π) :
    permHonest b n (π, S) = midHonest b n (extractMid b (project rateEquiv v)) π := by
  have hkeys (u : Fin n) :
      let o := Spec.runFixed π (Spec.shake256 (keysInput b (S u)) (N + 32))
      o.take N = (keyP (project rateEquiv v (u, none))).toList ∧
      o.drop N = (keyPrf (project rateEquiv v (u, none))).toList := by
    have habs : Spec.runFixed π (absorbWith queryPermutation shakePadFirst
        ((keysInput b (S u)).length / rate) (Vector.replicate 25 0) (keysInput b (S u))) =
        v (u, none) := by
      rw [absorbWith_zero_fixed π shakePadFirst (keysInput b (S u))
        (by rw [keysInput_length]; decide)]
      exact hfit (u, none)
    have hr : (Spec.runFixed π (Spec.shake256 (keysInput b (S u)) (N + 32))) =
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
  have hwots (u : Fin n) (e : Fin (2 ^ b.val)) :
      Spec.runFixed π (Spec.wotsSecrets (keyP (project rateEquiv v (u, none))).toList
        (S u).toList e.val) =
      List.ofFn fun i : Fin V ↦
        (extractStarts (fun k ↦ project rateEquiv v (u, some (Sum.inl (e, k)))) i).toList := by
    set P := keyP (project rateEquiv v (u, none))
    have habs : Spec.runFixed π (absorbWith queryPermutation shakePadFirst
        ((wotsPrfInput P (S u) e.val).length / rate) (Vector.replicate 25 0)
        (wotsPrfInput P (S u) e.val)) = v (u, some (Sum.inl (e, ⟨0, by decide⟩))) := by
      rw [absorbWith_zero_fixed π shakePadFirst (wotsPrfInput P (S u) e.val)
        (by rw [wotsPrfInput_length]; decide)]
      exact hfit (u, some (Sum.inl (e, ⟨0, by decide⟩)))
    have hstep_k (k : ℕ) (hk : k + 1 < 12) :
        π (v (u, some (Sum.inl (e, ⟨k, by omega⟩)))) = v (u, some (Sum.inl (e, ⟨k + 1, hk⟩))) :=
      hfit (u, some (Sum.inl (e, ⟨k + 1, hk⟩)))
    have hsq : ∀ (m : ℕ) (hm : m < 12),
        Spec.runFixed π (squeezeWith queryPermutation m (v (u, some (Sum.inl (e, ⟨11 - m, by omega⟩))))) =
        List.ofFn fun j : Fin (m + 1) ↦
          Keccak.rateBytes (v (u, some (Sum.inl (e, ⟨11 - m + j.val, by omega⟩)))) := fun m ↦ by
      induction m with
      | zero =>
          intro _
          simp [squeezeWith, Spec.runFixed_pure]
      | succ m ih =>
          intro hm
          simp only [squeezeWith, Spec.runFixed_bind, Spec.runFixed_pure,
            Spec.runFixed_queryPermutation]
          have hstep : π (v (u, some (Sum.inl (e, ⟨11 - (m + 1), by omega⟩)))) =
              v (u, some (Sum.inl (e, ⟨11 - m, by omega⟩))) := by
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
        (v (u, some (Sum.inl (e, ⟨0, by decide⟩))))) =
        List.ofFn fun k : Fin 12 ↦ project rateEquiv v (u, some (Sum.inl (e, k))) := by
      have h := hsq 11 (by decide)
      simpa [project, rateEquiv_fst] using h
    change Spec.runFixed π ((chunks · N) <$> Spec.shake256 (wotsPrfInput P (S u) e.val) (V * N)) = _
    simp only [Spec.shake256, Spec.runFixed_map, Keccak.shake256With, Spec.runFixed_bind,
      Spec.runFixed_pure]
    rw [habs]
    change chunks (Vector.ofFn fun j : Fin (V * N) ↦
      ((Spec.runFixed π (squeezeWith queryPermutation 11 (v (u, some (Sum.inl (e, ⟨0, by decide⟩)))))).flatMap
        Vector.toList).getD j.val 0).toList N = _
    rw [hsq11]
    exact wotsSecrets_eq_extractStarts _
  have hwotsPk (u : Fin n) (e : Fin (2 ^ b.val)) :
      Spec.runFixed π (Spec.wotsPk (keyP (project rateEquiv v (u, none))).toList
        (S u).toList e.val) =
      Spec.runFixed π (wotsPkFromStarts (keyP (project rateEquiv v (u, none))).toList
        ((extractMid b (project rateEquiv v)).2.2.1 u (prunedIdx b e)) e.val) := by
    unfold Spec.wotsPk wotsPkFromStarts
    simp only [extractMid, prunedIdx, e.isLt, ↓reduceDIte, Spec.runFixed_bind, hwots u e]
  have hsurr (u : Fin n) (z : ℕ) (hz : z < H) (hbz : b.val ≤ z) :
      Spec.runFixed π (Spec.surrogate (keyP (project rateEquiv v (u, none))).toList
        (S u).toList z) = ((extractMid b (project rateEquiv v)).2.2.2 u ⟨z, hz⟩).toList := by
    set P := keyP (project rateEquiv v (u, none))
    let z' : Fin (H - b.val) := ⟨z - b.val, by omega⟩
    have hbz_eq : b.val + z'.val = z := by dsimp [z']; omega
    have habs : Spec.runFixed π (absorbWith queryPermutation shakePadFirst
        ((surrogateInput P (S u) z).length / rate) (Vector.replicate 25 0)
        (surrogateInput P (S u) z)) = v (u, some (Sum.inr z')) := by
      rw [absorbWith_zero_fixed π shakePadFirst (surrogateInput P (S u) z)
        (by rw [surrogateInput_length]; decide)]
      simpa only [shakeSource, hbz_eq, P, project] using hfit (u, some (Sum.inr z'))
    have hr : Spec.runFixed π (Spec.shake256 (surrogateInput P (S u) z) (1 * N)) =
        (takeWord (project rateEquiv v (u, some (Sum.inr z')))).toList := by
      simp only [Spec.shake256, Spec.runFixed_map, Keccak.shake256With, Spec.runFixed_bind,
        Spec.runFixed_pure]
      rw [habs, takeWord_toList, project, rateEquiv_fst]
      change (Vector.ofFn fun j : Fin 20 ↦
        ([Keccak.rateBytes (v (u, some (Sum.inr z')))].flatMap Vector.toList).getD j.val 0).toList =
        (Keccak.rateBytes (v (u, some (Sum.inr z')))).toList.take 20
      apply List.ext_getElem
      · simp
      · intro j hj₁ hj₂
        have hj : j < 20 := by simpa using hj₁
        rw [Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_take]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact List.getD_eq_getElem _ _ (by simp; omega)
    have hch : (chunks (takeWord (project rateEquiv v (u, some (Sum.inr z')))).toList N).getD 0 [] =
        (takeWord (project rateEquiv v (u, some (Sum.inr z')))).toList := by
      rw [chunks, Spec.Calls.toChunks_mul N (by decide) 1 _ (by simp)]
      simp [List.getD_eq_getElem?_getD]
    change Spec.runFixed π ((·.getD 0 []) <$> ((chunks · N) <$> Spec.shake256 (surrogateInput P (S u) z) (1 * N))) = _
    simp only [Spec.runFixed_map, hr, hch, extractMid, hbz, ↓reduceDIte]
    rfl
  have hkeygen (u : Fin n) :
      Spec.runFixed π (Spec.keygen (S u).toList b.val) =
      let k := extractMid b (project rateEquiv v)
      let t := Spec.runFixed π (treeFromStarts b (k.1 u).toList (k.2.2.1 u) (k.2.2.2 u))
      ((k.1 u).toList ++ t.1, ⟨(S u).toList, (k.1 u).toList, (k.2.1 u).toList, t.1, b.val, t.2⟩) :=
    keygen_eq_treeFromStarts b π (S u).toList
      (keyP (project rateEquiv v (u, none))).toList
      (keyPrf (project rateEquiv v (u, none))).toList
      ((extractMid b (project rateEquiv v)).2.2.1 u)
      ((extractMid b (project rateEquiv v)).2.2.2 u)
      (hkeys u) (hwotsPk u) (hsurr u)
  refine honest_ext ?_ ?_ ?_
  · funext u
    simp only [permHonest, midHonest, Spec.scheme, hkeygen u]
  · funext u ⟨e, m⟩
    simp only [permHonest, midHonest, Spec.scheme, hkeygen u]
    exact sign_eq_midSign b π (S u).toList
      ((extractMid b (project rateEquiv v)).1 u).toList
      ((extractMid b (project rateEquiv v)).2.1 u).toList
      (Spec.runFixed π (treeFromStarts b ((extractMid b (project rateEquiv v)).1 u).toList
        ((extractMid b (project rateEquiv v)).2.2.1 u)
        ((extractMid b (project rateEquiv v)).2.2.2 u))).1
      (Spec.runFixed π (treeFromStarts b ((extractMid b (project rateEquiv v)).1 u).toList
        ((extractMid b (project rateEquiv v)).2.2.1 u)
        ((extractMid b (project rateEquiv v)).2.2.2 u))).2
      ((extractMid b (project rateEquiv v)).2.2.1 u) e m
      (fun he ↦ by simpa [extractMid, he] using hwots u ⟨e.val, he⟩)
      (fun he ↦ path_eq_pathFromStarts b π (S u).toList
        ((extractMid b (project rateEquiv v)).1 u).toList
        ((extractMid b (project rateEquiv v)).2.1 u).toList
        (Spec.runFixed π (treeFromStarts b ((extractMid b (project rateEquiv v)).1 u).toList
          ((extractMid b (project rateEquiv v)).2.2.1 u)
          ((extractMid b (project rateEquiv v)).2.2.2 u))).1
        (Spec.runFixed π (treeFromStarts b ((extractMid b (project rateEquiv v)).1 u).toList
          ((extractMid b (project rateEquiv v)).2.2.1 u)
          ((extractMid b (project rateEquiv v)).2.2.2 u))).2
        ((extractMid b (project rateEquiv v)).2.2.1 u) e he (hwotsPk u))
  · funext u m sig
    simp only [permHonest, midHonest, Spec.scheme, hkeygen u]

/-- Collision bound `β₁` for Hop 1 (`SHAKE256`). -/
noncomputable def shakeCollBound (n : ℕ) : ℝ≥0∞ :=
  (n.choose 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
    (((n * (1 + 12 * 2 ^ H)).choose 2 + (n * (1 + 12 * 2 ^ H)) ^ 2 : ℕ) : ℝ≥0∞) *
      (2 ^ 1600 : ℝ≥0∞)⁻¹

/-- Support bound `δ₁` for Hop 1 (`SHAKE256`). -/
noncomputable def shakeSupportBound (n : ℕ) : ℝ≥0∞ :=
  (n : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
    (2 * (n * (1 + 12 * 2 ^ H)) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹

private def isFirstBlock {b : Fin (H + 1)} {n : ℕ} : ShakeIdx b n → Bool
  | (_, none) => true
  | (_, some (Sum.inl (_, ⟨0, _⟩))) => true
  | (_, some (Sum.inl (_, ⟨_ + 1, _⟩))) => false
  | (_, some (Sum.inr _)) => true

private theorem shakeSource_first_inj (b : Fin (H + 1)) {n : ℕ} {S : Fin n → Seed}
    (hS : Function.Injective S) (v : ShakeIdx b n → KeccakState) {j₁ j₂ : ShakeIdx b n}
    (hf₁ : isFirstBlock j₁ = true) (hf₂ : isFirstBlock j₂ = true)
    (heq : shakeSource b S v j₁ = shakeSource b S v j₂) : j₁ = j₂ := by
  have huser : j₁.1 = j₂.1 := by
    apply hS
    have h1 : sliceSeed (shakeSource b S v j₁) 42 = S j₁.1 := by
      rcases j₁ with ⟨u, _ | (⟨e, ⟨_ | k, hk⟩⟩ | z)⟩
      · exact sliceSeed_keysInput b (S u)
      · exact sliceSeed_wotsPrfInput _ (S u) e.val
      · simp [isFirstBlock] at hf₁
      · exact sliceSeed_surrogateInput _ (S u) (b.val + z.val)
    have h2 : sliceSeed (shakeSource b S v j₂) 42 = S j₂.1 := by
      rcases j₂ with ⟨u, _ | (⟨e, ⟨_ | k, hk⟩⟩ | z)⟩
      · exact sliceSeed_keysInput b (S u)
      · exact sliceSeed_wotsPrfInput _ (S u) e.val
      · simp [isFirstBlock] at hf₂
      · exact sliceSeed_surrogateInput _ (S u) (b.val + z.val)
    rw [← h1, ← h2, heq]
  rcases j₁ with ⟨u₁, o₁⟩
  rcases j₂ with ⟨u₂, o₂⟩
  dsimp only at huser
  subst huser
  have h2b : 2 ^ b.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ b.isLt)
  rcases o₁ with _ | (⟨e₁, ⟨_ | k₁, hk₁⟩⟩ | z₁) <;> rcases o₂ with _ | (⟨e₂, ⟨_ | k₂, hk₂⟩⟩ | z₂)
  · rfl
  · exfalso
    have hb := firstBlock_eq_imp_bytes (by rw [keysInput_length]; decide)
      (by rw [wotsPrfInput_length]; decide) heq 29
      (by rw [keysInput_length]; decide) (by rw [wotsPrfInput_length]; decide)
    rw [keysInput_byte29, wotsPrfInput_byte29] at hb
    exact absurd hb (by decide)
  · simp [isFirstBlock] at hf₂
  · exfalso
    have hb := firstBlock_eq_imp_bytes (by rw [keysInput_length]; decide)
      (by rw [surrogateInput_length]; decide) heq 29
      (by rw [keysInput_length]; decide) (by rw [surrogateInput_length]; decide)
    rw [keysInput_byte29, surrogateInput_byte29] at hb
    exact absurd hb (by decide)
  · exfalso
    have hb := firstBlock_eq_imp_bytes (by rw [wotsPrfInput_length]; decide)
      (by rw [keysInput_length]; decide) heq 29
      (by rw [wotsPrfInput_length]; decide) (by rw [keysInput_length]; decide)
    rw [wotsPrfInput_byte29, keysInput_byte29] at hb
    exact absurd hb (by decide)
  · have he : e₁ = e₂ := by
      apply Fin.ext
      apply be4_inj (lt_of_lt_of_le e₁.isLt h2b) (lt_of_lt_of_le e₂.isLt h2b)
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
  · exfalso
    have hb := firstBlock_eq_imp_bytes (by rw [wotsPrfInput_length]; decide)
      (by rw [surrogateInput_length]; decide) heq 29
      (by rw [wotsPrfInput_length]; decide) (by rw [surrogateInput_length]; decide)
    rw [wotsPrfInput_byte29, surrogateInput_byte29] at hb
    exact absurd hb (by decide)
  · simp [isFirstBlock] at hf₁
  · simp [isFirstBlock] at hf₁
  · simp [isFirstBlock] at hf₁
  · simp [isFirstBlock] at hf₁
  · exfalso
    have hb := firstBlock_eq_imp_bytes (by rw [surrogateInput_length]; decide)
      (by rw [keysInput_length]; decide) heq 29
      (by rw [surrogateInput_length]; decide) (by rw [keysInput_length]; decide)
    rw [surrogateInput_byte29, keysInput_byte29] at hb
    exact absurd hb (by decide)
  · exfalso
    have hb := firstBlock_eq_imp_bytes (by rw [surrogateInput_length]; decide)
      (by rw [wotsPrfInput_length]; decide) heq 29
      (by rw [surrogateInput_length]; decide) (by rw [wotsPrfInput_length]; decide)
    rw [surrogateInput_byte29, wotsPrfInput_byte29] at hb
    exact absurd hb (by decide)
  · simp [isFirstBlock] at hf₂
  · have hz : z₁ = z₂ := by
      have hz1 : b.val + z₁.val < 2 ^ 32 := by have := z₁.isLt; simp only [H] at this; omega
      have hz2 : b.val + z₂.val < 2 ^ 32 := by have := z₂.isLt; simp only [H] at this; omega
      have hadd := be4_inj hz1 hz2 (by
        apply List.ext_getElem
        · simp [Spec.Calls.be_length]
        · intro k hk₁' hk₂'
          have hk4 : k < 4 := by rwa [Spec.Calls.be_length] at hk₁'
          have hb := firstBlock_eq_imp_bytes (by rw [surrogateInput_length]; decide)
            (by rw [surrogateInput_length]; decide) heq (34 + k)
            (by rw [surrogateInput_length]; omega) (by rw [surrogateInput_length]; omega)
          rw [surrogateInput_byte_z _ _ _ ⟨k, hk4⟩, surrogateInput_byte_z _ _ _ ⟨k, hk4⟩,
            List.getD_eq_getElem _ _ hk₁', List.getD_eq_getElem _ _ hk₂'] at hb
          exact hb)
      exact Fin.ext (by omega)
    subst hz; rfl

theorem shakeSource_collision (b : Fin (H + 1)) {n : ℕ} :
    avg (fun S : Fin n → Seed ↦ avg fun v : ShakeIdx b n → KeccakState ↦
      flag (¬Good (shakeSource b S v) v)) ≤ shakeCollBound n := by
  let prev : {j : ShakeIdx b n // isFirstBlock j = false} → ShakeIdx b n := fun ⟨j, hj⟩ ↦
    match j, hj with
    | (u, some (Sum.inl (e, ⟨k + 1, hk⟩))), _ => (u, some (Sum.inl (e, ⟨k, by omega⟩)))
  have hprev_eq (j : {j : ShakeIdx b n // isFirstBlock j = false}) (S : Fin n → Seed)
      (v : ShakeIdx b n → KeccakState) : shakeSource b S v j.1 = v (prev j) := by
    rcases j with ⟨⟨u, _ | (⟨e, ⟨_ | k, hk⟩⟩ | z)⟩, hj⟩
    · simp [isFirstBlock] at hj
    · simp [isFirstBlock] at hj
    · rfl
    · simp [isFirstBlock] at hj
  have hprev_inj : Function.Injective prev := by
    rintro ⟨⟨u₁, o₁⟩, h₁⟩ ⟨⟨u₂, o₂⟩, h₂⟩ heq
    rcases o₁ with _ | (⟨e₁, ⟨_ | k₁, hk₁⟩⟩ | z₁) <;>
      rcases o₂ with _ | (⟨e₂, ⟨_ | k₂, hk₂⟩⟩ | z₂)
    · simp [isFirstBlock] at h₁
    · simp [isFirstBlock] at h₁
    · simp [isFirstBlock] at h₁
    · simp [isFirstBlock] at h₁
    · simp [isFirstBlock] at h₁
    · simp [isFirstBlock] at h₁
    · simp [isFirstBlock] at h₁
    · simp [isFirstBlock] at h₁
    · simp [isFirstBlock] at h₂
    · simp [isFirstBlock] at h₂
    · simp only [prev, Prod.mk.injEq, Option.some.injEq, Sum.inl.injEq, Fin.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      rfl
    · simp [isFirstBlock] at h₂
    · simp [isFirstBlock] at h₁
    · simp [isFirstBlock] at h₁
    · simp [isFirstBlock] at h₁
    · simp [isFirstBlock] at h₁
  have hpoint (S : Fin n → Seed) (v : ShakeIdx b n → KeccakState) :
      flag (¬Good (shakeSource b S v) v) ≤
        flag (¬Function.Injective S) + flag (¬Function.Injective v) +
        ∑ jf : {j : ShakeIdx b n // isFirstBlock j = true},
          ∑ js : {j : ShakeIdx b n // isFirstBlock j = false},
            flag (v (prev js) = shakeSource b S v jf.1) := by
    by_cases hgood : Good (shakeSource b S v) v
    · rw [flag_false (not_not.2 hgood)]; exact zero_le
    · rw [flag_true hgood]
      by_cases hS : Function.Injective S
      · by_cases hv : Function.Injective v
        · have hnotu : ¬Function.Injective (shakeSource b S v) := fun hu ↦ hgood ⟨hu, hv⟩
          have hex : ∃ j₁ j₂, j₁ ≠ j₂ ∧ shakeSource b S v j₁ = shakeSource b S v j₂ := by
            by_contra h
            push Not at h
            exact hnotu fun a b hab ↦ by_contra fun hne ↦ h a b hne hab
          obtain ⟨j₁, j₂, hne, heq⟩ := hex
          cases hf₁ : isFirstBlock j₁ <;> cases hf₂ : isFirstBlock j₂
          · exfalso
            have h1 := hprev_eq ⟨j₁, hf₁⟩ S v
            have h2 := hprev_eq ⟨j₂, hf₂⟩ S v
            rw [h1, h2] at heq
            have hp : (⟨j₁, hf₁⟩ : {j : ShakeIdx b n // isFirstBlock j = false}) = ⟨j₂, hf₂⟩ :=
              hprev_inj (hv heq)
            exact hne (congrArg Subtype.val hp)
          · have heq' : v (prev ⟨j₁, hf₁⟩) = shakeSource b S v j₂ := by
              rw [← hprev_eq ⟨j₁, hf₁⟩ S v, heq]
            refine (flag_true heq').symm.trans_le ?_
            refine le_trans ?_ le_add_self
            have h1 : flag (v (prev ⟨j₁, hf₁⟩) = shakeSource b S v j₂) ≤
                ∑ js : {j : ShakeIdx b n // isFirstBlock j = false},
                  flag (v (prev js) = shakeSource b S v j₂) :=
              Finset.single_le_sum
                (f := fun js : {j : ShakeIdx b n // isFirstBlock j = false} ↦
                  flag (v (prev js) = shakeSource b S v j₂))
                (fun _ _ ↦ zero_le) (Finset.mem_univ ⟨j₁, hf₁⟩)
            have h2 : (∑ js : {j : ShakeIdx b n // isFirstBlock j = false},
                  flag (v (prev js) = shakeSource b S v j₂)) ≤
                ∑ jf : {j : ShakeIdx b n // isFirstBlock j = true},
                  ∑ js : {j : ShakeIdx b n // isFirstBlock j = false},
                    flag (v (prev js) = shakeSource b S v jf.1) :=
              Finset.single_le_sum
                (f := fun jf : {j : ShakeIdx b n // isFirstBlock j = true} ↦
                  ∑ js : {j : ShakeIdx b n // isFirstBlock j = false},
                    flag (v (prev js) = shakeSource b S v jf.1))
                (fun _ _ ↦ zero_le) (Finset.mem_univ ⟨j₂, hf₂⟩)
            exact h1.trans h2
          · have heq' : v (prev ⟨j₂, hf₂⟩) = shakeSource b S v j₁ := by
              rw [← hprev_eq ⟨j₂, hf₂⟩ S v, heq.symm]
            refine (flag_true heq').symm.trans_le ?_
            refine le_trans ?_ le_add_self
            have h1 : flag (v (prev ⟨j₂, hf₂⟩) = shakeSource b S v j₁) ≤
                ∑ js : {j : ShakeIdx b n // isFirstBlock j = false},
                  flag (v (prev js) = shakeSource b S v j₁) :=
              Finset.single_le_sum
                (f := fun js : {j : ShakeIdx b n // isFirstBlock j = false} ↦
                  flag (v (prev js) = shakeSource b S v j₁))
                (fun _ _ ↦ zero_le) (Finset.mem_univ ⟨j₂, hf₂⟩)
            have h2 : (∑ js : {j : ShakeIdx b n // isFirstBlock j = false},
                  flag (v (prev js) = shakeSource b S v j₁)) ≤
                ∑ jf : {j : ShakeIdx b n // isFirstBlock j = true},
                  ∑ js : {j : ShakeIdx b n // isFirstBlock j = false},
                    flag (v (prev js) = shakeSource b S v jf.1) :=
              Finset.single_le_sum
                (f := fun jf : {j : ShakeIdx b n // isFirstBlock j = true} ↦
                  ∑ js : {j : ShakeIdx b n // isFirstBlock j = false},
                    flag (v (prev js) = shakeSource b S v jf.1))
                (fun _ _ ↦ zero_le) (Finset.mem_univ ⟨j₁, hf₁⟩)
            exact h1.trans h2
          · exact absurd (shakeSource_first_inj b hS v hf₁ hf₂ heq) hne
        · rw [flag_true hv]; exact le_add_self.trans le_self_add
      · rw [flag_true hS]; exact le_self_add.trans le_self_add
  have hcross (S : Fin n → Seed) (jf : {j : ShakeIdx b n // isFirstBlock j = true})
      (js : {j : ShakeIdx b n // isFirstBlock j = false}) :
      avg (fun v : ShakeIdx b n → KeccakState ↦ flag (v (prev js) = shakeSource b S v jf.1)) =
        (2 ^ 1600 : ℝ≥0∞)⁻¹ := by
    let : Fintype {j : ShakeIdx b n // j ≠ prev js} := Subtype.fintype _
    have hnot_none : prev js ≠ (jf.1.1, none) := by
      rcases js with ⟨⟨u, _ | (⟨e, ⟨_ | k, hk⟩⟩ | z)⟩, hjs⟩
      · simp [isFirstBlock] at hjs
      · simp [isFirstBlock] at hjs
      · intro h; simp [prev] at h
      · simp [isFirstBlock] at hjs
    let split : (ShakeIdx b n → KeccakState) ≃
        KeccakState × ({j : ShakeIdx b n // j ≠ prev js} → KeccakState) :=
      { toFun := fun v ↦ (v (prev js), fun j ↦ v j.1)
        invFun := fun p j ↦ if h : j = prev js then p.1 else p.2 ⟨j, h⟩
        left_inv := fun v ↦ funext fun j ↦ by dsimp only; split_ifs with h <;> simp [h]
        right_inv := fun ⟨a, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj]) }
    let targetVal (g : {j : ShakeIdx b n // j ≠ prev js} → KeccakState) : KeccakState :=
      match jf with
      | ⟨(u, none), _⟩ => firstBlock shakePadFirst (keysInput b (S u))
      | ⟨(u, some (Sum.inl (e, ⟨0, _⟩))), _⟩ =>
          firstBlock shakePadFirst
            (wotsPrfInput (keyP (rateEquiv (g ⟨(u, none), hnot_none.symm⟩)).1) (S u) e.val)
      | ⟨(_, some (Sum.inl (_, ⟨_ + 1, _⟩))), hjf⟩ => absurd hjf (by simp [isFirstBlock])
      | ⟨(u, some (Sum.inr z)), _⟩ =>
          firstBlock shakePadFirst
            (surrogateInput (keyP (rateEquiv (g ⟨(u, none), hnot_none.symm⟩)).1) (S u) (b.val + z.val))
    have hindep (a : KeccakState) (g : {j : ShakeIdx b n // j ≠ prev js} → KeccakState) :
        shakeSource b S (split.symm (a, g)) jf.1 = targetVal g := by
      rcases jf with ⟨⟨u, _ | (⟨e, ⟨_ | k, hk⟩⟩ | z)⟩, hjf⟩
      · rfl
      · change firstBlock shakePadFirst
          (wotsPrfInput (keyP (rateEquiv (if h : (u, none) = prev js then a else g ⟨(u, none), h⟩)).1) (S u) e.val) = _
        have hne : (u, none) ≠ prev js := hnot_none.symm
        simp only [hne, ↓reduceDIte]
        rfl
      · simp [isFirstBlock] at hjf
      · change firstBlock shakePadFirst
          (surrogateInput (keyP (rateEquiv (if h : (u, none) = prev js then a else g ⟨(u, none), h⟩)).1) (S u) (b.val + z.val)) = _
        have hne : (u, none) ≠ prev js := hnot_none.symm
        simp only [hne, ↓reduceDIte]
        rfl
    rw [← avg_equiv split.symm, avg_prod, avg_comm]
    have hinner (g : {j : ShakeIdx b n // j ≠ prev js} → KeccakState) :
        avg (fun a : KeccakState ↦
          flag (split.symm (a, g) (prev js) = shakeSource b S (split.symm (a, g)) jf.1)) =
        (2 ^ 1600 : ℝ≥0∞)⁻¹ := by
      have hcongr (a : KeccakState) :
          flag (split.symm (a, g) (prev js) = shakeSource b S (split.symm (a, g)) jf.1) =
            flag (a = targetVal g) := by
        have h1 : split.symm (a, g) (prev js) = a := by simp [split]
        rw [h1, hindep a g]
      rw [avg_congr hcongr, avg_eq_val (targetVal g), card_keccakState, Nat.cast_pow, Nat.cast_ofNat]
    rw [avg_congr hinner, avg_const]
  calc avg (fun S : Fin n → Seed ↦ avg fun v : ShakeIdx b n → KeccakState ↦
        flag (¬Good (shakeSource b S v) v))
      ≤ avg (fun S ↦ avg fun v ↦
          flag (¬Function.Injective S) + flag (¬Function.Injective v) +
          ∑ jf : {j : ShakeIdx b n // isFirstBlock j = true},
            ∑ js : {j : ShakeIdx b n // isFirstBlock j = false},
              flag (v (prev js) = shakeSource b S v jf.1)) :=
        avg_mono fun S ↦ avg_mono fun v ↦ hpoint S v
    _ = avg (fun S : Fin n → Seed ↦ flag (¬Function.Injective S)) +
        avg (fun v : ShakeIdx b n → KeccakState ↦ flag (¬Function.Injective v)) +
        (Fintype.card {j : ShakeIdx b n // isFirstBlock j = true} *
          Fintype.card {j : ShakeIdx b n // isFirstBlock j = false} : ℕ) *
          (2 ^ 1600 : ℝ≥0∞)⁻¹ := by
        have hinner (S : Fin n → Seed) :
            avg (fun v : ShakeIdx b n → KeccakState ↦
              flag (¬Function.Injective S) + flag (¬Function.Injective v) +
              ∑ jf : {j : ShakeIdx b n // isFirstBlock j = true},
                ∑ js : {j : ShakeIdx b n // isFirstBlock j = false},
                  flag (v (prev js) = shakeSource b S v jf.1)) =
            flag (¬Function.Injective S) +
              avg (fun v : ShakeIdx b n → KeccakState ↦ flag (¬Function.Injective v)) +
              (Fintype.card {j : ShakeIdx b n // isFirstBlock j = true} *
                Fintype.card {j : ShakeIdx b n // isFirstBlock j = false} : ℕ) *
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
        have hv := avg_not_injective_pairs (S := KeccakState) (Fintype.card (ShakeIdx b n))
        have hv' : avg (fun v : ShakeIdx b n → KeccakState ↦ flag (¬Function.Injective v)) ≤
            ((n * (1 + 12 * 2 ^ H)).choose 2 : ℝ≥0∞) * (2 ^ 1600 : ℝ≥0∞)⁻¹ := by
          let eFin := Equiv.arrowCongr (Fintype.equivFin (ShakeIdx b n)).symm (Equiv.refl KeccakState)
          rw [← avg_equiv eFin]
          have heq (f : Fin (Fintype.card (ShakeIdx b n)) → KeccakState) :
              flag (¬Function.Injective (eFin f)) = flag (¬Function.Injective f) := by
            congr 1; apply propext; constructor <;> intro h hinj
            · exact h (hinj.comp (Fintype.equivFin _).injective)
            · exact h (fun a b hab ↦ (Fintype.equivFin _).symm.injective
                (hinj (by simpa [eFin] using hab)))
          rw [avg_congr heq]
          rw [card_keccakState, Nat.cast_pow, Nat.cast_ofNat] at hv
          exact hv.trans (mul_le_mul_left (Nat.cast_le.mpr (Nat.choose_le_choose 2 (card_shakeIdx_le b n))) _)
        have hcf : Fintype.card {j : ShakeIdx b n // isFirstBlock j = true} ≤
            Fintype.card (ShakeIdx b n) := Fintype.card_subtype_le _
        have hcs : Fintype.card {j : ShakeIdx b n // isFirstBlock j = false} ≤
            Fintype.card (ShakeIdx b n) := Fintype.card_subtype_le _
        have hprod : Fintype.card {j : ShakeIdx b n // isFirstBlock j = true} *
            Fintype.card {j : ShakeIdx b n // isFirstBlock j = false} ≤
            (n * (1 + 12 * 2 ^ H)) ^ 2 := by
          rw [pow_two]
          exact Nat.mul_le_mul (hcf.trans (card_shakeIdx_le b n)) (hcs.trans (card_shakeIdx_le b n))
        rw [add_assoc]
        refine add_le_add hS ?_
        rw [Nat.cast_add, add_mul]
        refine add_le_add hv' ?_
        exact mul_le_mul_left (Nat.cast_le.mpr hprod) _

private theorem reassemble_snd {J A B : Type} (e : KeccakState ≃ A × B)
    (r : J → A) (z : J → B) (j : J) : (e (reassemble e r z j)).2 = z j := by
  rw [reassemble, Equiv.apply_symm_apply]

theorem shakeSource_support (b : Fin (H + 1)) {n : ℕ} (r : ShakeIdx b n → Rate)
    (π : Equiv.Perm KeccakState) (t : BasisQuery) :
    avg (fun θ : (Fin n → Seed) × (ShakeIdx b n → Cap) ↦
      flag (basisAnswer π t ≠ basisAnswer (swapAt rateEquiv (shakeSource b) r π θ) t)) ≤
      shakeSupportBound n := by
  have hcard_cast : (Fintype.card (ShakeIdx b n) : ℝ≥0∞) ≤ (n * (1 + 12 * 2 ^ H) : ℝ≥0∞) := by
    have h := Nat.cast_le (α := ℝ≥0∞).mpr (card_shakeIdx_le b n)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using h
  have hhit_u (x : KeccakState) :
      avg (fun θ : (Fin n → Seed) × (ShakeIdx b n → Cap) ↦
        flag (∃ j, shakeSource b θ.1 (reassemble rateEquiv r θ.2) j = x)) ≤
        (n : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
          (n * (1 + 12 * 2 ^ H) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ := by
    have hpt (θ : (Fin n → Seed) × (ShakeIdx b n → Cap)) :
        flag (∃ j, shakeSource b θ.1 (reassemble rateEquiv r θ.2) j = x) ≤
          flag (∃ u : Fin n, θ.1 u = sliceSeed x 42) +
          flag (∃ j : ShakeIdx b n, θ.2 j = (rateEquiv x).2) := by
      by_cases hex : ∃ j, shakeSource b θ.1 (reassemble rateEquiv r θ.2) j = x
      · rw [flag_true hex]
        obtain ⟨j, hj⟩ := hex
        rcases j with ⟨u, _ | (⟨e, ⟨_ | k, hk⟩⟩ | z)⟩
        · have hu : θ.1 u = sliceSeed x 42 := by
            rw [← hj]; exact (sliceSeed_keysInput b (θ.1 u)).symm
          rw [flag_true ⟨u, hu⟩]; exact le_self_add
        · have hu : θ.1 u = sliceSeed x 42 := by
            rw [← hj]; exact (sliceSeed_wotsPrfInput _ (θ.1 u) e.val).symm
          rw [flag_true ⟨u, hu⟩]; exact le_self_add
        · have hc : θ.2 (u, some (Sum.inl (e, ⟨k, by omega⟩))) = (rateEquiv x).2 := by
            rw [← hj]; exact (reassemble_snd rateEquiv r θ.2 (u, some (Sum.inl (e, ⟨k, by omega⟩)))).symm
          have hfl : flag (∃ j : ShakeIdx b n, θ.2 j = (rateEquiv x).2) = 1 :=
            flag_true ⟨(u, some (Sum.inl (e, ⟨k, by omega⟩))), hc⟩
          rw [hfl]; exact le_add_self
        · have hu : θ.1 u = sliceSeed x 42 := by
            rw [← hj]; exact (sliceSeed_surrogateInput _ (θ.1 u) (b.val + z.val)).symm
          rw [flag_true ⟨u, hu⟩]; exact le_self_add
      · rw [flag_false hex]; exact zero_le
    calc avg (fun θ : (Fin n → Seed) × (ShakeIdx b n → Cap) ↦
          flag (∃ j, shakeSource b θ.1 (reassemble rateEquiv r θ.2) j = x))
        ≤ avg (fun θ : (Fin n → Seed) × (ShakeIdx b n → Cap) ↦
            flag (∃ u : Fin n, θ.1 u = sliceSeed x 42) +
            flag (∃ j : ShakeIdx b n, θ.2 j = (rateEquiv x).2)) := avg_mono hpt
      _ = avg (fun S : Fin n → Seed ↦ flag (∃ u : Fin n, S u = sliceSeed x 42)) +
          avg (fun z : ShakeIdx b n → Cap ↦ flag (∃ j : ShakeIdx b n, z j = (rateEquiv x).2)) := by
          rw [avg_add, avg_fst (fun S : Fin n → Seed ↦ flag (∃ u : Fin n, S u = sliceSeed x 42)),
            avg_snd (fun z : ShakeIdx b n → Cap ↦ flag (∃ j : ShakeIdx b n, z j = (rateEquiv x).2))]
      _ ≤ (n : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
          (n * (1 + 12 * 2 ^ H) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ := by
          refine add_le_add ?_ ?_
          · have h := avg_exists_fun_apply_eq (ι := Fin n) (sliceSeed x 42)
            rw [Fintype.card_fin, card_seed, Nat.cast_pow, Nat.cast_ofNat] at h
            exact h
          · have h := avg_exists_fun_apply_eq (ι := ShakeIdx b n) (rateEquiv x).2
            rw [card_cap, Nat.cast_pow, Nat.cast_ofNat] at h
            exact h.trans (mul_le_mul_left hcard_cast _)
  have hhit_v (y : KeccakState) :
      avg (fun θ : (Fin n → Seed) × (ShakeIdx b n → Cap) ↦
        flag (∃ j, reassemble rateEquiv r θ.2 j = y)) ≤
        (n * (1 + 12 * 2 ^ H) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ := by
    calc avg (fun θ : (Fin n → Seed) × (ShakeIdx b n → Cap) ↦
          flag (∃ j, reassemble rateEquiv r θ.2 j = y))
        ≤ avg (fun θ : (Fin n → Seed) × (ShakeIdx b n → Cap) ↦
            flag (∃ j : ShakeIdx b n, θ.2 j = (rateEquiv y).2)) := avg_mono fun θ ↦ by
          by_cases hex : ∃ j, reassemble rateEquiv r θ.2 j = y
          · obtain ⟨j, hj⟩ := hex
            rw [flag_true ⟨j, hj⟩, flag_true ⟨j, by rw [← hj]; exact (reassemble_snd rateEquiv r θ.2 j).symm⟩]
          · rw [flag_false hex]; exact zero_le
      _ = avg (fun z : ShakeIdx b n → Cap ↦ flag (∃ j : ShakeIdx b n, z j = (rateEquiv y).2)) :=
          avg_snd (fun z : ShakeIdx b n → Cap ↦ flag (∃ j : ShakeIdx b n, z j = (rateEquiv y).2))
      _ ≤ (n * (1 + 12 * 2 ^ H) : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ := by
          have h := avg_exists_fun_apply_eq (ι := ShakeIdx b n) (rateEquiv y).2
          rw [card_cap, Nat.cast_pow, Nat.cast_ofNat] at h
          exact h.trans (mul_le_mul_left hcard_cast _)
  have hcomb (t' : BasisQuery) (x y : KeccakState)
      (himp : ∀ θ, basisAnswer π t' ≠ basisAnswer (swapAt rateEquiv (shakeSource b) r π θ) t' →
        (∃ j, shakeSource b θ.1 (reassemble rateEquiv r θ.2) j = x) ∨
        (∃ j, reassemble rateEquiv r θ.2 j = y)) :
      avg (fun θ ↦ flag (basisAnswer π t' ≠ basisAnswer (swapAt rateEquiv (shakeSource b) r π θ) t')) ≤
        shakeSupportBound n := by
    calc avg (fun θ ↦ flag (basisAnswer π t' ≠ basisAnswer (swapAt rateEquiv (shakeSource b) r π θ) t'))
        ≤ avg (fun θ ↦ flag (∃ j, shakeSource b θ.1 (reassemble rateEquiv r θ.2) j = x) +
            flag (∃ j, reassemble rateEquiv r θ.2 j = y)) := avg_mono fun θ ↦ by
          by_cases hne : basisAnswer π t' ≠ basisAnswer (swapAt rateEquiv (shakeSource b) r π θ) t'
          · rw [flag_true hne]
            rcases himp θ hne with h1 | h2
            · rw [flag_true h1]; exact le_self_add
            · rw [flag_true h2]; exact le_add_self
          · rw [flag_false hne]; exact zero_le
      _ = avg (fun θ : (Fin n → Seed) × (ShakeIdx b n → Cap) ↦
            flag (∃ j, shakeSource b θ.1 (reassemble rateEquiv r θ.2) j = x)) +
          avg (fun θ : (Fin n → Seed) × (ShakeIdx b n → Cap) ↦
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
  · exact hcomb (false, x) x (π x) fun θ hne ↦ swapAt_forward rateEquiv (shakeSource b) r π θ x hne
  · exact hcomb (true, x) (π.symm x) x fun θ hne ↦ swapAt_inverse rateEquiv (shakeSource b) r π θ x hne

/-- `midHonest b` depends only on `starts` at leaf indices `< 2^b` and `surr` at levels `≥ b`. -/
private theorem midHonest_congr_active (b : Fin (H + 1)) {n : ℕ} (k₁ k₂ : MidKey n)
    (hP : k₁.1 = k₂.1) (hprf : k₁.2.1 = k₂.2.1)
    (hstarts : ∀ (u : Fin n) (e : Idx), e.val < 2 ^ b.val → k₁.2.2.1 u e = k₂.2.2.1 u e)
    (hsurr : ∀ (u : Fin n) (z : Fin H), b.val ≤ z.val → k₁.2.2.2 u z = k₂.2.2.2 u z)
    (π : Equiv.Perm KeccakState) :
    midHonest b n k₁ π = midHonest b n k₂ π := by
  have htree (u : Fin n) :
      treeFromStarts b (k₂.1 u).toList (k₁.2.2.1 u) (k₁.2.2.2 u) =
      treeFromStarts b (k₂.1 u).toList (k₂.2.2.1 u) (k₂.2.2.2 u) := by
    unfold treeFromStarts
    have hleaves : ((List.finRange (2 ^ b.val)).mapM fun e ↦
        wotsPkFromStarts (k₂.1 u).toList (k₁.2.2.1 u (prunedIdx b e)) e.val) =
      ((List.finRange (2 ^ b.val)).mapM fun e ↦
        wotsPkFromStarts (k₂.1 u).toList (k₂.2.2.1 u (prunedIdx b e)) e.val) := by
      congr 1; funext e
      rw [hstarts u (prunedIdx b e) e.isLt]
    have hspine : ∀ (k z : ℕ) (top : Bytes), b.val ≤ z →
        spineFromSurr (k₂.1 u).toList (k₁.2.2.2 u) z top k =
        spineFromSurr (k₂.1 u).toList (k₂.2.2.2 u) z top k := by
      intro k
      induction k with
      | zero => intro _ _ _; rfl
      | succ k ih =>
          intro z top hbz
          unfold spineFromSurr
          have hs : (if h : z < H then (k₁.2.2.2 u ⟨z, h⟩).toList else List.replicate N 0) =
              (if h : z < H then (k₂.2.2.2 u ⟨z, h⟩).toList else List.replicate N 0) := by
            split_ifs with hz
            · rw [hsurr u ⟨z, hz⟩ hbz]
            · rfl
          simp only [hs]
          congr 1; funext up
          rw [ih (z + 1) up (by omega)]
    rw [hleaves]
    congr 1; funext leaves; congr 1; funext kept
    rw [hspine (H - b.val) b.val _ le_rfl]
  have hpath (u : Fin n) (upper : List (List Bytes)) (e : Idx) (he : e.val < 2 ^ b.val) :
      pathFromStarts b (k₂.1 u).toList upper (k₁.2.2.1 u) e.val =
      pathFromStarts b (k₂.1 u).toList upper (k₂.2.2.1 u) e.val := by
    unfold pathFromStarts
    dsimp only
    set c := min CACHED b.val
    have hcb : c ≤ b.val := min_le_right _ _
    have hmap : ∀ l : List ℕ, (∀ j ∈ l, e.val / 2 ^ c * 2 ^ c + j < 2 ^ b.val) →
        (l.mapM fun j ↦
          if h : e.val / 2 ^ c * 2 ^ c + j < 2 ^ H then
            wotsPkFromStarts (k₂.1 u).toList (k₁.2.2.1 u ⟨e.val / 2 ^ c * 2 ^ c + j, h⟩)
              (e.val / 2 ^ c * 2 ^ c + j)
          else pure (List.replicate N 0)) =
        (l.mapM fun j ↦
          if h : e.val / 2 ^ c * 2 ^ c + j < 2 ^ H then
            wotsPkFromStarts (k₂.1 u).toList (k₂.2.2.1 u ⟨e.val / 2 ^ c * 2 ^ c + j, h⟩)
              (e.val / 2 ^ c * 2 ^ c + j)
          else pure (List.replicate N 0)) := fun l ↦ by
      induction l with
      | nil => intro _; rfl
      | cons j rest ih =>
          intro hlt
          simp only [List.mapM_cons]
          have hj := hlt j List.mem_cons_self
          have h2b : 2 ^ b.val ≤ 2 ^ H := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ b.isLt)
          have hjH : e.val / 2 ^ c * 2 ^ c + j < 2 ^ H := lt_of_lt_of_le hj h2b
          simp only [hjH, ↓reduceDIte, hstarts u ⟨e.val / 2 ^ c * 2 ^ c + j, hjH⟩ hj]
          rw [ih fun j' hj' ↦ hlt j' (List.mem_cons_of_mem _ hj')]
    have hl := hmap (List.range (2 ^ c)) fun j hj ↦ by
      rw [List.mem_range] at hj
      have hdiv : 2 ^ b.val = 2 ^ (b.val - c) * 2 ^ c := by
        rw [← pow_add, Nat.sub_add_cancel hcb]
      have hq : e.val / 2 ^ c < 2 ^ (b.val - c) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact hdiv ▸ he
      have hq1 : e.val / 2 ^ c + 1 ≤ 2 ^ (b.val - c) := hq
      calc e.val / 2 ^ c * 2 ^ c + j
          < e.val / 2 ^ c * 2 ^ c + 2 ^ c := Nat.add_lt_add_left hj _
        _ = (e.val / 2 ^ c + 1) * 2 ^ c := by ring
        _ ≤ 2 ^ (b.val - c) * 2 ^ c := Nat.mul_le_mul_right _ hq1
        _ = 2 ^ b.val := hdiv.symm
    rw [hl]
  refine honest_ext ?_ ?_ ?_
  · funext u; simp only [midHonest, htree u, hP]
  · funext u ⟨e, m⟩
    simp only [midHonest, htree u, hP, hprf]
    unfold midSign
    split_ifs with hge
    · rfl
    · have hlt : e.val < 2 ^ b.val := Nat.lt_of_not_le hge
      rw [hstarts u e hlt, hpath u _ e hlt]
  · funext u m sig; simp only [midHonest, htree u, hP]

/-- Reindex uniform `r : ShakeIdx b n → Rate` into uniform `MidKey n` for any function `f` that
depends only on `(P, prf, starts|_{< 2^b}, surr|_{≥ b})`. -/
theorem avg_extractMid (b : Fin (H + 1)) {n : ℕ} (f : MidKey n → ℝ≥0∞)
    (hf : ∀ k₁ k₂ : MidKey n, k₁.1 = k₂.1 → k₁.2.1 = k₂.2.1 →
      (∀ u e, e.val < 2 ^ b.val → k₁.2.2.1 u e = k₂.2.2.1 u e) →
      (∀ u z, b.val ≤ z.val → k₁.2.2.2 u z = k₂.2.2.2 u z) → f k₁ = f k₂) :
    (avg fun r : ShakeIdx b n → Rate ↦ f (extractMid b r)) = avg f := by
  let ActiveKey :=
    (Fin n → Word) × (Fin n → Seed) × (Fin n → Fin (2 ^ b.val) → Fin V → Word) ×
      (Fin n → Fin (H - b.val) → Word)
  let InactiveKey :=
    (Fin n → {e : Idx // 2 ^ b.val ≤ e.val} → Fin V → Word) ×
      (Fin n → {z : Fin H // z.val < b.val} → Word)
  let split1 : (ShakeIdx b n → Rate) ≃
      (Fin n → Rate) × (Fin n → Fin (2 ^ b.val) → Fin 12 → Rate) × (Fin n → Fin (H - b.val) → Rate) :=
    { toFun := fun r ↦
        (fun u ↦ r (u, none), fun u e k ↦ r (u, some (Sum.inl (e, k))),
         fun u z ↦ r (u, some (Sum.inr z)))
      invFun := fun p j ↦ match j with
        | (u, none) => p.1 u
        | (u, some (Sum.inl (e, k))) => p.2.1 u e k
        | (u, some (Sum.inr z)) => p.2.2 u z
      left_inv := fun r ↦ funext fun ⟨u, o⟩ ↦ by rcases o with _ | (⟨e, k⟩ | z) <;> rfl
      right_inv := fun ⟨a, b', c⟩ ↦ rfl }
  let splitK : (Fin n → Rate) ≃ ((Fin n → Word) × (Fin n → Seed)) × (Fin n → Vector UInt8 84) :=
    (Equiv.piCongrRight fun _ ↦ keyRateEquiv).trans
      ((Equiv.arrowProdEquivProdArrow _ _ _).trans
        ((Equiv.arrowProdEquivProdArrow _ _ _).prodCongr (Equiv.refl _)))
  let splitW : (Fin n → Fin (2 ^ b.val) → Fin 12 → Rate) ≃
      (Fin n → Fin (2 ^ b.val) → Fin V → Word) × (Fin n → Fin (2 ^ b.val) → Vector UInt8 32) :=
    (Equiv.piCongrRight fun _ ↦ (Equiv.piCongrRight fun _ ↦ wotsRatesEquiv).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)
  let splitS : (Fin n → Fin (H - b.val) → Rate) ≃
      (Fin n → Fin (H - b.val) → Word) × (Fin n → Fin (H - b.val) → Vector UInt8 116) :=
    (Equiv.piCongrRight fun _ ↦ (Equiv.piCongrRight fun _ ↦ splitVec 20 116).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)
  let totalEquiv : (ShakeIdx b n → Rate) ≃
      ActiveKey × ((Fin n → Vector UInt8 84) × (Fin n → Fin (2 ^ b.val) → Vector UInt8 32) ×
        (Fin n → Fin (H - b.val) → Vector UInt8 116)) :=
    split1.trans ((splitK.prodCongr (splitW.prodCongr splitS)).trans
      { toFun := fun ⟨⟨⟨P, prf⟩, zK⟩, ⟨⟨st, zW⟩, ⟨su, zS⟩⟩⟩ ↦ ((P, prf, st, su), (zK, zW, zS))
        invFun := fun ⟨⟨P, prf, st, su⟩, ⟨zK, zW, zS⟩⟩ ↦ (((P, prf), zK), ((st, zW), (su, zS)))
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _⟩⟩ ↦ rfl })
  let padActive (ak : ActiveKey) : MidKey n :=
    (ak.1, ak.2.1,
      fun u e ↦ if h : e.val < 2 ^ b.val then ak.2.2.1 u ⟨e.val, h⟩ else fun _ ↦ Vector.replicate N 0,
      fun u z ↦ if h : b.val ≤ z.val then ak.2.2.2 u ⟨z.val - b.val, by omega⟩ else Vector.replicate N 0)
  have hL : (avg fun r : ShakeIdx b n → Rate ↦ f (extractMid b r)) = avg (fun ak : ActiveKey ↦ f (padActive ak)) := by
    have hcomp (r : ShakeIdx b n → Rate) : extractMid b r = padActive (totalEquiv r).1 := rfl
    rw [avg_congr fun r ↦ congrArg f (hcomp r), ← avg_equiv totalEquiv.symm, avg_prod]
    exact avg_congr fun ak ↦ by
      rw [avg_congr fun z ↦ by rw [Equiv.apply_symm_apply]]
      exact avg_const (f (padActive ak))
  let splitMid : MidKey n ≃ ActiveKey × InactiveKey :=
    { toFun := fun ⟨P, prf, st, su⟩ ↦
        ((P, prf, fun u e ↦ st u (prunedIdx b e),
          fun u z ↦ su u ⟨b.val + z.val, by have := z.isLt; omega⟩),
         (fun u e ↦ st u e.1, fun u z ↦ su u z.1))
      invFun := fun ⟨⟨P, prf, stA, suA⟩, ⟨stI, suI⟩⟩ ↦
        (P, prf,
          fun u e ↦ if h : e.val < 2 ^ b.val then stA u ⟨e.val, h⟩ else stI u ⟨e, Nat.not_lt.mp h⟩,
          fun u z ↦ if h : b.val ≤ z.val then suA u ⟨z.val - b.val, by omega⟩
                    else suI u ⟨z, Nat.not_le.mp h⟩)
      left_inv := fun ⟨P, prf, st, su⟩ ↦ by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
        · funext u e; dsimp only; split_ifs with h
          · rfl
          · rfl
        · funext u z; dsimp only; split_ifs with h
          · congr 1; apply Fin.ext; dsimp only; omega
          · rfl
      right_inv := fun ⟨⟨P, prf, stA, suA⟩, ⟨stI, suI⟩⟩ ↦ by
        refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))) (Prod.ext ?_ ?_)
        · funext u e; dsimp only [prunedIdx]; simp [e.isLt]
        · funext u z; dsimp only; simp
        · funext u ⟨e, he⟩; dsimp only; simp [Nat.not_lt.mpr he]
        · funext u ⟨z, hz⟩; dsimp only; simp [Nat.not_le.mpr hz] }
  have hR : avg f = avg (fun ak : ActiveKey ↦ f (padActive ak)) := by
    rw [← avg_equiv splitMid.symm, avg_prod]
    refine avg_congr fun ⟨P, prf, stA, suA⟩ ↦ ?_
    have hcongr (ik : InactiveKey) :
        f (splitMid.symm ((P, prf, stA, suA), ik)) = f (padActive (P, prf, stA, suA)) := by
      rcases ik with ⟨stI, suI⟩
      exact hf (splitMid.symm ((P, prf, stA, suA), (stI, suI)))
        (padActive (P, prf, stA, suA)) rfl rfl
        (fun u e he ↦ by simp [splitMid, padActive, he])
        (fun u z hz ↦ by simp [splitMid, padActive, hz])
    rw [avg_congr hcongr, avg_const]
  exact hL.trans hR.symm

/-- **Hop 1 (`SHAKE256` decoupling)** at pruning `b`: replaces coupled `permHonest b` by uniform
`MidKey n` and independent `π`. -/
theorem hop1_shake (b : Fin (H + 1)) {n m q s : ℕ} {a : Adversary (Rpm m) n} (ha : Bounded a q s) :
    rpmWin b n m a ^ (2⁻¹ : ℝ) ≤
      (avg fun k : MidKey n ↦ avg fun π ↦
        winOf (unitaryOracle (rpmPAct m π)) (midHonest b n k π) a) ^ (2⁻¹ : ℝ) +
      switchCost m q s (n * treeCalls) signCalls verifyCalls (shakeSupportBound n) +
      (shakeCollBound n) ^ (2⁻¹ : ℝ) := by
  have h := Compare.reprogram (e := rateEquiv) (u := shakeSource b)
    (f := fun S π ↦ permHonest b n (π, S)) (g := fun r π ↦ midHonest b n (extractMid b r) π) ha
    (fun S ↦ shakeSource_uniqueFit b S)
    (fun S v π hfit ↦ shakeSource_agree b S v π hfit)
    (shakeSource_collision b)
    (fun r π t ↦ shakeSource_support b r π t)
    (fun r π ↦ midHistories b (extractMid b r) π)
  rw [avg_extractMid b (fun k ↦ avg fun π ↦ winOf (unitaryOracle (rpmPAct m π)) (midHonest b n k π) a)
    (fun k₁ k₂ hP hprf hst hsu ↦ avg_congr fun π ↦ by
      rw [midHonest_congr_active b k₁ k₂ hP hprf hst hsu π])] at h
  have hrpm : rpmWin b n m a =
      avg (fun S : Fin n → Seed ↦ avg fun π ↦
        winOf (unitaryOracle (rpmPAct m π)) (permHonest b n (π, S)) a) := by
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

theorem prfSource_agree (b : Fin (H + 1)) {n : ℕ} (P : Fin n → Word)
    (starts : Fin n → Idx → Fin V → Word) (surr : Fin n → Fin H → Word)
    (prf : Fin n → Seed) (v : PrfIdx n → KeccakState) (π : Equiv.Perm KeccakState)
    (hfit : Fits (prfSource P prf v) v π) :
    midHonest b n (P, prf, starts, surr) π =
      detachedHonest b n (P, starts, surr, curryR0 (project headEquiv v)) π := by
  refine honest_ext rfl ?_ rfl
  funext u ⟨e, m⟩
  simp only [midHonest, detachedHonest]
  unfold midSign detachedSign
  split_ifs with hge
  · rfl
  · simp only [Spec.runFixed_bind]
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

/-- **Hop 2 (`PRF` decoupling)** at pruning `b`: replaces `midHonest b` by uniform `DetachedKey n`
and independent `π`. -/
theorem hop2_prf (b : Fin (H + 1)) {n m q s : ℕ} {a : Adversary (Rpm m) n} (ha : Bounded a q s) :
    (avg fun k : MidKey n ↦ avg fun π ↦
        winOf (unitaryOracle (rpmPAct m π)) (midHonest b n k π) a) ^ (2⁻¹ : ℝ) ≤
      (avg fun k : DetachedKey n ↦ avg fun π ↦
        winOf (unitaryOracle (rpmPAct m π)) (detachedHonest b n k π) a) ^ (2⁻¹ : ℝ) +
      switchCost m q s (n * treeCalls) signCalls verifyCalls (prfSupportBound n) +
      (prfCollBound n) ^ (2⁻¹ : ℝ) := by
  let reMid : MidKey n ≃
      ((Fin n → Word) × (Fin n → Idx → Fin V → Word) × (Fin n → Fin H → Word)) × (Fin n → Seed) :=
    { toFun := fun ⟨P, prf, starts, surr⟩ ↦ ((P, starts, surr), prf)
      invFun := fun ⟨⟨P, starts, surr⟩, prf⟩ ↦ (P, prf, starts, surr)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
  let reDet : DetachedKey n ≃
      ((Fin n → Word) × (Fin n → Idx → Fin V → Word) × (Fin n → Fin H → Word)) × (PrfIdx n → Word) :=
    { toFun := fun ⟨P, starts, surr, R0⟩ ↦ ((P, starts, surr), fun ⟨u, e, m⟩ ↦ R0 u e m)
      invFun := fun ⟨⟨P, starts, surr⟩, r⟩ ↦ (P, starts, surr, curryR0 r)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
  have hL : (avg fun k : MidKey n ↦ avg fun π ↦
        winOf (unitaryOracle (rpmPAct m π)) (midHonest b n k π) a) =
      avg fun ps : (Fin n → Word) × (Fin n → Idx → Fin V → Word) × (Fin n → Fin H → Word) ↦
        avg fun prf : Fin n → Seed ↦ avg fun π ↦
          winOf (unitaryOracle (rpmPAct m π)) (midHonest b n (ps.1, prf, ps.2.1, ps.2.2) π) a := by
    rw [← avg_equiv reMid.symm]
    exact avg_prod (fun x :
        ((Fin n → Word) × (Fin n → Idx → Fin V → Word) × (Fin n → Fin H → Word)) × (Fin n → Seed) ↦
      avg fun π ↦ winOf (unitaryOracle (rpmPAct m π)) (midHonest b n (reMid.symm x) π) a)
  have hR : (avg fun k : DetachedKey n ↦ avg fun π ↦
        winOf (unitaryOracle (rpmPAct m π)) (detachedHonest b n k π) a) =
      avg fun ps : (Fin n → Word) × (Fin n → Idx → Fin V → Word) × (Fin n → Fin H → Word) ↦
        avg fun r : PrfIdx n → Word ↦ avg fun π ↦
          winOf (unitaryOracle (rpmPAct m π)) (detachedHonest b n (ps.1, ps.2.1, ps.2.2, curryR0 r) π) a := by
    rw [← avg_equiv reDet.symm]
    exact avg_prod (fun x :
        ((Fin n → Word) × (Fin n → Idx → Fin V → Word) × (Fin n → Fin H → Word)) × (PrfIdx n → Word) ↦
      avg fun π ↦ winOf (unitaryOracle (rpmPAct m π)) (detachedHonest b n (reDet.symm x) π) a)
  rw [hL, hR, add_assoc]
  refine avg_shift _ _ _ fun ⟨P, starts, surr⟩ ↦ ?_
  rw [← add_assoc]
  exact Compare.reprogram (e := headEquiv) (u := prfSource P)
    (f := fun prf π ↦ midHonest b n (P, prf, starts, surr) π)
    (g := fun r π ↦ detachedHonest b n (P, starts, surr, curryR0 r) π) ha
    (fun prf ↦ prfSource_uniqueFit P prf)
    (fun prf v π hfit ↦ prfSource_agree b P starts surr prf v π hfit)
    (prfSource_collision P)
    (fun r π t ↦ prfSource_support P r π t)
    (fun r π ↦ detachedHistories b (P, starts, surr, curryR0 r) π)

/-! ## Combined P1 decoupling theorem -/

/-- Detached winning probability restricted to `GoodP P` at pruning `b`. -/
noncomputable def detachedWinGood (b : Fin (H + 1)) (n m : ℕ) (a : Adversary (Rpm m) n) : ℝ≥0∞ :=
  avg fun w : DetachedWorld n ↦
    flag (GoodP w.2.1) * winOf (unitaryOracle (rpmPAct m w.1)) (detachedHonest b n w.2 w.1) a

/-- Total amplitude loss of P1 (`SHAKE256` decoupling + `PRF` decoupling + `GoodP` conditioning). -/
noncomputable def p1Loss (n m q s : ℕ) : ℝ≥0∞ :=
  switchCost m q s (n * treeCalls) signCalls verifyCalls (shakeSupportBound n) +
    (shakeCollBound n) ^ (2⁻¹ : ℝ) +
  switchCost m q s (n * treeCalls) signCalls verifyCalls (prfSupportBound n) +
    (prfCollBound n) ^ (2⁻¹ : ℝ) +
  ((n.choose 2 : ℝ≥0∞) * (2 ^ 160 : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ)

/-- **P1 Decoupling Theorem** at pruning `b`: bounds the coupled RPM winning amplitude by the
detached `GoodP` winning amplitude plus `p1Loss n m q s`. -/
theorem rpmWin_le_detached (b : Fin (H + 1)) {n m q s : ℕ} {a : Adversary (Rpm m) n}
    (ha : Bounded a q s) :
    rpmWin b n m a ^ (2⁻¹ : ℝ) ≤ detachedWinGood b n m a ^ (2⁻¹ : ℝ) + p1Loss n m q s := by
  have hgood :
      (avg fun k : DetachedKey n ↦ avg fun π ↦
        winOf (unitaryOracle (rpmPAct m π)) (detachedHonest b n k π) a) ^ (2⁻¹ : ℝ) ≤
      detachedWinGood b n m a ^ (2⁻¹ : ℝ) +
        ((n.choose 2 : ℝ≥0∞) * (2 ^ 160 : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ) := by
    have hsplit : (avg fun k : DetachedKey n ↦ avg fun π ↦
          winOf (unitaryOracle (rpmPAct m π)) (detachedHonest b n k π) a) ≤
        detachedWinGood b n m a + avg (fun P : Fin n → Word ↦ flag (¬GoodP P)) := by
      have hdw : detachedWinGood b n m a =
          avg fun k : DetachedKey n ↦ avg fun π ↦
            flag (GoodP k.1) * winOf (unitaryOracle (rpmPAct m π)) (detachedHonest b n k π) a := by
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
  calc rpmWin b n m a ^ (2⁻¹ : ℝ)
      ≤ (avg fun k : MidKey n ↦ avg fun π ↦
          winOf (unitaryOracle (rpmPAct m π)) (midHonest b n k π) a) ^ (2⁻¹ : ℝ) +
        switchCost m q s (n * treeCalls) signCalls verifyCalls (shakeSupportBound n) +
        (shakeCollBound n) ^ (2⁻¹ : ℝ) := hop1_shake b ha
    _ ≤ ((avg fun k : DetachedKey n ↦ avg fun π ↦
          winOf (unitaryOracle (rpmPAct m π)) (detachedHonest b n k π) a) ^ (2⁻¹ : ℝ) +
        switchCost m q s (n * treeCalls) signCalls verifyCalls (prfSupportBound n) +
        (prfCollBound n) ^ (2⁻¹ : ℝ)) +
        switchCost m q s (n * treeCalls) signCalls verifyCalls (shakeSupportBound n) +
        (shakeCollBound n) ^ (2⁻¹ : ℝ) := by
        gcongr
        exact hop2_prf b ha
    _ ≤ (detachedWinGood b n m a ^ (2⁻¹ : ℝ) +
          ((n.choose 2 : ℝ≥0∞) * (2 ^ 160 : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ)) +
        switchCost m q s (n * treeCalls) signCalls verifyCalls (prfSupportBound n) +
        (prfCollBound n) ^ (2⁻¹ : ℝ) +
        switchCost m q s (n * treeCalls) signCalls verifyCalls (shakeSupportBound n) +
        (shakeCollBound n) ^ (2⁻¹ : ℝ) := by
        gcongr
    _ = detachedWinGood b n m a ^ (2⁻¹ : ℝ) + p1Loss n m q s := by
        unfold p1Loss
        ac_rfl

end leanXMSS.QuantumGame.Xmss
