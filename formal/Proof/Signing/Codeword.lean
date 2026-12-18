module

public import Proof.Signing.Rom

@[expose] public section

/-!
# The share of codewords

A uniform answer of the hash is a codeword, its first `N` bytes read as `V = 80` digits of two bits
(most significant first in each byte) summing to `T = 160`, with probability at least
`codeWords / 4^80`: the digits are the base-4 digits of the answer's number below `4^80`, in another
order (`digitsOf_sum`); there are `codeWords = [z^160](1 + z + z^2 + z^3)^80` digit words of sum `T`
(`codeCount_target`, the coefficient read as a digit of a power in a base above every coefficient),
and each, with any of the `2^96` values of the last bits, is a codeword answer
(`codeWords_mul_le_card`). So the search
rejects an answer with probability `rho ≤ 1 - codeWords / 2^160` (`rho_le`).
-/

open OracleComp OracleSpec ENNReal Finset

namespace leanXMSS.Spec.Gen

open Transfer Transfer.SufCma

/-! ### The count of digit words -/

/-- The digit words of sum `T`. -/
def codeWords : ℕ := 17326145386381819991965458544813820423464375

/-- The words of `V` digits below `W` of sum `s`. -/
def codeCount (s : ℕ) : ℕ := (univ.filter fun g : Fin 80 → Fin 4 ↦ ∑ i, (g i).val = s).card

theorem digit_of_sum (B : ℕ) (hB : 0 < B) (c : ℕ → ℕ) (hc : ∀ s, c s < B) :
    ∀ (n k : ℕ), k < n → (∑ s ∈ range n, c s * B ^ s) / B ^ k % B = c k := by
  intro n
  induction n generalizing c with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
      intro k hk
      have hsplit : ∑ s ∈ range (n + 1), c s * B ^ s = c 0 + B * ∑ s ∈ range n, c (s + 1) * B ^ s := by
        rw [sum_range_succ', mul_sum]
        simp only [pow_zero, mul_one, pow_succ]
        rw [Nat.add_comm]
        congr 1
        refine sum_congr rfl fun s _ ↦ ?_
        ring
      cases k with
      | zero =>
          rw [hsplit, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc 0)]
      | succ k =>
          rw [hsplit, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
            Nat.div_eq_of_lt (hc 0), Nat.zero_add]
          exact ih (fun s ↦ c (s + 1)) (fun s ↦ hc (s + 1)) k (Nat.lt_of_succ_lt_succ hk)

theorem weight_pow (B : ℕ) :
    (∑ d : Fin 4, B ^ d.val) ^ 80 = ∑ g : Fin 80 → Fin 4, B ^ (∑ i, (g i).val) := by
  have h1 : (∑ d : Fin 4, B ^ d.val) ^ 80 = ∏ _i : Fin 80, ∑ d : Fin 4, B ^ d.val := by
    rw [prod_const, card_univ, Fintype.card_fin]
  rw [h1, prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun g _ ↦ ?_
  rw [prod_pow_eq_pow_sum]

theorem sum_lt_241 (g : Fin 80 → Fin 4) : ∑ i, (g i).val < 241 := by
  have : ∑ i, (g i).val ≤ ∑ _i : Fin 80, 3 := sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (g i).isLt
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

set_option maxRecDepth 100000 in
theorem sum_word_pow (B : ℕ) :
    ∑ g : Fin 80 → Fin 4, B ^ (∑ i, (g i).val) = ∑ s ∈ range 241, codeCount s * B ^ s := by
  rw [← sum_fiberwise_of_maps_to (g := fun g : Fin 80 → Fin 4 ↦ ∑ i, (g i).val) (t := range 241)
    (fun g _ ↦ mem_range.mpr (sum_lt_241 g))]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_congr rfl fun g hg ↦ by rw [(mem_filter.mp hg).2], sum_const, codeCount, smul_eq_mul]

/-- A base above every coefficient. -/
def base : ℕ := 2 ^ 161

theorem codeCount_lt_base (s : ℕ) : codeCount s < base := by
  have h : codeCount s ≤ Fintype.card (Fin 80 → Fin 4) := card_filter_le _ _
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  exact Nat.lt_of_le_of_lt h (by decide)

theorem weight_eq : (∑ d : Fin 4, base ^ d.val) = (base ^ 4 - 1) / (base - 1) := by decide

/-- `[z^160](1 + z + z^2 + z^3)^80`. -/
theorem codeCount_target : codeCount T = codeWords := by
  have h := digit_of_sum base (by decide) codeCount codeCount_lt_base 241 T (by decide)
  rw [← sum_word_pow, ← weight_pow, weight_eq] at h
  rw [← h]
  decide

/-! ### Codeword answers -/

theorem byte_toNat (u : BitVec 256) {k : ℕ} (hk : k < 32) :
    ((digestBytesEquivBitVec.symm u).toList.getD k 0).toNat = u.toNat / 256 ^ k % 256 := by
  simp [digestBytesEquivBitVec, List.getD_eq_getElem?_getD, hk, Equiv.arrowCongr,
    arrayVectorEquivFin]
  change ((finFunctionFinEquiv.symm u.toFin ⟨k, hk⟩ : Fin 256) : ℕ) = _
  rw [finFunctionFinEquiv_symm_apply_val]
  rfl

theorem digit_byte (x q k : ℕ) (hk : k < 4) :
    x / 256 ^ q % 256 / 4 ^ k % 4 = x / 4 ^ (4 * q + k) % 4 := by
  have hi : 4 ^ (4 * q + k) = 256 ^ q * 4 ^ k := by
    rw [pow_add, pow_mul]
    norm_num
  have h256 : (256 : ℕ) = 4 ^ k * 4 ^ (4 - k) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]; norm_num
  rw [hi, ← Nat.div_div_eq_div_mul]
  generalize x / 256 ^ q = y
  conv_lhs => rw [h256, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self 4 (by omega))

/-- The position of digit `i` among the base-4 digits of an answer's number: its byte's digits are
read most significant first. -/
def digitPos (i : ℕ) : ℕ := 4 * (i / 4) + (3 - i % 4)

theorem list_sum_map_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := (Nat.add_zero _).symm

/-- The digit sum of an answer is the sum of the base-4 digits of its number. -/
theorem digitsOf_sum (u : BitVec 256) :
    (digitsOf (digestBytesEquivBitVec.symm u).toList).sum = ∑ j ∈ range 80, u.toNat / 4 ^ j % 4 := by
  unfold digitsOf
  rw [list_sum_map_range]
  have h : ∀ i ∈ range V, ((digestBytesEquivBitVec.symm u).toList.getD (i / 4) 0).toNat /
      4 ^ (3 - i % 4) % 4 = u.toNat / 4 ^ digitPos i % 4 := by
    intro i hi
    have hi' : i < 80 := mem_range.mp hi
    rw [byte_toNat u (by omega), digit_byte _ _ _ (by omega)]
    rfl
  rw [sum_congr rfl h]
  refine sum_nbij' digitPos digitPos (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i _ ↦ ?_) (fun i _ ↦ ?_)
    (fun i _ ↦ rfl)
  · have := mem_range.mp hi
    exact mem_range.mpr (by unfold digitPos V at *; omega)
  · have := mem_range.mp hi
    exact mem_range.mpr (by unfold digitPos V at *; omega)
  · unfold digitPos; omega
  · unfold digitPos; omega

/-- The answer of a digit word and of `t`, for the last bits. -/
def answerOf (g : Fin 80 → Fin 4) (t : ℕ) : BitVec 256 :=
  BitVec.ofNat 256 ((finFunctionFinEquiv g : ℕ) + 4 ^ 80 * t)

theorem toNat_answerOf (g : Fin 80 → Fin 4) {t : ℕ} (ht : t < 2 ^ 96) :
    (answerOf g t).toNat = (finFunctionFinEquiv g : ℕ) + 4 ^ 80 * t := by
  rw [answerOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := (finFunctionFinEquiv g).isLt
  calc (finFunctionFinEquiv g : ℕ) + 4 ^ 80 * t < 4 ^ 80 + 4 ^ 80 * t := by omega
    _ = 4 ^ 80 * (t + 1) := by ring
    _ ≤ 4 ^ 80 * 2 ^ 96 := Nat.mul_le_mul_left _ ht
    _ = 2 ^ 256 := by norm_num

theorem digit_answerOf (g : Fin 80 → Fin 4) {t : ℕ} (ht : t < 2 ^ 96) {i : ℕ} (hi : i < 80) :
    (answerOf g t).toNat / 4 ^ i % 4 = (g ⟨i, hi⟩).val := by
  rw [toNat_answerOf g ht]
  have h80 : 4 ^ 80 * t = 4 ^ i * (4 ^ (80 - i) * t) := by
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_cancel' hi.le]
  rw [h80, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mod,
    Nat.mul_mod, Nat.mod_eq_zero_of_dvd (dvd_pow_self 4 (by omega : 80 - i ≠ 0)), zero_mul,
    Nat.zero_mod, add_zero, Nat.mod_mod]
  have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv g) ⟨i, hi⟩
  rw [Equiv.symm_apply_apply] at this
  exact this.symm

theorem codeword_answerOf (g : Fin 80 → Fin 4) (hg : ∑ i, (g i).val = T) {t : ℕ}
    (ht : t < 2 ^ 96) : Codeword (answerOf g t) := by
  rw [Codeword, digitsOf_sum, ← hg, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ ↦ digit_answerOf g ht i.isLt

theorem answerOf_inj {g g' : Fin 80 → Fin 4} {t t' : ℕ} (ht : t < 2 ^ 96) (ht' : t' < 2 ^ 96)
    (h : answerOf g t = answerOf g' t') : g = g' ∧ t = t' := by
  have hg : g = g' := funext fun i ↦ Fin.ext (by
    rw [← digit_answerOf g ht i.isLt, ← digit_answerOf g' ht' i.isLt, h])
  subst hg
  refine ⟨rfl, ?_⟩
  have := congrArg BitVec.toNat h
  rw [toNat_answerOf g ht, toNat_answerOf g ht'] at this
  have h4 : (0 : ℕ) < 4 ^ 80 := by positivity
  exact Nat.eq_of_mul_eq_mul_left h4 (Nat.add_left_cancel this)

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 100000 in
/-- At least `codeWords · 2^96` answers are codewords. -/
theorem codeWords_mul_le_card :
    codeWords * 2 ^ 96 ≤ (univ.filter Codeword).card := by
  have hS : ((univ.filter fun g : Fin 80 → Fin 4 ↦ ∑ i, (g i).val = T) ×ˢ
      (univ : Finset (Fin (2 ^ 96)))).card = codeWords * 2 ^ 96 := by
    rw [card_product, card_univ, Fintype.card_fin, ← codeCount_target, codeCount]
  rw [← hS]
  refine card_le_card_of_injOn (fun p ↦ answerOf p.1 p.2.val) (fun p hp ↦ ?_) (fun p _ q _ h ↦ ?_)
  · simp only [Finset.coe_product, Finset.coe_filter, Finset.coe_univ, Set.mem_prod,
      Set.mem_ofPred_eq, Set.mem_univ, and_true] at hp ⊢
    exact ⟨mem_univ _, codeword_answerOf p.1 hp.2 p.2.isLt⟩
  · obtain ⟨h1, h2⟩ := answerOf_inj p.2.isLt q.2.isLt h
    exact Prod.ext h1 (Fin.ext h2)

/-- **The share of rejected answers**: at most `1 - codeWords / 2^160`. -/
theorem rho_le : rho ≤ 1 - (codeWords : ℝ≥0∞) / 2 ^ 160 := by
  classical
  have hacc : Pr{let u ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))}[Codeword u] =
      ((univ.filter Codeword).card : ℝ≥0∞) / 2 ^ 256 := by
    rw [SampleableType.prEvent_uniformSample]
    congr 1
    simp only [Fintype.card_bitVec]
    norm_num
  have hshare : (codeWords : ℝ≥0∞) / 2 ^ 160 ≤ ((univ.filter Codeword).card : ℝ≥0∞) / 2 ^ 256 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp)),
      show (2 : ℝ≥0∞) ^ 256 = 2 ^ 160 * 2 ^ 96 by rw [← pow_add],
      ← mul_assoc, ENNReal.div_mul_cancel (pow_ne_zero _ two_ne_zero)
        (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
    exact_mod_cast codeWords_mul_le_card
  rw [rho, prEvent_not_eq_one_sub, hacc]
  exact tsub_le_tsub_left hshare 1

end leanXMSS.Spec.Gen
