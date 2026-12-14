module

public import Proof.Correctness.Transfer
import Mathlib.Data.Fintype.Perm
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Proof.Signing.Codeword
import Proof.Transfer.Lanes
import VCVio.EvalDist.ProbabilityBounds

/-!
# Adaptive correctness from search exhaustion

Under any fixed permutation every returned signature verifies. Rejection therefore requires
a search in which all `2^32` randomizers fail. The trial inputs are distinct, so the chance
that every trial fails is at most the corresponding probability for independent draws.
A union bound over all search windows covers any adaptive choice of seed, leaf and message.

The permutation counting argument is adapted from leanVM, commit 91da651d3a,
`formal/lean_xmss/XmssSecurity/SigningFailure/Permutation.lean`.
-/

public section

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Exhaustion

/-! ## Sampling without replacement -/

section Counting

variable {S : Type} [Fintype S] [DecidableEq S] (C : S → Prop) [DecidablePred C]

/-- The permutations that map no point of `l` into `C`. -/
private def avoiding (l : List S) : Finset (Equiv.Perm S) :=
  Finset.univ.filter fun σ ↦ ∀ y ∈ l, ¬C (σ y)

private theorem mem_avoiding {l : List S} {σ : Equiv.Perm S} :
    σ ∈ avoiding C l ↔ ∀ y ∈ l, ¬C (σ y) := by
  simp [avoiding]

private theorem avoiding_cons (x : S) (l : List S) :
    avoiding C (x :: l) = (avoiding C l).filter fun σ ↦ ¬C (σ x) := by
  ext σ
  simp only [Finset.mem_filter, mem_avoiding, List.forall_mem_cons]
  exact and_comm

/-- For `x` and `z` outside `l`, as many permutations of `avoiding C l` map `z` into
`C` as map `x` into it. -/
private theorem card_filter_apply_eq (l : List S) {x z : S} (hx : x ∉ l) (hz : z ∉ l) :
    ((avoiding C l).filter fun σ ↦ C (σ z)).card =
      ((avoiding C l).filter fun σ ↦ C (σ x)).card := by
  have hfix (σ : Equiv.Perm S) : ∀ y ∈ l, (σ * Equiv.swap x z) y = σ y := fun y hy ↦ by
    rw [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hy hx) (ne_of_mem_of_not_mem hy hz)]
  have hinv (σ : Equiv.Perm S) : σ * Equiv.swap x z * Equiv.swap x z = σ := by
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  refine Finset.card_bij' (fun σ _ ↦ σ * Equiv.swap x z) (fun σ _ ↦ σ * Equiv.swap x z)
    (fun σ hσ ↦ ?_) (fun σ hσ ↦ ?_) (fun σ _ ↦ hinv σ) (fun σ _ ↦ hinv σ)
  · rw [Finset.mem_filter, mem_avoiding] at hσ ⊢
    refine ⟨fun y hy ↦ hfix σ y hy ▸ hσ.1 y hy, ?_⟩
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact hσ.2
  · rw [Finset.mem_filter, mem_avoiding] at hσ ⊢
    refine ⟨fun y hy ↦ hfix σ y hy ▸ hσ.1 y hy, ?_⟩
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    exact hσ.2

/-- A permutation of `avoiding C l` maps exactly `#C` points into `C`, all of them outside `l`. -/
private theorem card_filter_not_mem (l : List S) {σ : Equiv.Perm S} (hσ : σ ∈ avoiding C l) :
    ((Finset.univ.filter fun z ↦ z ∉ l).filter fun z ↦ C (σ z)).card =
      Fintype.card {y // C y} := by
  have h : ((Finset.univ.filter fun z ↦ z ∉ l).filter fun z ↦ C (σ z)) =
      Finset.univ.filter fun z ↦ C (σ z) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hz hzl ↦ (mem_avoiding C).mp hσ z hzl hz
  rw [h, ← Fintype.card_subtype]
  exact Fintype.card_congr (σ.subtypeEquiv fun _ ↦ Iff.rfl)

/-- Among permutations missing `C` on the distinct inputs in `l`, the fraction sending
a fresh `x` into `C` is `|C| / (|S| - l.length)` when the set of such permutations is nonempty.
The equality clears denominators and also holds when no permutation misses on `l`. -/
private theorem card_sub_length_mul (l : List S) (hl : l.Nodup) {x : S} (hx : x ∉ l) :
    (Fintype.card S - l.length) * ((avoiding C l).filter fun σ ↦ C (σ x)).card =
      (avoiding C l).card * Fintype.card {y // C y} := by
  have hT : (Finset.univ.filter fun z : S ↦ z ∉ l).card = Fintype.card S - l.length := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (· ∈ l)
    have hl' : (Finset.univ.filter fun z : S ↦ z ∈ l) = l.toFinset := by ext; simp
    rw [hl', List.toFinset_card_of_nodup hl, Finset.card_univ] at h
    omega
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := avoiding C l)
    (t := Finset.univ.filter fun z : S ↦ z ∉ l) (r := fun σ z ↦ C (σ z))
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
  rw [Finset.sum_congr rfl fun σ hσ ↦ card_filter_not_mem C l hσ,
    Finset.sum_congr rfl fun z hz ↦ card_filter_apply_eq C l hx (Finset.mem_filter.mp hz).2,
    Finset.sum_const, Finset.sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, hT] at h
  exact h.symm

private theorem step (l : List S) (hl : l.Nodup) {x : S} (hx : x ∉ l) :
    (avoiding C (x :: l)).card * Fintype.card S ≤
      (Fintype.card S - Fintype.card {y // C y}) * (avoiding C l).card := by
  have hit := card_sub_length_mul C l hl hx
  have split := Finset.card_filter_add_card_filter_not (s := avoiding C l) (fun σ ↦ C (σ x))
  rw [avoiding_cons]
  generalize (avoiding C l).card = a at *
  generalize ((avoiding C l).filter fun σ ↦ C (σ x)).card = b at *
  generalize ((avoiding C l).filter fun σ ↦ ¬C (σ x)).card = c at *
  generalize Fintype.card S = n at *
  generalize Fintype.card {y // C y} = k at *
  have h : a * k ≤ n * b := hit ▸ Nat.mul_le_mul_right b (Nat.sub_le n l.length)
  calc
    c * n = a * n - n * b := by rw [← split, Nat.add_mul, Nat.mul_comm n b, Nat.add_sub_cancel_left]
    _ ≤ a * n - a * k := Nat.sub_le_sub_left h _
    _ = (n - k) * a := by rw [Nat.mul_comm (n - k), Nat.mul_sub]

/-- A cardinality bound for the event that a uniform permutation sends all listed inputs outside
the target. Both sides are multiplied by the number of permutations and by the sample-space size
raised to the list length. -/
private theorem card_missed_image_mul_pow_le (l : List S) (hl : l.Nodup) :
    (Finset.univ.filter (fun σ : Equiv.Perm S ↦ ∀ x ∈ l, ¬C (σ x))).card *
        (Fintype.card S) ^ l.length ≤
      (Fintype.card S - Fintype.card {y // C y}) ^ l.length * Fintype.card (Equiv.Perm S) := by
  change (avoiding C l).card * _ ≤ _
  induction l with
  | nil => simp [avoiding]
  | cons x l ih =>
    have one := step C l hl.of_cons hl.notMem
    have rest := ih hl.of_cons
    rw [List.length_cons, pow_succ, pow_succ]
    calc
      _ = (avoiding C (x :: l)).card * Fintype.card S * Fintype.card S ^ l.length := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ one
      _ = _ := Nat.mul_assoc _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ rest
      _ = _ := by ring

end Counting

private theorem fraction {a b c d k : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ^ k ≤ c ^ k * b) :
    (a : ℝ≥0∞) / b ≤ ((c : ℝ≥0∞) / d) ^ k := by
  rw [ENNReal.div_le_iff (by positivity) (by simp), div_eq_mul_inv, mul_pow,
    ← ENNReal.inv_pow, ← div_eq_mul_inv, mul_comm _ (b : ℝ≥0∞), ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (Or.inl (by positivity))
      (Or.inl (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))),
    mul_comm (b : ℝ≥0∞)]
  exact_mod_cast h

/-- For distinct inputs of a uniform permutation, the probability of avoiding a target
is at most the probability of avoiding it under independent sampling with replacement. -/
private theorem prEvent_misses_le {S : Type} [Fintype S] [DecidableEq S]
    [SampleableType (Equiv.Perm S)] (C : S → Prop) [DecidablePred C]
    (l : List S) (hl : l.Nodup) :
    Pr{let σ ← ($ᵗ (Equiv.Perm S) : ProbComp (Equiv.Perm S))}[∀ x ∈ l, ¬C (σ x)] ≤
      ((Fintype.card {y // ¬ C y} : ℝ≥0∞) / Fintype.card S) ^ l.length := by
  rcases isEmpty_or_nonempty S with h | h
  · have hl' : l = [] := by
      cases l with
      | nil => rfl
      | cons x _ => exact isEmptyElim x
    simp [hl']
  rw [SampleableType.prEvent_uniformSample, Fintype.card_subtype_compl]
  exact fraction Fintype.card_pos Fintype.card_pos
    (card_missed_image_mul_pow_le C l hl)

/-! ## Rejected digests -/

open Model Spec Spec.Gen Correctness Transfer Keccak

private theorem split_misses {S B : Type} [SampleableType B]
    [SampleableType (Equiv.Perm S)] (e : S ≃ BitVec 256 × B)
    (l : List S) (hl : l.Nodup) :
    Pr{let σ ← ($ᵗ (Equiv.Perm S) : ProbComp (Equiv.Perm S))}[
      ∀ x ∈ l, ¬ Codeword (e (σ x)).1] ≤ rho ^ l.length := by
  classical
  let _ := SampleableType.ofEquiv e.symm
  let _ := Fintype.ofFinite S
  refine (prEvent_misses_le (fun y ↦ Codeword (e y).1) l hl).trans (pow_le_pow_left' (le_of_eq ?_) _)
  rw [Fintype.card_subtype, ← SampleableType.prEvent_uniformSample]
  exact (SampleableType.prEvent_uniformSample_equiv e (fun z ↦ ¬ Codeword z.1)).trans
    (SampleableType.prEvent_uniformSample_fst (fun u ↦ ¬ Codeword u))

private noncomputable def p : ℝ := (codeWords : ℝ) / 2 ^ 160

/-- For `2^32` independent uniform digests, the probability that every digest misses the
target sum is at most `2^(-73458)`. -/
private theorem one_window : (1 - p) ^ (2^32 : ℕ) ≤ (2 : ℝ)⁻¹ ^ 73458 := by
  let x : ℝ := 73458 * 0.6931471808 / (8 * 2^32)
  have h : 1 - p ≤ (1 - x)^8 := by norm_num [p, codeWords, x]
  have h' : 1 - x ≤ Real.exp (-x) := by
    rw [sub_eq_neg_add]
    exact Real.add_one_le_exp _
  calc
    _ ≤ (Real.exp (-x) ^ 8) ^ (2^32 : ℕ) := by
      exact pow_le_pow_left₀ (by norm_num [p, codeWords])
        (h.trans (pow_le_pow_left₀ (by norm_num [x]) h' 8)) _
    _ = Real.exp (-(73458 * 0.6931471808)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      norm_num [x]
    _ ≤ Real.exp (-(73458 * Real.log 2)) := by
      apply Real.exp_le_exp.mpr
      linarith only [Real.log_two_lt_d9]
    _ = _ := by
      have he (n : ℕ) : Real.exp (n * Real.log 2) = (2 : ℝ) ^ n := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [Real.exp_neg, inv_pow, ← he, Nat.cast_ofNat]

/-- The sum of the independent rejection estimates for all `2^832` windows is at most
`2^(-72626)`. -/
private theorem all_windows :
    2^832 * (1 - p) ^ (2^32 : ℕ) ≤ (2 : ℝ)⁻¹ ^ 72626 := by
  refine (mul_le_mul_of_nonneg_left one_window (by positivity : (0 : ℝ) ≤ 2^832)).trans ?_
  rw [show 73458 = 832 + 72626 by decide, pow_add, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]

/-- For the single-trial rejection probability `rho`, the total bound
`2^832 * rho^(2^32)` is at most `2^(-72626)`. -/
private theorem windows_rho : 2^832 * rho ^ (2^32 : ℕ) ≤ (2 : ℝ≥0∞)⁻¹ ^ 72626 := by
  have hr : 1 - (codeWords : ℝ≥0∞) / 2 ^ 160 = ENNReal.ofReal (1 - p) := by
    unfold p
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  refine (mul_le_mul' le_rfl (pow_le_pow_left' rho_le _)).trans ?_
  have h := ENNReal.ofReal_le_ofReal all_windows
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_pow (by norm_num [p, codeWords]), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat] at h
  rw [hr]
  exact h

/-! ## Keccak states for a search window -/

private abbrev Rest := ExtBytes × KRest × KCap

private def splitState : KeccakState ≃ BitVec 256 × Rest :=
  Lanes.stateEquiv.trans <|
    (Equiv.prodAssoc RateBytes KRest KCap).trans <|
      (Equiv.prodCongr RateBytes.splitEquiv (Equiv.refl _)).trans <|
        (Equiv.prodAssoc DigestBytes ExtBytes (KRest × KCap)).trans <|
          Equiv.prodCongr digestBytesEquivBitVec (Equiv.refl _)

private def hit (y : KeccakState) := Codeword (splitState y).1

private theorem prEvent_miss_le (l : List KeccakState) (hl : l.Nodup) :
    Pr{let σ ← uniformPermutation}[∀ x ∈ l, ¬ hit (σ x)] ≤ rho ^ l.length := by
  let _ := SampleableType.ofFintype (Equiv.Perm KeccakState)
  exact split_misses splitState l hl

private def input (d : Bytes) : KeccakState :=
  let s := Vector.replicate 25 (0 : UInt64)
  Vector.ofFn fun i : Fin 25 ↦
    if i.val < 17 then lane s i ^^^ littleEndianLane (padBlock padFirst d) i else lane s i

private theorem input_inj {d d' : Bytes} (hd : d.length < 136) (hd' : d'.length < 136)
    (h : input d = input d') : d = d' := by
  have e := congrArg Lanes.KState.toRpm h
  simp only [input, Lanes.toRpm_absorbInput] at e
  have hp := congrArg KBlock.toBytes (absorb_injective _ e)
  rw [KBlock.toBytes_ofBytes (Lanes.length_padBlock _ _ hd),
    KBlock.toBytes_ofBytes (Lanes.length_padBlock _ _ hd'),
    ← Lanes.padBytes_eq_padBlock _ _ hd, ← Lanes.padBytes_eq_padBlock _ _ hd'] at hp
  simpa only [stripPad_padBytes (show padFirst ≠ 0 by decide)] using congrArg stripPad hp

private theorem hit_iff (σ : Equiv.Perm KeccakState) {d : Bytes} (hd : d.length < 136) :
    hit (σ (input d)) ↔ (digitsOf (keccakOf σ d).run).sum = T := by
  have h0 : d.length / rate = 0 := Nat.div_eq_of_lt hd
  have hash : (keccakOf σ d).run =
      (digestBytesEquivBitVec.symm (splitState (σ (input d))).1).toList := by
    simp only [keccakOf, keccak256With, h0, absorbWith, absorbBlockWith, Id.run_bind,
      Id.run_pure]
    let s := σ (input d)
    change digestBytes #v[lane s 0, lane s 1, lane s 2, lane s 3] =
      (digestBytesEquivBitVec.symm (digestBytesEquivBitVec
        (RateBytes.digest (Lanes.KState.toRpm s).1.1))).toList
    rw [Lanes.digestLanes_eq, Lanes.rateBytes_eq, Equiv.symm_apply_apply]
    have hd' := congrArg Vector.toList (Lanes.toBytes_ofRpm (RateBytes.digest (Lanes.KState.toRpm s).1.1))
    simpa [Digest256.toBytes] using hd'
  rw [hash]
  rfl

/-- The public parameter, root, leaf, message and initial randomizer determine a search. -/
private abbrev Window := Vector UInt8 N × Vector UInt8 N × Fin (2 ^ H) ×
  Vector UInt8 MSG_LEN × Fin (2 ^ (8 * N))

private def data (w : Window) (j : ℕ) :=
  dIn w.1.toList w.2.1.toList w.2.2.1 w.2.2.2.1.toList w.2.2.2.2 j

private theorem short (w : Window) (j : ℕ) : (data w j).length < 136 := by
  have h : IsSearchInput (data w j) :=
    isSearchInput_dIn (by simp) (Or.inr (by simp)) _ (by simp) _ _
  unfold IsSearchInput at h
  omega

private def trials (w : Window) := (List.range ATTEMPTS).map (fun j ↦ input (data w j))

private theorem distinct (w : Window) : (trials w).Nodup := by
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj h
  have ht : ATTEMPTS ≤ 2 ^ (8 * N) := by decide
  exact dIn_inj _ _ _ _ _ ((List.mem_range.mp hi).trans_le ht)
    ((List.mem_range.mp hj).trans_le ht) (input_inj (short w i) (short w j) h)

private def bad (w : Window) (σ : Equiv.Perm KeccakState) :=
  ∀ x ∈ trials w, ¬ hit (σ x)

private theorem bad_le :
    Pr{let σ ← uniformPermutation}[∃ w, bad w σ] ≤ (2 : ℝ≥0∞)⁻¹ ^ 72626 := by
  have hw : Fintype.card Window = 2 ^ 832 := by
    unfold Window
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      card_vector_uInt8, card_vector_uInt8, Fintype.card_fin, Fintype.card_fin]
    rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul, ← pow_mul,
      ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    exact congrArg (fun k : ℕ ↦ (2 : ℕ) ^ k)
      (show 8 * N + (8 * N + (H + (8 * MSG_LEN + 8 * N))) = 832 by decide)
  have h : ∀ w, Pr{let σ ← uniformPermutation}[bad w σ] ≤ rho ^ (2^32 : ℕ) := by
    intro w
    have hl : (trials w).length = 2 ^ 32 := by simp [trials, ATTEMPTS]
    exact (prEvent_miss_le (trials w) (distinct w)).trans (by rw [hl])
  refine (prEvent_exists_le_card_mul _ bad h).trans ?_
  rw [hw, Nat.cast_pow, Nat.cast_ofNat]
  exact windows_rho

/-! ## The signer's failed searches -/

private theorem none_all (f : Bytes → Id Bytes) (P root : Bytes) (e : ℕ) (m : Bytes) (r : ℕ) :
    ∀ a c, (Gen.randomizerTries f P root e m r a c).run.1 = none →
      ∀ j < a, (digitsOf (f (dIn P root e m r (c + j))).run).sum ≠ T := by
  intro a
  induction a with
  | zero => intro _ _ j hj; exact absurd hj (Nat.not_lt_zero _)
  | succ a ih =>
    intro c h j hj
    simp only [Gen.randomizerTries, Id.run_bind] at h
    split_ifs at h with hs
    · simp at h
    rw [Id.run_map] at h
    cases j with
    | zero => exact hs
    | succ j =>
      rw [show c + j.succ = c + 1 + j by omega]
      exact ih (c + 1) h j (by omega)

private theorem failed_search (a : ℕ) (f : Bytes → Id Bytes)
    (g : Bytes → HashSig.XofRead → Id Bytes)
    (sk : SecretKey) (hP : sk.P.length = N) (hr : sk.root.length = N)
    (e : Fin (2 ^ H)) (m : Vector UInt8 MSG_LEN)
    (h : (Gen.signTriesWith f g a CACHED H (2 ^ H) sk e m.toList).run.1 = none) :
    ∃ w, ∀ j < a, (digitsOf (f (data w j)).run).sum ≠ T := by
  rw [Gen.signTriesWith, ite_eq_right (by simp)] at h
  simp only [Id.run_bind] at h
  generalize he : (Gen.randomizerTries f sk.P sk.root e m.toList _ a 0).run = x at h
  rcases x with ⟨_ | ⟨R, ds⟩, tries⟩
  · let r := toNat ((f (prfInput sk e m.toList)).run.take N)
    refine ⟨(⟨sk.P.toArray, by simp [hP]⟩, ⟨sk.root.toArray, by simp [hr]⟩, e, m,
      ⟨r % 2 ^ (8 * N), Nat.mod_lt _ (by positivity)⟩), ?_⟩
    intro j hj
    have hall := none_all f sk.P sk.root e m.toList r a 0 (by rw [he]) j hj
    simpa only [data, Vector.toList_mk, List.toList_toArray, Nat.zero_add, dIn,
      Nat.mod_add_mod] using hall
  · simp only [Id.run_bind, Id.run_pure] at h
    cases h

private theorem bad_of_failure (σ : Equiv.Perm KeccakState)
    (x : Vector UInt8 32 × Fin (2 ^ H) × Vector UInt8 MSG_LEN) (h : fixedSign σ x = none) :
    ∃ w, bad w σ := by
  rw [fixedSign, Gen.keygen, keygenWith_run] at h
  dsimp only at h
  have hex := failed_search ATTEMPTS (keccakOf σ) (shakeOf σ)
    (Gen.keygen (keccakOf σ) (shakeOf σ) x.1.toList).run.2
  rw [Gen.keygen, keygenWith_run] at hex
  dsimp only at hex
  obtain ⟨w, hw⟩ := hex (by rw [List.length_take, shakeOf_length]; rfl)
    (tree_length _ _ (shakeOf_length σ) (keccakOf_length σ) _ _ _ _) x.2.1 x.2.2 h
  refine ⟨w, ?_⟩
  intro s hs
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
  exact fun hh ↦ hw j (List.mem_range.mp hj) ((hit_iff σ (short w j)).mp hh)

/-- For every chooser, the correctness game rejects with probability at most `2^(-72626)`.
The chooser may query the permutation in both directions without a query budget before
selecting the seed, leaf index and message. -/
theorem prEvent_reject_le (A : OracleComp RandomPermutationOracles
    (Vector UInt8 32 × Fin (2 ^ H) × Vector UInt8 MSG_LEN)) :
    Pr{let accepted ← runWithRandomPermutation (correctnessGame scheme A)}[
      accepted = false] ≤ (2 : ℝ≥0∞)⁻¹ ^ 72626 := by
  rw [(runWithRandomPermutation_evalDistEq _).prEvent_eq]
  refine le_trans ?_ bad_le
  refine prEvent_bind_le_prEvent_of_forall_eq_zero _ _ _ _ fun σ good ↦ ?_
  rw [correctnessGame_fixed]
  apply nonpos_iff_eq_zero.mp
  refine prEvent_bind_le_of_forall_le _ _ _ fun x ↦ ?_
  cases h : fixedSign σ x with
  | none => exact (good (bad_of_failure σ x h)).elim
  | some sig =>
    have hv := verify_signTries (keccakOf σ) (shakeOf σ) (shakeOf_length σ)
      (keccakOf_length σ) x.1.toList x.2.1 x.2.2.toList sig h
    simp [hv]

/-- The full-key scheme satisfies `Correct` with error at most `2^(-72626)` at every budget. -/
theorem correct : Correct Spec.scheme (fun _ ↦ (2 : ℝ≥0∞)⁻¹ ^ 72626) :=
  fun _ A _ ↦ prEvent_reject_le A

end leanXMSS.Exhaustion
