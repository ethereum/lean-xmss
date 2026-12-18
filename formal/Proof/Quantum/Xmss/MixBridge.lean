module

public import Proof.Quantum.Xmss.Schedule
public import Proof.Quantum.Sponge.Oracle.Hardwired.DecUniform
public import Proof.Quantum.Sponge.Oracle.Hardwired.Average

@[expose] public section

/-!
# Bridging `mix1R` to fixed-function parallel execution

Connects the grouped compressed-oracle runtime `Round.mix1R X Z m L m₀` to the fixed-function
runtime `fnMixR t m₀`:

1. **Consistent-table isometry (`tabulateMask`, `tabulateConsistent`)**: for any hardwired view
   `L : Hw X Z`, maps each consistent function triple `t : ConsistentT X Z L` to the compressed
   database state that is `none` on `dom L` and `compressAt (some (t a))` off `dom L`.
2. **Exact intertwining (`evalDistMap_mix1R_eq_avg_consistent`)**: for any `mixSpec` program whose
   `program` calls only touch cells in `dom L` (`OnlyPorts (AllowedPort L)`), running against
   `mix1R X Z m L m₀` produces the exact uniform average over `ConsistentT X Z L` of running
   against the classical-register fixed-function runtime `fnMixR t.val m₀`.
-/

open IPFunctor Matrix MeasureTheory
open scoped ENNReal NNReal Kronecker ComplexOrder

namespace leanXMSS.QuantumGame.Xmss.MixBridge

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
open _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly _root_.Quantum.Parallel
open leanXMSS.QuantumGame leanXMSS.QuantumGame.Parallel
open leanXMSS.QuantumGame.Parallel.Qrpm.Round
open leanXMSS.QuantumGame.Xmss.Schedule

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Nonempty X]
  [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Nonempty Z]

/-! ## Single-database consistent-table isometry -/

section SingleDb

variable {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- Functions `f : A → Y` consistent with a partial database `w : Database A Y`. -/
abbrev Consistent1 (w : Database A Y) : Type :=
  {f : A → Y // ∀ a v, w a = some v → f a = v}

instance instDecidablePredConsistent1 (w : Database A Y) :
    DecidablePred (fun f : A → Y ↦ ∀ a v, w a = some v → f a = v) :=
  fun _ ↦ inferInstance

instance instFintypeConsistent1 (w : Database A Y) : Fintype (Consistent1 w) :=
  Subtype.fintype _

instance instDecidableEqConsistent1 (w : Database A Y) : DecidableEq (Consistent1 w) :=
  Subtype.instDecidableEq

/-- One-cell operator selecting `cellCompress Y` (when `true`) or `1` (when `false`). -/
noncomputable def maskCell (Y : Type) [Fintype Y] [DecidableEq Y] [Nonempty Y] :
    Bool → Matrix (Option Y) (Option Y) ℂ
  | true => cellCompress Y
  | false => 1

theorem conjTranspose_maskCell (b : Bool) : (maskCell Y b)ᴴ = maskCell Y b := by
  cases b with
  | true => exact conjTranspose_cellCompress Y
  | false => exact conjTranspose_one

theorem maskCell_mul_self (b : Bool) : maskCell Y b * maskCell Y b = 1 := by
  cases b with
  | true => exact cellCompress_mul_self Y
  | false => exact Matrix.mul_one 1

/-- Compress only the cells where `w a = none`; keep the cells where `w a ≠ none`. -/
noncomputable def compressOff (w : Database A Y) : Matrix (Database A Y) (Database A Y) ℂ :=
  piKron fun a : A ↦ maskCell Y (w a).isNone

theorem conjTranspose_compressOff (w : Database A Y) :
    (compressOff w)ᴴ = compressOff w := by
  ext D D'
  simp only [compressOff, conjTranspose_apply, piKron_apply]
  rw [star_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  exact congrFun (congrFun (conjTranspose_maskCell (Y := Y) (w a).isNone) (D a)) (D' a)

theorem compressOff_mul_self (w : Database A Y) :
    compressOff w * compressOff w = 1 := by
  rw [compressOff, piKron_mul]
  have h1 : (fun a : A ↦ maskCell Y (w a).isNone * maskCell Y (w a).isNone) =
      fun _ ↦ (1 : Matrix (Option Y) (Option Y) ℂ) :=
    funext fun a ↦ maskCell_mul_self _
  rw [h1, piKron_one]

/-- Compress only the cells where `w a ≠ none`. -/
noncomputable def compressOn (w : Database A Y) : Matrix (Database A Y) (Database A Y) ℂ :=
  piKron fun a : A ↦ maskCell Y (w a).isSome

theorem compressAll_mul_compressOff (w : Database A Y) :
    compressAll A Y * compressOff w = compressOn w := by
  rw [compressAll, compressOff, compressOn, piKron_mul]
  congr 1
  funext a
  cases w a with
  | none => exact cellCompress_mul_self Y
  | some _ => exact Matrix.mul_one _

/-- Embed a consistent function `f` as a partial database: `some (f a)` off `dom w`, `none` on
`dom w`. -/
def maskOfFun (w : Database A Y) (f : Consistent1 w) : Database A Y :=
  fun a ↦ if w a = none then some (f.1 a) else none

theorem maskOfFun_injective (w : Database A Y) : Function.Injective (maskOfFun w) := by
  intro f g h
  apply Subtype.ext
  funext a
  rcases hwa : w a with _ | v
  · have := congrFun h a
    simp only [maskOfFun, hwa, ↓reduceIte, Option.some.injEq] at this
    exact this
  · rw [f.2 a v hwa, g.2 a v hwa]

/-- The consistent-table isometry on one database: `none` on `dom w`, compressed `some (f a)` off
`dom w`. -/
noncomputable def tabulateMask (w : Database A Y) : Matrix (Database A Y) (Consistent1 w) ℂ :=
  compressOff w * basisMatrix (maskOfFun w)

theorem conjTranspose_tabulateMask_mul_self (w : Database A Y) :
    (tabulateMask w)ᴴ * tabulateMask w = 1 := by
  rw [tabulateMask, conjTranspose_mul, conjTranspose_compressOff, Matrix.mul_assoc,
    ← Matrix.mul_assoc (compressOff w), compressOff_mul_self, Matrix.one_mul,
    conjTranspose_basisMatrix_mul_self (maskOfFun_injective w)]

theorem tabulateMask_apply (w : Database A Y) (D : Database A Y) (f : Consistent1 w) :
    tabulateMask w D f =
      ∏ a : A, if w a = none then cellCompress Y (D a) (some (f.1 a))
        else if D a = none then 1 else 0 := by
  rw [tabulateMask, Matrix.mul_apply]
  rw [Finset.sum_eq_single (maskOfFun w f)
    (fun D' _ hne ↦ by simp [basisMatrix, hne]) (by simp)]
  simp only [basisMatrix, of_apply, ↓reduceIte, mul_one, compressOff, piKron_apply, maskOfFun]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  cases hwa : w a with
  | none => simp [maskCell]
  | some v => simp [maskCell, Matrix.one_apply]

theorem compressAll_mul_tabulateMask_apply (w : Database A Y) (D : Database A Y)
    (f : Consistent1 w) :
    (compressAll A Y * tabulateMask w) D f =
      ∏ a : A, if w a = none then (if D a = some (f.1 a) then 1 else 0)
        else cellCompress Y (D a) none := by
  rw [tabulateMask, ← Matrix.mul_assoc, compressAll_mul_compressOff, Matrix.mul_apply]
  rw [Finset.sum_eq_single (maskOfFun w f)
    (fun D' _ hne ↦ by simp [basisMatrix, hne]) (by simp)]
  simp only [basisMatrix, of_apply, ↓reduceIte, mul_one, compressOn, piKron_apply, maskOfFun]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  cases hwa : w a with
  | none => simp [maskCell, Matrix.one_apply]
  | some v => simp [maskCell]

theorem tabulateMask_eq_zero_of_ne_none {w : Database A Y} {D : Database A Y} {f : Consistent1 w}
    {a : A} (hwa : w a ≠ none) (hDa : D a ≠ none) :
    tabulateMask w D f = 0 := by
  rw [tabulateMask_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
  simp [hwa, hDa]

theorem compressAll_mul_tabulateMask_eq_zero_of_ne {w : Database A Y} {D : Database A Y}
    {f : Consistent1 w} {a : A} (hwa : w a = none) (hDa : D a ≠ some (f.1 a)) :
    (compressAll A Y * tabulateMask w) D f = 0 := by
  rw [compressAll_mul_tabulateMask_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
  simp [hwa, hDa]

/-- On `dom w`, `cellDiscard` sees `D a = none` deterministically. -/
theorem cellDiscard_mul_tabulateMask (w : Database A Y) {a : A} (hwa : w a ≠ none)
    (o : Option Y) :
    cellDiscard a o * tabulateMask w = (if o = none then (1 : ℂ) else 0) • tabulateMask w := by
  ext D f
  rw [Matrix.mul_apply]
  by_cases hDa : D a = none
  · by_cases ho : o = none
    · subst ho
      have hupd : Function.update D a none = D := by
        funext x; by_cases hx : x = a <;> simp [hx, hDa]
      rw [Finset.sum_eq_single D]
      · simp [cellDiscard, hDa, hupd]
      · intro D' _ hne
        simp only [cellDiscard, of_apply]
        split_ifs with h
        · exfalso
          have hupd' : Function.update D' a none = D' := by
            funext x; by_cases hx : x = a <;> simp [hx, h.1]
          exact hne (h.2.trans hupd').symm
        · simp
      · simp
    · simp only [ho, ↓reduceIte, zero_smul, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun D' _ ↦ ?_
      by_cases hD'a : D' a = none
      · simp [cellDiscard, hD'a, Ne.symm ho]
      · rw [tabulateMask_eq_zero_of_ne_none hwa hD'a, mul_zero]
  · rw [Matrix.smul_apply, smul_eq_mul, tabulateMask_eq_zero_of_ne_none hwa hDa, mul_zero]
    refine Finset.sum_eq_zero fun D' _ ↦ ?_
    simp only [cellDiscard, of_apply]
    split_ifs with h
    · exfalso; exact hDa (by rw [h.2, Function.update_self])
    · simp

/-- Effective value of `f` overwritten by `W`. -/
def eff1 (W : Database A Y) (f : A → Y) (a : A) : Y :=
  (W a).getD (f a)

/-- `cellRead` on `W.or w` acts deterministically as `some (eff1 W f a)` on `tabulateMask w`. -/
theorem cellRead_mul_tabulateMask (w W : Database A Y) (a : A) (o : Option Y) :
    cellRead (fun x ↦ (W x).or (w x)) a o * tabulateMask w =
      tabulateMask w * diagonal (fun f : Consistent1 w ↦
        if some (eff1 W f.1 a) = o then (1 : ℂ) else 0) := by
  have h1 : compressAll A Y * (cellRead (fun x ↦ (W x).or (w x)) a o * tabulateMask w) =
      compressAll A Y * (tabulateMask w * diagonal (fun f : Consistent1 w ↦
        if some (eff1 W f.1 a) = o then (1 : ℂ) else 0)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      show compressAll A Y * cellRead (fun x ↦ (W x).or (w x)) a o =
        (compressAll A Y * cellRead (fun x ↦ (W x).or (w x)) a o * compressAll A Y) *
          compressAll A Y by rw [Matrix.mul_assoc, compressAll_mul_self, Matrix.mul_one],
      compressAll_mul_cellRead_mul_compressAll_dec, Matrix.mul_assoc]
    ext D f
    simp only [diagonal_mul, mul_diagonal]
    by_cases hW : W a = none
    · by_cases hw : w a = none
      · by_cases hDa : D a = some (f.1 a)
        · simp [eff1, hW, hw, hDa]
        · rw [compressAll_mul_tabulateMask_eq_zero_of_ne hw hDa]
          simp
      · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hw
        have hf : f.1 a = v := f.2 a v hv
        simp [eff1, hW, hv, hf]
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hW
      simp [eff1, hv]
  have := congrArg (compressAll A Y * ·) h1
  simpa only [← Matrix.mul_assoc, compressAll_mul_self, Matrix.one_mul] using this

/-- Every consistent function is uniquely determined by its restriction to `{a // w a = none}`. -/
def consistent1Equiv (w : Database A Y) : Consistent1 w ≃ ({a : A // w a = none} → Y) where
  toFun f a := f.1 a.1
  invFun g := ⟨fun a ↦ if h : w a = none then g ⟨a, h⟩ else (w a).get (Option.isSome_iff_ne_none.2 h),
    fun a v hv ↦ by simp [hv]⟩
  left_inv f := by
    apply Subtype.ext; funext a
    by_cases h : w a = none
    · simp [h]
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
      simp [hv, f.2 a v hv]
  right_inv g := by
    funext ⟨a, ha⟩
    simp [ha]

theorem card_consistent1 (w : Database A Y) :
    Fintype.card (Consistent1 w) = Fintype.card Y ^ Fintype.card {a : A // w a = none} := by
  rw [Fintype.card_congr (consistent1Equiv w), Fintype.card_fun]

theorem nonempty_consistent1 (w : Database A Y) : Nonempty (Consistent1 w) :=
  ⟨⟨fun a ↦ (w a).getD (Classical.arbitrary Y), fun a v hv ↦ by simp [hv]⟩⟩

/-- Uniform column vector over `Consistent1 w`. -/
noncomputable def uniformConsistentCol (w : Database A Y) : Matrix (Consistent1 w) Unit ℂ :=
  Matrix.of fun _ _ ↦ cellAmp Y ^ Fintype.card {a : A // w a = none}

theorem conjTranspose_uniformConsistentCol_mul_self (w : Database A Y) :
    (uniformConsistentCol w)ᴴ * uniformConsistentCol w = 1 := by
  have hN : (Fintype.card Y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext ⟨⟩ ⟨⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, uniformConsistentCol, of_apply, star_pow,
    star_cellAmp, ← mul_pow, cellAmp_mul_self, Finset.sum_const, Finset.card_univ,
    card_consistent1, nsmul_eq_mul, Matrix.one_apply_eq, Nat.cast_pow]
  rw [mul_inv_cancel₀ hN, one_pow]

/-- Uniform superposition over `Consistent1 w`. -/
noncomputable def uniformConsistent1 (w : Database A Y) : SubState (QReg.of (Consistent1 w)) :=
  (SubInstrument.ofIsometry (uniformConsistentCol w)
    (conjTranspose_uniformConsistentCol_mul_self w)).post (SubState.basis ()) ()

theorem matrix_uniformConsistent1 (w : Database A Y) :
    (uniformConsistent1 w).matrix =
      MatrixMap.conj (uniformConsistentCol w) (Matrix.single () () 1) := by
  rw [uniformConsistent1, DSubInstrument.matrix_post, SubInstrument.branch_ofIsometry_apply,
    SubState.matrix_basis]

theorem basisMatrix_maskOfFun_mul_uniformConsistentCol (w : Database A Y) :
    basisMatrix (maskOfFun w) * uniformConsistentCol w =
      compressOff w * basisMatrix (fun _ : Unit ↦ (Database.empty : Database A Y)) := by
  ext D ⟨⟩
  simp only [Matrix.mul_apply, basisMatrix, uniformConsistentCol, of_apply, compressOff,
    piKron_apply]
  rw [Finset.sum_eq_single (Database.empty : Database A Y)
    (fun D' _ hne ↦ by simp [hne]) (by simp)]
  simp only [↓reduceIte, mul_one, Database.empty]
  have hL : (∑ x : Consistent1 w,
      (if D = maskOfFun w x then (1 : ℂ) else 0) * cellAmp Y ^ Fintype.card {a : A // w a = none}) =
      if (∀ a, w a = none → (D a).isSome) ∧ (∀ a, w a ≠ none → D a = none) then
        cellAmp Y ^ Fintype.card {a : A // w a = none}
      else 0 := by
    by_cases hcond : (∀ a, w a = none → (D a).isSome) ∧ (∀ a, w a ≠ none → D a = none)
    · rw [ite_eq_left hcond]
      let f₀ : Consistent1 w :=
        ⟨fun a ↦ if h : w a = none then (D a).get (hcond.1 a h)
            else (w a).get (Option.isSome_iff_ne_none.2 h),
          fun a v hv ↦ by simp [hv]⟩
      have hmask : maskOfFun w f₀ = D := by
        funext a
        by_cases h : w a = none
        · simp [maskOfFun, f₀, h]
        · rw [maskOfFun, ite_eq_right h, (hcond.2 a h).symm]
      rw [Finset.sum_eq_single f₀]
      · simp [hmask]
      · intro g _ hne
        have : D ≠ maskOfFun w g := fun h ↦ hne (maskOfFun_injective w (hmask.trans h).symm)
        simp [this]
      · simp
    · rw [ite_eq_right hcond]
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      have : D ≠ maskOfFun w g := by
        rintro rfl
        apply hcond
        exact ⟨fun a ha ↦ by simp [maskOfFun, ha], fun a ha ↦ by simp [maskOfFun, ha]⟩
      simp [this]
  rw [hL]
  by_cases hcond : (∀ a, w a = none → (D a).isSome) ∧ (∀ a, w a ≠ none → D a = none)
  · rw [ite_eq_left hcond, ← Fintype.prod_subtype_mul_prod_subtype (fun a ↦ w a = none)]
    have h1 : (∏ a : {a : A // w a = none}, maskCell Y (w a.1).isNone (D a.1) none) =
        cellAmp Y ^ Fintype.card {a : A // w a = none} := by
      have hterm : ∀ a : {a : A // w a = none},
          maskCell Y (w a.1).isNone (D a.1) none = cellAmp Y := fun ⟨a, ha⟩ ↦ by
        rw [Option.isNone_iff_eq_none.2 ha]
        rcases hDa : D a with _ | v
        · exfalso; have := hcond.1 a ha; simp [hDa] at this
        · exact cellCompress_some_none Y v
      simp_rw [hterm, Finset.prod_const, Finset.card_univ]
    have h2 : (∏ a : {a : A // w a ≠ none}, maskCell Y (w a.1).isNone (D a.1) none) = 1 := by
      refine Finset.prod_eq_one fun ⟨a, ha⟩ _ ↦ ?_
      have hF : (w a).isNone = false := Option.isNone_eq_false_iff.2 (Option.isSome_iff_ne_none.2 ha)
      rw [hF, maskCell, hcond.2 a ha, Matrix.one_apply_eq]
    rw [h1, h2, mul_one]
  · rw [ite_eq_right hcond]
    symm
    have hex : (∃ a, w a = none ∧ D a = none) ∨ (∃ a, w a ≠ none ∧ D a ≠ none) := by
      by_contra h
      push Not at h
      exact hcond ⟨fun a ha ↦ Option.isSome_iff_ne_none.2 (h.1 a ha), h.2⟩
    rcases hex with ⟨a, hwa, hDa⟩ | ⟨a, hwa, hDa⟩
    · refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      rw [Option.isNone_iff_eq_none.2 hwa, maskCell, hDa]
      exact cellCompress_none_none Y
    · refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      have hF : (w a).isNone = false :=
        Option.isNone_eq_false_iff.2 (Option.isSome_iff_ne_none.2 hwa)
      rw [hF, maskCell, Matrix.one_apply_ne hDa]

/-- `tabulateMask w` maps `uniformConsistent1 w` to `Database.empty`. -/
theorem conj_tabulateMask_init (w : Database A Y) :
    MatrixMap.conj (tabulateMask w) (uniformConsistent1 w).matrix =
      (SubState.basis (Database.empty : Database A Y)).matrix := by
  rw [matrix_uniformConsistent1, ← LinearMap.comp_apply, ← MatrixMap.conj_mul, tabulateMask,
    Matrix.mul_assoc, basisMatrix_maskOfFun_mul_uniformConsistentCol, ← Matrix.mul_assoc,
    compressOff_mul_self, Matrix.one_mul, SubState.matrix_basis]
  ext D D'
  simp only [MatrixMap.conj_apply, Matrix.mul_apply, conjTranspose_apply, basisMatrix,
    Matrix.single_apply, Fintype.sum_unique]
  by_cases h1 : D = Database.empty <;> by_cases h2 : D' = Database.empty <;>
    simp [h1, h2, eq_comm]

theorem uniformConsistent1_diag (w : Database A Y) (f : Consistent1 w) :
    (uniformConsistent1 w).matrix f f = ((Fintype.card (Consistent1 w) : ℝ) : ℂ)⁻¹ := by
  rw [matrix_uniformConsistent1]
  simp only [MatrixMap.conj_apply, Matrix.mul_apply, conjTranspose_apply, uniformConsistentCol,
    of_apply, Matrix.single_apply, Fintype.sum_unique, and_self, ↓reduceIte, mul_one, star_pow,
    star_cellAmp, ← mul_pow, cellAmp_mul_self, card_consistent1, Nat.cast_pow, Complex.ofReal_pow,
    Complex.ofReal_natCast, inv_pow]

end SingleDb

/-! ## Three-database consistent-table isometry -/

section TripleDb

/-- Function triples consistent with `L : Hw X Z`. -/
abbrev ConsistentT (X Z : Type) (L : Hw X Z) : Type :=
  Consistent1 L.1 × Consistent1 L.2.1 × Consistent1 L.2.2

instance instFintypeConsistentT (L : Hw X Z) : Fintype (ConsistentT X Z L) :=
  inferInstance

instance instDecidableEqConsistentT (L : Hw X Z) : DecidableEq (ConsistentT X Z L) :=
  inferInstance

/-- Underlying triple of total functions `(h, k, k')`. -/
def ConsistentT.val {L : Hw X Z} (t : ConsistentT X Z L) :
    (Z → X) × (X → Z) × (X → Z) :=
  (t.1.1, t.2.1.1, t.2.2.1)

theorem ConsistentT.consistent {L : Hw X Z} (t : ConsistentT X Z L) :
    Consistent L t.val := by
  simp only [Consistent, overwrite, ConsistentT.val, Prod.mk.injEq]
  refine ⟨funext fun z ↦ ?_, funext fun x ↦ ?_, funext fun x ↦ ?_⟩
  · cases h : L.1 z with
    | none => rfl
    | some v => exact (t.1.2 z v h).symm
  · cases h : L.2.1 x with
    | none => rfl
    | some v => exact (t.2.1.2 x v h).symm
  · cases h : L.2.2 x with
    | none => rfl
    | some v => exact (t.2.2.2 x v h).symm

/-- Equivalence between `ConsistentT X Z L` and `{t // Consistent L t}`. -/
def consistentTEquiv (L : Hw X Z) :
    ConsistentT X Z L ≃ {t : (Z → X) × (X → Z) × (X → Z) // Consistent L t} where
  toFun t := ⟨t.val, t.consistent⟩
  invFun t :=
    (⟨t.1.1, fun z v h ↦ by
        have := congrFun (congrArg Prod.fst t.2) z
        simpa [overwrite, h] using this.symm⟩,
     ⟨t.1.2.1, fun x v h ↦ by
        have := congrFun (congrArg (fun p ↦ p.2.1) t.2) x
        simpa [overwrite, h] using this.symm⟩,
     ⟨t.1.2.2, fun x v h ↦ by
        have := congrFun (congrArg (fun p ↦ p.2.2) t.2) x
        simpa [overwrite, h] using this.symm⟩)
  left_inv t := by rcases t with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩; rfl
  right_inv t := by rcases t with ⟨⟨_, _, _⟩, _⟩; rfl

/-- The three-database consistent-table isometry. -/
noncomputable def tabulateConsistent (L : Hw X Z) :
    Matrix (DbReg X Z) (ConsistentT X Z L) ℂ :=
  tabulateMask L.1 ⊗ₖ (tabulateMask L.2.1 ⊗ₖ tabulateMask L.2.2)

theorem conjTranspose_tabulateConsistent_mul_self (L : Hw X Z) :
    (tabulateConsistent L)ᴴ * tabulateConsistent L = 1 := by
  rw [tabulateConsistent, conjTranspose_kronecker, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← mul_kronecker_mul, conjTranspose_tabulateMask_mul_self, conjTranspose_tabulateMask_mul_self,
    conjTranspose_tabulateMask_mul_self, one_kronecker_one, one_kronecker_one]

/-- Uniform superposition over `ConsistentT X Z L`. -/
noncomputable def uniformConsistentT (L : Hw X Z) :
    SubState (QReg.of (ConsistentT X Z L)) :=
  (uniformConsistent1 L.1).prod ((uniformConsistent1 L.2.1).prod (uniformConsistent1 L.2.2))

theorem conj_tabulateConsistent_init (L : Hw X Z) :
    MatrixMap.conj (tabulateConsistent L) (uniformConsistentT L).matrix =
      (SubState.basis ((Database.empty, Database.empty, Database.empty) : DbReg X Z)).matrix := by
  rw [tabulateConsistent, uniformConsistentT, SubState.matrix_prod, SubState.matrix_prod,
    conj_kronecker_kronecker, conj_kronecker_kronecker, conj_tabulateMask_init,
    conj_tabulateMask_init, conj_tabulateMask_init, ← SubState.matrix_prod, ← SubState.matrix_prod,
    SubState.basis_prod_basis, SubState.basis_prod_basis]

/-- Look up port `i` in a function triple. -/
def funAt (t : (Z → X) × (X → Z) × (X → Z)) :
    (i : SpongePort) → Addr X Z i → Parallel.Qrpm.Round.Resp X Z i
  | .h => t.1
  | .k => t.2.1
  | .k' => t.2.2

theorem read1_eq_funAt_overwrite {M : Type} (L : Hw X Z) (W : Hw X Z) (m : M)
    (D : DbReg X Z) (t : ConsistentT X Z L)
    (hne : (compressDbs X Z * tabulateConsistent L) D t ≠ 0) (i : SpongePort) :
    read1 L i (D, W, m) = funAt (overwrite W t.val) i := by
  have hkr : (compressDbs X Z * tabulateConsistent L) D t =
      (compressAll Z X * tabulateMask L.1) D.1 t.1 *
      ((compressAll X Z * tabulateMask L.2.1) D.2.1 t.2.1 *
        (compressAll X Z * tabulateMask L.2.2) D.2.2 t.2.2) := by
    simp only [compressDbs, tabulateConsistent, ← mul_kronecker_mul, kroneckerMap_apply]
  rw [hkr] at hne
  have h1 : (compressAll Z X * tabulateMask L.1) D.1 t.1 ≠ 0 := left_ne_zero_of_mul hne
  have h2 : (compressAll X Z * tabulateMask L.2.1) D.2.1 t.2.1 ≠ 0 :=
    left_ne_zero_of_mul (right_ne_zero_of_mul hne)
  have h3 : (compressAll X Z * tabulateMask L.2.2) D.2.2 t.2.2 ≠ 0 :=
    right_ne_zero_of_mul (right_ne_zero_of_mul hne)
  cases i with
  | h =>
    funext z
    simp only [read1, hwView, funAt, overwrite, ConsistentT.val]
    rcases hW : W.1 z with _ | v
    · rcases hL : L.1 z with _ | v'
      · have hD : D.1 z = some (t.1.1 z) := by
          by_contra hne'; exact h1 (compressAll_mul_tabulateMask_eq_zero_of_ne hL hne')
        simp only [Database.lookup, hD, Option.or_none, Option.getD_some]; rfl
      · simp only [Option.none_or, Option.getD_some, t.1.2 z v' hL]; rfl
    · simp only [Option.some_or, Option.getD_some]; rfl
  | k =>
    funext x
    simp only [read1, hwView, funAt, overwrite, ConsistentT.val]
    rcases hW : W.2.1 x with _ | v
    · rcases hL : L.2.1 x with _ | v'
      · have hD : D.2.1 x = some (t.2.1.1 x) := by
          by_contra hne'; exact h2 (compressAll_mul_tabulateMask_eq_zero_of_ne hL hne')
        simp only [Database.lookup, hD, Option.or_none, Option.getD_some]; rfl
      · simp only [Option.none_or, Option.getD_some, t.2.1.2 x v' hL]; rfl
    · simp only [Option.some_or, Option.getD_some]; rfl
  | k' =>
    funext x
    simp only [read1, hwView, funAt, overwrite, ConsistentT.val]
    rcases hW : W.2.2 x with _ | v
    · rcases hL : L.2.2 x with _ | v'
      · have hD : D.2.2 x = some (t.2.2.1 x) := by
          by_contra hne'; exact h3 (compressAll_mul_tabulateMask_eq_zero_of_ne hL hne')
        simp only [Database.lookup, hD, Option.or_none, Option.getD_some]; rfl
      · simp only [Option.none_or, Option.getD_some, t.2.2.2 x v' hL]; rfl
    · simp only [Option.some_or, Option.getD_some]; rfl

end TripleDb

/-! ## Fixed-function and purified runtimes on `mixSpec` -/

section MixEquiv

variable {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']
  {m : ℕ}

/-- Classical register `(W, m')` of the fixed-function `mixSpec` runtime. -/
abbrev ClsReg (X Z S M' : Type) := Hw X Z × (Finset S × M')

instance (priority := high) instDecidableEqClsReg : DecidableEq (ClsReg X Z S M') :=
  inferInstanceAs (DecidableEq (DbReg X Z × (Finset S × M')))

instance (priority := high) instFintypeClsReg : Fintype (ClsReg X Z S M') :=
  inferInstanceAs (Fintype (DbReg X Z × (Finset S × M')))

/-- A `mixSpec` port is allowed for view `L` if any `program` call targets a cell in `dom L`. -/
def AllowedPort (L : Hw X Z) : (mixSpec X Z S M' m).Port → Prop
  | .inl (.inl (.inr (.programH z _))) => L.1 z ≠ none
  | .inl (.inl (.inr (.programK x _))) => L.2.1 x ≠ none
  | .inl (.inl (.inr (.programK' x _))) => L.2.2 x ≠ none
  | _ => True

instance instDecidablePredAllowedPort (L : Hw X Z) :
    DecidablePred (AllowedPort (S := S) (M' := M') (m := m) L) := fun i ↦ by
  rcases i with (((_ | _) | (_ | _ | _)) | _) | _ <;> unfold AllowedPort <;> infer_instance

/-- Syntactic predicate: a program only queries ports satisfying `P`. -/
def OnlyPorts {sp : QuantumOracleSpec.{0, 0}} (P : sp.Port → Prop) {Y : QReg → Type} :
    {A : QReg} → QuantumComp LocalSig.instruments sp Y A → Prop
  | _, .pure _ => True
  | _, .liftBind (.prim _) k => ∀ b, OnlyPorts P (k b)
  | _, .liftBind (.query i _ _) k => P i ∧ ∀ r, OnlyPorts P (k r)

/-- Restrict a runtime's steps to ports satisfying `P` (failing outside `P`). -/
@[reducible]
noncomputable def restrictRuntime {sp : QuantumOracleSpec.{0, 0}} (P : sp.Port → Prop)
    [DecidablePred P] (R : QuantumRuntime sp) : QuantumRuntime sp where
  D := R.D
  init := R.init
  step i := if P i then R.step i else SubInstrument.fail

theorem forallQueries_of_onlyPorts {sp : QuantumOracleSpec.{0, 0}} (P : sp.Port → Prop)
    (R : QuantumRuntime sp) {Y : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments sp Y A) (hx : OnlyPorts P x)
    (ρ : Matrix (A × R.D) (A × R.D) ℂ) :
    R.ForallQueries .instruments (fun i _ _ ↦ P i) x ρ := by
  induction x using QuantumComp.inductionOn with
  | pure B y => trivial
  | primBind B o k ih => exact fun b ↦ ih b (hx ⟨b⟩) _
  | queryBind B i E ℓ k ih => exact ⟨hx.1, fun r ↦ ih r (hx.2 ⟨r⟩) _⟩

theorem evalDistMap_restrictRuntime {sp : QuantumOracleSpec.{0, 0}} (P : sp.Port → Prop)
    [DecidablePred P] (R : QuantumRuntime sp) {Y : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments sp Y A) (hx : OnlyPorts P x) (ρ : SubState A)
    {γ : Type*} [MeasurableSpace γ] (f : (Σ u, Y u) → γ) :
    (restrictRuntime P R).evalDistMap .instruments x ρ f =
      R.evalDistMap .instruments x ρ f := by
  have hrun : ∀ p, ((restrictRuntime P R).run .instruments x).branch p (ρ.matrix ⊗ₖ R.init.matrix) =
      (R.run .instruments x).branch p (ρ.matrix ⊗ₖ R.init.matrix) := fun p ↦
    (run_branch_apply_eq_of_forallQueries (D := R.D) (σ₁ := R.init) (σ₂ := R.init)
      (s₁ := R.step) (s₂ := (restrictRuntime P R).step) .instruments
      (fun i _ _ hi _ ↦ by simp [hi])
      (forallQueries_of_onlyPorts P R x hx _) p).symm
  refine Measure.ext fun E hE ↦ ?_
  simp only [QuantumRuntime.evalDistMap_apply _ _ _ _ _ hE, QuantumRuntime.matrix_jointPost]
  refine tsum_congr fun p ↦ ?_
  by_cases hp : f p ∈ E
  · simp only [Set.indicator_of_mem hp, Pi.one_apply, mul_one]
    exact congrArg (fun M ↦ ENNReal.ofReal M.trace.re) (hrun p)
  · simp only [Set.indicator_of_notMem hp, mul_zero]

/-- Deterministic classical Kraus operator from `(res : B → R)` and `(next : B → B)`. -/
def detClsKraus {B R : Type} [DecidableEq B] [DecidableEq R] (res : B → R) (next : B → B) (r : R) :
    Matrix (Unit × B) (Unit × B) ℂ :=
  (1 : Matrix Unit Unit ℂ) ⊗ₖ Matrix.of fun b' b ↦ if res b = r ∧ b' = next b then 1 else 0

theorem sum_conjTranspose_detClsKraus_mul_self {B R : Type} [Fintype B] [DecidableEq B]
    [Fintype R] [DecidableEq R] (res : B → R) (next : B → B)
    (hinj : ∀ b₁ b₂, res b₁ = res b₂ → next b₁ = next b₂ → b₁ = b₂) :
    ∑ r : R, (detClsKraus res next r)ᴴ * detClsKraus res next r = 1 := by
  ext ⟨u, b₁⟩ ⟨u', b₂⟩
  have hu : u = u' := Subsingleton.elim u u'
  subst hu
  simp only [detClsKraus, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    kroneckerMap_apply, Matrix.one_apply, of_apply, Fintype.sum_prod_type, Fintype.sum_unique,
    ↓reduceIte, one_mul]
  rw [Finset.sum_eq_single (res b₁) (fun r _ hr ↦ by
        refine Finset.sum_eq_zero fun _ _ ↦ ?_
        have : ¬(res b₁ = r) := Ne.symm hr
        simp [this]) (by simp)]
  rw [Finset.sum_eq_single (next b₁) (fun b' _ hb' ↦ by simp [hb']) (by simp)]
  by_cases h : b₁ = b₂
  · subst h; simp
  · have hne : ¬(res b₂ = res b₁ ∧ next b₁ = next b₂) := fun ⟨h1, h2⟩ ↦ h (hinj b₁ b₂ h1.symm h2)
    simp [h, hne]

/-- Kraus operators of the fixed-function `mixSpec` runtime. -/
noncomputable def fnMixKraus (t : (Z → X) × (X → Z) × (X → Z)) :
    ∀ i : (mixSpec X Z S M' m).Port, (mixSpec X Z S M' m).Result i →
      Matrix ((mixSpec X Z S M' m).Out i × ClsReg X Z S M')
        ((mixSpec X Z S M' m).In i × ClsReg X Z S M') ℂ
  | .inl (.inl (.inl (.inl .h))), _ =>
      tableOracle (fun b : ClsReg X Z S M' ↦ (overwrite b.1 t).1)
  | .inl (.inl (.inl (.inl .k))), _ =>
      tableOracle (fun b : ClsReg X Z S M' ↦ (overwrite b.1 t).2.1)
  | .inl (.inl (.inl (.inl .k'))), _ =>
      tableOracle (fun b : ClsReg X Z S M' ↦ (overwrite b.1 t).2.2)
  | .inl (.inl (.inl (.inr (.readH z upd)))), res =>
      detClsKraus (fun b : ClsReg X Z S M' ↦ (some ((overwrite b.1 t).1 z), b.2))
        (fun b ↦ (b.1, upd b.2 (some ((overwrite b.1 t).1 z)))) res
  | .inl (.inl (.inl (.inr (.readK x upd)))), res =>
      detClsKraus (fun b : ClsReg X Z S M' ↦ (some ((overwrite b.1 t).2.1 x), b.2))
        (fun b ↦ (b.1, upd b.2 (some ((overwrite b.1 t).2.1 x)))) res
  | .inl (.inl (.inl (.inr (.readK' x upd)))), res =>
      detClsKraus (fun b : ClsReg X Z S M' ↦ (some ((overwrite b.1 t).2.2 x), b.2))
        (fun b ↦ (b.1, upd b.2 (some ((overwrite b.1 t).2.2 x)))) res
  | .inl (.inl (.inr (.programH z v))), res =>
      detClsKraus (fun b : ClsReg X Z S M' ↦ ((none : Option X), b.1.1 z))
        (fun b ↦ ((Function.update b.1.1 z (some v), b.1.2.1, b.1.2.2), b.2)) res
  | .inl (.inl (.inr (.programK x v))), res =>
      detClsKraus (fun b : ClsReg X Z S M' ↦ ((none : Option Z), b.1.2.1 x))
        (fun b ↦ ((b.1.1, Function.update b.1.2.1 x (some v), b.1.2.2), b.2)) res
  | .inl (.inl (.inr (.programK' x v))), res =>
      detClsKraus (fun b : ClsReg X Z S M' ↦ ((none : Option Z), b.1.2.2 x))
        (fun b ↦ ((b.1.1, b.1.2.1, Function.update b.1.2.2 x (some v)), b.2)) res
  | .inl (.inr T), res =>
      detClsKraus (fun b : ClsReg X Z S M' ↦ b.2)
        (fun b ↦ (b.1, (b.2.1 ∪ T, b.2.2))) res
  | .inr c, _ =>
      tableOracle (layerRead (fun p (b : ClsReg X Z S M') ↦ funAt (overwrite b.1 t) p) c)

/-- Block-diagonal lift of a family of `ClsReg`-operators over `ConsistentT X Z L`. -/
def diagOverT {L : Hw X Z} {A' B' : Type}
    (K : ConsistentT X Z L → Matrix (B' × ClsReg X Z S M') (A' × ClsReg X Z S M') ℂ) :
    Matrix (B' × (ConsistentT X Z L × ClsReg X Z S M'))
      (A' × (ConsistentT X Z L × ClsReg X Z S M')) ℂ :=
  Matrix.of fun p q ↦ if p.2.1 = q.2.1 then K q.2.1 (p.1, p.2.2) (q.1, q.2.2) else 0

theorem sum_conjTranspose_diagOverT_mul_self {L : Hw X Z} {A' B' R : Type}
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] [Fintype R]
    (K : ConsistentT X Z L → R → Matrix (B' × ClsReg X Z S M') (A' × ClsReg X Z S M') ℂ)
    (hK : ∀ t, ∑ r, (K t r)ᴴ * K t r = 1) :
    ∑ r, (diagOverT (S := S) (M' := M') fun t ↦ K t r)ᴴ *
      diagOverT (S := S) (M' := M') (fun t ↦ K t r) = 1 := by
  ext ⟨a₁, t₁, b₁⟩ ⟨a₂, t₂, b₂⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, diagOverT, of_apply]
  by_cases ht : t₁ = t₂
  · subst ht
    have hsum : ∀ r : R,
        (∑ p : B' × ConsistentT X Z L × ClsReg X Z S M',
          star (if p.2.1 = t₁ then K t₁ r (p.1, p.2.2) (a₁, b₁) else 0) *
            if p.2.1 = t₁ then K t₁ r (p.1, p.2.2) (a₂, b₂) else 0) =
        ((K t₁ r)ᴴ * K t₁ r) (a₁, b₁) (a₂, b₂) := fun r ↦ by
      rw [Fintype.sum_prod_type]
      simp only [Matrix.mul_apply, conjTranspose_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single t₁ (fun y _ hy ↦ by
        refine Finset.sum_eq_zero fun _ _ ↦ ?_
        rw [ite_eq_right hy, star_zero, zero_mul]) (by simp)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [ite_eq_left rfl, ite_eq_left rfl]
    refine (Finset.sum_congr rfl fun r _ ↦ hsum r).trans ?_
    have h := congrFun (congrFun (hK t₁) (a₁, b₁)) (a₂, b₂)
    rw [Matrix.sum_apply, Matrix.one_apply] at h
    rw [h, Matrix.one_apply]
    by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;> simp [h1, h2]
  · have hzero : ∀ r : R,
        (∑ p : B' × ConsistentT X Z L × ClsReg X Z S M',
          star (if p.2.1 = t₁ then K t₁ r (p.1, p.2.2) (a₁, b₁) else 0) *
            if p.2.1 = t₂ then K t₂ r (p.1, p.2.2) (a₂, b₂) else 0) = 0 := fun r ↦ by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases hy : p.2.1 = t₁
      · have hy2 : p.2.1 ≠ t₂ := hy ▸ ht
        rw [ite_eq_right hy2, mul_zero]
      · rw [ite_eq_right hy, star_zero, zero_mul]
    refine (Finset.sum_congr rfl fun r _ ↦ hzero r).trans ?_
    rw [Finset.sum_const_zero, Matrix.one_apply_ne (fun h ↦ ht (Prod.mk.inj (Prod.mk.inj h).2).1)]

/-- Build a `SubInstrument` for each port of `mixSpec` from a complete Kraus family. -/
noncomputable def mkFnMixStep (t : (Z → X) × (X → Z) × (X → Z)) :
    ∀ i : (mixSpec X Z S M' m).Port,
      SubInstrument ((mixSpec X Z S M' m).In i × QReg.of (ClsReg X Z S M'))
        ((mixSpec X Z S M' m).Out i × QReg.of (ClsReg X Z S M')) ((mixSpec X Z S M' m).Result i)
  | .inl (.inl (.inl (.inl .h))) =>
      show SubInstrument ((Z × X) × ClsReg X Z S M') ((Z × X) × ClsReg X Z S M') Unit from
      SubInstrument.ofKraus (fun _ : Unit ↦
        tableOracle (fun b : ClsReg X Z S M' ↦ (overwrite b.1 t).1))
        (by rw [Fintype.sum_unique]; exact conjTranspose_tableOracle_mul_self _)
  | .inl (.inl (.inl (.inl .k))) =>
      show SubInstrument ((X × Z) × ClsReg X Z S M') ((X × Z) × ClsReg X Z S M') Unit from
      SubInstrument.ofKraus (fun _ : Unit ↦
        tableOracle (fun b : ClsReg X Z S M' ↦ (overwrite b.1 t).2.1))
        (by rw [Fintype.sum_unique]; exact conjTranspose_tableOracle_mul_self _)
  | .inl (.inl (.inl (.inl .k'))) =>
      show SubInstrument ((X × Z) × ClsReg X Z S M') ((X × Z) × ClsReg X Z S M') Unit from
      SubInstrument.ofKraus (fun _ : Unit ↦
        tableOracle (fun b : ClsReg X Z S M' ↦ (overwrite b.1 t).2.2))
        (by rw [Fintype.sum_unique]; exact conjTranspose_tableOracle_mul_self _)
  | .inl (.inl (.inl (.inr (.readH z upd)))) =>
      show SubInstrument (Unit × ClsReg X Z S M') (Unit × ClsReg X Z S M')
          (Option X × (Finset S × M')) from
      SubInstrument.ofKraus (fnMixKraus (m := m) t (.inl (.inl (.inl (.inr (.readH z upd))))))
        (sum_conjTranspose_detClsKraus_mul_self _ _
          fun _ _ h1 h2 ↦ Prod.ext (Prod.mk.inj h2).1 (Prod.mk.inj h1).2)
  | .inl (.inl (.inl (.inr (.readK x upd)))) =>
      show SubInstrument (Unit × ClsReg X Z S M') (Unit × ClsReg X Z S M')
          (Option Z × (Finset S × M')) from
      SubInstrument.ofKraus (fnMixKraus (m := m) t (.inl (.inl (.inl (.inr (.readK x upd))))))
        (sum_conjTranspose_detClsKraus_mul_self _ _
          fun _ _ h1 h2 ↦ Prod.ext (Prod.mk.inj h2).1 (Prod.mk.inj h1).2)
  | .inl (.inl (.inl (.inr (.readK' x upd)))) =>
      show SubInstrument (Unit × ClsReg X Z S M') (Unit × ClsReg X Z S M')
          (Option Z × (Finset S × M')) from
      SubInstrument.ofKraus (fnMixKraus (m := m) t (.inl (.inl (.inl (.inr (.readK' x upd))))))
        (sum_conjTranspose_detClsKraus_mul_self _ _
          fun _ _ h1 h2 ↦ Prod.ext (Prod.mk.inj h2).1 (Prod.mk.inj h1).2)
  | .inl (.inl (.inr (.programH z v))) =>
      show SubInstrument (Unit × ClsReg X Z S M') (Unit × ClsReg X Z S M')
          (Option X × Option X) from
      SubInstrument.ofKraus (fnMixKraus (m := m) t (.inl (.inl (.inr (.programH z v)))))
        (sum_conjTranspose_detClsKraus_mul_self _ _ fun b₁ b₂ h1 h2 ↦ by
          obtain ⟨h2', hm⟩ := Prod.mk.inj h2
          obtain ⟨h2a, h2bc⟩ := Prod.mk.inj h2'
          obtain ⟨h2b, h2c⟩ := Prod.mk.inj h2bc
          have hz := (Prod.mk.inj h1).2
          refine Prod.ext (Prod.ext (funext fun z' ↦ ?_) (Prod.ext h2b h2c)) hm
          by_cases he : z' = z
          · subst he; exact hz
          · simpa [Function.update_of_ne he] using congrFun h2a z')
  | .inl (.inl (.inr (.programK x v))) =>
      show SubInstrument (Unit × ClsReg X Z S M') (Unit × ClsReg X Z S M')
          (Option Z × Option Z) from
      SubInstrument.ofKraus (fnMixKraus (m := m) t (.inl (.inl (.inr (.programK x v)))))
        (sum_conjTranspose_detClsKraus_mul_self _ _ fun b₁ b₂ h1 h2 ↦ by
          obtain ⟨h2', hm⟩ := Prod.mk.inj h2
          obtain ⟨h2a, h2bc⟩ := Prod.mk.inj h2'
          obtain ⟨h2b, h2c⟩ := Prod.mk.inj h2bc
          have hx := (Prod.mk.inj h1).2
          refine Prod.ext (Prod.ext h2a (Prod.ext (funext fun x' ↦ ?_) h2c)) hm
          by_cases he : x' = x
          · subst he; exact hx
          · simpa [Function.update_of_ne he] using congrFun h2b x')
  | .inl (.inl (.inr (.programK' x v))) =>
      show SubInstrument (Unit × ClsReg X Z S M') (Unit × ClsReg X Z S M')
          (Option Z × Option Z) from
      SubInstrument.ofKraus (fnMixKraus (m := m) t (.inl (.inl (.inr (.programK' x v)))))
        (sum_conjTranspose_detClsKraus_mul_self _ _ fun b₁ b₂ h1 h2 ↦ by
          obtain ⟨h2', hm⟩ := Prod.mk.inj h2
          obtain ⟨h2a, h2bc⟩ := Prod.mk.inj h2'
          obtain ⟨h2b, h2c⟩ := Prod.mk.inj h2bc
          have hx := (Prod.mk.inj h1).2
          refine Prod.ext (Prod.ext h2a (Prod.ext h2b (funext fun x' ↦ ?_))) hm
          by_cases he : x' = x
          · subst he; exact hx
          · simpa [Function.update_of_ne he] using congrFun h2c x')
  | .inl (.inr T) =>
      show SubInstrument (Unit × ClsReg X Z S M') (Unit × ClsReg X Z S M') (Finset S × M') from
      SubInstrument.ofKraus (fnMixKraus (m := m) t (.inl (.inr T)))
        (sum_conjTranspose_detClsKraus_mul_self _ _
          fun _ _ h1 h2 ↦ Prod.ext (Prod.mk.inj h2).1 h1)
  | .inr c =>
      show SubInstrument (Lane X Z c × ClsReg X Z S M') (Lane X Z c × ClsReg X Z S M') Unit from
      SubInstrument.ofKraus (fun _ : Unit ↦
        tableOracle (layerRead (fun p (b : ClsReg X Z S M') ↦ funAt (overwrite b.1 t) p) c))
        (by
          rw [Fintype.sum_unique]
          exact conjTranspose_tableOracle_mul_self
            (layerRead (fun p (b : ClsReg X Z S M') ↦ funAt (overwrite b.1 t) p) c))

/-- The fixed-function runtime on `mixSpec X Z S M' m` with register `ClsReg X Z S M'`. -/
@[reducible]
noncomputable def fnMixR (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M') :
    QuantumRuntime (mixSpec X Z S M' m) where
  D := QReg.of (ClsReg X Z S M')
  init := SubState.basis (hwEmpty X Z, m₀)
  step := mkFnMixStep t

theorem fnMixR_branch (t : (Z → X) × (X → Z) × (X → Z)) (m₀ : Finset S × M') :
    ∀ i r, ((fnMixR (m := m) t m₀).step i).branch r = MatrixMap.conj (fnMixKraus t i r) := by
  intro i r
  rcases i with ((((_ | _ | _) | (_ | _ | _)) | (_ | _ | _)) | T) | c <;>
    (simp only [fnMixR, mkFnMixStep, SubInstrument.ofKraus]; rfl)

/-- Build the purified step over `ConsistentT X Z L` port by port. -/
noncomputable def mkPurMixStep (L : Hw X Z) :
    ∀ i : (mixSpec X Z S M' m).Port,
      SubInstrument ((mixSpec X Z S M' m).In i × QReg.of (ConsistentT X Z L × ClsReg X Z S M'))
        ((mixSpec X Z S M' m).Out i × QReg.of (ConsistentT X Z L × ClsReg X Z S M'))
        ((mixSpec X Z S M' m).Result i)
  | .inl (.inl (.inl (.inl .h))) =>
      show SubInstrument ((Z × X) × (ConsistentT X Z L × ClsReg X Z S M'))
          ((Z × X) × (ConsistentT X Z L × ClsReg X Z S M')) Unit from
      SubInstrument.ofKraus
        (fun r : Unit ↦ diagOverT (fun t : ConsistentT X Z L ↦ fnMixKraus (m := m) t.val (.inl (.inl (.inl (.inl .h)))) r))
        (sum_conjTranspose_diagOverT_mul_self _ fun t ↦ by
          rw [Fintype.sum_unique]
          exact conjTranspose_tableOracle_mul_self (fun b : ClsReg X Z S M' ↦ (overwrite b.1 t.val).1))
  | .inl (.inl (.inl (.inl .k))) =>
      show SubInstrument ((X × Z) × (ConsistentT X Z L × ClsReg X Z S M'))
          ((X × Z) × (ConsistentT X Z L × ClsReg X Z S M')) Unit from
      SubInstrument.ofKraus
        (fun r : Unit ↦ diagOverT (fun t : ConsistentT X Z L ↦ fnMixKraus (m := m) t.val (.inl (.inl (.inl (.inl .k)))) r))
        (sum_conjTranspose_diagOverT_mul_self _ fun t ↦ by
          rw [Fintype.sum_unique]
          exact conjTranspose_tableOracle_mul_self (fun b : ClsReg X Z S M' ↦ (overwrite b.1 t.val).2.1))
  | .inl (.inl (.inl (.inl .k'))) =>
      show SubInstrument ((X × Z) × (ConsistentT X Z L × ClsReg X Z S M'))
          ((X × Z) × (ConsistentT X Z L × ClsReg X Z S M')) Unit from
      SubInstrument.ofKraus
        (fun r : Unit ↦ diagOverT (fun t : ConsistentT X Z L ↦ fnMixKraus (m := m) t.val (.inl (.inl (.inl (.inl .k')))) r))
        (sum_conjTranspose_diagOverT_mul_self
          (K := fun (t : ConsistentT X Z L) (r : Unit) ↦ fnMixKraus (m := m) t.val (.inl (.inl (.inl (.inl .k')))) r)
          fun t ↦ by
            rw [Fintype.sum_unique]
            exact conjTranspose_tableOracle_mul_self (fun b : ClsReg X Z S M' ↦ (overwrite b.1 t.val).2.2))
  | .inl (.inl (.inl (.inr (.readH z upd)))) =>
      show SubInstrument (Unit × (ConsistentT X Z L × ClsReg X Z S M'))
          (Unit × (ConsistentT X Z L × ClsReg X Z S M')) (Option X × (Finset S × M')) from
      SubInstrument.ofKraus
        (fun r ↦ diagOverT (fun t : ConsistentT X Z L ↦
          fnMixKraus (m := m) t.val (.inl (.inl (.inl (.inr (.readH z upd))))) r))
        (sum_conjTranspose_diagOverT_mul_self _ fun _ ↦
          sum_conjTranspose_detClsKraus_mul_self _ _
            fun _ _ h1 h2 ↦ Prod.ext (Prod.mk.inj h2).1 (Prod.mk.inj h1).2)
  | .inl (.inl (.inl (.inr (.readK x upd)))) =>
      show SubInstrument (Unit × (ConsistentT X Z L × ClsReg X Z S M'))
          (Unit × (ConsistentT X Z L × ClsReg X Z S M')) (Option Z × (Finset S × M')) from
      SubInstrument.ofKraus
        (fun r ↦ diagOverT (fun t : ConsistentT X Z L ↦
          fnMixKraus (m := m) t.val (.inl (.inl (.inl (.inr (.readK x upd))))) r))
        (sum_conjTranspose_diagOverT_mul_self _ fun _ ↦
          sum_conjTranspose_detClsKraus_mul_self _ _
            fun _ _ h1 h2 ↦ Prod.ext (Prod.mk.inj h2).1 (Prod.mk.inj h1).2)
  | .inl (.inl (.inl (.inr (.readK' x upd)))) =>
      show SubInstrument (Unit × (ConsistentT X Z L × ClsReg X Z S M'))
          (Unit × (ConsistentT X Z L × ClsReg X Z S M')) (Option Z × (Finset S × M')) from
      SubInstrument.ofKraus
        (fun r ↦ diagOverT (fun t : ConsistentT X Z L ↦
          fnMixKraus (m := m) t.val (.inl (.inl (.inl (.inr (.readK' x upd))))) r))
        (sum_conjTranspose_diagOverT_mul_self _ fun _ ↦
          sum_conjTranspose_detClsKraus_mul_self _ _
            fun _ _ h1 h2 ↦ Prod.ext (Prod.mk.inj h2).1 (Prod.mk.inj h1).2)
  | .inl (.inl (.inr (.programH z v))) =>
      show SubInstrument (Unit × (ConsistentT X Z L × ClsReg X Z S M'))
          (Unit × (ConsistentT X Z L × ClsReg X Z S M')) (Option X × Option X) from
      SubInstrument.ofKraus
        (fun r ↦ diagOverT (fun t : ConsistentT X Z L ↦
          fnMixKraus (m := m) t.val (.inl (.inl (.inr (.programH z v)))) r))
        (sum_conjTranspose_diagOverT_mul_self _ fun _ ↦
          sum_conjTranspose_detClsKraus_mul_self _ _ fun b₁ b₂ h1 h2 ↦ by
            obtain ⟨h2', hm⟩ := Prod.mk.inj h2
            obtain ⟨h2a, h2bc⟩ := Prod.mk.inj h2'
            obtain ⟨h2b, h2c⟩ := Prod.mk.inj h2bc
            have hz := (Prod.mk.inj h1).2
            refine Prod.ext (Prod.ext (funext fun z' ↦ ?_) (Prod.ext h2b h2c)) hm
            by_cases he : z' = z
            · subst he; exact hz
            · simpa [Function.update_of_ne he] using congrFun h2a z')
  | .inl (.inl (.inr (.programK x v))) =>
      show SubInstrument (Unit × (ConsistentT X Z L × ClsReg X Z S M'))
          (Unit × (ConsistentT X Z L × ClsReg X Z S M')) (Option Z × Option Z) from
      SubInstrument.ofKraus
        (fun r ↦ diagOverT (fun t : ConsistentT X Z L ↦
          fnMixKraus (m := m) t.val (.inl (.inl (.inr (.programK x v)))) r))
        (sum_conjTranspose_diagOverT_mul_self _ fun _ ↦
          sum_conjTranspose_detClsKraus_mul_self _ _ fun b₁ b₂ h1 h2 ↦ by
            obtain ⟨h2', hm⟩ := Prod.mk.inj h2
            obtain ⟨h2a, h2bc⟩ := Prod.mk.inj h2'
            obtain ⟨h2b, h2c⟩ := Prod.mk.inj h2bc
            have hx := (Prod.mk.inj h1).2
            refine Prod.ext (Prod.ext h2a (Prod.ext (funext fun x' ↦ ?_) h2c)) hm
            by_cases he : x' = x
            · subst he; exact hx
            · simpa [Function.update_of_ne he] using congrFun h2b x')
  | .inl (.inl (.inr (.programK' x v))) =>
      show SubInstrument (Unit × (ConsistentT X Z L × ClsReg X Z S M'))
          (Unit × (ConsistentT X Z L × ClsReg X Z S M')) (Option Z × Option Z) from
      SubInstrument.ofKraus
        (fun r ↦ diagOverT (fun t : ConsistentT X Z L ↦
          fnMixKraus (m := m) t.val (.inl (.inl (.inr (.programK' x v)))) r))
        (sum_conjTranspose_diagOverT_mul_self _ fun _ ↦
          sum_conjTranspose_detClsKraus_mul_self _ _ fun b₁ b₂ h1 h2 ↦ by
            obtain ⟨h2', hm⟩ := Prod.mk.inj h2
            obtain ⟨h2a, h2bc⟩ := Prod.mk.inj h2'
            obtain ⟨h2b, h2c⟩ := Prod.mk.inj h2bc
            have hx := (Prod.mk.inj h1).2
            refine Prod.ext (Prod.ext h2a (Prod.ext h2b (funext fun x' ↦ ?_))) hm
            by_cases he : x' = x
            · subst he; exact hx
            · simpa [Function.update_of_ne he] using congrFun h2c x')
  | .inl (.inr T) =>
      show SubInstrument (Unit × (ConsistentT X Z L × ClsReg X Z S M'))
          (Unit × (ConsistentT X Z L × ClsReg X Z S M')) (Finset S × M') from
      SubInstrument.ofKraus
        (fun r ↦ diagOverT (fun t : ConsistentT X Z L ↦ fnMixKraus (m := m) t.val (.inl (.inr T)) r))
        (sum_conjTranspose_diagOverT_mul_self _ fun _ ↦
          sum_conjTranspose_detClsKraus_mul_self _ _
            fun _ _ h1 h2 ↦ Prod.ext (Prod.mk.inj h2).1 h1)
  | .inr c =>
      letI : DecidableEq (Lane X Z c) := inferInstance
      letI : Fintype (Lane X Z c) := inferInstance
      show SubInstrument (Lane X Z c × (ConsistentT X Z L × ClsReg X Z S M'))
          (Lane X Z c × (ConsistentT X Z L × ClsReg X Z S M')) Unit from
      SubInstrument.ofKraus
        (fun r : Unit ↦ diagOverT (fun t : ConsistentT X Z L ↦ fnMixKraus (m := m) t.val (.inr c) r))
        (sum_conjTranspose_diagOverT_mul_self _ fun t ↦ by
          rw [Fintype.sum_unique]
          exact conjTranspose_tableOracle_mul_self
            (layerRead (fun p (b : ClsReg X Z S M') ↦ funAt (overwrite b.1 t.val) p) c))

/-- The purified runtime over `ConsistentT X Z L × ClsReg X Z S M'`. -/
@[reducible]
noncomputable def purMixR (L : Hw X Z) (m₀ : Finset S × M') :
    QuantumRuntime (mixSpec X Z S M' m) where
  D := QReg.of (ConsistentT X Z L × ClsReg X Z S M')
  init := (uniformConsistentT L).prod (SubState.basis (hwEmpty X Z, m₀))
  step := mkPurMixStep L

theorem purMixR_branch (L : Hw X Z) (m₀ : Finset S × M') :
    ∀ i r, ((purMixR (m := m) L m₀).step i).branch r =
      MatrixMap.conj (diagOverT (fun t : ConsistentT X Z L ↦ fnMixKraus t.val i r)) := by
  intro i r
  rcases i with ((((_ | _ | _) | (_ | _ | _)) | (_ | _ | _)) | T) | c <;>
    (simp only [purMixR, mkPurMixStep, SubInstrument.ofKraus]; rfl)

attribute [irreducible] mkFnMixStep mkPurMixStep

/-- The isometry `V_L ⊗ 1` from `ConsistentT X Z L × ClsReg X Z S M'` into `HwReg`. -/
noncomputable def isoConsistent (L : Hw X Z) :
    Matrix (HwReg X Z (Finset S × M')) (ConsistentT X Z L × ClsReg X Z S M') ℂ :=
  tabulateConsistent L ⊗ₖ (1 : Matrix (ClsReg X Z S M') (ClsReg X Z S M') ℂ)

theorem conjTranspose_isoConsistent_mul_self (L : Hw X Z) :
    (isoConsistent (S := S) (M' := M') L)ᴴ * isoConsistent (S := S) (M' := M') L = 1 := by
  rw [isoConsistent, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    conjTranspose_tabulateConsistent_mul_self, Matrix.one_mul, one_kronecker_one]

/-- Intertwining helper for any `hwPort` (both scalar sponge ports and sublayer ports). -/
private theorem hwPort_mul_isoConsistent {A' Y' : Type} [Fintype A'] [DecidableEq A']
    [Fintype Y'] [DecidableEq Y'] [AddCommGroup Y']
    (L : Hw X Z) (rd : HwReg X Z (Finset S × M') → A' → Y')
    (rt : ConsistentT X Z L → ClsReg X Z S M' → A' → Y')
    (hagree : ∀ (D : DbReg X Z) (b : ClsReg X Z S M') (t : ConsistentT X Z L),
      (compressDbs X Z * tabulateConsistent L) D t ≠ 0 → rd (D, b) = rt t b) :
    hwPort rd * ((1 : Matrix (A' × Y') (A' × Y') ℂ) ⊗ₖ isoConsistent (S := S) (M' := M') L) =
      ((1 : Matrix (A' × Y') (A' × Y') ℂ) ⊗ₖ isoConsistent (S := S) (M' := M') L) *
        diagOverT (fun t : ConsistentT X Z L ↦ tableOracle (rt t)) := by
  have h1 : ((1 : Matrix (A' × Y') (A' × Y') ℂ) ⊗ₖ compressReg X Z (Finset S × M')) *
      (hwPort rd * ((1 : Matrix (A' × Y') (A' × Y') ℂ) ⊗ₖ isoConsistent (S := S) (M' := M') L)) =
    ((1 : Matrix (A' × Y') (A' × Y') ℂ) ⊗ₖ compressReg X Z (Finset S × M')) *
      (((1 : Matrix (A' × Y') (A' × Y') ℂ) ⊗ₖ isoConsistent (S := S) (M' := M') L) *
        diagOverT (fun t : ConsistentT X Z L ↦ tableOracle (rt t))) := by
    simp only [hwPort, ← Matrix.mul_assoc]
    rw [← mul_kronecker_mul, Matrix.one_mul, compressReg_mul_self, one_kronecker_one,
      Matrix.one_mul, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
    have hc : compressReg X Z (Finset S × M') * isoConsistent (S := S) (M' := M') L =
        (compressDbs X Z * tabulateConsistent L) ⊗ₖ
          (1 : Matrix (ClsReg X Z S M') (ClsReg X Z S M') ℂ) := by
      rw [compressReg, isoConsistent, ← mul_kronecker_mul, Matrix.one_mul]
    rw [hc]
    ext ⟨⟨a', y'⟩, D, b'⟩ ⟨⟨a, y⟩, t, b⟩
    simp only [Matrix.mul_apply, tableOracle, basisMatrix, kroneckerMap_apply, Matrix.one_apply,
      diagOverT, of_apply]
    rw [Fintype.sum_prod_type (f := fun q : (A' × Y') × HwReg X Z (Finset S × M') ↦ _),
      Finset.sum_comm,
      Finset.sum_eq_single (D, b') (fun q _ hq ↦ by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have : ¬((D, b') = q) := fun h ↦ hq h.symm
        simp [this]) (by simp),
      Finset.sum_eq_single (a', y' - rd (D, b') a') (fun p _ hp ↦ by
        have : ¬((a', y') = (p.1, p.2 + rd (D, b') p.1)) := by
          intro h
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          exact hp (Prod.ext h1.symm (by rw [h2, ← h1, add_sub_cancel_right]))
        simp [this]) (by simp)]
    rw [Fintype.sum_prod_type (f := fun q : (A' × Y') × (ConsistentT X Z L × ClsReg X Z S M') ↦ _),
      Finset.sum_comm,
      Finset.sum_eq_single (t, b) (fun q _ hq ↦ by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have : ¬(q.1 = t ∧ ((p.1, p.2), q.2) = ((a, y + rt t b a), b)) := by
          rintro ⟨h1, h2⟩
          exact hq (Prod.ext h1 (Prod.mk.inj h2).2)
        by_cases h1 : q.1 = t
        · have h2 : q.2 ≠ b := fun h ↦ hq (Prod.ext h1 h)
          simp [h1, h2]
        · simp [h1]) (by simp),
      Finset.sum_eq_single (a, y + rt t b a) (fun p _ hp ↦ by
        simp [hp]) (by simp)]
    simp only [↓reduceIte]
    by_cases hbb : b' = b
    · subst hbb
      simp only [↓reduceIte, mul_one]
      rw [← Matrix.mul_apply]
      by_cases hz : (compressDbs X Z * tabulateConsistent L) D t = 0
      · simp [hz]
      · have hrt := congrFun (hagree D b' t hz) a'
        by_cases ha : a' = a
        · subst ha
          by_cases hy : y' - rt t b' a' = y
          · have hy' : y' = y + rt t b' a' := eq_add_of_sub_eq hy
            simp [hy', hrt]
          · have hy' : y' ≠ y + rt t b' a' := fun h ↦ hy (by rw [h, add_sub_cancel_right])
            simp [hy, hy', hrt]
        · simp [ha]
    · simp [hbb]
  have h2 := congrArg (((1 : Matrix (A' × Y') (A' × Y') ℂ) ⊗ₖ compressReg X Z (Finset S × M')) * ·) h1
  simpa only [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, compressReg_mul_self,
    one_kronecker_one, Matrix.one_mul] using h2

/-- Intertwining helper for classical Kraus operators on `HwReg`. -/
private theorem clsKraus_mul_isoConsistent {R : Type} [DecidableEq R]
    (L : Hw X Z) (p : ClsReg X Z S M' → Prop) [DecidablePred p]
    (φ : ClsReg X Z S M' → ClsReg X Z S M')
    (Kdb : ClsReg X Z S M' → Matrix (DbReg X Z) (DbReg X Z) ℂ)
    (res : ConsistentT X Z L → ClsReg X Z S M' → R)
    (next : ConsistentT X Z L → ClsReg X Z S M' → ClsReg X Z S M')
    (r : R)
    (hact : ∀ b, p b → Kdb b * tabulateConsistent L =
        tabulateConsistent L * diagonal (fun t' : ConsistentT X Z L ↦
          if res t' b = r then (1 : ℂ) else 0))
    (hnext : ∀ b t, res t b = r → p b ∧ φ b = next t b) :
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ clsKraus p φ Kdb) *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ isoConsistent (S := S) (M' := M') L) =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ isoConsistent (S := S) (M' := M') L) *
        diagOverT (fun t : ConsistentT X Z L ↦ detClsKraus (res t) (next t) r) := by
  ext ⟨u', D', b'⟩ ⟨u, t, b⟩
  have hu : u' = u := Subsingleton.elim u' u; subst hu
  simp only [clsKraus, isoConsistent, diagOverT, detClsKraus, Matrix.mul_apply,
    kroneckerMap_apply, Matrix.one_apply, of_apply]
  rw [Fintype.sum_prod_type (f := fun p : Unit × HwReg X Z (Finset S × M') ↦ _),
    Fintype.sum_unique (f := fun _ : Unit ↦ _),
    Fintype.sum_prod_type (f := fun p : DbReg X Z × ClsReg X Z S M' ↦ _), Finset.sum_comm,
    Finset.sum_eq_single b (fun b'' _ hb'' ↦ by
      refine Finset.sum_eq_zero fun _ _ ↦ ?_; simp [hb'']) (by simp)]
  rw [Fintype.sum_prod_type (f := fun p : Unit × (ConsistentT X Z L × ClsReg X Z S M') ↦ _),
    Fintype.sum_unique (f := fun _ : Unit ↦ _),
    Fintype.sum_prod_type (f := fun p : ConsistentT X Z L × ClsReg X Z S M' ↦ _),
    Finset.sum_eq_single t (fun t' _ ht' ↦ by
      refine Finset.sum_eq_zero fun _ _ ↦ ?_; simp [ht']) (by simp),
    Finset.sum_eq_single (next t b) (fun b'' _ hb'' ↦ by
      have : ¬(res t b = r ∧ b'' = next t b) := fun h ↦ hb'' h.2
      simp [this]) (by simp)]
  simp only [↓reduceIte, one_mul, mul_one]
  by_cases hpb : p b ∧ b' = φ b
  · have hK := congrFun (congrFun (hact b hpb.1) D') t
    rw [mul_diagonal, Matrix.mul_apply] at hK
    rw [show (∑ x : DbReg X Z, (if p b ∧ b' = φ b then Kdb b D' x else 0) * tabulateConsistent L x t) =
        ∑ x : DbReg X Z, Kdb b D' x * tabulateConsistent L x t from
      Finset.sum_congr rfl fun _ _ ↦ by simp [hpb], hK]
    by_cases hr : res t b = r
    · have ⟨_, hfn⟩ := hnext b t hr
      rw [hpb.2, hfn]
      simp [hr]
    · simp [hr]
  · rw [show (∑ x : DbReg X Z, (if p b ∧ b' = φ b then Kdb b D' x else 0) * tabulateConsistent L x t) = 0 from
      Finset.sum_eq_zero fun _ _ ↦ by simp [hpb]]
    by_cases hr : res t b = r
    · have ⟨hp, hfn⟩ := hnext b t hr
      have hb' : b' ≠ next t b := fun h ↦ hpb ⟨hp, h.trans hfn.symm⟩
      simp [hb']
    · simp [hr]

private theorem mixKraus1_readH_mul_isoConsistent (L : Hw X Z) (m₀ : Finset S × M')
    (z : Z) (upd : (Finset S × M') → Option X → (Finset S × M'))
    (r : Option X × (Finset S × M')) :
    mixKraus1 X Z S M' m L m₀ (.inl (.inl (.inl (.inr (.readH z upd))))) r *
        ((1 : Matrix ((mixSpec X Z S M' m).In (.inl (.inl (.inl (.inr (.readH z upd))))))
            ((mixSpec X Z S M' m).In (.inl (.inl (.inl (.inr (.readH z upd)))))) ℂ) ⊗ₖ
          isoConsistent (S := S) (M' := M') L) =
      ((1 : Matrix ((mixSpec X Z S M' m).Out (.inl (.inl (.inl (.inr (.readH z upd))))))
            ((mixSpec X Z S M' m).Out (.inl (.inl (.inl (.inr (.readH z upd)))))) ℂ) ⊗ₖ
          isoConsistent (S := S) (M' := M') L) *
        diagOverT (fun t : ConsistentT X Z L ↦
          fnMixKraus t.val (.inl (.inl (.inl (.inr (.readH z upd))))) r) := by
  rcases r with ⟨r1, r2⟩
  dsimp only [mixSpec, recHwSpec, hwSpec, hwReadSpec, hwReadCmdSpec, QuantumOracleSpec.sum,
    mixKraus1, sumKraus, kraus1, readKraus1H, hwView, fnMixKraus]
  refine clsKraus_mul_isoConsistent L _ _ _ _ _ (r1, r2) (fun b h1 ↦ ?_)
    (fun b t h ↦ ⟨(Prod.mk.inj h).2, by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]⟩)
  dsimp only [hwView]
  rw [tabulateConsistent, ← mul_kronecker_mul, Matrix.one_mul, cellRead_mul_tabulateMask]
  ext D t'
  simp only [mul_diagonal, kroneckerMap_apply]
  by_cases h2 : some (eff1 b.1.1 t'.1.1 z) = r1
  · have h3 : (some ((overwrite b.1 (ConsistentT.val t')).1 z), b.2) = (r1, r2) := Prod.ext h2 h1
    simp only [h2, h3, ↓reduceIte, mul_one]
  · have h3 : ¬((some ((overwrite b.1 (ConsistentT.val t')).1 z), b.2) = (r1, r2)) :=
      fun h ↦ h2 (Prod.mk.inj h).1
    simp only [h2, h3, ↓reduceIte, mul_zero, zero_mul]

private theorem mixKraus1_readK_mul_isoConsistent (L : Hw X Z) (m₀ : Finset S × M')
    (x : X) (upd : (Finset S × M') → Option Z → (Finset S × M'))
    (r : Option Z × (Finset S × M')) :
    mixKraus1 X Z S M' m L m₀ (.inl (.inl (.inl (.inr (.readK x upd))))) r *
        ((1 : Matrix ((mixSpec X Z S M' m).In (.inl (.inl (.inl (.inr (.readK x upd))))))
            ((mixSpec X Z S M' m).In (.inl (.inl (.inl (.inr (.readK x upd)))))) ℂ) ⊗ₖ
          isoConsistent (S := S) (M' := M') L) =
      ((1 : Matrix ((mixSpec X Z S M' m).Out (.inl (.inl (.inl (.inr (.readK x upd))))))
            ((mixSpec X Z S M' m).Out (.inl (.inl (.inl (.inr (.readK x upd)))))) ℂ) ⊗ₖ
          isoConsistent (S := S) (M' := M') L) *
        diagOverT (fun t : ConsistentT X Z L ↦
          fnMixKraus t.val (.inl (.inl (.inl (.inr (.readK x upd))))) r) := by
  rcases r with ⟨r1, r2⟩
  dsimp only [mixSpec, recHwSpec, hwSpec, hwReadSpec, hwReadCmdSpec, QuantumOracleSpec.sum,
    mixKraus1, sumKraus, kraus1, readKraus1K, hwView, fnMixKraus]
  refine clsKraus_mul_isoConsistent L _ _ _ _ _ (r1, r2) (fun b h1 ↦ ?_)
    (fun b t h ↦ ⟨(Prod.mk.inj h).2, by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]⟩)
  dsimp only [hwView]
  rw [tabulateConsistent, ← mul_kronecker_mul, Matrix.one_mul, ← mul_kronecker_mul,
    Matrix.one_mul, cellRead_mul_tabulateMask]
  ext D t'
  simp only [mul_diagonal, kroneckerMap_apply]
  by_cases h2 : some (eff1 b.1.2.1 t'.2.1.1 x) = r1
  · have h3 : (some ((overwrite b.1 (ConsistentT.val t')).2.1 x), b.2) = (r1, r2) := Prod.ext h2 h1
    simp only [h2, h3, ↓reduceIte, mul_one]
  · have h3 : ¬((some ((overwrite b.1 (ConsistentT.val t')).2.1 x), b.2) = (r1, r2)) :=
      fun h ↦ h2 (Prod.mk.inj h).1
    simp only [h2, h3, ↓reduceIte, mul_zero, zero_mul]

private theorem mixKraus1_readK'_mul_isoConsistent (L : Hw X Z) (m₀ : Finset S × M')
    (x : X) (upd : (Finset S × M') → Option Z → (Finset S × M'))
    (r : Option Z × (Finset S × M')) :
    mixKraus1 X Z S M' m L m₀ (.inl (.inl (.inl (.inr (.readK' x upd))))) r *
        ((1 : Matrix ((mixSpec X Z S M' m).In (.inl (.inl (.inl (.inr (.readK' x upd))))))
            ((mixSpec X Z S M' m).In (.inl (.inl (.inl (.inr (.readK' x upd)))))) ℂ) ⊗ₖ
          isoConsistent (S := S) (M' := M') L) =
      ((1 : Matrix ((mixSpec X Z S M' m).Out (.inl (.inl (.inl (.inr (.readK' x upd))))))
            ((mixSpec X Z S M' m).Out (.inl (.inl (.inl (.inr (.readK' x upd)))))) ℂ) ⊗ₖ
          isoConsistent (S := S) (M' := M') L) *
        diagOverT (fun t : ConsistentT X Z L ↦
          fnMixKraus t.val (.inl (.inl (.inl (.inr (.readK' x upd))))) r) := by
  rcases r with ⟨r1, r2⟩
  dsimp only [mixSpec, recHwSpec, hwSpec, hwReadSpec, hwReadCmdSpec, QuantumOracleSpec.sum,
    mixKraus1, sumKraus, kraus1, readKraus1K', hwView, fnMixKraus]
  refine clsKraus_mul_isoConsistent L _ _ _ _ _ (r1, r2) (fun b h1 ↦ ?_)
    (fun b t h ↦ ⟨(Prod.mk.inj h).2, by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]⟩)
  dsimp only [hwView]
  rw [tabulateConsistent, ← mul_kronecker_mul, Matrix.one_mul, ← mul_kronecker_mul,
    Matrix.one_mul, cellRead_mul_tabulateMask]
  ext D t'
  simp only [mul_diagonal, kroneckerMap_apply]
  by_cases h2 : some (eff1 b.1.2.2 t'.2.2.1 x) = r1
  · have h3 : (some ((overwrite b.1 (ConsistentT.val t')).2.2 x), b.2) = (r1, r2) := Prod.ext h2 h1
    simp only [h2, h3, ↓reduceIte, mul_one]
  · have h3 : ¬((some ((overwrite b.1 (ConsistentT.val t')).2.2 x), b.2) = (r1, r2)) :=
      fun h ↦ h2 (Prod.mk.inj h).1
    simp only [h2, h3, ↓reduceIte, mul_zero]

private theorem mixKraus1_prog_mul_isoConsistent (L : Hw X Z) (m₀ : Finset S × M')
    (prg : HwProg X Z) (hi : AllowedPort (S := S) (M' := M') (m := m) L (.inl (.inl (.inr prg))))
    (r : prg.Result) :
    mixKraus1 X Z S M' m L m₀ (.inl (.inl (.inr prg))) r *
        ((1 : Matrix ((mixSpec X Z S M' m).In (.inl (.inl (.inr prg))))
            ((mixSpec X Z S M' m).In (.inl (.inl (.inr prg)))) ℂ) ⊗ₖ
          isoConsistent (S := S) (M' := M') L) =
      ((1 : Matrix ((mixSpec X Z S M' m).Out (.inl (.inl (.inr prg))))
            ((mixSpec X Z S M' m).Out (.inl (.inl (.inr prg)))) ℂ) ⊗ₖ
          isoConsistent (S := S) (M' := M') L) *
        diagOverT (fun t : ConsistentT X Z L ↦ fnMixKraus t.val (.inl (.inl (.inr prg))) r) := by
  cases prg with
  | programH z v =>
    rcases r with ⟨r1, r2⟩
    simp only [AllowedPort] at hi
    dsimp only [mixSpec, recHwSpec, hwSpec, hwProgSpec, QuantumOracleSpec.sum,
      mixKraus1, sumKraus, kraus1, hwProgKraus, programKrausH, fnMixKraus]
    refine clsKraus_mul_isoConsistent L _ _ _ _ _ (r1, r2) (fun b h1 ↦ ?_)
      (fun _ _ h ↦ ⟨(Prod.mk.inj h).2, rfl⟩)
    rw [tabulateConsistent, ← mul_kronecker_mul, Matrix.one_mul,
      cellDiscard_mul_tabulateMask L.1 hi r1, smul_kronecker]
    ext D t'
    simp only [mul_diagonal, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply]
    by_cases h2 : r1 = none
    · have h3 : ((none : Option X), b.1.1 z) = (r1, r2) := Prod.ext h2.symm h1
      simp only [h2, h3, ↓reduceIte, one_mul, mul_one]
    · have h3 : ¬(((none : Option X), b.1.1 z) = (r1, r2)) := fun h ↦ h2 (Prod.mk.inj h).1.symm
      simp only [h2, h3, ↓reduceIte, zero_mul, mul_zero]
  | programK x v =>
    rcases r with ⟨r1, r2⟩
    simp only [AllowedPort] at hi
    dsimp only [mixSpec, recHwSpec, hwSpec, hwProgSpec, QuantumOracleSpec.sum,
      mixKraus1, sumKraus, kraus1, hwProgKraus, programKrausK, fnMixKraus]
    refine clsKraus_mul_isoConsistent L _ _ _ _ _ (r1, r2) (fun b h1 ↦ ?_)
      (fun _ _ h ↦ ⟨(Prod.mk.inj h).2, rfl⟩)
    rw [tabulateConsistent, ← mul_kronecker_mul, Matrix.one_mul, ← mul_kronecker_mul,
      Matrix.one_mul, cellDiscard_mul_tabulateMask L.2.1 hi r1, smul_kronecker, kronecker_smul]
    ext D t'
    simp only [mul_diagonal, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply]
    by_cases h2 : r1 = none
    · have h3 : ((none : Option Z), b.1.2.1 x) = (r1, r2) := Prod.ext h2.symm h1
      simp only [h2, h3, ↓reduceIte, one_mul, mul_one]
    · have h3 : ¬(((none : Option Z), b.1.2.1 x) = (r1, r2)) := fun h ↦ h2 (Prod.mk.inj h).1.symm
      simp only [h2, h3, ↓reduceIte, zero_mul, mul_zero]
  | programK' x v =>
    rcases r with ⟨r1, r2⟩
    simp only [AllowedPort] at hi
    dsimp only [mixSpec, recHwSpec, hwSpec, hwProgSpec, QuantumOracleSpec.sum,
      mixKraus1, sumKraus, kraus1, hwProgKraus, programKrausK', fnMixKraus]
    refine clsKraus_mul_isoConsistent L _ _ _ _ _ (r1, r2) (fun b h1 ↦ ?_)
      (fun _ _ h ↦ ⟨(Prod.mk.inj h).2, rfl⟩)
    rw [tabulateConsistent, ← mul_kronecker_mul, Matrix.one_mul, ← mul_kronecker_mul,
      Matrix.one_mul, cellDiscard_mul_tabulateMask L.2.2 hi r1, kronecker_smul, kronecker_smul]
    ext D t'
    simp only [mul_diagonal, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply]
    by_cases h2 : r1 = none
    · have h3 : ((none : Option Z), b.1.2.2 x) = (r1, r2) := Prod.ext h2.symm h1
      simp only [h2, h3, ↓reduceIte, one_mul, mul_one]
    · have h3 : ¬(((none : Option Z), b.1.2.2 x) = (r1, r2)) := fun h ↦ h2 (Prod.mk.inj h).1.symm
      simp only [h2, h3, ↓reduceIte, zero_mul, mul_zero]

/-- Key Kraus intertwining across all allowed ports of `mixSpec`. -/
theorem mixKraus1_mul_isoConsistent (L : Hw X Z) (m₀ : Finset S × M')
    (i : (mixSpec X Z S M' m).Port) (hi : AllowedPort L i)
    (r : (mixSpec X Z S M' m).Result i) :
    mixKraus1 X Z S M' m L m₀ i r *
        ((1 : Matrix ((mixSpec X Z S M' m).In i) ((mixSpec X Z S M' m).In i) ℂ) ⊗ₖ
          isoConsistent (S := S) (M' := M') L) =
      ((1 : Matrix ((mixSpec X Z S M' m).Out i) ((mixSpec X Z S M' m).Out i) ℂ) ⊗ₖ
          isoConsistent (S := S) (M' := M') L) *
        diagOverT (fun t : ConsistentT X Z L ↦ fnMixKraus t.val i r) := by
  rcases i with (((p | rad) | prg) | T) | c
  · cases p with
    | h => exact hwPort_mul_isoConsistent L _ _ fun D b t hne ↦
        read1_eq_funAt_overwrite L b.1 b.2 D t hne .h
    | k => exact hwPort_mul_isoConsistent L _ _ fun D b t hne ↦
        read1_eq_funAt_overwrite L b.1 b.2 D t hne .k
    | k' => exact hwPort_mul_isoConsistent L _ _ fun D b t hne ↦
        read1_eq_funAt_overwrite L b.1 b.2 D t hne .k'
  · cases rad with
    | readH z upd => exact mixKraus1_readH_mul_isoConsistent L m₀ z upd r
    | readK x upd => exact mixKraus1_readK_mul_isoConsistent L m₀ x upd r
    | readK' x upd => exact mixKraus1_readK'_mul_isoConsistent L m₀ x upd r
  · exact mixKraus1_prog_mul_isoConsistent L m₀ prg hi r
  · have hrec (r' : Finset S × M') :
        mixKraus1 X Z S M' m L m₀ (.inl (.inr T)) r' *
            ((1 : Matrix ((mixSpec X Z S M' m).In (.inl (.inr T)))
                ((mixSpec X Z S M' m).In (.inl (.inr T))) ℂ) ⊗ₖ
              isoConsistent (S := S) (M' := M') L) =
          ((1 : Matrix ((mixSpec X Z S M' m).Out (.inl (.inr T)))
                ((mixSpec X Z S M' m).Out (.inl (.inr T))) ℂ) ⊗ₖ
              isoConsistent (S := S) (M' := M') L) *
            diagOverT (fun t : ConsistentT X Z L ↦ fnMixKraus t.val (.inl (.inr T)) r') := by
      dsimp only [mixSpec, recHwSpec, recSpec, QuantumOracleSpec.sum, mixKraus1, sumKraus,
        recKraus, fnMixKraus]
      refine clsKraus_mul_isoConsistent L _ _ _ _ _ r' (fun b h1 ↦ ?_) (fun _ _ h ↦ ⟨h, rfl⟩)
      rw [Matrix.one_mul]
      ext D t'
      simp only [mul_diagonal, h1, ↓reduceIte, mul_one]
    exact hrec r
  · exact hwPort_mul_isoConsistent L _ _ fun D b t hne ↦ by
      funext a j
      exact congrFun (read1_eq_funAt_overwrite L b.1 b.2 D t hne (c j)) (a j)

private theorem fail_step_intertwine {A B C D : Type} (f : MatrixMap A B) (g : MatrixMap C D) :
    (0 : MatrixMap B D) ∘ₗ f = g ∘ₗ (0 : MatrixMap A C) := by
  rw [LinearMap.zero_comp, LinearMap.comp_zero]

private theorem mix1R_restrict_step_intertwine (L : Hw X Z) (m₀ : Finset S × M')
    (i : (mixSpec X Z S M' m).Port) (r : (mixSpec X Z S M' m).Result i) :
    ((restrictRuntime (AllowedPort L) (mix1R X Z m L m₀)).step i).branch r ∘ₗ
      (MatrixMap.conj (isoConsistent (S := S) (M' := M') L)).amplifyLeft
        ((mixSpec X Z S M' m).In i) =
    (MatrixMap.conj (isoConsistent L)).amplifyLeft ((mixSpec X Z S M' m).Out i) ∘ₗ
      ((restrictRuntime (AllowedPort L) (purMixR L m₀)).step i).branch r := by
  by_cases hi : AllowedPort L i
  · simp only [restrictRuntime, hi, ↓reduceIte]
    have hm := mix1R_branch (X := X) (Z := Z) (S := S) (M' := M') m L m₀ i r
    have hp := purMixR_branch (X := X) (Z := Z) (S := S) (M' := M') (m := m) L m₀ i r
    have hstep' :
        MatrixMap.conj (mixKraus1 X Z S M' m L m₀ i r) ∘ₗ
          (MatrixMap.conj (isoConsistent (S := S) (M' := M') L)).amplifyLeft
            ((mixSpec X Z S M' m).In i) =
        (MatrixMap.conj (isoConsistent (S := S) (M' := M') L)).amplifyLeft
            ((mixSpec X Z S M' m).Out i) ∘ₗ
          MatrixMap.conj (diagOverT (fun t : ConsistentT X Z L ↦ fnMixKraus t.val i r)) := by
      rw [MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul, ← MatrixMap.conj_mul,
        mixKraus1_mul_isoConsistent L m₀ i hi r]
    rw [hm, hp]
    exact hstep'
  · simp only [restrictRuntime, hi, ↓reduceIte, SubInstrument.fail, DSubInstrument.fail,
      Pi.zero_apply]
    exact fail_step_intertwine _ _

private theorem mix1R_init_eq_conj_purMixR (L : Hw X Z) (m₀ : Finset S × M') :
    MatrixMap.conj (isoConsistent (S := S) (M' := M') L) (purMixR (m := m) L m₀).init.matrix =
      (mix1R X Z m L m₀).init.matrix := by
  change MatrixMap.conj (isoConsistent (S := S) (M' := M') L)
      ((uniformConsistentT L).prod (SubState.basis (hwEmpty X Z, m₀))).matrix =
    (initHw X Z m₀).matrix
  rw [SubState.matrix_prod, isoConsistent, conj_kronecker_kronecker,
    conj_tabulateConsistent_init, MatrixMap.conj_apply, Matrix.one_mul, conjTranspose_one,
    Matrix.mul_one, ← SubState.matrix_prod, SubState.basis_prod_basis]
  rfl

private theorem evalDistMap_mix1R_eq_purMixR (L : Hw X Z) (m₀ : Finset S × M')
    {Y : QReg → Type} {A : QReg} (x : QuantumComp LocalSig.instruments (mixSpec X Z S M' m) Y A)
    (hx : OnlyPorts (AllowedPort L) x) (ρ : SubState A) {γ : Type*} [MeasurableSpace γ]
    (f : (Σ u, Y u) → γ) :
    (mix1R X Z m L m₀).evalDistMap .instruments x ρ f =
      (purMixR L m₀).evalDistMap .instruments x ρ f := by
  have hsim : ∀ p : Σ u, Y u,
      ((restrictRuntime (AllowedPort (S := S) (M' := M') (m := m) L) (mix1R X Z m L m₀)).jointPost
        .instruments x ρ p).matrix.trace =
      ((restrictRuntime (AllowedPort (S := S) (M' := M') (m := m) L) (purMixR L m₀)).jointPost
        .instruments x ρ p).matrix.trace := fun p ↦ by
    have hs := QuantumRuntime.simulation
      (R₁ := restrictRuntime (AllowedPort L) (purMixR L m₀))
      (R₂ := restrictRuntime (AllowedPort L) (mix1R X Z m L m₀))
      (V := MatrixMap.conj (isoConsistent L)) .instruments
      (mix1R_restrict_step_intertwine L m₀) x p
    have h' := LinearMap.congr_fun hs (ρ.matrix ⊗ₖ (purMixR (m := m) L m₀).init.matrix)
    have htr : (((restrictRuntime (AllowedPort L) (mix1R X Z m L m₀)).run .instruments x).branch p
        (ρ.matrix ⊗ₖ (mix1R X Z m L m₀).init.matrix)).trace =
      (((MatrixMap.conj (isoConsistent (S := S) (M' := M') L)).amplifyLeft p.1)
        (((restrictRuntime (AllowedPort L) (purMixR L m₀)).run .instruments x).branch p
          (ρ.matrix ⊗ₖ (purMixR (m := m) L m₀).init.matrix))).trace := by
      have h1 : (MatrixMap.conj (isoConsistent (S := S) (M' := M') L)).amplifyLeft A
          (ρ.matrix ⊗ₖ (purMixR (m := m) L m₀).init.matrix) =
          ρ.matrix ⊗ₖ (mix1R X Z m L m₀).init.matrix := by
        rw [MatrixMap.amplifyLeft_kronecker, mix1R_init_eq_conj_purMixR L m₀]; rfl
      exact congrArg Matrix.trace
        ((congrArg (((restrictRuntime (AllowedPort L) (mix1R X Z m L m₀)).run .instruments x).branch p)
          h1.symm).trans h')
    rw [QuantumRuntime.matrix_jointPost, QuantumRuntime.matrix_jointPost]
    dsimp only [restrictRuntime]
    rw [htr, MatrixMap.amplifyLeft_conj, MatrixMap.conj_apply, Matrix.trace_mul_cycle,
      conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      conjTranspose_isoConsistent_mul_self, one_kronecker_one, Matrix.one_mul]
  rw [← evalDistMap_restrictRuntime (AllowedPort L) (mix1R X Z m L m₀) x hx ρ f]
  have h12 : (restrictRuntime (AllowedPort L) (mix1R X Z m L m₀)).evalDistMap .instruments x ρ f =
      (restrictRuntime (AllowedPort L) (purMixR L m₀)).evalDistMap .instruments x ρ f := by
    refine Measure.ext fun E hE ↦ ?_
    simp only [QuantumRuntime.evalDistMap_apply _ _ _ _ _ hE, hsim]
  rw [h12, evalDistMap_restrictRuntime (AllowedPort L) (purMixR L m₀) x hx ρ f]

private def rowT (L : Hw X Z) (t : ConsistentT X Z L) :
    Matrix (ClsReg X Z S M') (ConsistentT X Z L × ClsReg X Z S M') ℂ :=
  Matrix.of fun b' p ↦ if p.1 = t ∧ p.2 = b' then 1 else 0

private theorem sum_conjTranspose_rowT_mul_self (L : Hw X Z) :
    ∑ t : ConsistentT X Z L, (rowT (S := S) (M' := M') L t)ᴴ * rowT L t = 1 := by
  ext ⟨t₁, b₁⟩ ⟨t₂, b₂⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, rowT, of_apply]
  rw [Finset.sum_eq_single t₁ (fun t _ ht ↦ by
        refine Finset.sum_eq_zero fun _ _ ↦ ?_; simp [Ne.symm ht]) (by simp)]
  rw [Finset.sum_eq_single b₁ (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
  rw [Matrix.one_apply]
  by_cases ht : t₁ = t₂ <;> by_cases hb : b₁ = b₂ <;> simp [ht, hb, eq_comm]

private theorem rowT_step_intertwine (L : Hw X Z) (m₀ : Finset S × M')
    (t : ConsistentT X Z L) (i : (mixSpec X Z S M' m).Port)
    (r : (mixSpec X Z S M' m).Result i) :
    ((fnMixR t.val m₀).step i).branch r ∘ₗ
      (MatrixMap.conj (rowT L t)).amplifyLeft ((mixSpec X Z S M' m).In i) =
    (MatrixMap.conj (rowT L t)).amplifyLeft ((mixSpec X Z S M' m).Out i) ∘ₗ
      ((purMixR L m₀).step i).branch r := by
  rw [fnMixR_branch, purMixR_branch, MatrixMap.amplifyLeft_conj,
    ← MatrixMap.conj_mul, ← MatrixMap.conj_mul]
  congr 1
  ext ⟨o, b'⟩ ⟨a, t', b⟩
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, rowT, diagOverT, of_apply]
  rw [Fintype.sum_prod_type,
    Finset.sum_eq_single a (fun a' _ ha' ↦ by
      refine Finset.sum_eq_zero fun _ _ ↦ ?_; simp [ha']) (by simp),
    Finset.sum_eq_single b (fun b'' _ hb'' ↦ by
      have : ¬(t' = t ∧ b = b'') := fun h ↦ hb'' h.2.symm; simp [this]) (by simp)]
  rw [Fintype.sum_prod_type,
    Finset.sum_eq_single o (fun o' _ ho' ↦ by
      refine Finset.sum_eq_zero fun _ _ ↦ ?_; simp [Ne.symm ho']) (by simp),
    Fintype.sum_prod_type,
    Finset.sum_eq_single t (fun t'' _ ht'' ↦ by
      refine Finset.sum_eq_zero fun _ _ ↦ ?_; simp [ht'']) (by simp),
    Finset.sum_eq_single b' (fun b'' _ hb'' ↦ by simp [hb'']) (by simp)]
  by_cases ht : t' = t
  · subst ht; simp
  · simp [ht, Ne.symm ht]

private theorem rowT_init (L : Hw X Z) (m₀ : Finset S × M') (t : ConsistentT X Z L) :
    MatrixMap.conj (rowT L t) (purMixR (m := m) L m₀).init.matrix =
      ((((Fintype.card (ConsistentT X Z L) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : ℂ) •
        (fnMixR (m := m) t.val m₀).init.matrix := by
  have hdiag : (uniformConsistentT L).matrix t t =
      (((Fintype.card (ConsistentT X Z L) : ℝ≥0)⁻¹ : ℝ≥0) : ℂ) := by
    simp only [uniformConsistentT, SubState.matrix_prod, kroneckerMap_apply,
      uniformConsistent1_diag]
    rw [Fintype.card_prod, Fintype.card_prod]
    push_cast
    ring
  ext b₁ b₂
  simp only [MatrixMap.conj_apply, Matrix.mul_apply, conjTranspose_apply, rowT, of_apply,
    purMixR, fnMixR, SubState.matrix_prod, SubState.matrix_basis, kroneckerMap_apply,
    Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type,
    Finset.sum_eq_single t (fun t' _ ht' ↦ by
      refine Finset.sum_eq_zero fun _ _ ↦ ?_; simp [ht']) (by simp),
    Finset.sum_eq_single b₂ (fun b' _ hb' ↦ by simp [hb']) (by simp),
    Fintype.sum_prod_type,
    Finset.sum_eq_single t (fun t' _ ht' ↦ by
      refine Finset.sum_eq_zero fun _ _ ↦ ?_; simp [ht']) (by simp),
    Finset.sum_eq_single b₁ (fun b' _ hb' ↦ by simp [hb']) (by simp)]
  simp only [and_self, ↓reduceIte, one_mul, hdiag]
  by_cases h1 : (hwEmpty X Z, m₀) = b₁ <;> by_cases h2 : (hwEmpty X Z, m₀) = b₂ <;>
    simp [h1, h2]

/-- **Main runtime-1 equivalence**: for any program whose `program` calls only touch cells in
`dom L`, `mix1R X Z m L m₀` has the exact uniform average law over `ConsistentT X Z L` of
`fnMixR t.val m₀`. -/
theorem evalDistMap_mix1R_eq_avg_consistent (L : Hw X Z) (m₀ : Finset S × M')
    {Y : QReg → Type} {A : QReg} (x : QuantumComp LocalSig.instruments (mixSpec X Z S M' m) Y A)
    (hx : OnlyPorts (AllowedPort L) x) (ρ : SubState A) {γ : Type*} [MeasurableSpace γ]
    (f : (Σ u, Y u) → γ) :
    (mix1R X Z m L m₀).evalDistMap .instruments x ρ f =
      ∑ t : ConsistentT X Z L, (Fintype.card (ConsistentT X Z L) : ℝ≥0∞)⁻¹ •
        (fnMixR t.val m₀).evalDistMap .instruments x ρ f := by
  rw [evalDistMap_mix1R_eq_purMixR L m₀ x hx ρ f]
  have : Nonempty (ConsistentT X Z L) :=
    ⟨(Classical.choice (nonempty_consistent1 L.1),
      Classical.choice (nonempty_consistent1 L.2.1),
      Classical.choice (nonempty_consistent1 L.2.2))⟩
  have hne0 : (Fintype.card (ConsistentT X Z L) : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine (evalDistMap_eq_sum_of_rows (purMixR L m₀) (fun t ↦ fnMixR t.val m₀) (rowT L)
    (fun _ ↦ (Fintype.card (ConsistentT X Z L) : ℝ≥0)⁻¹)
    (sum_conjTranspose_rowT_mul_self L) (rowT_step_intertwine L m₀) (rowT_init L m₀)
    .instruments x ρ f).trans ?_
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [ENNReal.coe_inv hne0, ENNReal.coe_natCast]

end MixEquiv

end leanXMSS.QuantumGame.Xmss.MixBridge

end