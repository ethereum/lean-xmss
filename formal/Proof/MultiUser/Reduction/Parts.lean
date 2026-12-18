module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.DeriveFintype
public import Proof.MultiUser.Reduction.Formats

@[expose] public section

/-!
# The parts of an answer of the unified oracle

An answer of the unified oracle is a pair `y : HashOutput × XofOutput` (`Rng`). The hidden table
stores the answer of a node as parts, one per `Tag`; how wide each part is depends only on the kind
of the node (`kindWidth`), and the parts a node does not have are `BitVec 0`:

* a Keccak-256 node (`Kind.keccak`): `lo` (160 bits = `truncateHash y.1`), `hi` (96 bits), and
  `wide` (`XofOutput`);
* a SHAKE256 derivation of secrets (`Kind.secrets`): `narrow` (`HashOutput`) and `sec i` (160 bits
  = `secretOf i.val y.2`, for each `i : ChainIndex`, `80 × 160 = 12800 = 8 * xofBytes`);
* the key derivation (`Kind.keys`): `narrow` (`HashOutput`), `param` (160 bits = `keyParameter y.2`),
  `prf` (256 bits = `keyPrf y.2`), and `tail` (12384 bits = the remaining bits of `y.2`).
-/

namespace leanXMSS.MultiUser.Core

open leanXMSS.HashSig leanXMSS.Generic

/-- The remaining bits of `XofOutput` after `param` (160 bits) and `prf` (256 bits): `12384`. -/
def keyRestBits : ℕ := 8 * xofBytes - (digestBits + 256)

/-- The name of a part of an answer. -/
inductive Tag where
  | lo
  | hi
  | wide
  | narrow
  | sec (i : ChainIndex)
  | param
  | prf
  | tail
deriving DecidableEq, Fintype

/-- The kind of a node. -/
inductive Kind where
  | keccak
  | secrets
  | keys
deriving DecidableEq

/-- The width in bits of a part of the answer of a node of a kind; `0` for unused parts. -/
def kindWidth : Kind → Tag → ℕ
  | .keccak, .lo => digestBits
  | .keccak, .hi => 256 - digestBits
  | .keccak, .wide => 8 * xofBytes
  | .secrets, .narrow => 256
  | .secrets, .sec _ => digestBits
  | .keys, .narrow => 256
  | .keys, .param => digestBits
  | .keys, .prf => 256
  | .keys, .tail => keyRestBits
  | _, _ => 0

theorem bitVec_zero_eq (x y : BitVec 0) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk; omega

/-! ## Splitting `HashOutput` and `XofOutput` (symbolic, no large exponent evaluation) -/

/-- Join `lo : Digest` (160 bits) and `hi : BitVec 96` into `HashOutput` (`BitVec 256`). -/
def joinLoHi (lo : Digest) (hi : BitVec (256 - digestBits)) : HashOutput :=
  BitVec.ofNat 256 (lo.toNat + 2 ^ digestBits * hi.toNat)

theorem joinLoHi_toNat (lo : Digest) (hi : BitVec (256 - digestBits)) :
    (joinLoHi lo hi).toNat = lo.toNat + 2 ^ digestBits * hi.toNat := by
  rw [joinLoHi, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have hlo := lo.isLt
  have hhi := hi.isLt
  have hpow : (2 : ℕ) ^ 256 = 2 ^ digestBits * 2 ^ (256 - digestBits) := by
    rw [← pow_add]; rfl
  rw [hpow]
  have h1 : hi.toNat + 1 ≤ 2 ^ (256 - digestBits) := hhi
  calc lo.toNat + 2 ^ digestBits * hi.toNat
      < 2 ^ digestBits + 2 ^ digestBits * hi.toNat := Nat.add_lt_add_right hlo _
    _ = 2 ^ digestBits * (hi.toNat + 1) := by ring
    _ ≤ 2 ^ digestBits * 2 ^ (256 - digestBits) := Nat.mul_le_mul_left _ h1

/-- Split `HashOutput` (`BitVec 256`) into `lo : Digest` (`160` bits) and `hi : BitVec 96`. -/
def loHiEquiv : HashOutput ≃ Digest × BitVec (256 - digestBits) where
  toFun y := (truncateHash y, y.extractLsb' digestBits (256 - digestBits))
  invFun p := joinLoHi p.1 p.2
  left_inv y := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [truncateHash]
    rw [joinLoHi_toNat, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
      Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow]
    have hdiv : y.toNat / 2 ^ digestBits < 2 ^ (256 - digestBits) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
      exact y.isLt
    rw [Nat.mod_eq_of_lt hdiv, Nat.mod_add_div]
  right_inv p := by
    rcases p with ⟨lo, hi⟩
    refine Prod.ext (BitVec.eq_of_toNat_eq ?_) (BitVec.eq_of_toNat_eq ?_)
    · dsimp only [truncateHash]
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, joinLoHi_toNat,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lo.isLt]
    · rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, joinLoHi_toNat,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt lo.isLt, Nat.zero_add,
        Nat.mod_eq_of_lt hi.isLt]

@[simp] theorem truncateHash_loHiEquiv_symm (lo : Digest) (hi : BitVec (256 - digestBits)) :
    truncateHash (loHiEquiv.symm (lo, hi)) = lo :=
  congrArg Prod.fst (loHiEquiv.apply_symm_apply (lo, hi))

/-- The tail of `XofOutput` after `param` (160 bits) and `prf` (256 bits). -/
def keysTail (y : XofOutput) : BitVec keyRestBits :=
  y.extractLsb' (digestBits + 256) keyRestBits

/-- Join `(param, prf, tail)` into `XofOutput`. -/
def keysAnswer (parameter : PublicParameter) (prf : PrfKey) (tail : BitVec keyRestBits) :
    XofOutput :=
  BitVec.ofNat (8 * xofBytes)
    (parameter.toNat + 2 ^ digestBits * (prf.toNat + 2 ^ 256 * tail.toNat))

theorem xofBits_split : 8 * xofBytes = digestBits + (256 + keyRestBits) := by
  unfold keyRestBits xofBytes digestBits
  omega

private theorem add_mul_add_mul_lt {a b c d e f : ℕ} (ha : a < d) (hb : b < e) (hc : c < f) :
    a + d * (b + e * c) < d * (e * f) := by
  have h1 : b + e * c < e * f := by
    calc b + e * c < e + e * c := Nat.add_lt_add_right hb _
      _ = e * (c + 1) := by ring
      _ ≤ e * f := Nat.mul_le_mul_left _ hc
  calc a + d * (b + e * c) < d + d * (b + e * c) := Nat.add_lt_add_right ha _
    _ = d * (b + e * c + 1) := by ring
    _ ≤ d * (e * f) := Nat.mul_le_mul_left _ h1

theorem keysAnswer_toNat (parameter : PublicParameter) (prf : PrfKey)
    (tail : BitVec keyRestBits) :
    (keysAnswer parameter prf tail).toNat =
      parameter.toNat + 2 ^ digestBits * (prf.toNat + 2 ^ 256 * tail.toNat) := by
  rw [keysAnswer, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  rw [xofBits_split, pow_add, pow_add]
  have ht := tail.isLt
  generalize (2 ^ keyRestBits : ℕ) = f at ht ⊢
  exact add_mul_add_mul_lt parameter.isLt prf.isLt ht

/-- Split `XofOutput` into `(param, prf, tail)` of widths `160, 256, keyRestBits`. -/
def keysSplitEquiv : XofOutput ≃ PublicParameter × PrfKey × BitVec keyRestBits where
  toFun y := (keyParameter y, keyPrf y, keysTail y)
  invFun p := keysAnswer p.1 p.2.1 p.2.2
  left_inv y := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [keyParameter, keyPrf, keysTail]
    rw [keysAnswer_toNat, BitVec.extractLsb'_toNat,
      BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul]
    have hdiv : y.toNat / 2 ^ digestBits / 2 ^ 256 < 2 ^ keyRestBits := by
      rw [Nat.div_div_eq_div_mul,
        Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)),
        ← pow_add, ← pow_add,
        show keyRestBits + (digestBits + 256) = 8 * xofBytes by rw [xofBits_split]; omega]
      exact y.isLt
    rw [Nat.mod_eq_of_lt hdiv, Nat.mod_add_div, Nat.mod_add_div]
  right_inv p := by
    rcases p with ⟨param, prf, tail⟩
    refine Prod.ext (BitVec.eq_of_toNat_eq ?_)
      (Prod.ext (BitVec.eq_of_toNat_eq ?_) (BitVec.eq_of_toNat_eq ?_))
    · dsimp only [keyParameter]
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, keysAnswer_toNat,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt param.isLt]
    · dsimp only [keyPrf]
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, keysAnswer_toNat,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt param.isLt, Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt prf.isLt]
    · dsimp only [keysTail]
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, keysAnswer_toNat,
        pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt param.isLt, Nat.zero_add, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt prf.isLt, Nat.zero_add, Nat.mod_eq_of_lt tail.isLt]

def bitVecEquivFin (w : ℕ) : BitVec w ≃ Fin (2 ^ w) :=
  ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩

theorem two_pow_xofOutputBits : 2 ^ (8 * xofBytes) = (2 ^ digestBits) ^ chainCount := by
  rw [← pow_mul]; congr 1

/-- Split `XofOutput` (`BitVec (8 * 1600)`) into `80` slots of `160` bits (`ChainIndex → Digest`). -/
def slotsEquiv : XofOutput ≃ (ChainIndex → Digest) :=
  (bitVecEquivFin (8 * xofBytes)).trans ((finCongr two_pow_xofOutputBits).trans
    (finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => (bitVecEquivFin digestBits).symm)))

theorem slotsEquiv_toNat (y : XofOutput) (i : ChainIndex) :
    (slotsEquiv y i).toNat = y.toNat / 2 ^ (digestBits * i.val) % 2 ^ digestBits := by
  simp [slotsEquiv, bitVecEquivFin, finFunctionFinEquiv, pow_mul]

theorem secretOf_eq_slotsEquiv (i : ChainIndex) (y : XofOutput) :
    secretOf i.val y = slotsEquiv y i := by
  apply BitVec.eq_of_toNat_eq
  rw [slotsEquiv_toNat, secretOf, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-! ## `kindEquiv`: an answer of the unified oracle as its parts -/

def keccakParts (y : Rng) : ∀ t, BitVec (kindWidth .keccak t)
  | .lo => truncateHash y.1
  | .hi => y.1.extractLsb' digestBits (256 - digestBits)
  | .wide => y.2
  | .narrow => 0
  | .sec _ => 0
  | .param => 0
  | .prf => 0
  | .tail => 0

def secretsParts (y : Rng) : ∀ t, BitVec (kindWidth .secrets t)
  | .narrow => y.1
  | .sec i => secretOf i.val y.2
  | .lo => 0
  | .hi => 0
  | .wide => 0
  | .param => 0
  | .prf => 0
  | .tail => 0

def keysParts (y : Rng) : ∀ t, BitVec (kindWidth .keys t)
  | .narrow => y.1
  | .param => keyParameter y.2
  | .prf => keyPrf y.2
  | .tail => keysTail y.2
  | .lo => 0
  | .hi => 0
  | .wide => 0
  | .sec _ => 0

/-- An answer of the unified oracle is the parts of a node of a kind. -/
def kindEquiv : (k : Kind) → (∀ t, BitVec (kindWidth k t)) ≃ Rng
  | .keccak =>
    { toFun := fun f => (loHiEquiv.symm (f .lo, f .hi), f .wide)
      invFun := keccakParts
      left_inv := fun f => by
        funext t
        cases t
        · exact congrArg Prod.fst (loHiEquiv.apply_symm_apply (f .lo, f .hi))
        · exact congrArg Prod.snd (loHiEquiv.apply_symm_apply (f .lo, f .hi))
        · rfl
        all_goals exact bitVec_zero_eq _ _
      right_inv := fun y => Prod.ext (loHiEquiv.symm_apply_apply y.1) rfl }
  | .secrets =>
    { toFun := fun f => (f .narrow, slotsEquiv.symm fun i => f (.sec i))
      invFun := secretsParts
      left_inv := fun f => by
        funext t
        cases t
        · exact bitVec_zero_eq _ _
        · exact bitVec_zero_eq _ _
        · exact bitVec_zero_eq _ _
        · rfl
        · rename_i i
          dsimp only [secretsParts]
          rw [secretOf_eq_slotsEquiv]
          exact congrFun (slotsEquiv.apply_symm_apply fun j => f (.sec j)) i
        all_goals exact bitVec_zero_eq _ _
      right_inv := fun y => by
        refine Prod.ext rfl ?_
        have h : (fun i : ChainIndex => secretOf i.val y.2) = slotsEquiv y.2 :=
          funext fun i => secretOf_eq_slotsEquiv i y.2
        dsimp only [secretsParts]
        rw [h, slotsEquiv.symm_apply_apply] }
  | .keys =>
    { toFun := fun f => (f .narrow, keysSplitEquiv.symm (f .param, f .prf, f .tail))
      invFun := keysParts
      left_inv := fun f => by
        funext t
        have h := keysSplitEquiv.apply_symm_apply (f .param, f .prf, f .tail)
        cases t
        · exact bitVec_zero_eq _ _
        · exact bitVec_zero_eq _ _
        · exact bitVec_zero_eq _ _
        · rfl
        · exact bitVec_zero_eq _ _
        · exact congrArg Prod.fst h
        · exact congrArg (Prod.fst ∘ Prod.snd) h
        · exact congrArg (Prod.snd ∘ Prod.snd) h
      right_inv := fun y => Prod.ext rfl (keysSplitEquiv.symm_apply_apply y.2) }

/-! ## What `xofPrefix` preserves on `keys` and `chains` -/

theorem keyParameter_xofPrefix_keys (y : XofOutput) :
    keyParameter (xofPrefix .keys y) = keyParameter y := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [keyParameter, xofPrefix, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
    Nat.zero_add, BitVec.getLsbD_ofNat]
  have hlt : k < 8 * XofRead.keys.bytes := by simp [XofRead.bytes, digestBits] at hk ⊢; omega
  have hlt2 : k < 8 * xofBytes := by simp [xofBytes, digestBits] at hk ⊢; omega
  simp [hlt2, Nat.testBit_mod_two_pow, hlt, BitVec.getElem_eq_testBit_toNat]

theorem keyPrf_xofPrefix_keys (y : XofOutput) :
    keyPrf (xofPrefix .keys y) = keyPrf y := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [keyPrf, xofPrefix, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
    BitVec.getLsbD_ofNat]
  have hlt : digestBits + k < 8 * XofRead.keys.bytes := by
    simp [XofRead.bytes, digestBits] at hk ⊢; omega
  have hlt2 : digestBits + k < 8 * xofBytes := by
    simp [xofBytes, digestBits] at hk ⊢; omega
  simp [hlt2, Nat.testBit_mod_two_pow, hlt, BitVec.getElem_eq_testBit_toNat]

theorem secretOf_xofPrefix_surrogate (y : XofOutput) :
    secretOf 0 (xofPrefix .surrogate y) = secretOf 0 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [secretOf, xofPrefix, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
    Nat.mul_zero, Nat.zero_add, BitVec.getLsbD_ofNat]
  have hlt : k < 8 * XofRead.surrogate.bytes := by simp [XofRead.bytes, digestBits] at hk ⊢; omega
  have hlt2 : k < 8 * xofBytes := by simp [xofBytes, digestBits] at hk ⊢; omega
  simp [hlt2, Nat.testBit_mod_two_pow, hlt, BitVec.getElem_eq_testBit_toNat]

theorem xofPrefix_chains (y : XofOutput) : xofPrefix .chains y = y := by
  apply BitVec.eq_of_toNat_eq
  simp only [xofPrefix, XofRead.bytes, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt y.isLt, Nat.mod_eq_of_lt y.isLt]

/-- Reading a 160-bit digest from a `BitVec w` (`asDigest`). -/
def asDigest {w : ℕ} (x : BitVec w) : Digest := x.extractLsb' 0 digestBits

theorem asDigest_self (d : Digest) : asDigest d = d := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [asDigest, hk]

theorem asDigest_injective {w : ℕ} (hw : w ≤ digestBits) {a b : BitVec w}
    (h : asDigest a = asDigest b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hbit := congrArg (fun d : Digest => d.getLsbD k) h
  have hk' : k < digestBits := lt_of_lt_of_le hk hw
  simpa [asDigest, BitVec.getLsbD_extractLsb', hk'] using hbit

theorem truncateHash_kindEquiv (k : Kind) (hk : k = .keccak) (f : ∀ t, BitVec (kindWidth k t)) :
    truncateHash (kindEquiv k f).1 = asDigest (f .lo) := by
  subst hk
  let lo : Digest := f .lo
  let hi : BitVec (256 - digestBits) := f .hi
  change truncateHash (loHiEquiv.symm (lo, hi)) = asDigest lo
  rw [truncateHash_loHiEquiv_symm, asDigest_self]

theorem secretOf_kindEquiv (k : Kind) (hk : k = .secrets) (f : ∀ t, BitVec (kindWidth k t))
    (i : ChainIndex) :
    secretOf i.val (kindEquiv k f).2 = asDigest (f (.sec i)) := by
  subst hk
  dsimp only [kindEquiv, Equiv.coe_fn_mk]
  let g : ChainIndex → Digest := fun j => f (.sec j)
  change secretOf i.val (slotsEquiv.symm g) = asDigest (g i)
  rw [secretOf_eq_slotsEquiv, slotsEquiv.apply_symm_apply, asDigest_self]

theorem keyParameter_kindEquiv (f : ∀ t, BitVec (kindWidth .keys t)) :
    keyParameter (kindEquiv .keys f).2 = f .param := by
  dsimp only [kindEquiv, Equiv.coe_fn_mk]
  exact congrArg Prod.fst (keysSplitEquiv.apply_symm_apply (f .param, f .prf, f .tail))

theorem keyPrf_kindEquiv (f : ∀ t, BitVec (kindWidth .keys t)) :
    keyPrf (kindEquiv .keys f).2 = f .prf := by
  dsimp only [kindEquiv, Equiv.coe_fn_mk]
  exact congrArg (Prod.fst ∘ Prod.snd) (keysSplitEquiv.apply_symm_apply (f .param, f .prf, f .tail))

/-- `randomizerOf` is a bijection on the low 160 bits (`truncateHash`). -/
def reverseBytes20 (d : Digest) : Randomizer :=
  ofBigEndianBytes 20 (littleEndianBytes 20 d)

theorem randomizerOf_eq_reverseBytes20 (o : HashOutput) :
    randomizerOf o = reverseBytes20 (truncateHash o) := by
  unfold randomizerOf reverseBytes20
  congr 1
  apply List.ext_getElem
  · simp [littleEndianBytes]
  · intro i hi1 hi2
    simp only [List.getElem_take, littleEndianBytes, List.getElem_ofFn, truncateHash]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hlt : 8 * i + k < digestBits := by
      simp [littleEndianBytes] at hi1
      simp [digestBits]; omega
    let d : BitVec (8 * 20) := truncateHash o
    change (BitVec.extractLsb' (8 * i) 8 o).getLsbD k = (BitVec.extractLsb' (8 * i) 8 d).getLsbD k
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    have hd : d.getLsbD (8 * i + k) = o.getLsbD (8 * i + k) := by
      change (BitVec.extractLsb' 0 digestBits o).getLsbD (8 * i + k) = o.getLsbD (8 * i + k)
      rw [BitVec.getLsbD_extractLsb']
      simp [hlt]
    rw [hd]

theorem reverseBytes20_bijective : Function.Bijective reverseBytes20 := by
  have hrev : ∀ d : Digest, ofLittleEndianBytes 20 (bigEndianBytes 20 (reverseBytes20 d)) = d := by
    intro d
    have hbe : ∀ l : List UInt8, l.length = 20 → bigEndianBytes 20 (ofBigEndianBytes 20 l) = l := by
      intro l hl
      have hval : (ofBigEndianBytes 20 l).toNat =
          l.foldl (fun acc byte => 256 * acc + byte.toNat) 0 := by
        unfold ofBigEndianBytes
        rw [BitVec.toNat_ofNat]
        have hlt : ∀ xs : List UInt8,
            xs.foldl (fun acc byte => 256 * acc + byte.toNat) 0 < 256 ^ xs.length := by
          intro xs
          induction xs using List.reverseRecOn with
          | nil => simp
          | append_singleton xs b ih =>
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
              List.length_singleton, pow_succ]
            have hb := b.toNat_lt
            omega
        have hlt' := hlt l
        rw [hl] at hlt'
        exact Nat.mod_eq_of_lt (lt_of_lt_of_eq hlt' (by norm_num))
      have hfold_get : ∀ (xs : List UInt8) (j : ℕ) (hj : j < xs.length),
          (xs.foldl (fun acc b => 256 * acc + b.toNat) 0 / 256 ^ (xs.length - 1 - j)) % 256 =
            xs[j].toNat := by
        intro xs
        induction xs using List.reverseRecOn with
        | nil => intro j hj; simp at hj
        | append_singleton xs b ih =>
          intro j hj
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
            List.length_singleton]
          by_cases hlast : j = xs.length
          · subst hlast
            simp only [Nat.add_sub_cancel, pow_zero, Nat.div_one,
              List.getElem_append_right, le_refl, tsub_self, List.getElem_singleton]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt b.toNat_lt]
          · have hjl : j < xs.length := by simp at hj; omega
            have hsub : xs.length + 1 - 1 - j = (xs.length - 1 - j) + 1 := by omega
            rw [hsub, pow_succ', ← Nat.div_div_eq_div_mul,
              show (256 * xs.foldl (fun acc b => 256 * acc + b.toNat) 0 + b.toNat) / 256 =
                xs.foldl (fun acc b => 256 * acc + b.toNat) 0 by
                have := b.toNat_lt; omega,
              List.getElem_append_left hjl]
            exact ih j hjl
      apply List.ext_getElem (by rw [bigEndianBytes_length, hl])
      intro j hj1 hj2
      simp only [bigEndianBytes, List.getElem_ofFn]
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hval]
      have hpow : 2 ^ (8 * (20 - 1 - j)) = 256 ^ (l.length - 1 - j) := by
        rw [hl, pow_mul]; rfl
      rw [hpow]
      simpa using hfold_get l j hj2
    have hle_inv : ∀ x : Digest, ofLittleEndianBytes 20 (littleEndianBytes 20 x) = x := by
      intro x
      have h1 : ∀ (l : List UInt8), l.length = 20 →
          littleEndianBytes 20 (ofLittleEndianBytes 20 l) = l := by
        intro l hl
        have hval : (ofLittleEndianBytes 20 l).toNat =
            l.foldr (fun b acc => b.toNat + 256 * acc) 0 := by
          unfold ofLittleEndianBytes
          rw [BitVec.toNat_ofNat]
          have hlt : ∀ xs : List UInt8,
              xs.foldr (fun b acc => b.toNat + 256 * acc) 0 < 256 ^ xs.length := by
            intro xs
            induction xs with
            | nil => simp
            | cons b xs ih =>
              simp only [List.foldr_cons, List.length_cons, pow_succ]
              have := b.toNat_lt; omega
          have hlt' := hlt l; rw [hl] at hlt'
          exact Nat.mod_eq_of_lt (lt_of_lt_of_eq hlt' (by norm_num))
        have hfold_get : ∀ (xs : List UInt8) (j : ℕ) (hj : j < xs.length),
            (xs.foldr (fun b acc => b.toNat + 256 * acc) 0 / 256 ^ j) % 256 = xs[j].toNat := by
          intro xs
          induction xs with
          | nil => intro j hj; simp at hj
          | cons b xs ih =>
            intro j hj
            cases j with
            | zero =>
              simp only [List.foldr_cons, pow_zero, Nat.div_one, List.getElem_cons_zero]
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.toNat_lt]
            | succ j =>
              simp only [List.foldr_cons, pow_succ', ← Nat.div_div_eq_div_mul,
                List.getElem_cons_succ]
              rw [show (b.toNat + 256 * xs.foldr (fun b acc => b.toNat + 256 * acc) 0) / 256 =
                xs.foldr (fun b acc => b.toNat + 256 * acc) 0 by have := b.toNat_lt; omega]
              exact ih j (by simpa using hj)
        apply List.ext_getElem (by rw [littleEndianBytes_length, hl])
        intro j hj1 hj2
        simp only [littleEndianBytes, List.getElem_ofFn]
        apply UInt8.toNat_inj.mp
        rw [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hval]
        have hpow : 2 ^ (8 * j) = 256 ^ j := by rw [pow_mul]; rfl
        rw [hpow]
        simpa using hfold_get l j hj2
      exact littleEndianBytes_inj 20 (h1 _ (littleEndianBytes_length 20 x))
    rw [reverseBytes20, hbe _ (littleEndianBytes_length 20 d), hle_inv]
  have hinj : Function.Injective reverseBytes20 := fun a b h => by
    have := congrArg (fun r => ofLittleEndianBytes 20 (bigEndianBytes 20 r)) h
    rwa [hrev, hrev] at this
  exact Finite.injective_iff_bijective.mp hinj

end leanXMSS.MultiUser.Core

end
