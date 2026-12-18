module

public import Proof.Quantum.Xmss.Compare
public import Proof.Transfer.Lanes
public import Proof.Spec.CountKeygen
public import Proof.Spec.CountSign
public import Proof.Spec.CountVerify

@[expose] public section

/-!
# Detached XMSS world and byte-level Keccak state splits

Defines:
* Fixed-width byte types (`Word`, `Rate`, `Cap`, `Tail`) and the coordinate splits
  `rateEquiv : KeccakState ≃ Rate × Cap` and `headEquiv : KeccakState ≃ Word × Tail`.
* `firstBlock`, the initial 1-block Keccak state for any `< 136`-byte input, together with
  exact byte-extraction lemmas for `KEYS`, `WOTS_PRF`, and `PRF`.
* The intermediate world (`MidKey n`, `midHonest n`) after SHAKE256 decoupling (uniform
  independent `P`, `prf`, `starts`, no `SHAKE256` calls) and the fully detached world
  (`DetachedKey n`, `DetachedWorld n`, `detachedHonest n`) after PRF decoupling (uniform
  independent `P`, `starts`, `R0`, no `SHAKE256` or `PRF` calls).
* `GoodP`, the public-parameter event that `P` is injective across users and avoids the
  128-bit `WOTS_PK` address prefix at bytes `20..39`.
* `midHistories` and `detachedHistories`, extracted from `Spec.Calls.Runs` via `Compare.trace`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanXMSS.QuantumGame.Xmss

open Model Spec Keccak Compare Parallel

/-! ## Byte types and Keccak state splits -/

abbrev Word := Vector UInt8 N
abbrev Rate := Vector UInt8 136
abbrev Cap := Vector UInt8 64
abbrev Tail := Vector UInt8 180

/-- Split a `(a + b)`-byte vector into its first `a` and last `b` bytes. -/
def splitVec (a b : ℕ) : Vector UInt8 (a + b) ≃ Vector UInt8 a × Vector UInt8 b where
  toFun v := (Vector.ofFn fun i : Fin a ↦ v.toList.getD i.val 0,
    Vector.ofFn fun j : Fin b ↦ v.toList.getD (a + j.val) 0)
  invFun p := p.1 ++ p.2
  left_inv v := by
    apply Vector.ext; intro i hi
    rw [Vector.getElem_append]
    split_ifs with h
    · rw [Vector.getElem_ofFn, List.getD_eq_getElem _ _ (by simp; omega)]
      simp
    · rw [Vector.getElem_ofFn, List.getD_eq_getElem _ _ (by simp; omega)]
      have : a + (i - a) = i := by omega
      simp [this]
  right_inv p := by
    apply Prod.ext <;> apply Vector.ext <;> intro i hi
    · rw [Vector.getElem_ofFn, List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [Vector.toList_append]
      rw [List.getElem_append_left (by rw [Vector.length_toList]; exact hi)]
      rfl
    · rw [Vector.getElem_ofFn, List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [Vector.toList_append]
      rw [List.getElem_append_right (by rw [Vector.length_toList]; exact Nat.le_add_right a i)]
      simp [Vector.length_toList]

theorem splitVec_fst_toList (a b : ℕ) (v : Vector UInt8 (a + b)) :
    (splitVec a b v).1.toList = v.toList.take a := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [splitVec, Equiv.coe_fn_mk, Vector.toList_ofFn, List.getElem_ofFn,
      List.getElem_take]
    rw [List.getD_eq_getElem _ _ (by simp at hi₁ ⊢; omega)]

theorem splitVec_snd_toList (a b : ℕ) (v : Vector UInt8 (a + b)) :
    (splitVec a b v).2.toList = v.toList.drop a := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [splitVec, Equiv.coe_fn_mk, Vector.toList_ofFn, List.getElem_ofFn,
      List.getElem_drop]
    rw [List.getD_eq_getElem _ _ (by simp at hi₁ ⊢; omega)]

def dropEmpty : Rate × Vector UInt8 0 ≃ Rate where
  toFun := Prod.fst
  invFun r := (r, Vector.replicate 0 0)
  left_inv _ := Prod.ext rfl (Vector.ext fun i hi ↦ False.elim (Nat.not_lt_zero i hi))
  right_inv _ := rfl

/-- Split a Keccak state into its 136-byte rate and 64-byte capacity. -/
def rateEquiv : KeccakState ≃ Rate × Cap :=
  Lanes.stateEquiv.trans (Equiv.prodCongr dropEmpty (Equiv.refl Cap))

theorem rateEquiv_fst (s : KeccakState) : (rateEquiv s).1 = Keccak.rateBytes s := by
  change (Lanes.KState.toRpm s).1.1 = Keccak.rateBytes s
  exact (Lanes.rateBytes_eq s).symm

/-- First 20 bytes of a rate block. -/
def takeWord (r : Rate) : Word := (splitVec 20 116 r).1

theorem takeWord_toList (r : Rate) : (takeWord r).toList = r.toList.take 20 :=
  splitVec_fst_toList 20 116 r

/-- Split a Keccak state into its first 20 bytes (`Word`) and remaining 180 bytes (`Tail`). -/
def headEquiv : KeccakState ≃ Word × Tail :=
  rateEquiv.trans
    (((splitVec 20 116).prodCongr (Equiv.refl Cap)).trans
      ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl Word).prodCongr (splitVec 116 64).symm)))

theorem headEquiv_fst (s : KeccakState) : (headEquiv s).1 = takeWord (Keccak.rateBytes s) := by
  change (splitVec 20 116 (rateEquiv s).1).1 = takeWord (Keccak.rateBytes s)
  rw [rateEquiv_fst, takeWord]

/-- First-block Keccak input state for a `< 136`-byte message with padding byte `first`. -/
def firstBlock (first : UInt8) (data : Bytes) : KeccakState :=
  Vector.ofFn fun i : Fin 25 ↦
    if i.val < 17 then littleEndianLane (padBlock first data) i else 0

private theorem absorbInput_zero (block : Bytes) :
    Vector.ofFn (fun i : Fin 25 ↦
      if i.val < 17 then lane (Vector.replicate 25 0) i.val ^^^ littleEndianLane block i.val
      else lane (Vector.replicate 25 0) i.val) =
    Vector.ofFn (fun i : Fin 25 ↦
      if i.val < 17 then littleEndianLane block i.val else 0) := by
  apply Vector.ext; intro i hi
  simp only [Vector.getElem_ofFn]
  have hlane : lane (Vector.replicate 25 0) i = 0 := by
    simp [lane, hi]
  rw [hlane]
  split_ifs
  · exact UInt64.zero_xor
  · rfl

theorem absorbWith_zero_fixed (σ : Equiv.Perm KeccakState) (first : UInt8) (data : Bytes)
    (h : data.length < 136) :
    Spec.runFixed σ (absorbWith queryPermutation first (data.length / rate)
      (Vector.replicate 25 0) data) = σ (firstBlock first data) := by
  have hdiv : data.length / rate = 0 := Nat.div_eq_of_lt h
  rw [hdiv, Spec.runFixed_absorbWith]
  exact congrArg σ (absorbInput_zero (padBlock first data))

theorem rateBytes_firstBlock_getD (first : UInt8) (data : Bytes) (h : data.length < 136)
    (j : ℕ) (hj : j < data.length) :
    (Keccak.rateBytes (firstBlock first data)).toList.getD j 0 = data.getD j 0 := by
  have hj136 : j < 136 := by omega
  have hq17 : j / 8 < 17 := by omega
  have hr8 : j % 8 < 8 := Nat.mod_lt j (by decide)
  rw [List.getD_eq_getElem _ _ (by simp; exact hj136), Vector.getElem_toList]
  have hrate : (Keccak.rateBytes (firstBlock first data))[j]'hj136 =
      (wordBytes (lane (firstBlock first data) (j / 8))).getD (j % 8) 0 := by
    unfold Keccak.rateBytes
    rw [Vector.getElem_ofFn]
  rw [hrate]
  have hlane : lane (firstBlock first data) (j / 8) =
      littleEndianLane (padBlock first data) (j / 8) := by
    simp [lane, firstBlock, hq17, show j / 8 < 25 by omega]
  rw [hlane, Lanes.leLane_eq_bytesLane, Lanes.wordBytes_bytesLane]
  rw [List.getD_eq_getElem _ _ (by simp [hr8]), List.getElem_map, List.getElem_range]
  have hdrop : ((padBlock first data).drop (8 * (j / 8))).getD (j % 8) 0 =
      (padBlock first data).getD j 0 := by
    have hdivmod : 8 * (j / 8) + j % 8 = j := by omega
    simp [List.getD_eq_getElem?_getD, hdivmod]
  rw [hdrop, ← Lanes.padBytes_eq_padBlock first data h]
  have hlen : data.length < (Transfer.padBytes first data).length := by
    rw [Lanes.padBytes_eq_padBlock first data h, Lanes.length_padBlock first data h]
    exact h
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj]
  unfold Transfer.padBytes
  have hmod : data.length % 136 = data.length := Nat.mod_eq_of_lt h
  simp only [hmod]
  split_ifs <;> simp [List.getElem_append_left hj]

theorem firstBlock_eq_imp_bytes {first : UInt8} {d₁ d₂ : Bytes}
    (h₁ : d₁.length < 136) (h₂ : d₂.length < 136)
    (heq : firstBlock first d₁ = firstBlock first d₂)
    (j : ℕ) (hj₁ : j < d₁.length) (hj₂ : j < d₂.length) :
    d₁.getD j 0 = d₂.getD j 0 := by
  rw [← rateBytes_firstBlock_getD first d₁ h₁ j hj₁,
    ← rateBytes_firstBlock_getD first d₂ h₂ j hj₂, heq]

theorem keccak256_take_N (σ : Equiv.Perm KeccakState) (data : Bytes) (h : data.length < 136) :
    (Spec.runFixed σ (Spec.keccak256 data)).take N =
      (takeWord (Keccak.rateBytes (σ (firstBlock padFirst data)))).toList := by
  rw [Spec.keccak256, Spec.runFixed_map, Spec.runFixed_keccak256With]
  have habs := absorbWith_zero_fixed σ padFirst data h
  rw [Spec.runFixed_absorbWith] at habs
  have hdiv : data.length / rate = 0 := Nat.div_eq_of_lt h
  change (Keccak.digestBytes #v[
    lane (absorbWith (m := Id) (fun s ↦ σ s) padFirst (data.length / rate) (Vector.replicate 25 0) data) 0,
    lane (absorbWith (m := Id) (fun s ↦ σ s) padFirst (data.length / rate) (Vector.replicate 25 0) data) 1,
    lane (absorbWith (m := Id) (fun s ↦ σ s) padFirst (data.length / rate) (Vector.replicate 25 0) data) 2,
    lane (absorbWith (m := Id) (fun s ↦ σ s) padFirst (data.length / rate) (Vector.replicate 25 0) data) 3]).take N = _
  rw [habs, takeWord_toList]
  set s := σ (firstBlock padFirst data)
  apply List.ext_getElem
  · simp [Keccak.digestBytes, Keccak.wordBytes, N]
  · intro j hj₁ hj₂
    have hjN : j < 20 := by simpa [N] using hj₂
    rw [List.getElem_take, List.getElem_take, Vector.getElem_toList]
    have hrate : (Keccak.rateBytes s)[j]'(by omega) =
        (wordBytes (lane s (j / 8))).getD (j % 8) 0 := by
      unfold Keccak.rateBytes
      rw [Vector.getElem_ofFn]
    rw [hrate]
    have hdig : (Keccak.digestBytes #v[lane s 0, lane s 1, lane s 2, lane s 3])[j]'(by
        simp [Keccak.digestBytes, Keccak.wordBytes]; omega) =
        (wordBytes (lane s (j / 8))).getD (j % 8) 0 := by
      have hwb : ∀ w : UInt64, (wordBytes w).length = 8 := fun _ ↦ rfl
      have hflat : Keccak.digestBytes #v[lane s 0, lane s 1, lane s 2, lane s 3] =
          wordBytes (lane s 0) ++ wordBytes (lane s 1) ++ wordBytes (lane s 2) ++
            wordBytes (lane s 3) := by
        simp [Keccak.digestBytes, List.append_assoc]
      have hsub : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 20) := by omega
      rcases hsub with hlt | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · have hq : j / 8 = 0 := by omega
        have hr : j % 8 = j := by omega
        simp only [hflat, hq, hr]
        rw [List.getElem_append_left (by simp [hwb]; omega),
          List.getElem_append_left (by simp [hwb]; omega),
          List.getElem_append_left (by rw [hwb]; omega),
          List.getD_eq_getElem _ _ (by rw [hwb]; omega)]
      · have hq : j / 8 = 1 := by omega
        have hr : j % 8 = j - 8 := by omega
        simp only [hflat, hq, hr]
        rw [List.getElem_append_left (by simp [hwb]; omega),
          List.getElem_append_left (by simp [hwb]; omega),
          List.getElem_append_right (by rw [hwb]; omega),
          List.getD_eq_getElem _ _ (by rw [hwb]; omega)]
        simp [hwb]
      · have hq : j / 8 = 2 := by omega
        have hr : j % 8 = j - 16 := by omega
        simp only [hflat, hq, hr]
        rw [List.getElem_append_left (by simp [hwb]; omega),
          List.getElem_append_right (by simp [hwb]; omega),
          List.getD_eq_getElem _ _ (by rw [hwb]; omega)]
        simp [hwb]
    exact hdig

/-! ## Extracting `(P, prf, starts)` from SHAKE256 rates -/

/-- Extract `(P, prf)` from the 136-byte `KEYS` rate block. -/
def keyRateEquiv : Rate ≃ (Word × Seed) × Vector UInt8 84 :=
  (splitVec 52 84).trans ((splitVec 20 32).prodCongr (Equiv.refl _))

def keyP (r : Rate) : Word := (keyRateEquiv r).1.1
def keyPrf (r : Rate) : Seed := (keyRateEquiv r).1.2

theorem keyP_toList (r : Rate) : (keyP r).toList = r.toList.take N := by
  change (splitVec 20 32 (splitVec 52 84 r).1).1.toList = r.toList.take 20
  rw [splitVec_fst_toList, splitVec_fst_toList, List.take_take]
  rfl

theorem keyPrf_toList (r : Rate) : (keyPrf r).toList = (r.toList.take (N + 32)).drop N := by
  change (splitVec 20 32 (splitVec 52 84 r).1).2.toList = (r.toList.take 52).drop 20
  rw [splitVec_snd_toList, splitVec_fst_toList]

/-- Flatten 12 rate blocks into 1632 bytes and split into 80 × 20-byte WOTS starts plus 32 tail bytes. -/
def wotsRatesFlat : (Fin 12 → Rate) ≃ Vector UInt8 1632 where
  toFun rs := Vector.ofFn fun j : Fin 1632 ↦ (rs ⟨j.val / 136, by omega⟩)[j.val % 136]'(Nat.mod_lt _ (by decide))
  invFun v k := Vector.ofFn fun j : Fin 136 ↦ v[136 * k.val + j.val]'(by omega)
  left_inv rs := funext fun k ↦ Vector.ext fun j hj ↦ by
    simp only [Vector.getElem_ofFn]
    have hq : (136 * k.val + j) / 136 = k.val := by omega
    have hr : (136 * k.val + j) % 136 = j := by omega
    simp [hq, hr]
  right_inv v := Vector.ext fun j hj ↦ by
    simp only [Vector.getElem_ofFn]
    congr 1; omega

def startsFlatEquiv : Vector UInt8 1600 ≃ (Fin V → Word) where
  toFun v i := Vector.ofFn fun j : Fin N ↦ v[N * i.val + j.val]'(by simp [N, V] at *; omega)
  invFun f := Vector.ofFn fun j : Fin 1600 ↦
    (f ⟨j.val / N, by simp [N, V]; omega⟩)[j.val % N]'(Nat.mod_lt _ (by decide))
  left_inv v := Vector.ext fun j hj ↦ by
    simp only [Vector.getElem_ofFn]
    congr 1; simp [N]; omega
  right_inv f := funext fun i ↦ Vector.ext fun j hj ↦ by
    simp only [Vector.getElem_ofFn]
    have hq : (N * i.val + j) / N = i.val := by simp [N] at hj ⊢; omega
    have hr : (N * i.val + j) % N = j := by simp [N] at hj ⊢; omega
    simp [hq, hr]

def wotsRatesEquiv : (Fin 12 → Rate) ≃ (Fin V → Word) × Vector UInt8 32 :=
  wotsRatesFlat.trans ((splitVec 1600 32).trans (startsFlatEquiv.prodCongr (Equiv.refl _)))

def extractStarts (rs : Fin 12 → Rate) : Fin V → Word := (wotsRatesEquiv rs).1

theorem flatMap_ofFn_rate_getD (rs : Fin 12 → Rate) (j : ℕ) (hj : j < 1632) :
    ((List.ofFn rs).flatMap Vector.toList).getD j 0 =
      (rs ⟨j / 136, by omega⟩)[j % 136]'(Nat.mod_lt _ (by decide)) := by
  have hlen : ∀ l : List Rate, (l.flatMap Vector.toList).length = l.length * 136 := fun l ↦ by
    induction l with
    | nil => rfl
    | cons r ls ih => simp [ih, Nat.add_mul, Nat.add_comm]
  have hget : ∀ (l : List Rate) (k : ℕ) (hk : k < l.length * 136),
      (l.flatMap Vector.toList)[k]'(by rw [hlen]; exact hk) =
        (l[k / 136]'(by omega))[k % 136]'(Nat.mod_lt _ (by decide)) := fun l ↦ by
    induction l with
    | nil => intro k hk; simp at hk
    | cons r ls ih =>
        intro k hk
        simp only [List.flatMap_cons]
        by_cases h136 : k < 136
        · rw [List.getElem_append_left (by simp [h136])]
          have hq : k / 136 = 0 := Nat.div_eq_of_lt h136
          have hr : k % 136 = k := Nat.mod_eq_of_lt h136
          simp [hq, hr]
        · rw [List.getElem_append_right (by simp; omega)]
          have hsub : k - r.toList.length = k - 136 := by simp
          have hlt : k - 136 < ls.length * 136 := by simp at hk; omega
          simp only [hsub]
          rw [ih (k - 136) hlt]
          have hq : k / 136 = (k - 136) / 136 + 1 := by omega
          have hr : k % 136 = (k - 136) % 136 := by omega
          simp [hq, hr]
  rw [List.getD_eq_getElem _ _ (by rw [hlen, List.length_ofFn]; exact hj)]
  rw [hget (List.ofFn rs) j (by rw [List.length_ofFn]; exact hj)]
  simp only [List.getElem_ofFn]

theorem wotsRatesFlat_getElem (rs : Fin 12 → Rate) (j : ℕ) (hj : j < 1632) :
    (wotsRatesFlat rs)[j]'hj = (rs ⟨j / 136, by omega⟩)[j % 136]'(Nat.mod_lt _ (by decide)) := by
  unfold wotsRatesFlat
  exact Vector.getElem_ofFn _

theorem startsFlatEquiv_getElem (w : Vector UInt8 1600) (i : Fin V) (j : ℕ) (hj : j < N) :
    (startsFlatEquiv w i)[j]'hj = w[N * i.val + j]'(by have := i.isLt; simp only [N, V] at hj this ⊢; omega) := by
  unfold startsFlatEquiv
  exact Vector.getElem_ofFn _

theorem extractStarts_eq (rs : Fin 12 → Rate) :
    extractStarts rs = startsFlatEquiv (splitVec 1600 32 (wotsRatesFlat rs)).1 := by
  have h : ∀ v : Vector UInt8 1632,
      ((splitVec 1600 32).trans (startsFlatEquiv.prodCongr (Equiv.refl _)) v).1 =
        startsFlatEquiv (splitVec 1600 32 v).1 := fun _ ↦ rfl
  exact h (wotsRatesFlat rs)

theorem wotsSecrets_eq_extractStarts (rs : Fin 12 → Rate) :
    chunks (Vector.ofFn fun j : Fin (V * N) ↦
      ((List.ofFn rs).flatMap Vector.toList).getD j.val 0).toList N =
      List.ofFn (fun i : Fin V ↦ (extractStarts rs i).toList) := by
  let w : Vector UInt8 1600 := (splitVec 1600 32 (wotsRatesFlat rs)).1
  have hlist : (Vector.ofFn fun j : Fin (V * N) ↦
      ((List.ofFn rs).flatMap Vector.toList).getD j.val 0).toList = w.toList := by
    apply List.ext_getElem
    · rw [Vector.length_toList, Vector.length_toList]; rfl
    · intro j hj₁ hj₂
      have hj : j < 1600 := by rw [Vector.length_toList] at hj₂; exact hj₂
      rw [Vector.getElem_toList, Vector.getElem_ofFn, Vector.getElem_toList]
      have hw : w[j]'hj = (wotsRatesFlat rs)[j]'(by omega) := by
        have h1 := splitVec_fst_toList 1600 32 (wotsRatesFlat rs)
        have h2 := congrArg (fun l : List UInt8 ↦ l.getD j 0) h1
        rw [List.getD_eq_getElem _ _ (by rw [Vector.length_toList]; exact hj),
          List.getD_eq_getElem _ _ (by rw [List.length_take, Vector.length_toList]; omega),
          Vector.getElem_toList, List.getElem_take, Vector.getElem_toList] at h2
        exact h2
      rw [hw, wotsRatesFlat_getElem]
      exact flatMap_ofFn_rate_getD rs j (by omega)
  have hchunks : ∀ w : Vector UInt8 1600,
      chunks w.toList N = List.ofFn (fun i : Fin V ↦ (startsFlatEquiv w i).toList) := fun w ↦ by
    rw [chunks, Spec.Calls.toChunks_mul N (by decide) V w.toList (by rw [Vector.length_toList]; rfl)]
    apply List.ext_getElem
    · rw [List.length_map, List.length_range, List.length_ofFn]
    · intro i hi₁ hi₂
      have hiV : i < V := by rw [List.length_ofFn] at hi₂; exact hi₂
      rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      apply List.ext_getElem
      · rw [List.length_take, List.length_drop, Vector.length_toList, Vector.length_toList]
        simp only [N, V] at hiV ⊢
        omega
      · intro j hj₁ hj₂
        have hjN : j < N := by rw [Vector.length_toList] at hj₂; exact hj₂
        rw [List.getElem_take, List.getElem_drop, Vector.getElem_toList, Vector.getElem_toList,
          startsFlatEquiv_getElem]
        simp only [Nat.mul_comm i N]
  have hrhs : (fun i : Fin V ↦ (extractStarts rs i).toList) =
      (fun i : Fin V ↦ (startsFlatEquiv w i).toList) := by
    funext i
    exact congrArg Vector.toList (congrFun (extractStarts_eq rs) i)
  exact (congrArg (fun l ↦ chunks l N) hlist).trans
    ((hchunks w).trans (congrArg List.ofFn hrhs.symm))

/-! ## Intermediate (post-SHAKE256) and Detached (post-PRF) XMSS worlds -/

/-- WOTS+C public key computed directly from the `V` chain start values (253 calls of `π`). -/
def wotsPkFromStarts (P : Bytes) (starts : Fin V → Word) (e : ℕ) : Perm Bytes := do
  let ends ← (List.ofFn fun i : Fin V ↦ (starts i).toList).zipIdx.mapM fun (x, i) ↦
    chain P e i x 0 (W - 1)
  th P (adrs WOTS_PK e) ends.flatten

/-- Spine from level `z` up to `H` using explicit surrogates `surr : Fin H → Word` (no `SHAKE256`). -/
def spineFromSurr (P : Bytes) (surr : Fin H → Word) (z : ℕ) (top : Bytes) :
    (k : ℕ) → Perm (List (List Bytes))
  | 0 => pure [[top]]
  | k + 1 => do
      let s := if h : z < H then (surr ⟨z, h⟩).toList else List.replicate N 0
      let up ← treeNode P (z + 1) 0 (top ++ s)
      pure ([top, s] :: (← spineFromSurr P surr (z + 1) up k))

/-- Path of leaf `e` at pruning `b` computed directly from `starts` and `upper` (no `SHAKE256`). -/
def pathFromStarts (b : Fin (H + 1)) (P : Bytes) (upper : List (List Bytes))
    (starts : Fin (2 ^ H) → Fin V → Word) (e : ℕ) : Perm (List Bytes) := do
  let c := min CACHED b.val
  let first := e / 2 ^ c * 2 ^ c
  let leaves ← (List.range (2 ^ c)).mapM fun j ↦
    if h : first + j < 2 ^ H then wotsPkFromStarts P (starts ⟨first + j, h⟩) (first + j)
    else pure (List.replicate N 0)
  let lower ← merkle (treeNode P) first c leaves
  pure ((List.range H).map fun z ↦
    if z < c then (lower.getD z []).getD ((e / 2 ^ z).xor 1 - first / 2 ^ z) []
    else (upper.getD (z - c) []).getD ((e / 2 ^ z).xor 1) [])

/-- Embed a pruned leaf index `Fin (2 ^ b)` into `Idx = Fin (2 ^ H)`. -/
def prunedIdx (b : Fin (H + 1)) (e : Fin (2 ^ b.val)) : Idx :=
  ⟨e.val, lt_of_lt_of_le e.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ b.isLt))⟩

/-- Key generation at pruning `b` from `(P, starts, surr)` without `SHAKE256`: computes `(root, upper)`. -/
def treeFromStarts (b : Fin (H + 1)) (P : Bytes) (starts : Fin (2 ^ H) → Fin V → Word)
    (surr : Fin H → Word) : Perm (Bytes × List (List Bytes)) := do
  let leaves ← (List.finRange (2 ^ b.val)).mapM fun e ↦
    wotsPkFromStarts P (starts (prunedIdx b e)) e.val
  let kept ← merkle (treeNode P) 0 b.val leaves
  let levels := kept.dropLast ++ (← spineFromSurr P surr b.val ((kept.getD b.val []).getD 0 []) (H - b.val))
  let root := (levels.getD H []).getD 0 []
  pure (root, levels.drop (min CACHED b.val))

/-- Intermediate signing at pruning `b` (post-SHAKE256, still uses `prf` via `keccak256`). -/
def midSign (b : Fin (H + 1)) (P prf root : Bytes) (upper : List (List Bytes))
    (starts : Fin (2 ^ H) → Fin V → Word) (e : Idx) (m : Msg) : Perm Resp := do
  if 2 ^ b.val ≤ e.val then pure none else do
    let o ← keccak256 (prf ++ P ++ FRAME ++ m.toList ++ be 4 e.val)
    let some (R, x) ← randomizer P root e.val m.toList (toNat (o.take N)) ATTEMPTS 0 | pure none
    let values ← (List.ofFn fun i : Fin V ↦ (starts e i).toList).zipIdx.mapM fun (start, i) ↦
      chain P e.val i start 0 (x.getD i 0)
    let p ← pathFromStarts b P upper starts e.val
    pure (some (be 4 e.val ++ R ++ values.flatten ++ p.flatten))

/-- Detached signing at pruning `b` (post-SHAKE256 and post-PRF, uses `R0` directly). -/
def detachedSign (b : Fin (H + 1)) (P root : Bytes) (upper : List (List Bytes))
    (starts : Fin (2 ^ H) → Fin V → Word) (R0 : Word) (e : Idx) (m : Msg) : Perm Resp := do
  if 2 ^ b.val ≤ e.val then pure none else do
    let some (R, x) ← randomizer P root e.val m.toList (toNat R0.toList) ATTEMPTS 0 | pure none
    let values ← (List.ofFn fun i : Fin V ↦ (starts e i).toList).zipIdx.mapM fun (start, i) ↦
      chain P e.val i start 0 (x.getD i 0)
    let p ← pathFromStarts b P upper starts e.val
    pure (some (be 4 e.val ++ R ++ values.flatten ++ p.flatten))

/-- Intermediate `n`-user key material (post-SHAKE256): `(P, prf, starts, surr)`. -/
abbrev MidKey (n : ℕ) :=
  (Fin n → Word) × (Fin n → Seed) × (Fin n → Fin (2 ^ H) → Fin V → Word) × (Fin n → Fin H → Word)

/-- Detached `n`-user key material (post-SHAKE256 & post-PRF): `(P, starts, surr, R0)`. -/
abbrev DetachedKey (n : ℕ) :=
  (Fin n → Word) × (Fin n → Fin (2 ^ H) → Fin V → Word) × (Fin n → Fin H → Word) ×
    (Fin n → Idx → Msg → Word)

/-- Full detached world: `(σ, P, starts, surr, R0)`. -/
abbrev DetachedWorld (n : ℕ) := Equiv.Perm KeccakState × DetachedKey n

/-- Honest interface for the intermediate world (post-SHAKE256) at pruning `b`. -/
noncomputable def midHonest (b : Fin (H + 1)) (n : ℕ) (k : MidKey n) (σ : Equiv.Perm KeccakState) :
    Honest n where
  pk u := (k.1 u).toList ++ (Spec.runFixed σ (treeFromStarts b (k.1 u).toList (k.2.2.1 u) (k.2.2.2 u))).1
  sign u r :=
    let t := Spec.runFixed σ (treeFromStarts b (k.1 u).toList (k.2.2.1 u) (k.2.2.2 u))
    Spec.runFixed σ (midSign b (k.1 u).toList (k.2.1 u).toList t.1 t.2 (k.2.2.1 u) r.1 r.2)
  verify u m sig :=
    let root := (Spec.runFixed σ (treeFromStarts b (k.1 u).toList (k.2.2.1 u) (k.2.2.2 u))).1
    Spec.runFixed σ (Spec.verify ((k.1 u).toList ++ root) m.toList sig)

/-- Honest interface for the fully detached world (post-SHAKE256 and post-PRF) at pruning `b`. -/
noncomputable def detachedHonest (b : Fin (H + 1)) (n : ℕ) (k : DetachedKey n)
    (σ : Equiv.Perm KeccakState) : Honest n where
  pk u := (k.1 u).toList ++ (Spec.runFixed σ (treeFromStarts b (k.1 u).toList (k.2.1 u) (k.2.2.1 u))).1
  sign u r :=
    let t := Spec.runFixed σ (treeFromStarts b (k.1 u).toList (k.2.1 u) (k.2.2.1 u))
    Spec.runFixed σ (detachedSign b (k.1 u).toList t.1 t.2 (k.2.1 u) (k.2.2.2 u r.1 r.2) r.1 r.2)
  verify u m sig :=
    let root := (Spec.runFixed σ (treeFromStarts b (k.1 u).toList (k.2.1 u) (k.2.2.1 u))).1
    Spec.runFixed σ (Spec.verify ((k.1 u).toList ++ root) m.toList sig)

/-! ## Call counts and `Histories` for `midHonest` and `detachedHonest` -/

def treeCalls : ℕ := 2 ^ H * 253 + (2 ^ H - 1)

def treeCallsPruned (b : Fin (H + 1)) : ℕ := 2 ^ b.val * 253 + (2 ^ b.val - 1) + (H - b.val)

theorem treeCallsPruned_le (b : Fin (H + 1)) : treeCallsPruned b ≤ treeCalls := by
  unfold treeCallsPruned treeCalls
  have hle : b.val ≤ H := Nat.le_of_lt_succ b.isLt
  generalize b.val = k at hle ⊢
  rcases Nat.lt_or_eq_of_le hle with hlt | rfl
  · change 2 ^ k * 253 + (2 ^ k - 1) + (32 - k) ≤ 2 ^ 32 * 253 + (2 ^ 32 - 1)
    have hlt32 : k < 32 := hlt
    have h2 : 2 ^ k * 2 ≤ 2 ^ 32 := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) hlt32
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  · simp

theorem runs_wotsPkFromStarts {P : Bytes} (starts : Fin V → Word) (e : ℕ) (hP : P.length = N) :
    Spec.Calls.Runs (wotsPkFromStarts P starts e) fun v c ↦ v.length = N ∧ c = 253 := by
  unfold wotsPkFromStarts
  refine (Spec.Calls.Runs.mapM (Q := fun _ b ↦ b.length = N) (fun _ ↦ 3) _ fun p hp ↦ ?_).bind
    fun ends m hm ↦ (Spec.Calls.runs_leaf e hP ?_ (Spec.Calls.Forall₂.mem hm.1)).mono
      fun _ _ h' ↦ ⟨h'.1, ?_⟩
  · rcases p with ⟨x, idx⟩
    have hmem := List.fst_mem_of_mem_zipIdx hp
    rw [List.mem_ofFn] at hmem
    obtain ⟨i, hi⟩ := hmem
    dsimp only at hi ⊢
    rw [← hi]
    exact Spec.Calls.runs_chain e idx 0 (W - 1) hP (by simp)
  · rw [← hm.1.length_eq, List.length_zipIdx, List.length_ofFn]
  · rw [hm.2, h'.2, Spec.Calls.sum_map_const, List.length_zipIdx, List.length_ofFn]
    rfl

theorem runs_spineFromSurr {P : Bytes} (surr : Fin H → Word) (hP : P.length = N) :
    ∀ (k z : ℕ) (top : Bytes), top.length ≤ N →
      Spec.Calls.Runs (spineFromSurr P surr z top k) fun lvls c ↦
        (∀ lvl ∈ lvls, ∀ v ∈ lvl, v.length ≤ N) ∧ c = k
  | 0, _, top, htop =>
      Spec.Calls.Runs.pure _ ⟨fun lvl hl v hv ↦ by
        simp only [List.mem_singleton] at hl; subst hl
        simp only [List.mem_singleton] at hv; subst hv; exact htop, rfl⟩
  | k + 1, z, top, htop => by
      unfold spineFromSurr
      have hs : (if h : z < H then (surr ⟨z, h⟩).toList else List.replicate N 0).length ≤ N := by
        split_ifs <;> simp
      refine (Spec.Calls.runs_treeNode (z + 1) 0 hP (by rw [List.length_append]; omega)).bind
        fun up c1 h1 ↦ (runs_spineFromSurr surr hP k (z + 1) up h1.1.le).bind fun rest c2 h2 ↦
          Spec.Calls.Runs.pure _ ⟨fun lvl hl v hv ↦ ?_, by rw [h1.2, h2.2]; omega⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact htop
        · simp only [List.mem_singleton] at hv; subst hv; exact hs
      · exact h2.1 lvl hl v hv

theorem runs_treeFromStarts (b : Fin (H + 1)) {P : Bytes} (starts : Fin (2 ^ H) → Fin V → Word)
    (surr : Fin H → Word) (hP : P.length = N) :
    Spec.Calls.Runs (treeFromStarts b P starts surr) fun out c ↦
      out.1.length ≤ N ∧ c ≤ treeCalls := by
  unfold treeFromStarts
  refine (Spec.Calls.Runs.mapM (Q := fun _ v ↦ v.length = N) (fun _ ↦ 253) (List.finRange (2 ^ b.val)) fun e _ ↦
    runs_wotsPkFromStarts (starts (prunedIdx b e)) e.val hP).bind fun leaves m hl ↦
      (Spec.Calls.runs_merkle 0 hP b.val leaves fun v hv ↦
        (Spec.Calls.Forall₂.mem hl.1 v hv).le).bind fun kept k hk ↦ ?_
  have htop : ((kept.getD b.val []).getD 0 []).length ≤ N := by
    rcases Spec.Calls.getD_mem_or (kept.getD b.val []) 0 [] with h | h
    · rcases Spec.Calls.getD_mem_or kept b.val [] with h' | h'
      · exact hk.1 _ h' _ h
      · rw [h'] at h; cases h
    · rw [h]; exact Nat.zero_le _
  refine (runs_spineFromSurr surr hP (H - b.val) b.val _ htop).bind fun spineLvls l hs ↦
    Spec.Calls.Runs.pure _ ⟨?_, ?_⟩
  · have hall : ∀ lvl ∈ kept.dropLast ++ spineLvls, ∀ v ∈ lvl, v.length ≤ N := by
      intro lvl hlvl v hv
      rcases List.mem_append.mp hlvl with hlvl | hlvl
      · exact hk.1 lvl (List.dropLast_subset _ hlvl) v hv
      · exact hs.1 lvl hlvl v hv
    rcases Spec.Calls.getD_mem_or ((kept.dropLast ++ spineLvls).getD H []) 0 [] with h | h
    · rcases Spec.Calls.getD_mem_or (kept.dropLast ++ spineLvls) H [] with h' | h'
      · exact hall _ h' _ h
      · rw [h'] at h; cases h
    · rw [h]; exact Nat.zero_le _
  · rw [hl.2, hk.2.2, hs.2, ← hl.1.length_eq, List.length_finRange,
      Spec.Calls.merkleCalls_pow b.val b.val le_rfl, Nat.sub_self, pow_zero,
      Spec.Calls.sum_map_const, List.length_finRange]
    calc 2 ^ b.val * 253 + (2 ^ b.val - 1 + (H - b.val))
        = treeCallsPruned b := by unfold treeCallsPruned; rw [Nat.add_assoc]
      _ ≤ treeCalls := treeCallsPruned_le b

private theorem runs_mapM_le {α β : Type} {f : α → Perm β} {Q : α → β → Prop} (c : α → ℕ) :
    ∀ l : List α, (∀ a ∈ l, Spec.Calls.Runs (f a) fun b n ↦ Q a b ∧ n ≤ c a) →
      Spec.Calls.Runs (l.mapM f) fun bs n ↦ List.Forall₂ Q l bs ∧ n ≤ (l.map c).sum
  | [], _ => by
    simp only [List.mapM_nil]
    exact Spec.Calls.Runs.pure _ ⟨List.Forall₂.nil, le_rfl⟩
  | a :: l, h => by
    simp only [List.mapM_cons]
    refine (h a List.mem_cons_self).bind fun b n hb ↦
      (runs_mapM_le c l fun a' ha' ↦ h a' (List.mem_cons_of_mem _ ha')).bind fun bs m hbs ↦
        Spec.Calls.Runs.pure _ ⟨List.Forall₂.cons hb.1 hbs.1, ?_⟩
    rw [List.map_cons, List.sum_cons]
    omega

theorem runs_randomizer {P root m : Bytes} (e : ℕ) (R0 : ℕ) (hP : P.length = N)
    (hroot : root.length ≤ N) (hm : m.length = MSG_LEN) (attempts c : ℕ) :
    Spec.Calls.Runs (randomizer P root e m R0 attempts c) fun r n ↦
      n ≤ attempts ∧ ∀ R x, r = some (R, x) → x.sum = T ∧ x.length = V := by
  rw [← Spec.randomizerTries_fst]
  exact Spec.Calls.Runs.map <|
    (Spec.Calls.runs_randomizerTries e R0 hP hroot hm attempts c).mono fun r n h ↦
      ⟨by omega, h.2.2⟩

theorem runs_pathFromStarts (b : Fin (H + 1)) {P : Bytes} (upper : List (List Bytes))
    (starts : Fin (2 ^ H) → Fin V → Word) (e : ℕ) (hP : P.length = N) :
    Spec.Calls.Runs (pathFromStarts b P upper starts e) fun _ c ↦
      c ≤ 2 ^ CACHED * 253 + (2 ^ CACHED - 1) := by
  unfold pathFromStarts
  dsimp only
  set c := min CACHED b.val
  have hleaf : ∀ j ∈ List.range (2 ^ c),
      Spec.Calls.Runs (if h : e / 2 ^ c * 2 ^ c + j < 2 ^ H then
          wotsPkFromStarts P (starts ⟨e / 2 ^ c * 2 ^ c + j, h⟩)
            (e / 2 ^ c * 2 ^ c + j)
        else pure (List.replicate N 0)) fun v k ↦ v.length = N ∧ k ≤ 253 := by
    intro j _
    split_ifs with h
    · exact (runs_wotsPkFromStarts _ _ hP).mono fun _ _ hv ↦ ⟨hv.1, hv.2.le⟩
    · exact Spec.Calls.Runs.pure _ ⟨by simp, Nat.zero_le _⟩
  refine (runs_mapM_le (Q := fun _ v ↦ v.length = N) (fun _ ↦ 253) _ hleaf).bind
    fun leaves m hl ↦
      (Spec.Calls.runs_merkle _ hP c leaves fun v hv ↦
        (Spec.Calls.Forall₂.mem hl.1 v hv).le).bind fun lower k hk ↦
          Spec.Calls.Runs.pure _ ?_
  rw [← hl.1.length_eq, List.length_range, Spec.Calls.merkleCalls_pow c c le_rfl,
    Nat.sub_self, pow_zero] at hk
  have hsum : ((List.range (2 ^ c)).map (fun _ ↦ 253)).sum = 2 ^ c * 253 := by
    rw [Spec.Calls.sum_map_const, List.length_range]
  have hle := hl.2
  rw [hsum] at hle
  have hc : 2 ^ c ≤ 2 ^ CACHED := Nat.pow_le_pow_right (by decide) (min_le_left _ _)
  have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  omega

theorem runs_midSign (b : Fin (H + 1)) {P prf root : Bytes} (upper : List (List Bytes))
    (starts : Fin (2 ^ H) → Fin V → Word) (e : Idx) (m : Msg)
    (hP : P.length = N) (hprf : prf.length = 32) (hroot : root.length ≤ N) :
    Spec.Calls.Runs (midSign b P prf root upper starts e m) fun _ c ↦ c ≤ signCalls := by
  unfold midSign
  split_ifs
  · exact Spec.Calls.Runs.pure _ (Nat.zero_le _)
  have hm : m.toList.length = MSG_LEN := Vector.length_toList
  have hlen : (prf ++ P ++ FRAME ++ m.toList ++ be 4 e.val).length = 116 := by
    rw [List.length_append, List.length_append, List.length_append, List.length_append,
      hprf, hP, Spec.Calls.FRAME_length, hm, Spec.Calls.be_length]
    rfl
  refine (Spec.Calls.runs_keccak256 _).bind fun o c1 ho ↦ ?_
  refine (runs_randomizer e.val _ hP hroot hm ATTEMPTS 0).bind fun r c2 hr ↦ ?_
  rcases r with _ | ⟨R, x⟩
  · refine Spec.Calls.Runs.pure _ ?_
    have hc1 : c1 = 1 := by rw [ho.2, hlen]
    have hc2 : c2 ≤ ATTEMPTS := hr.1
    rw [signCalls, Spec.signFixed_eq]
    omega
  · refine (Spec.Calls.Runs.mapM (Q := fun _ _ ↦ True) (fun p ↦ x.getD p.2 0) _ fun p hp ↦ ?_).bind
      fun _ c3 h3 ↦ (runs_pathFromStarts b upper starts e.val hP).bind fun _ c4 h4 ↦
        Spec.Calls.Runs.pure _ ?_
    · rcases p with ⟨start, idx⟩
      have hmem := List.fst_mem_of_mem_zipIdx hp
      rw [List.mem_ofFn] at hmem
      obtain ⟨i, hi⟩ := hmem
      dsimp only at hi ⊢
      rw [← hi]
      exact (Spec.Calls.runs_chain e.val idx 0 (x.getD idx 0) hP (by simp)).mono
        fun _ _ hc ↦ ⟨trivial, hc.2⟩
    · have hc1 : c1 = 1 := by rw [ho.2, hlen]
      have hc2 : c2 ≤ ATTEMPTS := hr.1
      have hrx := hr.2 R x rfl
      have hsumx : x.sum = T := hrx.1
      have hlenx : x.length = V := hrx.2
      have hc3 : c3 = T := by
        rw [h3.2]
        have hmap : ((List.ofFn fun i : Fin V ↦ (starts e i).toList).zipIdx.map
            fun p ↦ x.getD p.2 0) = x := by
          apply List.ext_getElem
          · simp [hlenx]
          · intro i hi₁ hi₂
            simp only [List.getElem_map, List.getElem_zipIdx, zero_add]
            exact List.getD_eq_getElem x 0 hi₂
        rw [hmap, hsumx]
      have hc4 : c4 ≤ 260095 := by simpa [CACHED] using h4
      rw [signCalls, Spec.signFixed_eq]
      simp only [T] at hc3
      omega

theorem runs_detachedSign (b : Fin (H + 1)) {P root : Bytes} (upper : List (List Bytes))
    (starts : Fin (2 ^ H) → Fin V → Word) (R0 : Word) (e : Idx) (m : Msg)
    (hP : P.length = N) (hroot : root.length ≤ N) :
    Spec.Calls.Runs (detachedSign b P root upper starts R0 e m) fun _ c ↦ c ≤ signCalls := by
  unfold detachedSign
  split_ifs
  · exact Spec.Calls.Runs.pure _ (Nat.zero_le _)
  have hm : m.toList.length = MSG_LEN := Vector.length_toList
  refine (runs_randomizer e.val _ hP hroot hm ATTEMPTS 0).bind fun r c2 hr ↦ ?_
  rcases r with _ | ⟨R, x⟩
  · refine Spec.Calls.Runs.pure _ ?_
    have hc2 : c2 ≤ ATTEMPTS := hr.1
    rw [signCalls, Spec.signFixed_eq]
    omega
  · refine (Spec.Calls.Runs.mapM (Q := fun _ _ ↦ True) (fun p ↦ x.getD p.2 0) _ fun p hp ↦ ?_).bind
      fun _ c3 h3 ↦ (runs_pathFromStarts b upper starts e.val hP).bind fun _ c4 h4 ↦
        Spec.Calls.Runs.pure _ ?_
    · rcases p with ⟨start, idx⟩
      have hmem := List.fst_mem_of_mem_zipIdx hp
      rw [List.mem_ofFn] at hmem
      obtain ⟨i, hi⟩ := hmem
      dsimp only at hi ⊢
      rw [← hi]
      exact (Spec.Calls.runs_chain e.val idx 0 (x.getD idx 0) hP (by simp)).mono
        fun _ _ hc ↦ ⟨trivial, hc.2⟩
    · have hc2 : c2 ≤ ATTEMPTS := hr.1
      have hrx := hr.2 R x rfl
      have hsumx : x.sum = T := hrx.1
      have hlenx : x.length = V := hrx.2
      have hc3 : c3 = T := by
        rw [h3.2]
        have hmap : ((List.ofFn fun i : Fin V ↦ (starts e i).toList).zipIdx.map
            fun p ↦ x.getD p.2 0) = x := by
          apply List.ext_getElem
          · simp [hlenx]
          · intro i hi₁ hi₂
            simp only [List.getElem_map, List.getElem_zipIdx, zero_add]
            exact List.getD_eq_getElem x 0 hi₂
        rw [hmap, hsumx]
      have hc4 : c4 ≤ 260095 := by simpa [CACHED] using h4
      rw [signCalls, Spec.signFixed_eq]
      simp only [T] at hc3
      omega

/-- Reference histories for `midHonest b n k`. -/
def midHistories (b : Fin (H + 1)) {n : ℕ} (k : MidKey n) (π : Equiv.Perm KeccakState) :
    Histories n (n * treeCalls) signCalls verifyCalls π (midHonest b n k) where
  key := (List.finRange n).flatMap fun u ↦
    trace π (treeFromStarts b (k.1 u).toList (k.2.2.1 u) (k.2.2.2 u))
  sign u r :=
    let t := Spec.runFixed π (treeFromStarts b (k.1 u).toList (k.2.2.1 u) (k.2.2.2 u))
    trace π (midSign b (k.1 u).toList (k.2.1 u).toList t.1 t.2 (k.2.2.1 u) r.1 r.2)
  verify f :=
    let root := (Spec.runFixed π (treeFromStarts b (k.1 f.1).toList (k.2.2.1 f.1) (k.2.2.2 f.1))).1
    trace π (Spec.verify ((k.1 f.1).toList ++ root) f.2.1.toList f.2.2)
  key_length := by
    rw [List.length_flatMap]
    calc ((List.finRange n).map fun u ↦
            (trace π (treeFromStarts b (k.1 u).toList (k.2.2.1 u) (k.2.2.2 u))).length).sum
        ≤ ((List.finRange n).map (fun _ ↦ treeCalls)).sum :=
          List.sum_le_sum fun u _ ↦
            (trace_length_of_runs π (runs_treeFromStarts b (k.2.2.1 u) (k.2.2.2 u) (by simp))).2
      _ = n * treeCalls := by rw [Spec.Calls.sum_map_const, List.length_finRange]
  sign_length u r := by
    have htr := trace_length_of_runs π
      (runs_treeFromStarts b (P := (k.1 u).toList) (k.2.2.1 u) (k.2.2.2 u) Vector.length_toList)
    exact trace_length_of_runs π
      (runs_midSign b (P := (k.1 u).toList) (prf := (k.2.1 u).toList) _ (k.2.2.1 u) r.1 r.2
        Vector.length_toList Vector.length_toList htr.1)
  verify_length f :=
    (trace_length_of_runs π (Spec.Calls.runs_verify _ _ _)).1
  pk τ hkey := funext fun u ↦ by
    have hu : Preserves π τ (trace π (treeFromStarts b (k.1 u).toList (k.2.2.1 u) (k.2.2.2 u))) :=
      fun t ht ↦ hkey t (List.mem_flatMap.2 ⟨u, List.mem_finRange u, ht⟩)
    simp only [midHonest, trace_preserves π τ _ hu]
  signed u r τ hkey hsig := by
    have hu : Preserves π τ (trace π (treeFromStarts b (k.1 u).toList (k.2.2.1 u) (k.2.2.2 u))) :=
      fun t ht ↦ hkey t (List.mem_flatMap.2 ⟨u, List.mem_finRange u, ht⟩)
    have htree := trace_preserves π τ _ hu
    simp only [midHonest]
    rw [← htree]
    exact trace_preserves π τ _ hsig
  checked f τ hkey hver := by
    have hu : Preserves π τ (trace π (treeFromStarts b (k.1 f.1).toList (k.2.2.1 f.1) (k.2.2.2 f.1))) :=
      fun t ht ↦ hkey t (List.mem_flatMap.2 ⟨f.1, List.mem_finRange f.1, ht⟩)
    have htree := trace_preserves π τ _ hu
    simp only [midHonest]
    rw [← htree]
    exact trace_preserves π τ _ hver

/-- Reference histories for `detachedHonest b n k`. -/
def detachedHistories (b : Fin (H + 1)) {n : ℕ} (k : DetachedKey n) (π : Equiv.Perm KeccakState) :
    Histories n (n * treeCalls) signCalls verifyCalls π (detachedHonest b n k) where
  key := (List.finRange n).flatMap fun u ↦
    trace π (treeFromStarts b (k.1 u).toList (k.2.1 u) (k.2.2.1 u))
  sign u r :=
    let t := Spec.runFixed π (treeFromStarts b (k.1 u).toList (k.2.1 u) (k.2.2.1 u))
    trace π (detachedSign b (k.1 u).toList t.1 t.2 (k.2.1 u) (k.2.2.2 u r.1 r.2) r.1 r.2)
  verify f :=
    let root := (Spec.runFixed π (treeFromStarts b (k.1 f.1).toList (k.2.1 f.1) (k.2.2.1 f.1))).1
    trace π (Spec.verify ((k.1 f.1).toList ++ root) f.2.1.toList f.2.2)
  key_length := by
    rw [List.length_flatMap]
    calc ((List.finRange n).map fun u ↦
            (trace π (treeFromStarts b (k.1 u).toList (k.2.1 u) (k.2.2.1 u))).length).sum
        ≤ ((List.finRange n).map (fun _ ↦ treeCalls)).sum :=
          List.sum_le_sum fun u _ ↦
            (trace_length_of_runs π (runs_treeFromStarts b (k.2.1 u) (k.2.2.1 u) (by simp))).2
      _ = n * treeCalls := by rw [Spec.Calls.sum_map_const, List.length_finRange]
  sign_length u r := by
    have htr := trace_length_of_runs π
      (runs_treeFromStarts b (P := (k.1 u).toList) (k.2.1 u) (k.2.2.1 u) Vector.length_toList)
    exact trace_length_of_runs π
      (runs_detachedSign b (P := (k.1 u).toList) _ (k.2.1 u) _ r.1 r.2
        Vector.length_toList htr.1)
  verify_length f :=
    (trace_length_of_runs π (Spec.Calls.runs_verify _ _ _)).1
  pk τ hkey := funext fun u ↦ by
    have hu : Preserves π τ (trace π (treeFromStarts b (k.1 u).toList (k.2.1 u) (k.2.2.1 u))) :=
      fun t ht ↦ hkey t (List.mem_flatMap.2 ⟨u, List.mem_finRange u, ht⟩)
    simp only [detachedHonest, trace_preserves π τ _ hu]
  signed u r τ hkey hsig := by
    have hu : Preserves π τ (trace π (treeFromStarts b (k.1 u).toList (k.2.1 u) (k.2.2.1 u))) :=
      fun t ht ↦ hkey t (List.mem_flatMap.2 ⟨u, List.mem_finRange u, ht⟩)
    have htree := trace_preserves π τ _ hu
    simp only [detachedHonest]
    rw [← htree]
    exact trace_preserves π τ _ hsig
  checked f τ hkey hver := by
    have hu : Preserves π τ (trace π (treeFromStarts b (k.1 f.1).toList (k.2.1 f.1) (k.2.2.1 f.1))) :=
      fun t ht ↦ hkey t (List.mem_flatMap.2 ⟨f.1, List.mem_finRange f.1, ht⟩)
    have htree := trace_preserves π τ _ hu
    simp only [detachedHonest]
    rw [← htree]
    exact trace_preserves π τ _ hver

/-! ## Public-parameter separation event (`GoodP`) -/

/-- A 20-byte parameter matches the 128-bit fixed pattern at bytes `20..39` of `WOTS_PK` block 0
(`0^9 ‖ 0x01 ‖ be4 e ‖ 0^6`). -/
def IsWotsPkPrefix (w : Word) : Prop :=
  (∀ i : Fin 9, w[i.val]'(by simp [N]; omega) = 0) ∧
    w[9]'(by decide) = 1 ∧
    (∀ i : Fin 6, w[14 + i.val]'(by simp [N]; omega) = 0)

/-- The public parameters `P : Fin n → Word` are pairwise distinct and never match the 128-bit
`WOTS_PK` block-0 prefix (making `DIGITS` and `WOTS_PK` block 0 deterministically disjoint). -/
def GoodP {n : ℕ} (P : Fin n → Word) : Prop :=
  Function.Injective P ∧ ∀ u : Fin n, ¬IsWotsPkPrefix (P u)

def wotsPrefixEquiv : Word ≃ Vector UInt8 16 × Vector UInt8 4 where
  toFun w :=
    (Vector.ofFn fun i : Fin 16 ↦
        if h : i.val < 10 then w[i.val]'(by simp only [N]; omega)
        else w[i.val + 4]'(by simp only [N]; omega),
      Vector.ofFn fun j : Fin 4 ↦ w[10 + j.val]'(by simp only [N]; omega))
  invFun p := Vector.ofFn fun k : Fin N ↦
    if h1 : k.val < 10 then p.1[k.val]'(by omega)
    else if h2 : k.val < 14 then p.2[k.val - 10]'(by omega)
    else p.1[k.val - 4]'(by have := k.isLt; simp only [N] at this; omega)
  left_inv w := Vector.ext fun k hk ↦ by
    rw [Vector.getElem_ofFn]
    dsimp only
    split_ifs with h1 h2
    · rw [Vector.getElem_ofFn]; dsimp only; simp only [h1, ↓reduceDIte]
    · rw [Vector.getElem_ofFn]; dsimp only; congr 1; omega
    · rw [Vector.getElem_ofFn]; dsimp only
      have hnot : ¬(k - 4 < 10) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; omega
  right_inv := fun ⟨a, b⟩ ↦ Prod.ext
    (Vector.ext fun i hi ↦ by
      rw [Vector.getElem_ofFn]; dsimp only
      split_ifs with h1
      · rw [Vector.getElem_ofFn]; dsimp only; simp only [h1, ↓reduceDIte]
      · rw [Vector.getElem_ofFn]; dsimp only
        have hnot1 : ¬(i + 4 < 10) := by omega
        have hnot2 : ¬(i + 4 < 14) := by omega
        simp only [hnot1, hnot2, ↓reduceDIte]
        congr 1)
    (Vector.ext fun j hj ↦ by
      rw [Vector.getElem_ofFn, Vector.getElem_ofFn]; dsimp only
      have hnot1 : ¬(10 + j < 10) := by omega
      have hlt2 : 10 + j < 14 := by omega
      simp only [hnot1, hlt2, ↓reduceDIte]
      congr 1; omega)

theorem avg_isWotsPkPrefix :
    avg (fun w : Word ↦ flag (IsWotsPkPrefix w)) = (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  let target : Vector UInt8 16 := Vector.ofFn fun i : Fin 16 ↦ if i.val = 9 then 1 else 0
  have hiff (a : Vector UInt8 16) (b : Vector UInt8 4) :
      IsWotsPkPrefix (wotsPrefixEquiv.symm (a, b)) ↔ a = target := by
    have hsymm (k : ℕ) (hk : k < N) :
        (wotsPrefixEquiv.symm (a, b))[k]'hk =
          if h1 : k < 10 then a[k]'(by omega)
          else if h2 : k < 14 then b[k - 10]'(by omega)
          else a[k - 4]'(by simp only [N] at hk; omega) :=
      Vector.getElem_ofFn _
    constructor
    · rintro ⟨h0, h9, h14⟩
      apply Vector.ext; intro i hi
      rw [Vector.getElem_ofFn]
      by_cases hi9 : i < 9
      · have h := h0 ⟨i, hi9⟩
        have hlt : i < 10 := by omega
        have hne : i ≠ 9 := by omega
        rw [hsymm] at h
        simp only [hlt, ↓reduceDIte] at h
        simp [h, hne]
      · by_cases heq : i = 9
        · subst heq
          rw [hsymm] at h9
          simp only [show (9 : ℕ) < 10 by decide, ↓reduceDIte] at h9
          simp [h9]
        · have h := h14 ⟨i - 10, by omega⟩
          have hnot1 : ¬(14 + (i - 10) < 10) := by omega
          have hnot2 : ¬(14 + (i - 10) < 14) := by omega
          rw [hsymm] at h
          simp only [hnot1, hnot2, ↓reduceDIte] at h
          have heqi : 14 + (i - 10) - 4 = i := by omega
          simp only [heqi] at h
          simp [h, heq]
    · rintro rfl
      refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
      · have hlt : i.val < 10 := by omega
        have hne : i.val ≠ 9 := by omega
        rw [hsymm]; simp only [hlt, ↓reduceDIte, target, Vector.getElem_ofFn, hne, ↓reduceIte]
      · rw [hsymm]; simp only [show (9 : ℕ) < 10 by decide, ↓reduceDIte, target, Vector.getElem_ofFn]
        rfl
      · have hnot1 : ¬(14 + i.val < 10) := by omega
        have hnot2 : ¬(14 + i.val < 14) := by omega
        have hne : 14 + i.val - 4 ≠ 9 := by omega
        rw [hsymm]; simp only [hnot1, hnot2, ↓reduceDIte, target, Vector.getElem_ofFn, hne, ↓reduceIte]
  rw [← avg_equiv wotsPrefixEquiv.symm, avg_prod]
  have hcongr (a : Vector UInt8 16) :
      avg (fun b : Vector UInt8 4 ↦ flag (IsWotsPkPrefix (wotsPrefixEquiv.symm (a, b)))) =
        flag (a = target) := by
    rw [avg_congr fun b ↦ congrArg flag (propext (hiff a b))]
    exact avg_const (flag (a = target))
  rw [avg_congr hcongr, avg_eq_val target]
  have hcard : Fintype.card (Vector UInt8 16) = 2 ^ 128 := by
    rw [Transfer.card_vector_uInt8, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]

theorem avg_not_goodP (n : ℕ) :
    avg (fun P : Fin n → Word ↦ flag (¬GoodP P)) ≤
      (n.choose 2 : ℝ≥0∞) * (2 ^ 160 : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  have hpoint (P : Fin n → Word) :
      flag (¬GoodP P) ≤ flag (¬Function.Injective P) + ∑ u : Fin n, flag (IsWotsPkPrefix (P u)) := by
    by_cases hgood : GoodP P
    · rw [flag_false (not_not.2 hgood)]; exact zero_le
    · rw [flag_true hgood]
      by_cases hinj : Function.Injective P
      · have hex : ∃ u : Fin n, IsWotsPkPrefix (P u) := by
          by_contra hno
          push Not at hno
          exact hgood ⟨hinj, hno⟩
        obtain ⟨u, hu⟩ := hex
        exact (flag_true hu).symm.trans_le
          ((Finset.single_le_sum (f := fun u ↦ flag (IsWotsPkPrefix (P u)))
            (fun _ _ ↦ zero_le) (Finset.mem_univ u)).trans le_add_self)
      · rw [flag_true hinj]; exact le_self_add
  calc avg (fun P : Fin n → Word ↦ flag (¬GoodP P))
      ≤ avg (fun P : Fin n → Word ↦
          flag (¬Function.Injective P) + ∑ u : Fin n, flag (IsWotsPkPrefix (P u))) :=
        avg_mono hpoint
    _ = avg (fun P : Fin n → Word ↦ flag (¬Function.Injective P)) +
          ∑ u : Fin n, avg (fun P : Fin n → Word ↦ flag (IsWotsPkPrefix (P u))) := by
        rw [avg_add, avg_finset_sum]
    _ ≤ (n.choose 2 : ℝ≥0∞) * (Fintype.card Word : ℝ≥0∞)⁻¹ +
          ∑ _u : Fin n, (2 ^ 128 : ℝ≥0∞)⁻¹ := by
        refine add_le_add (avg_not_injective_pairs n) (Finset.sum_le_sum fun u _ ↦ ?_)
        let split : (Fin n → Word) ≃ Word × ({v : Fin n // v ≠ u} → Word) :=
          { toFun := fun P ↦ (P u, fun v ↦ P v.1)
            invFun := fun p v ↦ if h : v = u then p.1 else p.2 ⟨v, h⟩
            left_inv := fun P ↦ funext fun v ↦ by dsimp only; split_ifs with h <;> simp [h]
            right_inv := fun ⟨w, g⟩ ↦ Prod.ext (by simp)
              (funext fun ⟨v, hv⟩ ↦ by simp [hv]) }
        rw [← avg_equiv split.symm, avg_prod]
        have hc : ∀ w : Word, avg (fun g : {v : Fin n // v ≠ u} → Word ↦
            flag (IsWotsPkPrefix (split.symm (w, g) u))) = flag (IsWotsPkPrefix w) := fun w ↦ by
          simp [split, avg_const]
        rw [avg_congr hc, avg_isWotsPkPrefix]
    _ = (n.choose 2 : ℝ≥0∞) * (2 ^ 160 : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞) * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
        have hcard : Fintype.card Word = 2 ^ 160 := by
          change Fintype.card (Vector UInt8 N) = 2 ^ 160
          rw [Transfer.card_vector_uInt8, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
          rfl
        simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat]

end leanXMSS.QuantumGame.Xmss
