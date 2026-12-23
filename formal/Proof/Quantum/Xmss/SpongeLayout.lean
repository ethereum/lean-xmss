module

public import Proof.Quantum.Xmss.Detached
public import Proof.Quantum.Sponge.Keccak
public import Proof.Quantum.Sponge.Hash

@[expose] public section

/-!
# Keccak-256 sponge layout and domain separation for detached XMSS

Bridges `Spec.keccak256`, `Spec.th`, and `Spec.digits` to `Quantum.Sponge.spongeHash` over
`spongeView σ : Equiv.Perm (X × Z)`, and establishes:

1. **Exact output correspondence**:
   * `runFixed_th_eq`: every tweakable hash reads `truncate160 (spongeHash (spongeView σ) (blocks input))`.
   * `runFixed_digits_eq`: `Spec.digits` reads the 80 two-bit digits of `truncate160 (spongeHash (spongeView σ) (blocks input))`.
2. **Exact block lengths** of the four post-P1 Keccak-256 domains:
   * `CHAIN` (`62` B) → `1` block,
   * `TREE` (`82` B) → `1` block,
   * `DIGITS` (`124` B) → `1` block,
   * `WOTS_PK` (`1642` B) → `13` blocks.
3. **Byte recovery and deterministic domain separation under `GoodP P`**:
   * `byteOfRate_blockOf`: every byte `j < 136` of a padded block is recovered from `blockOf`.
   * Under `GoodP P`, the entering (first) blocks of `CHAIN`, `TREE`, `DIGITS`, and `WOTS_PK`
     are **pairwise disjoint** across all families, and within each family the full block list
     identifies the user `u` and every input field injectively.
-/

open scoped ENNReal

namespace leanXMSS.QuantumGame.Xmss

open Model Spec Keccak _root_.Quantum.Sponge QuantumBridge

/-! ## Sponge blocks and Keccak-256 bridge -/

/-- XOR of a block into the rate lanes is addition into `X`. -/
theorem keccakStateEquiv_xorBlock (s : KeccakState) (block : Bytes) :
    keccakStateEquiv (Vector.ofFn fun i : Fin 25 ↦
      if i.val < 17 then Keccak.lane s i ^^^ littleEndianLane block i else Keccak.lane s i) =
      ((keccakStateEquiv s).1 + blockOf block, (keccakStateEquiv s).2) := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · change laneEquiv (Keccak.lane (Vector.ofFn _) (j / 64)) _ = _
    rw [lane_ofFn _ _ (by omega)]
    split_ifs with h
    · rw [laneEquiv_xor]; rfl
    · exfalso; simp only [not_lt] at h; omega
  · change laneEquiv (Keccak.lane (Vector.ofFn _) (17 + j / 64)) _ = _
    rw [lane_ofFn _ _ (by omega)]
    split_ifs with h
    · exfalso; simp only at h; omega
    · rfl

/-- One absorbed block of Keccak is one `absorbStep` on `spongeView π`. -/
theorem keccakStateEquiv_absorbBlockWith (π : Equiv.Perm KeccakState) (s : KeccakState)
    (block : Bytes) :
    keccakStateEquiv (absorbBlockWith (m := Id) (fun s ↦ pure (π s)) s block) =
      absorbStep (spongeView π) (keccakStateEquiv s) (blockOf block) := by
  rw [absorbStep, spongeView, Equiv.permCongr_apply, ← keccakStateEquiv_xorBlock,
    Equiv.symm_apply_apply]
  rfl

/-- The byte blocks absorbed by `absorbWith n`. -/
def blockBytes : ℕ → Bytes → List Bytes
  | 0, data => [padBlock padFirst data]
  | n + 1, data => data.take Keccak.rate :: blockBytes n (data.drop Keccak.rate)

/-- The sponge rate blocks of a Keccak-256 input. -/
def blocks (input : Bytes) : List X :=
  (blockBytes (input.length / Keccak.rate) input).map blockOf

theorem length_blockBytes (n : ℕ) (data : Bytes) : (blockBytes n data).length = n + 1 := by
  induction n generalizing data with
  | zero => rfl
  | succ n ih => simp [blockBytes, ih]

theorem length_blocks (input : Bytes) : (blocks input).length = input.length / 136 + 1 := by
  simp [blocks, length_blockBytes, Keccak.rate]

theorem blocks_ne_nil (input : Bytes) : blocks input ≠ [] := by
  intro h
  have hl := length_blocks input
  rw [h] at hl
  simp at hl

theorem blocks_of_lt_136 {input : Bytes} (h : input.length < 136) :
    blocks input = [blockOf (padBlock padFirst input)] := by
  unfold blocks
  have hd : input.length / Keccak.rate = 0 := Nat.div_eq_of_lt h
  rw [hd]
  rfl

theorem keccakStateEquiv_absorbWith (π : Equiv.Perm KeccakState) :
    ∀ (n : ℕ) (s : KeccakState) (data : Bytes),
      keccakStateEquiv (absorbWith (m := Id) (fun s ↦ pure (π s)) padFirst n s data) =
        ((blockBytes n data).map blockOf).foldl (absorbStep (spongeView π)) (keccakStateEquiv s)
  | 0, s, data => keccakStateEquiv_absorbBlockWith π s (padBlock padFirst data)
  | n + 1, s, data => by
      rw [blockBytes, List.map_cons, List.foldl_cons, ← keccakStateEquiv_absorbBlockWith,
        ← keccakStateEquiv_absorbWith π n]
      rfl

/-! ## Extracting bytes from a `KeccakRate` (`X`) -/

/-- Recover byte `j` (`0 ≤ j < 136`) from a rate `x : X` (little-endian bits per byte). -/
def byteOfRate (x : X) (j : ℕ) (hj : j < 136) : UInt8 :=
  UInt8.ofNat ((List.finRange 8).foldr (fun k acc ↦
    (if x ⟨8 * j + k.val, by omega⟩ = 1 then 1 else 0) + 2 * acc) 0)

/-- The 20-byte (`N`-byte) word read from the first 160 bits of a rate `x : X`. -/
def wordOfRate (x : X) : Word :=
  Vector.ofFn fun j : Fin N ↦ byteOfRate x j.val (by have := j.isLt; simp only [N] at this; omega)

/-- The 20-byte (`N`-byte) word corresponding to a 160-bit truncation `y : Fin 160 → ZMod 2`. -/
def wordOf160 (y : Fin 160 → ZMod 2) : Word :=
  Vector.ofFn fun j : Fin N ↦
    UInt8.ofNat ((List.finRange 8).foldr (fun k acc ↦
      (if y ⟨8 * j.val + k.val, by have := j.isLt; simp only [N] at this; omega⟩ = 1 then 1 else 0) +
        2 * acc) 0)

/-- The 160-bit truncation of a 1,088-bit Keccak rate. -/
def truncate160 (x : X) : Fin 160 → ZMod 2 :=
  fun i ↦ x ⟨i.val, by omega⟩

theorem wordOf160_truncate160 (x : X) : wordOf160 (truncate160 x) = wordOfRate x := by
  apply Vector.ext; intro j hj
  simp only [wordOf160, wordOfRate, byteOfRate, truncate160, Vector.getElem_ofFn]
  rfl

private theorem foldr_bits_eq (b : UInt8) :
    (List.finRange 8).foldr (fun k acc ↦ (if b.toNat.testBit k.val then 1 else 0) + 2 * acc) 0 = b.toNat := by
  revert b; decide

private theorem foldr_fin8_inj (a b : Fin 8 → ℕ) (ha : ∀ k, a k ≤ 1) (hb : ∀ k, b k ≤ 1)
    (heq : (List.finRange 8).foldr (fun k acc ↦ a k + 2 * acc) 0 =
      (List.finRange 8).foldr (fun k acc ↦ b k + 2 * acc) 0) : a = b := by
  rw [show List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl] at heq
  simp only [List.foldr_cons, List.foldr_nil] at heq
  have ha0 := ha 0; have ha1 := ha 1; have ha2 := ha 2; have ha3 := ha 3
  have ha4 := ha 4; have ha5 := ha 5; have ha6 := ha 6; have ha7 := ha 7
  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3
  have hb4 := hb 4; have hb5 := hb 5; have hb6 := hb 6; have hb7 := hb 7
  funext k
  fin_cases k
  · show a 0 = b 0; omega
  · show a 1 = b 1; omega
  · show a 2 = b 2; omega
  · show a 3 = b 3; omega
  · show a 4 = b 4; omega
  · show a 5 = b 5; omega
  · show a 6 = b 6; omega
  · show a 7 = b 7; omega

/-- `wordOf160` is injective (indeed a bijection `(Fin 160 → ZMod 2) ≃ Word`). -/
theorem wordOf160_injective : Function.Injective wordOf160 := by
  intro y₁ y₂ h
  funext i
  have hj : i.val / 8 < N := by have := i.isLt; simp only [N]; omega
  have hbyte : (wordOf160 y₁)[i.val / 8]'hj = (wordOf160 y₂)[i.val / 8]'hj := by rw [h]
  simp only [wordOf160, Vector.getElem_ofFn] at hbyte
  have hnat : ∀ y : Fin 160 → ZMod 2,
      (List.finRange 8).foldr (fun k acc ↦
        (if y ⟨8 * (i.val / 8) + k.val, by omega⟩ = 1 then 1 else 0) + 2 * acc) 0 < 256 := fun y ↦ by
    rw [show List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [List.foldr_cons, List.foldr_nil]
    have hle : ∀ c : ZMod 2, (if c = 1 then (1 : ℕ) else 0) ≤ 1 := fun c ↦ by split_ifs <;> omega
    have h0 := hle (y ⟨8 * (i.val / 8) + (0 : Fin 8).val, by omega⟩)
    have h1 := hle (y ⟨8 * (i.val / 8) + (1 : Fin 8).val, by omega⟩)
    have h2 := hle (y ⟨8 * (i.val / 8) + (2 : Fin 8).val, by omega⟩)
    have h3 := hle (y ⟨8 * (i.val / 8) + (3 : Fin 8).val, by omega⟩)
    have h4 := hle (y ⟨8 * (i.val / 8) + (4 : Fin 8).val, by omega⟩)
    have h5 := hle (y ⟨8 * (i.val / 8) + (5 : Fin 8).val, by omega⟩)
    have h6 := hle (y ⟨8 * (i.val / 8) + (6 : Fin 8).val, by omega⟩)
    have h7 := hle (y ⟨8 * (i.val / 8) + (7 : Fin 8).val, by omega⟩)
    omega
  have heq : (List.finRange 8).foldr (fun k acc ↦
        (if y₁ ⟨8 * (i.val / 8) + k.val, by omega⟩ = 1 then 1 else 0) + 2 * acc) 0 =
      (List.finRange 8).foldr (fun k acc ↦
        (if y₂ ⟨8 * (i.val / 8) + k.val, by omega⟩ = 1 then 1 else 0) + 2 * acc) 0 := by
    have := congrArg UInt8.toNat hbyte
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', Nat.mod_eq_of_lt (hnat y₁),
      Nat.mod_eq_of_lt (hnat y₂)] at this
    exact this
  have hfun := foldr_fin8_inj
    (fun k ↦ if y₁ ⟨8 * (i.val / 8) + k.val, by omega⟩ = 1 then 1 else 0)
    (fun k ↦ if y₂ ⟨8 * (i.val / 8) + k.val, by omega⟩ = 1 then 1 else 0)
    (fun k ↦ by split_ifs <;> omega) (fun k ↦ by split_ifs <;> omega) heq
  have hmod := congrFun hfun ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  have hidx : (⟨8 * (i.val / 8) + i.val % 8, by omega⟩ : Fin 160) = i := by
    ext; dsimp only; omega
  dsimp only at hmod
  rw [hidx] at hmod
  have hz : ∀ a b : ZMod 2, ((if a = 1 then (1 : ℕ) else 0) = (if b = 1 then 1 else 0)) → a = b := by
    decide
  exact hz (y₁ i) (y₂ i) hmod

private theorem testBit_wordBytes (w : UInt64) (r : ℕ) (hr : r < 8) (k : ℕ) (hk : k < 8) :
    ((wordBytes w).getD r 0).toNat.testBit k = w.toBitVec.getLsbD (8 * r + k) := by
  have hwb : (wordBytes w).getD r 0 = (w >>> (8 * r).toUInt64).toUInt8 := by
    rw [wordBytes, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  rw [hwb, BitVec.getLsbD]
  have hbv : w.toBitVec.toNat = w.toNat := rfl
  rw [hbv]
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.testBit]
  have hmod64 : 8 * r % 2 ^ 64 % 64 = 8 * r := by omega
  rw [hmod64, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod]
  congr 1
  have hpow : 2 ^ 8 = 2 ^ k * (2 * 2 ^ (7 - k)) := by
    rw [← pow_succ', ← pow_add, show k + (7 - k + 1) = 8 by omega]
  have hstep (a : ℕ) : a % 2 ^ 8 / 2 ^ k % 2 = a / 2 ^ k % 2 := by
    have h1 : a = a % 2 ^ 8 + 2 ^ k * (2 * 2 ^ (7 - k) * (a / 2 ^ 8)) := by
      calc a = a % 2 ^ 8 + 2 ^ 8 * (a / 2 ^ 8) := (Nat.mod_add_div a (2 ^ 8)).symm
        _ = a % 2 ^ 8 + 2 ^ k * (2 * 2 ^ (7 - k) * (a / 2 ^ 8)) := by rw [hpow, mul_assoc]
    have h2 : a / 2 ^ k = a % 2 ^ 8 / 2 ^ k + 2 * (2 ^ (7 - k) * (a / 2 ^ 8)) := by
      conv_lhs => rw [h1]
      rw [Nat.add_mul_div_left _ _ (by positivity), mul_assoc]
    rw [h2, Nat.add_mul_mod_self_left]
  rw [hstep (w.toNat / 2 ^ (8 * r)), Nat.div_div_eq_div_mul, ← pow_add]

theorem byteOfRate_keccakStateEquiv (s : KeccakState) (j : ℕ) (hj : j < 136) :
    byteOfRate (keccakStateEquiv s).1 j hj = (Keccak.rateBytes s)[j]'hj := by
  have hrate : (Keccak.rateBytes s)[j]'hj = (wordBytes (Keccak.lane s (j / 8))).getD (j % 8) 0 := by
    unfold Keccak.rateBytes
    exact Vector.getElem_ofFn _
  rw [hrate]
  apply UInt8.toNat_inj.mp
  unfold byteOfRate
  have heq : (List.finRange 8).foldr (fun k acc ↦
      (if (keccakStateEquiv s).1 ⟨8 * j + k.val, by omega⟩ = 1 then 1 else 0) + 2 * acc) 0 =
      ((wordBytes (Keccak.lane s (j / 8))).getD (j % 8) 0).toNat := by
    rw [← foldr_bits_eq ((wordBytes (Keccak.lane s (j / 8))).getD (j % 8) 0)]
    have hstep (k : Fin 8) :
        decide ((keccakStateEquiv s).1 ⟨8 * j + k.val, by omega⟩ = 1) =
          ((wordBytes (Keccak.lane s (j / 8))).getD (j % 8) 0).toNat.testBit k.val := by
      rw [testBit_wordBytes _ (j % 8) (Nat.mod_lt _ (by decide)) k.val k.isLt]
      change decide (bitOf ((Keccak.lane s ((8 * j + k.val) / 64)).toBitVec.getLsbD ((8 * j + k.val) % 64)) = 1) = _
      have hq : (8 * j + k.val) / 64 = j / 8 := by omega
      have hr : (8 * j + k.val) % 64 = 8 * (j % 8) + k.val := by omega
      rw [hq, hr]
      simp
    have hite (k : Fin 8) :
        (if (keccakStateEquiv s).1 ⟨8 * j + k.val, by omega⟩ = 1 then (1 : ℕ) else 0) =
        (if ((wordBytes (Keccak.lane s (j / 8))).getD (j % 8) 0).toNat.testBit k.val then 1 else 0) := by
      have h := hstep k
      by_cases hb : (keccakStateEquiv s).1 ⟨8 * j + k.val, by omega⟩ = 1
      · simp only [hb, decide_true] at h; rw [ite_eq_left_iff.mpr fun hc ↦ absurd hb hc,
          ite_eq_left_iff.mpr fun hc ↦ absurd h.symm hc]
      · simp only [hb, decide_false] at h; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hb,
          ite_eq_right_iff.mpr fun hc ↦ by rw [← h] at hc; exact absurd hc (by decide)]
    rw [show List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
    simp only [List.foldr_cons, List.foldr_nil, hite]
  rw [heq, UInt8.ofNat_toNat]

theorem byteOfRate_blockOf (block : Bytes) (j : ℕ) (hj : j < 136) :
    byteOfRate (blockOf block) j hj = block.getD j 0 := by
  let s : KeccakState := Vector.ofFn fun i : Fin 25 ↦
    if i.val < 17 then littleEndianLane block i.val else 0
  have h1 : (keccakStateEquiv s).1 = blockOf block := by
    funext b
    change laneEquiv (Keccak.lane s (b.val / 64)) _ = _
    rw [lane_ofFn _ _ (by omega)]
    have hlt : b.val / 64 < 17 := by omega
    simp only [hlt, ↓reduceIte]
    rfl
  rw [← h1, byteOfRate_keccakStateEquiv s j hj]
  have hrate : (Keccak.rateBytes s)[j]'hj = (wordBytes (Keccak.lane s (j / 8))).getD (j % 8) 0 := by
    unfold Keccak.rateBytes; exact Vector.getElem_ofFn _
  rw [hrate, lane_ofFn _ _ (by omega)]
  have hlt17 : j / 8 < 17 := by omega
  simp only [hlt17, ↓reduceIte]
  rw [Lanes.leLane_eq_bytesLane, Lanes.wordBytes_bytesLane,
    List.getD_eq_getElem _ _ (by simp; exact Nat.mod_lt _ (by decide)),
    List.getElem_map, List.getElem_range]
  have hdiv : 8 * (j / 8) + j % 8 = j := by omega
  simp [List.getD_eq_getElem?_getD, hdiv]

theorem byteOfRate_blockOf_padBlock (data : Bytes) (j : ℕ) (hj : j < 136) :
    byteOfRate (blockOf (padBlock padFirst data)) j hj = (padBlock padFirst data).getD j 0 :=
  byteOfRate_blockOf (padBlock padFirst data) j hj

private theorem padBlock_getD_lt (data : Bytes) (h : data.length < 136) (j : ℕ) (hj : j < data.length) :
    (padBlock padFirst data).getD j 0 = data.getD j 0 := by
  rw [← Lanes.padBytes_eq_padBlock padFirst data h]
  have hlen : data.length < (Transfer.padBytes padFirst data).length := by
    rw [Lanes.padBytes_eq_padBlock padFirst data h, Lanes.length_padBlock padFirst data h]
    exact h
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj]
  unfold Transfer.padBytes
  have hmod : data.length % 136 = data.length := Nat.mod_eq_of_lt h
  simp only [hmod]
  split_ifs <;> simp [List.getElem_append_left hj]

private theorem padBlock_getD_eq (data : Bytes) (h : data.length < 135) :
    (padBlock padFirst data).getD data.length 0 = padFirst := by
  rw [← Lanes.padBytes_eq_padBlock padFirst data (by omega)]
  unfold Transfer.padBytes
  have hmod : data.length % 136 = data.length := Nat.mod_eq_of_lt (by omega)
  have hne : data.length ≠ 135 := by omega
  simp only [hmod, hne, ↓reduceIte, List.append_assoc]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

private theorem padBlock_getD_between (data : Bytes) (h : data.length < 135) (j : ℕ)
    (hlo : data.length < j) (hhi : j < 135) :
    (padBlock padFirst data).getD j 0 = 0 := by
  rw [← Lanes.padBytes_eq_padBlock padFirst data (by omega)]
  unfold Transfer.padBytes
  have hmod : data.length % 136 = data.length := Nat.mod_eq_of_lt (by omega)
  have hne : data.length ≠ 135 := by omega
  simp only [hmod, hne, ↓reduceIte, List.append_assoc]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  have hsub : j - data.length = (j - data.length - 1) + 1 := by omega
  rw [List.singleton_append, hsub, List.getElem?_cons_succ,
    List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
  simp [show j - data.length - 1 < 134 - data.length by omega]

/-! ## Output bridges for `Spec.keccak256`, `Spec.th`, and `Spec.digits` -/

private theorem wordOfRate_getElem (x : X) (j : ℕ) (hj : j < N) :
    (wordOfRate x)[j]'hj = byteOfRate x j (by simp only [N] at hj; omega) :=
  Vector.getElem_ofFn _

theorem runFixed_keccak256_take_N (σ : Equiv.Perm KeccakState) (input : Bytes) :
    (Spec.runFixed σ (Spec.keccak256 input)).take N =
      (wordOf160 (truncate160 (spongeHash (spongeView σ) (blocks input)))).toList := by
  rw [wordOf160_truncate160, Spec.keccak256, Spec.runFixed_map, Spec.runFixed_keccak256With]
  set s := absorbWith (m := Id) (fun s ↦ pure (σ s)) padFirst (input.length / Keccak.rate)
    (Vector.replicate 25 0) input
  have hs : (keccakStateEquiv s).1 = spongeHash (spongeView σ) (blocks input) := by
    unfold s spongeHash blocks
    rw [keccakStateEquiv_absorbWith, keccakStateEquiv_zero]
    rfl
  rw [← hs]
  apply List.ext_getElem
  · rw [List.length_take, Vector.length_toList]; simp [Keccak.digestBytes, Keccak.wordBytes, N]
  · intro j hj₁ hj₂
    have hjN : j < N := by rw [Vector.length_toList] at hj₂; exact hj₂
    have hj20 : j < 20 := hjN
    rw [List.getElem_take, Vector.getElem_toList, wordOfRate_getElem _ j hjN,
      byteOfRate_keccakStateEquiv s j (by omega)]
    have hrate : (Keccak.rateBytes s)[j]'(by omega) =
        (wordBytes (Keccak.lane s (j / 8))).getD (j % 8) 0 := by
      unfold Keccak.rateBytes; exact Vector.getElem_ofFn _
    rw [hrate]
    have hwb : ∀ w : UInt64, (wordBytes w).length = 8 := fun _ ↦ rfl
    have hflat : Keccak.digestBytes #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2,
        Keccak.lane s 3] =
        wordBytes (Keccak.lane s 0) ++ wordBytes (Keccak.lane s 1) ++
          wordBytes (Keccak.lane s 2) ++ wordBytes (Keccak.lane s 3) := by
      simp [Keccak.digestBytes, List.append_assoc]
    change (Keccak.digestBytes #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2,
        Keccak.lane s 3])[j]'(by simp [Keccak.digestBytes, Keccak.wordBytes]; omega) = _
    have hsub : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 20) := by omega
    rcases hsub with hlt | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · have hq : j / 8 = 0 := by omega
      have hr : j % 8 = j := by omega
      simp only [hq, hr]
      rw [List.getD_eq_getElem _ _ (by rw [hwb]; omega)]
      have hl : (Keccak.digestBytes #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2,
          Keccak.lane s 3])[j]'(by simp [Keccak.digestBytes, Keccak.wordBytes]; omega) =
          (wordBytes (Keccak.lane s 0) ++ wordBytes (Keccak.lane s 1) ++
            wordBytes (Keccak.lane s 2) ++ wordBytes (Keccak.lane s 3))[j]'(by simp [hwb]; omega) := by
        simp only [hflat]
      rw [hl, List.getElem_append_left (by simp [hwb]; omega),
        List.getElem_append_left (by simp [hwb]; omega),
        List.getElem_append_left (by rw [hwb]; omega)]
    · have hq : j / 8 = 1 := by omega
      have hr : j % 8 = j - 8 := by omega
      simp only [hq, hr]
      rw [List.getD_eq_getElem _ _ (by rw [hwb]; omega)]
      have hl : (Keccak.digestBytes #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2,
          Keccak.lane s 3])[j]'(by simp [Keccak.digestBytes, Keccak.wordBytes]; omega) =
          (wordBytes (Keccak.lane s 0) ++ wordBytes (Keccak.lane s 1) ++
            wordBytes (Keccak.lane s 2) ++ wordBytes (Keccak.lane s 3))[j]'(by simp [hwb]; omega) := by
        simp only [hflat]
      rw [hl, List.getElem_append_left (by simp [hwb]; omega),
        List.getElem_append_left (by simp [hwb]; omega),
        List.getElem_append_right (by rw [hwb]; omega)]
      simp [hwb]
    · have hq : j / 8 = 2 := by omega
      have hr : j % 8 = j - 16 := by omega
      simp only [hq, hr]
      rw [List.getD_eq_getElem _ _ (by rw [hwb]; omega)]
      have hl : (Keccak.digestBytes #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2,
          Keccak.lane s 3])[j]'(by simp [Keccak.digestBytes, Keccak.wordBytes]; omega) =
          (wordBytes (Keccak.lane s 0) ++ wordBytes (Keccak.lane s 1) ++
            wordBytes (Keccak.lane s 2) ++ wordBytes (Keccak.lane s 3))[j]'(by simp [hwb]; omega) := by
        simp only [hflat]
      rw [hl, List.getElem_append_left (by simp [hwb]; omega),
        List.getElem_append_right (by simp [hwb]; omega)]
      simp [hwb]

theorem runFixed_th_eq (σ : Equiv.Perm KeccakState) (P address x : Bytes) :
    Spec.runFixed σ (Spec.th P address x) =
      (wordOf160 (truncate160 (spongeHash (spongeView σ) (blocks (P ++ address ++ x))))).toList := by
  rw [Spec.th, Spec.runFixed_map]
  exact runFixed_keccak256_take_N σ (P ++ address ++ x)

/-- Decode `V = 80` two-bit digits from a 20-byte word. -/
def digitsOfWord (w : Word) : List ℕ :=
  (List.range V).map fun i ↦ (w.toList.getD (i / 4) 0).toNat / 4 ^ (3 - i % 4) % 4

theorem runFixed_digits_eq (σ : Equiv.Perm KeccakState) (P root : Bytes) (e : ℕ) (m R : Bytes) :
    Spec.runFixed σ (Spec.digits P root e m R) =
      digitsOfWord (wordOf160 (truncate160
        (spongeHash (spongeView σ) (blocks (R ++ P ++ root ++ FRAME ++ m ++ be 4 e))))) := by
  unfold Spec.digits digitsOfWord
  simp only [Spec.runFixed_bind, Spec.runFixed_pure]
  rw [← runFixed_keccak256_take_N σ (R ++ P ++ root ++ FRAME ++ m ++ be 4 e)]
  refine List.map_congr_left fun i hi ↦ ?_
  rw [List.mem_range] at hi
  have hiN : i / 4 < N := by simp only [V, N] at hi ⊢; omega
  have hlen : (Spec.runFixed σ (Spec.keccak256 (R ++ P ++ root ++ FRAME ++ m ++ be 4 e))).length = 32 := by
    have h := Spec.Calls.runs_keccak256 (R ++ P ++ root ++ FRAME ++ m ++ be 4 e)
    exact (Compare.trace_length_of_runs σ h).1
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; simp only [N] at hiN; omega),
    List.getD_eq_getElem _ _ (by rw [List.length_take, hlen]; simp only [N] at hiN ⊢; omega),
    List.getElem_take]

/-! ## Canonical byte inputs and block lengths for the 4 post-P1 Keccak-256 domains -/

def chainInput (P : Word) (e i j : ℕ) (val : Bytes) : Bytes :=
  P.toList ++ adrs CHAIN e i j ++ val

def treeInput (P : Word) (z j : ℕ) (lr : Bytes) : Bytes :=
  P.toList ++ adrs TREE 0 z j ++ lr

def wotsPkInput (P : Word) (e : ℕ) (ends : Bytes) : Bytes :=
  P.toList ++ adrs WOTS_PK e ++ ends

def digitsInput (R P root : Bytes) (m : Bytes) (e : ℕ) : Bytes :=
  R ++ P ++ root ++ FRAME ++ m ++ be 4 e

theorem chainInput_length (P : Word) (e i j : ℕ) {val : Bytes} (hv : val.length = N) :
    (chainInput P e i j val).length = 62 := by
  unfold chainInput
  have hP : P.toList.length = N := Vector.length_toList
  rw [List.length_append, List.length_append, hP, Spec.Calls.adrs_length, hv]; rfl

theorem treeInput_length (P : Word) (z j : ℕ) {lr : Bytes} (hlr : lr.length = 2 * N) :
    (treeInput P z j lr).length = 82 := by
  unfold treeInput
  have hP : P.toList.length = N := Vector.length_toList
  rw [List.length_append, List.length_append, hP, Spec.Calls.adrs_length, hlr]; rfl

theorem wotsPkInput_length (P : Word) (e : ℕ) {ends : Bytes} (he : ends.length = V * N) :
    (wotsPkInput P e ends).length = 1642 := by
  unfold wotsPkInput
  have hP : P.toList.length = N := Vector.length_toList
  rw [List.length_append, List.length_append, hP, Spec.Calls.adrs_length, he]; rfl

theorem digitsInput_length {R P root m : Bytes} (hR : R.length = N) (hP : P.length = N)
    (hroot : root.length = N) (hm : m.length = MSG_LEN) (e : ℕ) :
    (digitsInput R P root m e).length = 124 := by
  unfold digitsInput
  rw [List.length_append, List.length_append, List.length_append, List.length_append,
    List.length_append, hR, hP, hroot, Spec.Calls.FRAME_length, hm, Spec.Calls.be_length]
  rfl

theorem blocks_chain_length (P : Word) (e i j : ℕ) {val : Bytes} (hv : val.length = N) :
    (blocks (chainInput P e i j val)).length = 1 := by
  rw [length_blocks, chainInput_length P e i j hv]

theorem blocks_tree_length (P : Word) (z j : ℕ) {lr : Bytes} (hlr : lr.length = 2 * N) :
    (blocks (treeInput P z j lr)).length = 1 := by
  rw [length_blocks, treeInput_length P z j hlr]

theorem blocks_wotsPk_length (P : Word) (e : ℕ) {ends : Bytes} (he : ends.length = V * N) :
    (blocks (wotsPkInput P e ends)).length = 13 := by
  rw [length_blocks, wotsPkInput_length P e he]

theorem blocks_digits_length {R P root m : Bytes} (hR : R.length = N) (hP : P.length = N)
    (hroot : root.length = N) (hm : m.length = MSG_LEN) (e : ℕ) :
    (blocks (digitsInput R P root m e)).length = 1 := by
  rw [length_blocks, digitsInput_length hR hP hroot hm e]

/-! ## Entering-block separation across all four domains under `GoodP` -/

private theorem head_blocks_of_lt_136 {d : Bytes} (h : d.length < 136) :
    (blocks d).head (blocks_ne_nil d) = blockOf (padBlock padFirst d) := by
  simp only [blocks_of_lt_136 h, List.head_cons]

private theorem head_blocks_of_ge_136 {d : Bytes} (h : 136 ≤ d.length) :
    (blocks d).head (blocks_ne_nil d) = blockOf (d.take 136) := by
  have heq : blocks d = blockOf (d.take 136) ::
      (blockBytes (d.length / 136 - 1) (d.drop 136)).map blockOf := by
    unfold blocks
    have hk : d.length / Keccak.rate = (d.length / 136 - 1) + 1 := by
      simp only [Keccak.rate]; omega
    rw [hk]
    rfl
  simp only [heq, List.head_cons]

private theorem byte_head_lt_136 {d : Bytes} (h : d.length < 136) (j : ℕ) (hj : j < d.length) :
    byteOfRate ((blocks d).head (blocks_ne_nil d)) j (by omega) = d.getD j 0 := by
  rw [head_blocks_of_lt_136 h, byteOfRate_blockOf_padBlock d j (by omega),
    padBlock_getD_lt d h j hj]

private theorem byte_head_ge_136 {d : Bytes} (h : 136 ≤ d.length) (j : ℕ) (hj : j < 136) :
    byteOfRate ((blocks d).head (blocks_ne_nil d)) j hj = d.getD j 0 := by
  rw [head_blocks_of_ge_136 h, byteOfRate_blockOf _ j hj,
    List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take,
    List.getD_eq_getElem _ _ (by omega)]

private theorem getD_append_left' (l₁ l₂ : Bytes) {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i 0 = l₁.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi,
    List.getElem_append_left hi]

private theorem getD_append_right' (l₁ l₂ : Bytes) {i : ℕ} (hi : l₁.length ≤ i)
    (hi₂ : i - l₁.length < l₂.length) : (l₁ ++ l₂).getD i 0 = l₂.getD (i - l₁.length) 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi₂,
    List.getElem_append_right hi]

private theorem adrs_getD_type (typ kp w2 w3 : ℕ) :
    (adrs typ kp w2 w3).getD 9 0 = typ.toUInt8 := by
  unfold adrs
  have h1 : (be 1 0 ++ be 8 0).length = 9 := by simp [Spec.Calls.be_length]
  rw [show be 1 0 ++ be 8 0 ++ be 1 typ ++ be 4 kp ++ be 4 w2 ++ be 4 w3 =
      (be 1 0 ++ be 8 0) ++ (be 1 typ ++ (be 4 kp ++ be 4 w2 ++ be 4 w3)) by simp [List.append_assoc]]
  rw [getD_append_right' _ _ (by omega) (by simp [Spec.Calls.be_length])]
  rw [h1, Nat.sub_self, getD_append_left' _ _ (by rw [Spec.Calls.be_length]; decide)]
  simp [be]

private theorem adrs_getD_lt9 (typ kp w2 w3 : ℕ) {i : ℕ} (hi : i < 9) :
    (adrs typ kp w2 w3).getD i 0 = 0 := by
  unfold adrs
  have h1 : (be 1 0 ++ be 8 0).length = 9 := by simp [Spec.Calls.be_length]
  rw [show be 1 0 ++ be 8 0 ++ be 1 typ ++ be 4 kp ++ be 4 w2 ++ be 4 w3 =
      (be 1 0 ++ be 8 0) ++ (be 1 typ ++ be 4 kp ++ be 4 w2 ++ be 4 w3) by simp [List.append_assoc]]
  rw [getD_append_left' _ _ (by omega)]
  by_cases h0 : i = 0
  · subst h0
    rw [getD_append_left' _ _ (by rw [Spec.Calls.be_length]; decide)]
    rfl
  · rw [getD_append_right' _ _ (by rw [Spec.Calls.be_length]; omega)
      (by simp [Spec.Calls.be_length]; omega)]
    have : be 8 0 = List.replicate 8 0 := by decide
    rw [this, List.getD_eq_getElem _ _ (by simp [Spec.Calls.be_length]; omega),
      List.getElem_replicate]

private theorem adrs_getD_ge14 (typ kp : ℕ) {i : ℕ} (hlo : 14 ≤ i) (hhi : i < 20) :
    (adrs typ kp 0 0).getD i 0 = 0 := by
  unfold adrs
  have h1 : (be 1 0 ++ be 8 0 ++ be 1 typ ++ be 4 kp).length = 14 := by simp [Spec.Calls.be_length]
  rw [show be 1 0 ++ be 8 0 ++ be 1 typ ++ be 4 kp ++ be 4 0 ++ be 4 0 =
      (be 1 0 ++ be 8 0 ++ be 1 typ ++ be 4 kp) ++ (be 4 0 ++ be 4 0) by simp [List.append_assoc]]
  rw [getD_append_right' _ _ (by omega) (by simp [Spec.Calls.be_length]; omega)]
  rw [h1]
  have h0 : be 4 0 ++ be 4 0 = List.replicate 8 0 := by decide
  rw [h0, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]

/-- Byte 29 of a `CHAIN` entering block is `0`. -/
theorem chain_head_byte29 (P : Word) (e i j : ℕ) {val : Bytes} (hv : val.length = N) :
    byteOfRate ((blocks (chainInput P e i j val)).head (blocks_ne_nil _)) 29 (by decide) = 0 := by
  rw [byte_head_lt_136 (by rw [chainInput_length P e i j hv]; decide) 29
    (by rw [chainInput_length P e i j hv]; decide)]
  unfold chainInput
  have hP : P.toList.length = 20 := Vector.length_toList
  rw [getD_append_left' _ _ (by rw [List.length_append, hP, Spec.Calls.adrs_length]; decide),
    getD_append_right' _ _ (by omega) (by rw [Spec.Calls.adrs_length]; omega), hP]
  exact adrs_getD_type CHAIN e i j

/-- Byte 29 of a `TREE` entering block is `2`. -/
theorem tree_head_byte29 (P : Word) (z j : ℕ) {lr : Bytes} (hlr : lr.length = 2 * N) :
    byteOfRate ((blocks (treeInput P z j lr)).head (blocks_ne_nil _)) 29 (by decide) = 2 := by
  rw [byte_head_lt_136 (by rw [treeInput_length P z j hlr]; decide) 29
    (by rw [treeInput_length P z j hlr]; decide)]
  unfold treeInput
  have hP : P.toList.length = 20 := Vector.length_toList
  rw [getD_append_left' _ _ (by rw [List.length_append, hP, Spec.Calls.adrs_length]; decide),
    getD_append_right' _ _ (by omega) (by rw [Spec.Calls.adrs_length]; omega), hP]
  exact adrs_getD_type TREE 0 z j

/-- Byte 29 of a `WOTS_PK` entering block is `1`. -/
theorem wotsPk_head_byte29 (P : Word) (e : ℕ) {ends : Bytes} (he : ends.length = V * N) :
    byteOfRate ((blocks (wotsPkInput P e ends)).head (blocks_ne_nil _)) 29 (by decide) = 1 := by
  rw [byte_head_ge_136 (by rw [wotsPkInput_length P e he]; decide) 29 (by decide)]
  unfold wotsPkInput
  have hP : P.toList.length = 20 := Vector.length_toList
  rw [getD_append_left' _ _ (by rw [List.length_append, hP, Spec.Calls.adrs_length]; decide),
    getD_append_right' _ _ (by omega) (by rw [Spec.Calls.adrs_length]; omega), hP]
  exact adrs_getD_type WOTS_PK e 0 0

/-- Byte 124 of a `CHAIN` entering block is `0x00`. -/
theorem chain_head_byte124 (P : Word) (e i j : ℕ) {val : Bytes} (hv : val.length = N) :
    byteOfRate ((blocks (chainInput P e i j val)).head (blocks_ne_nil _)) 124 (by decide) = 0 := by
  rw [head_blocks_of_lt_136 (by rw [chainInput_length P e i j hv]; decide),
    byteOfRate_blockOf_padBlock _]
  exact padBlock_getD_between _ (by rw [chainInput_length P e i j hv]; decide) 124
    (by rw [chainInput_length P e i j hv]; decide) (by decide)

/-- Byte 124 of a `TREE` entering block is `0x00`. -/
theorem tree_head_byte124 (P : Word) (z j : ℕ) {lr : Bytes} (hlr : lr.length = 2 * N) :
    byteOfRate ((blocks (treeInput P z j lr)).head (blocks_ne_nil _)) 124 (by decide) = 0 := by
  rw [head_blocks_of_lt_136 (by rw [treeInput_length P z j hlr]; decide),
    byteOfRate_blockOf_padBlock _]
  exact padBlock_getD_between _ (by rw [treeInput_length P z j hlr]; decide) 124
    (by rw [treeInput_length P z j hlr]; decide) (by decide)

/-- Byte 124 of a `DIGITS` entering block is `0x01` (`padFirst`). -/
theorem digits_head_byte124 {R P root m : Bytes} (hR : R.length = N) (hP : P.length = N)
    (hroot : root.length = N) (hm : m.length = MSG_LEN) (e : ℕ) :
    byteOfRate ((blocks (digitsInput R P root m e)).head (blocks_ne_nil _)) 124 (by decide) =
      padFirst := by
  rw [head_blocks_of_lt_136 (by rw [digitsInput_length hR hP hroot hm e]; decide),
    byteOfRate_blockOf_padBlock _]
  have hlen := digitsInput_length hR hP hroot hm e
  rw [← hlen]
  exact padBlock_getD_eq _ (by rw [hlen]; decide)

/-- Bytes `20..39` of a `WOTS_PK` entering block satisfy `IsWotsPkPrefix`. -/
theorem wotsPk_head_isWotsPkPrefix (P : Word) (e : ℕ) {ends : Bytes} (he : ends.length = V * N) :
    IsWotsPkPrefix (Vector.ofFn fun k : Fin N ↦
      byteOfRate ((blocks (wotsPkInput P e ends)).head (blocks_ne_nil _)) (20 + k.val)
        (by have := k.isLt; simp only [N] at this; omega)) := by
  have hget (k : ℕ) (hk : k < N) :
      byteOfRate ((blocks (wotsPkInput P e ends)).head (blocks_ne_nil _)) (20 + k)
        (by simp only [N] at hk; omega) = (adrs WOTS_PK e 0 0).getD k 0 := by
    rw [byte_head_ge_136 (by rw [wotsPkInput_length P e he]; decide) (20 + k)
      (by simp only [N] at hk; omega)]
    unfold wotsPkInput
    have hP : P.toList.length = 20 := Vector.length_toList
    rw [getD_append_left' _ _ (by rw [List.length_append, hP, Spec.Calls.adrs_length]; simp only [N] at hk; omega),
      getD_append_right' _ _ (by omega) (by rw [Spec.Calls.adrs_length]; simp only [N] at hk; omega),
      hP, Nat.add_sub_cancel_left]
  refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · rw [Vector.getElem_ofFn, hget i.val (by simp only [N]; omega)]
    exact adrs_getD_lt9 WOTS_PK e 0 0 i.isLt
  · rw [Vector.getElem_ofFn, hget 9 (by decide)]
    exact adrs_getD_type WOTS_PK e 0 0
  · rw [Vector.getElem_ofFn, hget (14 + i.val) (by simp only [N]; omega)]
    exact adrs_getD_ge14 WOTS_PK e (by omega) (by omega)

/-- Bytes `20..39` of a `DIGITS` entering block equal `P`. -/
theorem digits_head_bytes20_39 {R root m : Bytes} (P : Word) (hR : R.length = N)
    (hroot : root.length = N) (hm : m.length = MSG_LEN) (e : ℕ) :
    (Vector.ofFn fun k : Fin N ↦
      byteOfRate ((blocks (digitsInput R P.toList root m e)).head (blocks_ne_nil _)) (20 + k.val)
        (by have := k.isLt; simp only [N] at this; omega)) = P := by
  apply Vector.ext; intro k hk
  rw [Vector.getElem_ofFn]
  have hP : P.toList.length = N := Vector.length_toList
  rw [byte_head_lt_136 (by rw [digitsInput_length hR hP hroot hm e]; decide) (20 + k)
    (by rw [digitsInput_length hR hP hroot hm e]; simp only [N] at hk; omega)]
  unfold digitsInput
  rw [show R ++ P.toList ++ root ++ FRAME ++ m ++ be 4 e =
      R ++ (P.toList ++ (root ++ FRAME ++ m ++ be 4 e)) by simp [List.append_assoc]]
  rw [getD_append_right' _ _ (by rw [hR]; simp only [N]; omega)
    (by simp only [List.length_append, hR, hroot, Spec.Calls.FRAME_length, hm,
      Spec.Calls.be_length, N, MSG_LEN] at hk ⊢; omega)]
  rw [hR, show 20 + k - N = k by simp only [N]; omega,
    getD_append_left' _ _ (by rw [hP]; exact hk),
    List.getD_eq_getElem _ _ (by rw [hP]; exact hk)]
  rfl

/-- **Deterministic entering-block separation**: under `¬IsWotsPkPrefix P_d`, a `DIGITS` entering
block never equals a `WOTS_PK` entering block. -/
theorem digits_head_ne_wotsPk_head {R root m ends : Bytes} (P_d P_w : Word)
    (hgood : ¬IsWotsPkPrefix P_d) (hR : R.length = N) (hroot : root.length = N)
    (hm : m.length = MSG_LEN) (he : ends.length = V * N) (e_d e_w : ℕ) :
    (blocks (digitsInput R P_d.toList root m e_d)).head (blocks_ne_nil _) ≠
      (blocks (wotsPkInput P_w e_w ends)).head (blocks_ne_nil _) := by
  intro heq
  apply hgood
  have h1 := digits_head_bytes20_39 P_d hR hroot hm e_d
  have h2 := wotsPk_head_isWotsPkPrefix P_w e_w he
  rw [← h1]
  simpa only [heq] using h2

/-- A `CHAIN` entering block never equals a `TREE`, `WOTS_PK`, or `DIGITS` entering block. -/
theorem chain_head_ne_tree_head (P₁ P₂ : Word) (e i j z k : ℕ) {val lr : Bytes}
    (hv : val.length = N) (hlr : lr.length = 2 * N) :
    (blocks (chainInput P₁ e i j val)).head (blocks_ne_nil _) ≠
      (blocks (treeInput P₂ z k lr)).head (blocks_ne_nil _) := by
  intro h
  have h1 := chain_head_byte29 P₁ e i j hv
  have h2 := tree_head_byte29 P₂ z k hlr
  rw [h] at h1
  exact absurd (h1.symm.trans h2) (by decide)

theorem chain_head_ne_wotsPk_head (P₁ P₂ : Word) (e₁ i j e₂ : ℕ) {val ends : Bytes}
    (hv : val.length = N) (he : ends.length = V * N) :
    (blocks (chainInput P₁ e₁ i j val)).head (blocks_ne_nil _) ≠
      (blocks (wotsPkInput P₂ e₂ ends)).head (blocks_ne_nil _) := by
  intro h
  have h1 := chain_head_byte29 P₁ e₁ i j hv
  have h2 := wotsPk_head_byte29 P₂ e₂ he
  rw [h] at h1
  exact absurd (h1.symm.trans h2) (by decide)

theorem chain_head_ne_digits_head (P₁ : Word) (e₁ i j e₂ : ℕ) {val R P₂ root m : Bytes}
    (hv : val.length = N) (hR : R.length = N) (hP₂ : P₂.length = N) (hroot : root.length = N)
    (hm : m.length = MSG_LEN) :
    (blocks (chainInput P₁ e₁ i j val)).head (blocks_ne_nil _) ≠
      (blocks (digitsInput R P₂ root m e₂)).head (blocks_ne_nil _) := by
  intro h
  have h1 := chain_head_byte124 P₁ e₁ i j hv
  have h2 := digits_head_byte124 hR hP₂ hroot hm e₂
  rw [h] at h1
  exact absurd (h1.symm.trans h2) (by decide)

theorem tree_head_ne_wotsPk_head (P₁ P₂ : Word) (z j e : ℕ) {lr ends : Bytes}
    (hlr : lr.length = 2 * N) (he : ends.length = V * N) :
    (blocks (treeInput P₁ z j lr)).head (blocks_ne_nil _) ≠
      (blocks (wotsPkInput P₂ e ends)).head (blocks_ne_nil _) := by
  intro h
  have h1 := tree_head_byte29 P₁ z j hlr
  have h2 := wotsPk_head_byte29 P₂ e he
  rw [h] at h1
  exact absurd (h1.symm.trans h2) (by decide)

theorem tree_head_ne_digits_head (P₁ : Word) (z j e : ℕ) {lr R P₂ root m : Bytes}
    (hlr : lr.length = 2 * N) (hR : R.length = N) (hP₂ : P₂.length = N) (hroot : root.length = N)
    (hm : m.length = MSG_LEN) :
    (blocks (treeInput P₁ z j lr)).head (blocks_ne_nil _) ≠
      (blocks (digitsInput R P₂ root m e)).head (blocks_ne_nil _) := by
  intro h
  have h1 := tree_head_byte124 P₁ z j hlr
  have h2 := digits_head_byte124 hR hP₂ hroot hm e
  rw [h] at h1
  exact absurd (h1.symm.trans h2) (by decide)

/-- **Injectivity of `blocks` on equal-length byte strings**: for any two byte strings of the same
length, equal `blocks` implies equal byte strings. -/
theorem blocks_injective_of_length_eq :
    ∀ {d₁ d₂ : Bytes}, d₁.length = d₂.length → blocks d₁ = blocks d₂ → d₁ = d₂ := by
  intro d₁ d₂ hlen heq
  have hgo : ∀ (k : ℕ) (a b : Bytes), a.length = b.length → a.length / 136 = k →
      (blockBytes k a).map blockOf = (blockBytes k b).map blockOf → a = b := fun k ↦ by
    induction k with
    | zero =>
        intro a b hl hd hbm
        have ha : a.length < 136 := by omega
        have hb : b.length < 136 := by omega
        simp only [blockBytes, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hbm
        apply List.ext_getElem hl
        intro j hj₁ hj₂
        have h1 := byteOfRate_blockOf_padBlock a j (by omega)
        have h2 := byteOfRate_blockOf_padBlock b j (by omega)
        rw [hbm] at h1
        have h3 := h1.symm.trans h2
        rw [padBlock_getD_lt a ha j hj₁, padBlock_getD_lt b hb j hj₂,
          List.getD_eq_getElem _ _ hj₁, List.getD_eq_getElem _ _ hj₂] at h3
        exact h3
    | succ k ih =>
        intro a b hl hd hbm
        have ha : 136 ≤ a.length := by omega
        have hb : 136 ≤ b.length := by omega
        simp only [blockBytes, Keccak.rate, List.map_cons, List.cons.injEq] at hbm
        have htake : a.take 136 = b.take 136 := by
          apply List.ext_getElem (by simp; omega)
          intro j hj₁ hj₂
          have hj : j < 136 := by
            rw [List.length_take] at hj₁; omega
          have h1 := byteOfRate_blockOf (a.take 136) j hj
          have h2 := byteOfRate_blockOf (b.take 136) j hj
          rw [hbm.1] at h1
          have h3 := h1.symm.trans h2
          rw [List.getD_eq_getElem _ _ hj₁, List.getD_eq_getElem _ _ hj₂] at h3
          exact h3
        have hdrop : a.drop 136 = b.drop 136 :=
          ih (a.drop 136) (b.drop 136) (by simp [hl]) (by simp; omega) hbm.2
        rw [← List.take_append_drop 136 a, ← List.take_append_drop 136 b, htake, hdrop]
  exact hgo (d₁.length / 136) d₁ d₂ hlen rfl (by simpa [blocks, Keccak.rate, hlen] using heq)

end leanXMSS.QuantumGame.Xmss
