module

public import LeanXmssFv.Words
public import LeanXmssFv.Run
public import LeanXmssFv.Swar

/-!
# The verdict of the code is the verdict of the scheme

- The digits, the chain ends, the one-time key and the root are those of `Spec.verify`.
-/

@[expose] public section

namespace LeanXmssFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open leanXMSS

/-! ## The digits of the digest -/

/-- Byte `k` of a number on 32 bytes. -/
theorem getD_be {x k : Nat} (hk : k < 32) :
    ((Spec.be 32 x).getD k 0).toNat = x / 256 ^ (31 - k) % 256 := by
  simp only [Spec.be, List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_reverse (by simp; omega), List.length_range,
    List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some, Nat.toUInt8_eq, UInt8.toNat_ofNat']

/-- Digit `i` of the scheme: two bits of byte `i / 4` of the digest, the most significant first. -/
theorem digit_be (x : Nat) {i : Nat} (hi : i < 80) :
    ((Spec.be 32 x).getD (i / 4) 0).toNat / 4 ^ (3 - i % 4) % 4 = x / 2 ^ (254 - 2 * i) % 4 := by
  rw [getD_be (by omega), show 254 - 2 * i = 8 * (31 - i / 4) + 2 * (3 - i % 4) by omega,
    Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.pow_mul, Nat.pow_mul,
    show (2 : Nat) ^ 8 = 256 from rfl, show (2 : Nat) ^ 2 = 4 from rfl]
  generalize x / 256 ^ (31 - i / 4) = y
  rcases (by omega : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3) with h | h | h | h <;>
  rw [h] <;> simp only [Nat.reduceSub, Nat.reducePow] <;> omega

/-- The digits of the scheme are the digits of the word whose bytes the digest gives. -/
theorem run_digits {dg : U256} {P root m R : List UInt8} {e : Nat}
    (h : (wordBytes dg).data.toList =
      Spec.run (Spec.keccak256 (R ++ P ++ root ++ Spec.FRAME ++ m ++ Spec.be 4 e))) :
    Spec.run (Spec.digits P root e m R) = (List.range 80).map (digitAt dg) := by
  rw [Spec.digits, run_bind, ← h, run_pure, wordBytes_toList]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  exact digit_be _ (by simpa [Spec.V] using hi)

/-- **The digit sum**: the sum of the code is 160 exactly when the 80 digits sum to 160. -/
theorem sumWord_eq_iff (dg : U256) :
    sumWord dg = 160#256 ↔ ((List.range 80).map (digitAt dg)).sum = 160 := by
  have hsum := Swar.swar_sum dg.toNat
  simp only [Swar.M2, Swar.M4, Swar.K, show (2 : Nat) ^ 8 = 256 from rfl] at hsum
  rw [← BitVec.toNat_inj, show (160#256 : U256).toNat = 160 from rfl, sumWord,
    toNat_getByte _ _ (by decide)]
  simp only [mul, add, BitVec.toNat_mul, BitVec.toNat_add, toNat_bitwiseAnd, toNat_bitwiseShr,
    show (96#256 : U256).toNat = 96 from rfl, show (2#256 : U256).toNat = 2 from rfl,
    show (4#256 : U256).toNat = 4 from rfl, show (12#256 : U256).toNat = 12 from rfl,
    show (0x3333333333333333333333333333333333333333#256 : U256).toNat =
      0x3333333333333333333333333333333333333333 from rfl,
    show (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f#256 : U256).toNat =
      0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f from rfl,
    show (0x101010101010101010101010101010101010101#256 : U256).toNat =
      0x101010101010101010101010101010101010101 from rfl,
    show (31 - 12) * 8 = 152 from rfl]
  -- The two masked words fit in 160 bits, so their sums do not wrap.
  generalize hX : (dg.toNat / 2 ^ 96 &&& 0x3333333333333333333333333333333333333333) +
    (0x3333333333333333333333333333333333333333 &&& dg.toNat / 2 ^ 96 / 2 ^ 2) = X at hsum ⊢
  have hXlt : X < 2 ^ 161 := by
    have h1 : (dg.toNat / 2 ^ 96 &&& 0x3333333333333333333333333333333333333333) ≤
        0x3333333333333333333333333333333333333333 := Nat.and_le_right
    have h2 : (0x3333333333333333333333333333333333333333 &&& dg.toNat / 2 ^ 96 / 2 ^ 2) ≤
        0x3333333333333333333333333333333333333333 := Nat.and_le_left
    omega
  rw [Nat.mod_eq_of_lt (by omega : X < 2 ^ 256),
    Nat.mod_eq_of_lt (by omega : X / 2 ^ 4 + X < 2 ^ 256), hsum]
  exact Iff.rfl

/-! ## The chains -/

section Chains

variable {pw ew : U256} (hP : pw.toNat % 2 ^ 96 = 0) (he : ew.toNat < 2 ^ 32)
include hP he

/-- One hash of the code is the tweakable hash of the scheme at the position `k`. -/
theorem stepWord_take {k i : Nat} (hk : k < 3) (hi : i < 256) (v : U256) :
    (wordBytes (stepWord (chainW0 pw ew) (posWord k ew) (BitVec.ofNat 256 i) v)).data.toList.take
      20 =
      Spec.run (Spec.th ((wordBytes pw).data.toList.take 20) (Spec.adrs Spec.CHAIN ew.toNat i k)
        ((wordBytes v).data.toList.take 20)) :=
  (run_th_keccak (chainInput_toList hP he hk hi v)).symm

/-- **The end of a chain**: the 20 bytes the code keeps are the chain of the scheme. -/
theorem chainWord_take {i d : Nat} (hi : i < 256) (hd : d < 4) (v : U256) :
    (wordBytes (chainWord (chainW0 pw ew) ew (BitVec.ofNat 256 i) v d)).data.toList.take 20 =
      Spec.run (Spec.chain ((wordBytes pw).data.toList.take 20) ew.toNat i
        ((wordBytes v).data.toList.take 20) d (Spec.W - 1)) := by
  have h0 := stepWord_take hP he (k := 0) (by decide) hi
  have h1 := stepWord_take hP he (k := 1) (by decide) hi
  have h2 := stepWord_take hP he (k := 2) (by decide) hi
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;>
  simp only [chainWord, Spec.chain, Spec.W, Nat.reduceSub, List.range', List.foldlM_cons,
    List.foldlM_nil, run_bind, run_pure, Nat.reduceAdd, h0, h1, h2]

end Chains

/-- The bytes of the ends of the first `k` chains. -/
theorem ends_toList {fork : Fork} (message : Message fork) (w0 e dg : U256) : ∀ k,
    (ends message w0 e dg k).data.toList =
      ((List.range k).map fun i =>
        (wordBytes (endWord message w0 e dg i)).data.toList.take 20).flatten
  | 0 => rfl
  | k + 1 => by
    rw [ends, ByteArray.data_append, Array.toList_append, ends_toList message w0 e dg k,
      toList_memoryReadBytes, List.drop_zero, List.range_succ, List.map_append,
      List.flatten_append]
    simp

/-! ## The words of a call -/

section Words

variable {fork : Fork} {message : Message fork}

/-- `P` as the code clears it has 12 zero bytes at the end. -/
theorem toNat_pWord_mod : (pWord message).toNat % 2 ^ 96 = 0 := by
  rw [toNat_bitwiseShl, show (96#256 : U256).toNat = 96 from rfl,
    show (2 : Nat) ^ 256 = 2 ^ 160 * 2 ^ 96 from rfl, Nat.mul_mod_mul_right, Nat.mul_mod_left]

/-- The first 20 bytes of `P` as the code clears it are the first 20 bytes of the key. -/
theorem take_pWord :
    (wordBytes (pWord message)).data.toList.take 20 = bufferRead message.calldata 0x84 20 := by
  have h := (loadWord message.calldata 0x84 32).isLt
  have hp :
      (pWord message).toNat / 2 ^ 96 = (loadWord message.calldata 0x84 32).toNat / 2 ^ 96 := by
    rw [toNat_bitwiseShl, toNat_bitwiseShr, show (96#256 : U256).toNat = 96 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by positivity)]
  rw [take20_wordBytes, ← take_bufferRead _ _ (show 20 ≤ 32 by omega),
    ← wordBytes_loadWord_toList, take20_wordBytes, hp]

/-- The first `k` bytes of a word that CALLDATALOAD reads are the read of `k` bytes. -/
theorem take_loadWord (data : ByteArray) (o : Nat) {k : Nat} (hk : k ≤ 32) :
    (wordBytes (loadWord data o 32)).data.toList.take k = bufferRead data o k := by
  rw [wordBytes_loadWord_toList, take_bufferRead _ _ hk]

/-- The leaf index, read from 4 bytes, is below `2 ^ 32`. -/
theorem toNat_eWord_lt : (eWord message).toNat < 2 ^ 32 := by
  rw [toNat_top4]
  have h := EthLib.Base.ByteOrder.ofBE_lt (bufferRead message.calldata 0x144 4)
  rw [bufferRead_length] at h
  rw [specToNat_eq_ofBE]
  exact h

/-- Zero padding after the message leaves the 24 low bytes of the word of `m1` zero. -/
theorem toNat_m1Word_mod (h : zeros (bufferRead message.calldata 0x10c 24) = true) :
    (m1Word message).toNat % 2 ^ 192 = 0 := by
  have hz := (zeros_drop (m1Word message) (k := 8) (by decide)).mp (by
    rw [wordBytes_loadWord_toList, drop_bufferRead _ _ (by decide)]
    exact h)
  simpa using hz

end Words

/-! ## The one-time public key -/

section Key

variable {fork : Fork} (message : Message fork)

/-- The input of the one-time key: `P`, its type and the leaf index, then 22 zero bytes. -/
abbrev leafBytes (message : Message fork) : ByteArray :=
  wordBytes (bitwiseOr 65536#256 (chainW0 (pWord message) (eWord message))) ++
    memoryReadBytes (wordBytes (eLo (eWord message))) 0 10

/-- The digest of a call. -/
abbrev callDigest (message : Message fork) : U256 := digestWord message

/-- The one-time public key that the code hashes from a call. -/
abbrev leafWord (message : Message fork) : U256 :=
  keccak (leafBytes message ++ ends message (chainW0 (pWord message) (eWord message))
    (eWord message) (callDigest message) 80)

variable {message}

/-- **The one-time public key** from the signature is the code's key on a sum of 160, else none. -/
theorem run_wotsPkFromSig (hm : (m1Word message).toNat % 2 ^ 192 = 0) :
    Spec.run (Spec.wotsPkFromSig (bufferRead message.calldata 0x84 20)
        (bufferRead message.calldata 0x98 20) (eWord message).toNat
        (bufferRead message.calldata 0xe4 40)
        (((bufferRead message.calldata 0x144 2264).drop 4).take 20)
        (((bufferRead message.calldata 0x144 2264).drop 24).take 1600)) =
      if sumWord (callDigest message) = 160#256 then
        some ((wordBytes (leafWord message)).data.toList.take 20)
      else none := by
  have hP := toNat_pWord_mod (message := message)
  have he := toNat_eWord_lt (message := message)
  -- The digits are those of the digest that the code hashes.
  have hdig := run_digits (dg := callDigest message)
    (P := bufferRead message.calldata 0x84 20) (root := bufferRead message.calldata 0x98 20)
    (e := (eWord message).toNat) (m := bufferRead message.calldata 0xe4 40)
    (R := ((bufferRead message.calldata 0x144 2264).drop 4).take 20) (by
      rw [wordBytes_keccak, preimage_toList hm he, take_loadWord _ _ (by decide),
        take_loadWord _ _ (by decide), take_loadWord _ _ (by decide), take_loadWord _ _ (by decide),
        wordBytes_loadWord_toList, show (40 : Nat) = 32 + 8 from rfl, bufferRead_add,
        drop_bufferRead _ _ (by omega), take_bufferRead _ _ (by omega)])
  rw [Spec.wotsPkFromSig, run_bind, hdig]
  by_cases hT : ((List.range 80).map (digitAt (callDigest message))).sum = 160
  · rw [ite_eq_left ((sumWord_eq_iff _).mpr hT), ite_eq_right (by simpa [Spec.T] using hT),
      run_bind, run_map, run_mapM]
    -- The 80 chain values: the chunks of 20 bytes after `R`.
    have hch : Spec.chunks (((bufferRead message.calldata 0x144 2264).drop 24).take 1600) Spec.N =
        (List.range 80).map fun i => bufferRead message.calldata (0x15c + 20 * i) 20 := by
      rw [drop_bufferRead _ _ (by omega), take_bufferRead _ _ (by omega),
        show (1600 : Nat) = 20 * 80 from rfl, Spec.N, chunks_bufferRead]
    -- Each chain end is the high 20 bytes of the word that the code stores.
    have hends : ((List.range 80).map fun i =>
        (bufferRead message.calldata (0x15c + 20 * i) 20, i)).map
        (fun a => Spec.run (match a with
          | (value, i) => Spec.chain (bufferRead message.calldata 0x84 20)
            (eWord message).toNat i value
            (((List.range 80).map (digitAt (callDigest message))).getD i 0) (Spec.W - 1))) =
        (List.range 80).map fun i => (wordBytes (endWord message (chainW0 (pWord message)
          (eWord message)) (eWord message) (callDigest message) i)).data.toList.take 20 := by
      rw [List.map_map]
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      simp only [Function.comp, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hi, Option.map_some, Option.getD_some]
      simp only [endWord]
      rw [chainWord_take hP he (i := i) (by omega)
        (by unfold digitAt; exact Nat.mod_lt _ (by decide)), take_pWord,
        take_loadWord _ _ (by decide)]
    rw [hch, zipIdx_map_range, hends, ← ends_toList,
      run_th_keccak (B := leafBytes message ++ ends message (chainW0 (pWord message)
        (eWord message)) (eWord message) (callDigest message) 80)]
    rw [ByteArray.data_append, Array.toList_append, leafInput_toList hP he, take_pWord]
  · rw [ite_eq_right (fun h => hT ((sumWord_eq_iff _).mp h)),
      ite_eq_left (by simpa [Spec.T] using hT), run_pure]

end Key

/-! ## The Merkle path -/

section Path

variable {fork : Fork} {message : Message fork}

/-- The word 0 of the hashes of the tree: `P`, then the type 2. -/
abbrev treeW0 (message : Message fork) : U256 := bitwiseOr 131072#256 (pWord message)

/-- The sibling of level `n + 1`: 20 bytes of the calldata from byte 1,948 + 20 n. -/
abbrev sibling (data : ByteArray) (n : Nat) : List UInt8 := bufferRead data (1948 + 20 * n) 20

/-- The step of the scheme's climb at height `z`. -/
abbrev climbStep (P : List UInt8) (e : Nat) (value : List UInt8) (a : List UInt8 × Nat) :
    Spec.Perm (List UInt8) :=
  Spec.treeNode P (a.2 + 1) (e / 2 ^ (a.2 + 1))
    (if e / 2 ^ a.2 % 2 = 0 then value ++ a.1 else a.1 ++ value)

/-- **One level**: the hash of the code is the scheme's node of the tree. -/
theorem levelHash_take {e n : Nat} (he : e < 2 ^ 32) (hn : n < 32) (nd : U256) :
    (wordBytes (levelHash message.calldata (treeW0 message) (BitVec.ofNat 256 (n + 1)) (ecN e n)
      nd)).data.toList.take 20 =
      Spec.run (climbStep (bufferRead message.calldata 0x84 20) e
        ((wordBytes nd).data.toList.take 20) (sibling message.calldata n, n)) := by
  have hlv : (BitVec.ofNat 256 (n + 1) : U256).toNat = n + 1 := toNat_ofNat_lt (by omega)
  have hec : (ecN e n).toNat = e / 2 ^ n :=
    toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
  have hA := treeInput_toList (toNat_pWord_mod (message := message))
    (lv := BitVec.ofNat 256 (n + 1)) (ec := ecN e n)
    (by rw [hlv]; omega) (by rw [hec]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
  rw [hlv, hec, Nat.div_div_eq_div_mul, ← Nat.pow_succ, take_pWord] at hA
  have hsib : (sibBytes message.calldata (BitVec.ofNat 256 (n + 1))).data.toList =
      sibling message.calldata n := by
    show bufferRead _ _ _ = _
    congr 1
    simp only [add, mul, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have hbit : bitwiseAnd 1#256 (ecN e n) = 0 ↔ e / 2 ^ n % 2 = 0 := by
    rw [eq_zero_iff, toNat_bitwiseAnd, hec, show (1#256 : U256).toNat = 1 from rfl,
      Nat.one_and_eq_mod_two]
  unfold levelHash climbStep Spec.treeNode
  by_cases hb : e / 2 ^ n % 2 = 0
  · rw [ite_eq_left (hbit.mpr hb), ite_eq_left hb]
    refine (run_th_keccak ?_).symm
    simp only [ByteArray.data_append, Array.toList_append, treeW0] at hA hsib ⊢
    rw [← List.append_assoc, hA, toList_memoryReadBytes, List.drop_zero, hsib]
  · rw [ite_eq_right (fun h => hb (hbit.mp h)), ite_eq_right hb]
    refine (run_th_keccak ?_).symm
    simp only [ByteArray.data_append, Array.toList_append, treeW0] at hA hsib ⊢
    rw [← List.append_assoc, hA, toList_memoryReadBytes, List.drop_zero, hsib]

/-- **The first `n` levels** of the scheme's climb give the code's node at height `n`. -/
theorem run_climb_levels {e : Nat} (he : e < 2 ^ 32) (leaf : U256) : ∀ n, n ≤ 32 →
    Spec.run (((List.range n).map fun z => (sibling message.calldata z, z)).foldlM
        (climbStep (bufferRead message.calldata 0x84 20) e)
        ((wordBytes leaf).data.toList.take 20)) =
      (wordBytes (nodeW message.calldata (treeW0 message) e leaf n)).data.toList.take 20
  | 0, _ => by simp [nodeW, run_pure]
  | n + 1, hn => by
    rw [List.range_succ, List.map_append, List.foldlM_append, run_bind,
      run_climb_levels he leaf n (by omega)]
    simp only [List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil, run_bind, run_pure]
    rw [nodeW, levelHash_take he (by omega)]

end Path

/-! ## The verdict -/

/-- The word that the code returns is 1 when the 20 high bytes of the node are those of the root. -/
theorem rootWord_eq (data : ByteArray) (nd : U256) :
    rootWord data nd = if (wordBytes nd).data.toList.take 20 = bufferRead data 0x98 20 then 1
      else 0 := by
  rw [← take_loadWord data 0x98 (by decide), rootWord, isZero, take20_wordBytes, take20_wordBytes]
  have h1 := nd.isLt
  have h2 := (loadWord data 0x98 32).isLt
  refine if_congr ?_ rfl rfl
  rw [be_inj, Nat.mod_eq_of_lt (by omega : nd.toNat / 2 ^ 96 < 256 ^ 20),
    Nat.mod_eq_of_lt (by omega : (loadWord data 0x98 32).toNat / 2 ^ 96 < 256 ^ 20)]
  have hx : bitwiseShr 96#256 (bitwiseXor (loadWord data 0x98 32) nd) =
      bitwiseXor (bitwiseShr 96#256 (loadWord data 0x98 32)) (bitwiseShr 96#256 nd) := by
    simp only [bitwiseShr_eq, bitwiseXor, BitVec.ushiftRight_xor_distrib]
  rw [hx, xor_eq_zero, toNat_bitwiseShr, toNat_bitwiseShr,
    show (96#256 : U256).toNat = 96 from rfl]
  exact eq_comm

/-- **The verdict of the scheme** on the arguments of a call, as the code computes it.

- The code returns 0 when the digits of the digest do not sum to 160.
- Otherwise it returns whether the node it climbs to has the 20 high bytes of the root. -/
theorem accepts_args {fork : Fork} {message : Message fork}
    (hm : (m1Word message).toNat % 2 ^ 192 = 0) :
    (if accepts (args message) then 1 else 0 : U256) =
      if sumWord (callDigest message) = 160#256 then
        rootWord message.calldata (nodeW message.calldata (treeW0 message) (eWord message).toNat
          (leafWord message) 32)
      else 0 := by
  have he := toNat_eWord_lt (message := message)
  -- The leaf index is the number of the first 4 bytes of `sig`.
  have hE : leanXMSS.Spec.toNat ((bufferRead message.calldata 0x144 2264).take 4) =
      (eWord message).toNat := by
    rw [take_bufferRead _ _ (by omega), toNat_top4]
  simp only [accepts]
  have hpk : (bufferRead message.calldata 0x84 40).length = 2 * Spec.N := by
    rw [bufferRead_length]; rfl
  have hmsg : (bufferRead message.calldata 0xe4 40).length = Spec.MSG_LEN := by
    rw [bufferRead_length]; rfl
  have hsig : (bufferRead message.calldata 0x144 2264).length = Spec.SIG := by
    rw [bufferRead_length]; rfl
  simp only [Spec.verify, hpk, hmsg, hsig, ne_eq, not_true_eq_false, or_self, ↓reduceIte, Spec.N,
    Spec.V, Nat.reduceMul, Nat.reduceAdd, take_bufferRead _ _ (show 20 ≤ 40 by omega),
    drop_bufferRead _ _ (show 20 ≤ 40 by omega), hE, run_bind]
  rw [run_wotsPkFromSig hm]
  by_cases hg : sumWord (callDigest message) = 160#256
  · rw [ite_eq_left hg, ite_eq_left hg]
    simp only [run_bind, run_pure]
    -- The 32 siblings: the chunks of 20 bytes after the chain values.
    have hpath : Spec.climb (Spec.treeNode (bufferRead message.calldata 0x84 20))
        ((wordBytes (leafWord message)).data.toList.take 20) (eWord message).toNat
        (Spec.chunks (List.drop 1624 (bufferRead message.calldata 0x144 2264)) 20) =
        ((List.range 32).map fun z => (sibling message.calldata z, z)).foldlM
          (climbStep (bufferRead message.calldata 0x84 20) (eWord message).toNat)
          ((wordBytes (leafWord message)).data.toList.take 20) := by
      rw [drop_bufferRead _ _ (by omega), show (2264 - 1624 : Nat) = 20 * 32 from rfl,
        chunks_bufferRead, Spec.climb, zipIdx_map_range]
    rw [hpath, run_climb_levels he _ 32 le_rfl, rootWord_eq]
    by_cases ht : (wordBytes (nodeW message.calldata (treeW0 message) (eWord message).toNat
        (leafWord message) 32)).data.toList.take 20 = bufferRead message.calldata 0x98 20
    · rw [ite_eq_left ht, ite_eq_left (by simp [ht])]
    · rw [ite_eq_right ht, ite_eq_right (by simpa using ht)]
  · rw [ite_eq_right hg, ite_eq_right hg]
    simp only [run_pure]
    rfl

end LeanXmssFv
