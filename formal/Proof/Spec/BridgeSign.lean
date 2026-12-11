module

public import Proof.Spec.BridgeKeygen

@[expose] public section

/-!
# Signing, spec and proofs

Under a fixed permutation the spec's signer, with the spec's secret key of a proofs' secret key,
returns the encoding of what the proofs' signer returns, at every leaf index and message.
-/

open OracleComp OracleSpec

namespace leanXMSS.Spec

open Model HashSig HashSig.OverPermutation Generic Generic.Verification Generic.KeyGenerationAndSigning

variable (σ : Equiv.Perm KeccakState)

/-! ## The sibling's index -/

theorem xor_one_div_two_pow (q : ℕ) {k : ℕ} (hk : 0 < k) : Nat.xor q 1 / 2 ^ k = q / 2 ^ k := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  congr 1
  show (q ^^^ 1) / 2 = q / 2
  rw [Nat.xor_div_two]
  simp

/-- Below the cached levels the sibling lies in the subtree of `2^CACHED` leaves from `first`. -/
theorem sibling_low (e z : ℕ) (hz : z < CACHED) :
    e / 2 ^ CACHED * 2 ^ CACHED / 2 ^ z ≤ Nat.xor (e / 2 ^ z) 1 ∧
      Nat.xor (e / 2 ^ z) 1 - e / 2 ^ CACHED * 2 ^ CACHED / 2 ^ z < 2 ^ CACHED / 2 ^ z := by
  have hk : 0 < CACHED - z := by omega
  have hpow : (2 : ℕ) ^ CACHED = 2 ^ z * 2 ^ (CACHED - z) := by
    rw [← pow_add]; congr 1; omega
  have hM : 0 < 2 ^ (CACHED - z) := by positivity
  have hfirst : e / 2 ^ CACHED * 2 ^ CACHED / 2 ^ z =
      e / 2 ^ z / 2 ^ (CACHED - z) * 2 ^ (CACHED - z) := by
    rw [hpow, ← Nat.div_div_eq_div_mul, show e / 2 ^ z / 2 ^ (CACHED - z) * (2 ^ z * 2 ^ (CACHED - z)) =
      e / 2 ^ z / 2 ^ (CACHED - z) * 2 ^ (CACHED - z) * 2 ^ z by ring,
      Nat.mul_div_cancel _ (by positivity)]
  have hx := xor_one_div_two_pow (e / 2 ^ z) hk
  have hdm := Nat.div_add_mod (Nat.xor (e / 2 ^ z) 1) (2 ^ (CACHED - z))
  have hlt := Nat.mod_lt (Nat.xor (e / 2 ^ z) 1) hM
  rw [hfirst, hpow, Nat.mul_div_cancel_left _ (by positivity), ← hx]
  constructor
  · rw [mul_comm]; omega
  · rw [mul_comm]; omega

/-- From the cached levels up the sibling is a node of its level. -/
theorem sibling_high (e z : ℕ) (he : e < 2 ^ H) (hz : z < H) :
    Nat.xor (e / 2 ^ z) 1 < 2 ^ H / 2 ^ z := by
  have hpow : (2 : ℕ) ^ H = 2 ^ z * (2 * 2 ^ (H - z - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [hpow, Nat.mul_div_cancel_left _ (by positivity)]
  have hq : e / 2 ^ z < 2 * 2 ^ (H - z - 1) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hpow]; exact he
  have hx := xor_one_div_two_pow (e / 2 ^ z) (k := 1) (by omega)
  rw [pow_one] at hx
  omega

/-! ## The path -/

theorem getD_drop {α : Type} (l : List α) (n i : ℕ) (d : α) : (l.drop n).getD i d = l.getD (n + i) d := by
  simp [List.getD_eq_getElem?_getD]

theorem treePathRange_id (r : LeafRange) (P : PublicParameter) (s : MasterSeed) (key : LeafIndex) :
    Pruned.treePathRange (m := Id) (idπ σ) r P s key =
      fun z ↦ treeAt σ r P s z.val (Nat.xor (key.val / 2 ^ z.val) 1) := by
  simp only [Pruned.treePathRange, sequenceFin_id]

private theorem div_max_eq {a b d : ℕ} : max a b / d = max (a / d) (b / d) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Nat.div_le_div_right h)]
  · rw [max_eq_left h, max_eq_left (Nat.div_le_div_right h)]

private theorem div_min_eq {a b d : ℕ} : min a b / d = min (a / d) (b / d) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (Nat.div_le_div_right h)]
  · rw [min_eq_right h, min_eq_right (Nat.div_le_div_right h)]

/-- On any aligned `2^CACHED`-leaf block, `treeAt` restricted to the block agrees with `treeAt r`
at every node inside the block at level `z ≤ CACHED`. -/
theorem treeAt_block_eq (r : LeafRange) (P : PublicParameter) (s : MasterSeed)
    {block : ℕ} (hd : 2 ^ CACHED ∣ block) (hrb : max r.first block ≤ min r.last (block + 2 ^ CACHED - 1)) :
    let rb : LeafRange :=
      ⟨max r.first block, min r.last (block + 2 ^ CACHED - 1), hrb,
        lt_of_le_of_lt (min_le_left _ _) r.last_lt⟩
    ∀ z ≤ CACHED, ∀ j, block / 2 ^ z ≤ j → j ≤ (block + 2 ^ CACHED - 1) / 2 ^ z →
      treeAt σ rb P s z j = treeAt σ r P s z j := by
  intro rb z
  induction z with
  | zero =>
    intro _ j hlo hhi
    simp only [Nat.pow_zero, Nat.div_one] at hlo hhi
    have hiff : Pruned.ActiveNode rb 0 j ↔ Pruned.ActiveNode r 0 j := by
      simp only [Pruned.ActiveNode, Nat.pow_zero, Nat.div_one, rb]
      omega
    show (if Pruned.ActiveNode rb 0 j then _ else _) = (if Pruned.ActiveNode r 0 j then _ else _)
    simp only [hiff]
  | succ z ih =>
    intro hzc j hlo hhi
    have hiff : Pruned.ActiveNode rb (z + 1) j ↔ Pruned.ActiveNode r (z + 1) j := by
      simp only [Pruned.ActiveNode, rb, div_max_eq, div_min_eq]
      omega
    obtain ⟨q, rfl⟩ := hd
    have hpow : 2 ^ CACHED = 2 ^ (CACHED - (z + 1)) * 2 ^ (z + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hzc]
    have hpow0 : 2 ^ CACHED = (2 * 2 ^ (CACHED - (z + 1))) * 2 ^ z := by
      rw [Nat.mul_assoc, ← pow_add, show CACHED - (z + 1) + z = CACHED - 1 by omega, ← Nat.pow_succ',
        show (CACHED - 1).succ = CACHED by omega]
    have hlo_eq : 2 ^ CACHED * q / 2 ^ (z + 1) = q * 2 ^ (CACHED - (z + 1)) := by
      rw [hpow, show 2 ^ (CACHED - (z + 1)) * 2 ^ (z + 1) * q = (q * 2 ^ (CACHED - (z + 1))) * 2 ^ (z + 1) by
        ring, Nat.mul_div_cancel _ (by positivity)]
    have hlo0_eq : 2 ^ CACHED * q / 2 ^ z = 2 * (q * 2 ^ (CACHED - (z + 1))) := by
      rw [hpow0, show 2 * 2 ^ (CACHED - (z + 1)) * 2 ^ z * q =
        (2 * (q * 2 ^ (CACHED - (z + 1)))) * 2 ^ z by ring, Nat.mul_div_cancel _ (by positivity)]
    have hhi_eq : (2 ^ CACHED * q + 2 ^ CACHED - 1) / 2 ^ (z + 1) =
        q * 2 ^ (CACHED - (z + 1)) + 2 ^ (CACHED - (z + 1)) - 1 := by
      have h1 : 1 ≤ 2 ^ (CACHED - (z + 1)) := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ (z + 1) := Nat.one_le_two_pow
      have hmul : (q * 2 ^ (CACHED - (z + 1)) + 2 ^ (CACHED - (z + 1)) - 1) * 2 ^ (z + 1) =
          2 ^ CACHED * q + 2 ^ CACHED - 2 ^ (z + 1) := by
        rw [Nat.sub_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ← hpow, Nat.mul_comm q]
      have hle : 2 ^ (z + 1) ≤ 2 ^ CACHED * q + 2 ^ CACHED := by
        have : 2 ^ (z + 1) ≤ 2 ^ CACHED := Nat.pow_le_pow_right (by decide) hzc
        omega
      have hrew : 2 ^ CACHED * q + 2 ^ CACHED - 1 =
          (2 ^ (z + 1) - 1) + (q * 2 ^ (CACHED - (z + 1)) + 2 ^ (CACHED - (z + 1)) - 1) * 2 ^ (z + 1) := by
        omega
      rw [hrew, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hhi0_eq : (2 ^ CACHED * q + 2 ^ CACHED - 1) / 2 ^ z =
        2 * (q * 2 ^ (CACHED - (z + 1)) + 2 ^ (CACHED - (z + 1))) - 1 := by
      have h1 : 1 ≤ 2 ^ (CACHED - (z + 1)) := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ z := Nat.one_le_two_pow
      have hmul : (2 * (q * 2 ^ (CACHED - (z + 1)) + 2 ^ (CACHED - (z + 1))) - 1) * 2 ^ z =
          2 ^ CACHED * q + 2 ^ CACHED - 2 ^ z := by
        rw [Nat.sub_mul, Nat.one_mul,
          show 2 * (q * 2 ^ (CACHED - (z + 1)) + 2 ^ (CACHED - (z + 1))) * 2 ^ z =
            (2 * 2 ^ (CACHED - (z + 1))) * 2 ^ z * q + (2 * 2 ^ (CACHED - (z + 1))) * 2 ^ z by ring,
          ← hpow0]
      have hle : 2 ^ z ≤ 2 ^ CACHED * q + 2 ^ CACHED := by
        have : 2 ^ z ≤ 2 ^ CACHED := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hrew : 2 ^ CACHED * q + 2 ^ CACHED - 1 =
          (2 ^ z - 1) + (2 * (q * 2 ^ (CACHED - (z + 1)) + 2 ^ (CACHED - (z + 1))) - 1) * 2 ^ z := by
        omega
      rw [hrew, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    show (if Pruned.ActiveNode rb (z + 1) j then _ else _) =
      (if Pruned.ActiveNode r (z + 1) j then _ else _)
    simp only [hiff]
    split_ifs with hact
    · have h1 : 1 ≤ 2 ^ (CACHED - (z + 1)) := Nat.one_le_two_pow
      have hL := ih (by omega) (2 * j) (by omega) (by omega)
      have hR := ih (by omega) (2 * j + 1) (by omega) (by omega)
      show tweakableHash (idπ σ) P (.node (z + 1) j) (nodePayload (treeAt σ rb P s z (2 * j))
            (treeAt σ rb P s z (2 * j + 1))) =
          tweakableHash (idπ σ) P (.node (z + 1) j) (nodePayload (treeAt σ r P s z (2 * j))
            (treeAt σ r P s z (2 * j + 1)))
      rw [hL, hR]
    · rfl

theorem runFixed_path (r : LeafRange) (sk : Generic.SecretKey) (key : Pruned.ActiveLeafIndex r) :
    runFixed σ (path (encSecretKey σ r sk) key.val.val) =
      (List.ofFn (Pruned.treePathRange (m := Id) (idπ σ) r sk.parameter sk.seed key.val)).map
        encDigest := by
  set s := sk.seed
  set P := sk.parameter
  set e := key.val.val
  set block := e / 2 ^ CACHED * 2 ^ CACHED
  set bFirst := max r.first block
  set bLast := min r.last (block + 2 ^ CACHED - 1)
  have hbe_lo : block ≤ e := Nat.div_mul_le_self e _
  have hbe_hi : e ≤ block + 2 ^ CACHED - 1 := by
    have hpos : 0 < 2 ^ CACHED := by positivity
    have hdm := Nat.div_add_mod e (2 ^ CACHED)
    rw [Nat.mul_comm] at hdm
    have := Nat.mod_lt e hpos
    dsimp only [block]
    omega
  have hlo_e : r.first ≤ e := key.property.1
  have hhi_e : e ≤ r.last := key.property.2
  have hbfl : bFirst ≤ bLast := by omega
  let rb : LeafRange := ⟨bFirst, bLast, hbfl, lt_of_le_of_lt (min_le_left _ _) r.last_lt⟩
  simp only [path, runFixed_bind, runFixed_mapM]
  rw [show (encSecretKey σ r sk).P = encDigest P from rfl,
    show (encSecretKey σ r sk).S = le 32 s.toNat from rfl,
    show (encSecretKey σ r sk).first = r.first from rfl,
    show (encSecretKey σ r sk).last = r.last from rfl,
    runFixed_leaves σ rb P s le_rfl le_rfl,
    runFixed_merkle σ P (surrogate (encDigest P) (le 32 s.toNat)) (treeAt σ rb P s) hbfl
      (fun z j hlo hhi ↦ treeAt_succ_active σ rb P s z j ⟨hlo, hhi⟩)
      (fun z c hnot ↦ by rw [treeAt_inactive σ rb P s z c hnot]; exact runFixed_surrogate σ P s z c)
      CACHED _ rfl,
    List.map_ofFn, treePathRange_id]
  refine map_range_eq_ofFn (n := logLifetime) _ _ fun z ↦ ?_
  have hz : z.val < H := z.isLt
  split_ifs with hact hlow
  · rw [runFixed_pure]
    have hblk_lo : block / 2 ^ z.val ≤ Nat.xor (e / 2 ^ z.val) 1 := (sibling_low e z.val hlow).1
    have hblk_hi : Nat.xor (e / 2 ^ z.val) 1 ≤ (block + 2 ^ CACHED - 1) / 2 ^ z.val := by
      have h2 := (sibling_low e z.val hlow).2
      have hpow : 2 ^ CACHED = 2 ^ (CACHED - z.val) * 2 ^ z.val := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have h2c : 2 ^ CACHED / 2 ^ z.val = 2 ^ (CACHED - z.val) :=
        Nat.pow_div (by omega) (by norm_num)
      have hq_lo : block / 2 ^ z.val = e / 2 ^ CACHED * 2 ^ (CACHED - z.val) := by
        dsimp only [block]
        rw [hpow, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity)]
      have hq_hi : (block + 2 ^ CACHED - 1) / 2 ^ z.val =
          e / 2 ^ CACHED * 2 ^ (CACHED - z.val) + 2 ^ (CACHED - z.val) - 1 := by
        dsimp only [block]
        have h1 : 1 ≤ 2 ^ (CACHED - z.val) := Nat.one_le_two_pow
        have h2' : 1 ≤ 2 ^ z.val := Nat.one_le_two_pow
        have hmul : (e / 2 ^ CACHED * 2 ^ (CACHED - z.val) + 2 ^ (CACHED - z.val) - 1) * 2 ^ z.val =
            e / 2 ^ CACHED * 2 ^ CACHED + 2 ^ CACHED - 2 ^ z.val := by
          rw [Nat.sub_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ← hpow]
        have hle : 2 ^ z.val ≤ e / 2 ^ CACHED * 2 ^ CACHED + 2 ^ CACHED := by
          have : 2 ^ z.val ≤ 2 ^ CACHED := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hrew : e / 2 ^ CACHED * 2 ^ CACHED + 2 ^ CACHED - 1 =
            (2 ^ z.val - 1) + (e / 2 ^ CACHED * 2 ^ (CACHED - z.val) + 2 ^ (CACHED - z.val) - 1) * 2 ^ z.val := by
          omega
        rw [hrew, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have h2' : (e / 2 ^ z.val).xor 1 - block / 2 ^ z.val < 2 ^ CACHED / 2 ^ z.val := h2
      rw [hq_hi]
      rw [hq_lo, h2c] at h2'
      rw [hq_lo] at hblk_lo
      omega
    have hbf_le : bFirst / 2 ^ z.val ≤ Nat.xor (e / 2 ^ z.val) 1 := by
      rw [show bFirst = max r.first block from rfl, div_max_eq]
      exact max_le hact.1 hblk_lo
    have hbl_ge : Nat.xor (e / 2 ^ z.val) 1 ≤ bLast / 2 ^ z.val := by
      rw [show bLast = min r.last (block + 2 ^ CACHED - 1) from rfl, div_min_eq]
      exact le_min hact.2 hblk_hi
    have hidx : Nat.xor (e / 2 ^ z.val) 1 - bFirst / 2 ^ z.val <
        bLast / 2 ^ z.val + 1 - bFirst / 2 ^ z.val := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show z.val < CACHED + 1 by omega), Option.map_some, Option.getD_some]
    rw [show max r.first (e / 2 ^ CACHED * 2 ^ CACHED) = bFirst from rfl,
      List.getElem?_range' hidx, Option.map_some, Option.getD_some, Nat.one_mul,
      show bFirst / 2 ^ z.val + (Nat.xor (e / 2 ^ z.val) 1 - bFirst / 2 ^ z.val) =
        Nat.xor (e / 2 ^ z.val) 1 by omega]
    exact congrArg encDigest (treeAt_block_eq σ r P s (Nat.dvd_mul_left _ _) hbfl z.val
      (by omega) _ hblk_lo hblk_hi)
  · rw [runFixed_pure, show (encSecretKey σ r sk).upper = (levelsOf σ r P s).drop CACHED from rfl,
      getD_drop, show CACHED + (z.val - CACHED) = z.val by omega,
      levelsOf_getD σ r P s (by omega) hact.1 hact.2]
    rfl
  · rw [runFixed_surrogate, ← treeAt_inactive σ r P s z.val _ hact]
    rfl

/-! ## Signing -/

theorem randomizerInput_eq (prf : PrfKey) (P : Digest) (msg : Message) (key : LeafIndex) :
    randomizerInput prf P msg key =
      le 32 prf.toNat ++ encDigest P ++ FRAME ++ encMessage msg ++ be 4 key.val := by
  rw [randomizerInput, littleEndianBytes_eq, ← encDigest_eq, ← encMessage_eq,
    show bigEndianBytes 4 (BitVec.ofNat 32 key.val) = bigEndianBytes 4 (BitVec.ofNat (8 * 4) key.val)
      from rfl, be_ofNat_eq, show frame = FRAME by decide +kernel]

theorem runFixed_randomizerBase (prf : PrfKey) (P : Digest) (key : LeafIndex) (msg : Message) :
    toNat ((runFixed σ (keccak256 (le 32 prf.toNat ++ encDigest P ++ FRAME ++ encMessage msg ++
        be 4 key.val))).take N) =
      (randomizerBaseOf (m := Id) (idπ σ) prf P msg key).toNat := by
  rw [← randomizerInput_eq, ← le_keccakHash]
  show _ = (ofBigEndianBytes 18 ((littleEndianBytes 32
    (keccakHash (m := Id) (idπ σ) (randomizerInput prf P msg key))).take 18)).toNat
  have h := toNat_lt ((le 32 (keccakHash (m := Id) (idπ σ) (randomizerInput prf P msg key)).toNat).take N)
  rw [List.length_take, le_length, show min N 32 = 18 by decide] at h
  rw [ofBigEndianBytes_toNat, littleEndianBytes_eq]
  exact (Nat.mod_eq_of_lt h).symm

theorem otsSign_id (P : PublicParameter) (prf : PrfKey) (root : Digest) (key : LeafIndex)
    (s : MasterSeed) (msg : Message) :
    otsSign (m := Id) (idπ σ) P prf root key s msg =
      (firstCodeword σ P root key msg (randomizerBaseOf (m := Id) (idπ σ) prf P msg key)
        randomizerAttemptLimit 0).map fun rd ↦
          (rd.1, openChains σ P key s (digestDigits rd.2)) := by
  simp only [otsSign, id_bind]
  exact otsSignFrom_id σ _ _ _ _ _ _ _ _

theorem runFixed_values (P : PublicParameter) (s : MasterSeed) (key : LeafIndex) (d : Digest) :
    runFixed σ (((List.ofFn (otsSecrets (m := Id) (idπ σ) P key s)).map encDigest).zipIdx.mapM
        fun (start, i) ↦ chain (encDigest P) key.val i start 0 ((digitList d).getD i 0)) =
      (List.ofFn (openChains σ P key s (digestDigits d))).map encDigest := by
  have hd : ∀ ci : ChainIndex, (digestDigits d ci : WinternitzDigit).val ≤ 3 := fun ci ↦ by
    have : (digestDigits d ci : WinternitzDigit).val < 4 := (digestDigits d ci).isLt
    omega
  have h := runFixed_walks σ P key (otsSecrets (m := Id) (idπ σ) P key s) (fun _ ↦ 0)
    (fun i ↦ (digitList d).getD i 0) (fun ci ↦ (digestDigits d ci : WinternitzDigit).val)
    (fun ci ↦ by rw [getD_digitList]; simp) (fun ci ↦ by rw [getD_digitList]; exact hd ci)
  exact h

/-- **Signing**: under a fixed permutation the spec's signer, with the spec's key of a proofs' key
for range `r`, returns the encoding of the proofs' pruned signature. -/
theorem runFixed_sign_enc (r : LeafRange) (sk : Generic.SecretKey) (key : Pruned.ActiveLeafIndex r)
    (msg : Message) :
    runFixed σ (sign (encSecretKey σ r sk) key.val.val (encMessage msg)) =
      Option.map encSignature (Pruned.signRange (m := Id) (idπ σ) r sk key.val msg) := by
  have hcond : ¬((encMessage msg).length ≠ MSG_LEN ∨ key.val.val < (encSecretKey σ r sk).first ∨
      (encSecretKey σ r sk).last < key.val.val ∨ 2 ^ H ≤ key.val.val) := by
    have : key.val.val < 2 ^ H := key.val.isLt
    have hlo : r.first ≤ key.val.val := key.property.1
    have hhi : key.val.val ≤ r.last := key.property.2
    simp only [encMessage, encSecretKey, le_length, MSG_LEN]
    omega
  rw [sign, ite_eq_right hcond]
  simp only [runFixed_bind]
  rw [show (encSecretKey σ r sk).P = encDigest sk.parameter from rfl,
    show (encSecretKey σ r sk).S = le 32 sk.seed.toNat from rfl,
    show (encSecretKey σ r sk).prf = le 32 sk.prfKey.toNat from rfl,
    show (encSecretKey σ r sk).root = encDigest sk.root from rfl, runFixed_randomizerBase,
    show ATTEMPTS = randomizerAttemptLimit from rfl, runFixed_randomizer]
  simp only [Pruned.signRange, id_bind]
  rw [otsSign_id]
  rcases firstCodeword σ sk.parameter sk.root key.val msg _ randomizerAttemptLimit 0 with _ | ⟨r0, d⟩
  · simp only [Option.map_none, runFixed_pure]
    rfl
  · simp only [Option.map_some, runFixed_bind, runFixed_pure]
    rw [runFixed_wotsSecrets, runFixed_values, runFixed_path]
    simp only [id_pure, Option.map_some, encSignature, List.flatMap_def]

end leanXMSS.Spec
