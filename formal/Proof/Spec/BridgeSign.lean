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

/-- Below level `c` the sibling lies in the subtree of `2^c` leaves from `first`. -/
theorem sibling_low (c e z : ℕ) (hz : z < c) :
    e / 2 ^ c * 2 ^ c / 2 ^ z ≤ Nat.xor (e / 2 ^ z) 1 ∧
      Nat.xor (e / 2 ^ z) 1 - e / 2 ^ c * 2 ^ c / 2 ^ z < 2 ^ c / 2 ^ z := by
  have hk : 0 < c - z := by omega
  have hpow : (2 : ℕ) ^ c = 2 ^ z * 2 ^ (c - z) := by
    rw [← pow_add]; congr 1; omega
  have hM : 0 < 2 ^ (c - z) := by positivity
  have hfirst : e / 2 ^ c * 2 ^ c / 2 ^ z =
      e / 2 ^ z / 2 ^ (c - z) * 2 ^ (c - z) := by
    rw [hpow, ← Nat.div_div_eq_div_mul, show e / 2 ^ z / 2 ^ (c - z) * (2 ^ z * 2 ^ (c - z)) =
      e / 2 ^ z / 2 ^ (c - z) * 2 ^ (c - z) * 2 ^ z by ring,
      Nat.mul_div_cancel _ (by positivity)]
  have hx := xor_one_div_two_pow (e / 2 ^ z) hk
  have hdm := Nat.div_add_mod (Nat.xor (e / 2 ^ z) 1) (2 ^ (c - z))
  have hlt := Nat.mod_lt (Nat.xor (e / 2 ^ z) 1) hM
  rw [hfirst, hpow, Nat.mul_div_cancel_left _ (by positivity), ← hx]
  constructor
  · rw [mul_comm]; omega
  · rw [mul_comm]; omega

/-- Below the top of a tree of height `n` the sibling is a node of its level. -/
theorem sibling_high (n e z : ℕ) (he : e < 2 ^ n) (hz : z < n) :
    Nat.xor (e / 2 ^ z) 1 < 2 ^ n / 2 ^ z := by
  have hpow : (2 : ℕ) ^ n = 2 ^ z * (2 * 2 ^ (n - z - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [hpow, Nat.mul_div_cancel_left _ (by positivity)]
  have hq : e / 2 ^ z < 2 * 2 ^ (n - z - 1) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hpow]; exact he
  have hx := xor_one_div_two_pow (e / 2 ^ z) (k := 1) (by omega)
  rw [pow_one] at hx
  omega

/-- Above the leaf indices below `2^b`, from level `b` up, the sibling is node `1`. -/
theorem sibling_spine (b e z : ℕ) (he : e < 2 ^ b) (hz : b ≤ z) : Nat.xor (e / 2 ^ z) 1 = 1 := by
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le he (Nat.pow_le_pow_right (by norm_num) hz))]
  rfl

/-! ## The path -/

theorem getD_drop {α : Type} (l : List α) (n i : ℕ) (d : α) : (l.drop n).getD i d = l.getD (n + i) d := by
  simp [List.getD_eq_getElem?_getD]

variable [Pruning]

theorem treePath_id (P : PublicParameter) (s : MasterSeed) (key : LeafIndex) :
    treePath (m := Id) (idπ σ) P s key =
      fun z ↦ treeAt σ P s z.val (Nat.xor (key.val / 2 ^ z.val) 1) := by
  simp only [treePath, sequenceFin_id]

/-- The block of `2^c` leaves from `e / 2^c · 2^c`, `c ≤ b`, lies below `2^b` with `e`. -/
theorem block_le (c e : ℕ) (hc : c ≤ keptHeight) (he : e < 2 ^ keptHeight) :
    e / 2 ^ c * 2 ^ c + 2 ^ c ≤ 2 ^ keptHeight := by
  have hpow : (2 : ℕ) ^ keptHeight = 2 ^ c * 2 ^ (keptHeight - c) := by
    rw [← pow_add]; congr 1; omega
  have hq : e / 2 ^ c < 2 ^ (keptHeight - c) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hpow]; exact he
  rw [hpow, ← Nat.succ_mul, mul_comm]
  exact Nat.mul_le_mul_left _ hq

theorem runFixed_path (sk : Generic.SecretKey) (key : LeafIndex) (hkey : key.val < 2 ^ keptHeight) :
    runFixed σ (path (encSecretKey σ sk) key.val) =
      (List.ofFn (treePath (m := Id) (idπ σ) sk.parameter sk.seed key)).map encDigest := by
  set s := sk.seed
  set P := sk.parameter
  set c := min CACHED keptHeight with hcdef
  have hb := keptHeight_le (self := ‹Pruning›)
  have hbH : keptHeight ≤ H := hb
  have hcb : c ≤ keptHeight := min_le_right _ _
  have hfirst := block_le c key.val hcb hkey
  have hnode : ∀ z j, z < c → j < 2 ^ c / 2 ^ (z + 1) →
      ¬(keptHeight ≤ z + 1 ∧ key.val / 2 ^ c * 2 ^ c / 2 ^ (z + 1) + j = 1) := by
    rintro z j hz hj ⟨h1, h2⟩
    have hzc : z + 1 = c := by omega
    have hcb' : c = keptHeight := by omega
    rw [hzc, Nat.div_self (Nat.two_pow_pos _)] at hj
    rw [hzc, hcb', Nat.mul_div_cancel _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hkey] at h2
    omega
  simp only [path, runFixed_bind, runFixed_pure, runFixed_mapM]
  rw [show (encSecretKey σ sk).P = encDigest P from rfl,
    show (encSecretKey σ sk).S = le 32 s.toNat from rfl,
    show (encSecretKey σ sk).b = keptHeight from rfl, ← hcdef,
    runFixed_leaves σ P s _ _ hfirst,
    runFixed_merkle σ P (treeAt σ P s) _ (2 ^ c) c (Dvd.intro_left _ rfl)
      (fun z j hz hj ↦ treeAt_succ σ P s _ _ (hnode z j hz hj)) _ rfl,
    List.map_ofFn, treePath_id]
  refine map_range_eq_ofFn (n := logLifetime) _ _ fun z ↦ ?_
  have hz : z.val < H := z.isLt
  split
  · next hlow =>
    obtain ⟨h1, h2⟩ := sibling_low c key.val z.val hlow
    have h1' : key.val / 2 ^ c * 2 ^ c / 2 ^ z.val ≤ key.val / 2 ^ z.val ^^^ 1 := h1
    have h2' : (key.val / 2 ^ z.val ^^^ 1) - key.val / 2 ^ c * 2 ^ c / 2 ^ z.val <
      2 ^ c / 2 ^ z.val := h2
    simp [List.getD_eq_getElem?_getD, show z.val < c + 1 by omega, h2', Nat.add_sub_cancel' h1']
  · next hhigh =>
    have hx : Nat.xor (key.val / 2 ^ z.val) 1 < levelWidth z.val := by
      simp only [levelWidth]
      split_ifs with h1
      · exact sibling_high keptHeight key.val z.val hkey h1
      · rw [sibling_spine keptHeight key.val z.val hkey (by omega)]; omega
    rw [show (encSecretKey σ sk).upper = (levelsOf σ P s).drop c from rfl, getD_drop,
      show c + (z.val - c) = z.val by omega, levelsOf_getD σ P s (by omega) hx]
    rfl

/-! ## Signing -/

omit [Pruning] in
theorem randomizerInput_eq (prf : PrfKey) (P : Digest) (msg : Message) (key : LeafIndex) :
    randomizerInput prf P msg key =
      le 32 prf.toNat ++ encDigest P ++ FRAME ++ encMessage msg ++ be 4 key.val := by
  rw [randomizerInput, littleEndianBytes_eq, ← encDigest_eq, ← encMessage_eq,
    show bigEndianBytes 4 (BitVec.ofNat 32 key.val) = bigEndianBytes 4 (BitVec.ofNat (8 * 4) key.val)
      from rfl, be_ofNat_eq, show frame = FRAME by decide +kernel]

omit [Pruning] in
theorem runFixed_randomizerBase (prf : PrfKey) (P : Digest) (key : LeafIndex) (msg : Message) :
    toNat ((runFixed σ (keccak256 (le 32 prf.toNat ++ encDigest P ++ FRAME ++ encMessage msg ++
        be 4 key.val))).take N) =
      (randomizerBaseOf (m := Id) (idπ σ) prf P msg key).toNat := by
  rw [← randomizerInput_eq, ← le_keccakHash]
  show _ = (ofBigEndianBytes 20 ((littleEndianBytes 32
    (keccakHash (m := Id) (idπ σ) (randomizerInput prf P msg key))).take 20)).toNat
  have h := toNat_lt ((le 32 (keccakHash (m := Id) (idπ σ) (randomizerInput prf P msg key)).toNat).take N)
  rw [List.length_take, le_length, show min N 32 = 20 by decide] at h
  rw [ofBigEndianBytes_toNat, littleEndianBytes_eq]
  exact (Nat.mod_eq_of_lt h).symm

omit [Pruning] in
theorem otsSign_id (P : PublicParameter) (prf : PrfKey) (root : Digest) (key : LeafIndex)
    (s : MasterSeed) (msg : Message) :
    otsSign (m := Id) (idπ σ) P prf root key s msg =
      (firstCodeword σ P root key msg (randomizerBaseOf (m := Id) (idπ σ) prf P msg key)
        randomizerAttemptLimit 0).map fun rd ↦
          (rd.1, openChains σ P key s (digestDigits rd.2)) := by
  simp only [otsSign, id_bind]
  exact otsSignFrom_id σ _ _ _ _ _ _ _ _

omit [Pruning] in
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

/-- **Signing**: under a fixed permutation the spec's signer, with the spec's key of a proofs' key,
returns the encoding of the proofs' signature. -/
theorem runFixed_sign_enc (sk : Generic.SecretKey) (key : LeafIndex) (msg : Message) :
    runFixed σ (sign (encSecretKey σ sk) key.val (encMessage msg)) =
      Option.map encSignature (KeyGenerationAndSigning.sign (m := Id) (idπ σ) sk key msg) := by
  by_cases hkey : 2 ^ keptHeight ≤ key.val
  · have hcond : (encMessage msg).length ≠ MSG_LEN ∨ 2 ^ (encSecretKey σ sk).b ≤ key.val :=
      Or.inr hkey
    rw [sign, ite_eq_left hcond]
    simp only [KeyGenerationAndSigning.sign, ite_eq_left hkey, runFixed_pure]
    rfl
  have hcond : ¬((encMessage msg).length ≠ MSG_LEN ∨ 2 ^ (encSecretKey σ sk).b ≤ key.val) := by
    simp only [encMessage, le_length, MSG_LEN]
    exact fun h ↦ h.elim (fun h ↦ h rfl) hkey
  rw [sign, ite_eq_right hcond]
  simp only [runFixed_bind]
  rw [show (encSecretKey σ sk).P = encDigest sk.parameter from rfl,
    show (encSecretKey σ sk).S = le 32 sk.seed.toNat from rfl,
    show (encSecretKey σ sk).prf = le 32 sk.prfKey.toNat from rfl,
    show (encSecretKey σ sk).root = encDigest sk.root from rfl, runFixed_randomizerBase,
    show ATTEMPTS = randomizerAttemptLimit from rfl, runFixed_randomizer]
  simp only [KeyGenerationAndSigning.sign, ite_eq_right hkey, id_bind]
  rw [otsSign_id]
  rcases firstCodeword σ sk.parameter sk.root key msg _ randomizerAttemptLimit 0 with _ | ⟨r, d⟩
  · simp only [Option.map_none, runFixed_pure]
    rfl
  · simp only [Option.map_some, runFixed_bind, runFixed_pure]
    rw [runFixed_wotsSecrets, runFixed_values, runFixed_path σ sk key (by omega)]
    simp only [id_pure, Option.map_some, encSignature, List.flatMap_def]

end leanXMSS.Spec
