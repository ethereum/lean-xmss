module

public import Proof.Spec.Codec
public import Proof.Spec.Lists

@[expose] public section

/-!
# The one-time signature, spec and proofs

Under a fixed permutation the spec's chains, chain starts, one-time public keys, digits and randomizer
search (`Scheme/Spec.lean`) are the encodings of the proofs' (`Proof/Generic/Definitions.lean`, in
`Id`).
-/

open OracleComp OracleSpec

namespace leanXMSS.Spec

open Model HashSig HashSig.OverPermutation Generic Generic.Verification Generic.KeyGenerationAndSigning

variable (σ : Equiv.Perm KeccakState)

theorem le32_eq (s : MasterSeed) : littleEndianBytes 32 s = le 32 s.toNat := littleEndianBytes_eq 32 s

/-! ## Chains -/

theorem runFixed_chainStep (P : Digest) (key : LeafIndex) (ci : ChainIndex) (j : ℕ)
    (hj : j < chainLength - 1) (w : Digest) :
    runFixed σ (th (encDigest P) (adrs CHAIN key.val ci.val j) (encDigest w)) =
      encDigest (tweakableHash (idπ σ) P (.chain key ci ⟨j, hj⟩) (littleEndianBytes 20 w)) := by
  rw [adrs_eq, encDigest_eq w, runFixed_th_enc]
  rfl

theorem runFixed_chain (P : Digest) (key : LeafIndex) (ci : ChainIndex) (v : Digest) (start : ℕ) :
    ∀ steps : ℕ, start + steps ≤ chainLength - 1 →
      runFixed σ (chain (encDigest P) key.val ci.val (encDigest v) start (start + steps)) =
        encDigest (chainWalk (idπ σ) P key ci start steps v)
  | 0, _ => by simp [chain, chainWalk, walkChain]; rfl
  | steps + 1, h => by
    have ih := runFixed_chain P key ci v start steps (by omega)
    simp only [chain, runFixed_foldlM] at ih ⊢
    rw [show start + steps - start = steps by omega] at ih
    rw [show start + (steps + 1) - start = steps + 1 by omega, List.range'_concat, List.foldl_append,
      ih, List.foldl_cons, List.foldl_nil, Nat.one_mul,
      runFixed_chainStep σ P key ci (start + steps) (by omega)]
    have hlt : start + steps < chainLength - 1 := by omega
    simp only [chainWalk, walkChain, id_bind, hlt, ↓reduceDIte]

/-- `runFixed_chain` with the last position given. -/
theorem runFixed_chain' (P : Digest) (key : LeafIndex) (ci : ChainIndex) (v : Digest)
    (start stop steps : ℕ) (hstop : stop = start + steps) (h : stop ≤ chainLength - 1) :
    runFixed σ (chain (encDigest P) key.val ci.val (encDigest v) start stop) =
      encDigest (chainWalk (idπ σ) P key ci start steps v) := by
  subst hstop; exact runFixed_chain σ P key ci v start steps h

/-! ## Chain starts and one-time public keys -/

theorem secretsInput_eq (P : Digest) (s : MasterSeed) (key : LeafIndex) :
    secretsInput P key s = encDigest P ++ adrs WOTS_PRF key.val ++ le 32 s.toNat := by
  rw [secretsInput, thInput, hasherInput, ← encDigest_eq, adrs_eq, le32_eq]
  rfl

theorem otsSecrets_id (P : Digest) (key : LeafIndex) (s : MasterSeed) :
    otsSecrets (m := Id) (idπ σ) P key s = fun ci ↦
      secretOf ci.val (xofReading (runFixed σ (shake256 (secretsInput P key s) xofBytes))) := by
  simp only [otsSecrets, id_bind, xofHash_id]
  rfl

theorem runFixed_wotsSecrets (P : Digest) (s : MasterSeed) (key : LeafIndex) :
    runFixed σ (wotsSecrets (encDigest P) (le 32 s.toNat) key.val) =
      (List.ofFn (otsSecrets (m := Id) (idπ σ) P key s)).map encDigest := by
  set l := runFixed σ (shake256 (secretsInput P key s) xofBytes) with hl
  have hlen : l.length = V * N := shake256_length σ _ _
  rw [wotsSecrets, secrets, runFixed_map, ← secretsInput_eq, show V * N = xofBytes from rfl, ← hl,
    List.map_ofFn, otsSecrets_id]
  have hchunks := toChunks_length N (by decide) V l hlen
  refine List.ext_getElem (by simp only [chunks] at *; simp [hchunks, V, chainCount]) fun i h1 h2 ↦ ?_
  have hi : i < V := (by simpa using h2 : i < chainCount)
  simp only [List.getElem_ofFn, Function.comp_apply]
  rw [encDigest_secretOf hlen le_rfl hi, ← getD_eq_getElem']

/-- The one-time public key in `Id`: the chain ends. -/
theorem oneTimePublicKey_id (P : Digest) (key : LeafIndex) (s : MasterSeed) :
    oneTimePublicKey (m := Id) (idπ σ) P key s =
      fun ci ↦ chainWalk (idπ σ) P key ci 0 (chainLength - 1) (otsSecrets (m := Id) (idπ σ) P key s ci) := by
  simp only [oneTimePublicKey, id_bind, sequenceFin_id]

theorem flatten_map_encDigest {n : ℕ} (f : Fin n → Digest) :
    ((List.ofFn f).map encDigest).flatten = digestsPayload f := by
  have h : encDigest = littleEndianBytes 20 := funext encDigest_eq
  rw [h]
  rfl

/-- A list on `Fin n` as a list on `0 … n - 1`. -/
theorem ofFn_map_eq_range {α β : Type} {n : ℕ} (f : Fin n → α) (g : α → β) (d : α) :
    (List.ofFn f).map g = (List.range n).map fun i ↦ g (if h : i < n then f ⟨i, h⟩ else d) := by
  rw [List.map_ofFn]
  exact (map_range_eq_ofFn _ _ fun i ↦ by simp [i.isLt]).symm

/-- The chains of encoded values from given positions, as the spec walks them. -/
theorem runFixed_walks (P : Digest) (key : LeafIndex) (v : ChainIndex → Digest)
    (start stop : ℕ → ℕ) (steps : ChainIndex → ℕ)
    (hstop : ∀ ci : ChainIndex, stop ci.val = start ci.val + steps ci)
    (hle : ∀ ci : ChainIndex, stop ci.val ≤ chainLength - 1) :
    runFixed σ (((List.ofFn v).map encDigest).zipIdx.mapM fun (value, i) ↦
        chain (encDigest P) key.val i value (start i) (stop i)) =
      (List.ofFn fun ci ↦ chainWalk (idπ σ) P key ci (start ci.val) (steps ci) (v ci)).map
        encDigest := by
  rw [ofFn_map_eq_range v encDigest 0, zipIdx_map_range, runFixed_mapM, List.map_map, List.map_ofFn]
  refine map_range_eq_ofFn (n := chainCount) _ _ fun ci ↦ ?_
  simp only [Function.comp_apply, ci.isLt, ↓reduceDIte]
  exact runFixed_chain' σ P key ci _ _ _ _ (hstop ci) (hle ci)

theorem runFixed_wotsPk (P : Digest) (s : MasterSeed) (key : LeafIndex) :
    runFixed σ (wotsPk (encDigest P) (le 32 s.toNat) key.val) =
      encDigest (leafHash (idπ σ) P key (oneTimePublicKey (m := Id) (idπ σ) P key s)) := by
  simp only [wotsPk, runFixed_bind]
  rw [runFixed_wotsSecrets, runFixed_walks σ P key _ (fun _ ↦ 0) (fun _ ↦ W - 1)
    (fun _ ↦ chainLength - 1) (fun _ ↦ rfl) (fun _ ↦ le_rfl), flatten_map_encDigest, adrs_eq,
    runFixed_th_enc, oneTimePublicKey_id]
  rfl

/-! ## Digits -/

/-- The digits of a digest, as a list. -/
def digitList (d : Digest) : List ℕ :=
  List.ofFn fun i : ChainIndex ↦ (digestDigits d i : WinternitzDigit).val

theorem digestDigits_val {n : ℕ} (d : Digest) (i : Fin n) :
    (digestDigits d i).val = d.toNat / 256 ^ (i.val / 4) / 4 ^ (3 - i.val % 4) % 4 := by
  show (d.extractLsb' (8 * (i.val / 4) + 6 - 2 * (i.val % 4)) 2).toNat = _
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have hr : i.val % 4 < 4 := Nat.mod_lt _ (by norm_num)
  congr 2
  rw [show 8 * (i.val / 4) + 6 - 2 * (i.val % 4) = 8 * (i.val / 4) + 2 * (3 - i.val % 4) by omega,
    pow_add, pow_mul, pow_mul]
  norm_num

theorem digits_byte (y : ℕ) (r : ℕ) (hr : r < 4) : y % 256 / 4 ^ (3 - r) % 4 = y / 4 ^ (3 - r) % 4 := by
  interval_cases r <;> omega

theorem digestInput_eq (R : Randomizer) (P root : Digest) (msg : Message) (key : LeafIndex) :
    digestInput R P root msg key =
      encRandomizer R ++ encDigest P ++ encDigest root ++ FRAME ++ encMessage msg ++ be 4 key.val := by
  rw [digestInput, ← encRandomizer_eq, ← encDigest_eq, ← encDigest_eq, ← encMessage_eq,
    show bigEndianBytes 4 (BitVec.ofNat 32 key.val) = bigEndianBytes 4 (BitVec.ofNat (8 * 4) key.val)
      from rfl, be_ofNat_eq, show frame = FRAME by decide +kernel]

theorem runFixed_digits (P root : Digest) (key : LeafIndex) (msg : Message) (R : Randomizer) :
    runFixed σ (digits (encDigest P) (encDigest root) key.val (encMessage msg) (encRandomizer R)) =
      digitList (messageDigest (m := Id) (idπ σ) P root key msg R) := by
  simp only [digits, runFixed_bind, runFixed_pure]
  rw [← digestInput_eq, ← le_keccakHash]
  refine map_range_eq_ofFn (n := chainCount) _ _ fun i ↦ ?_
  have hi : i.val < 80 := i.isLt
  have hq : i.val / 4 < 20 := by omega
  rw [digestDigits_val]
  simp only [messageDigest, id_bind, id_pure, truncateHash, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero]
  rw [getD_eq_getElem' (by rw [le_length]; omega)]
  simp only [le, List.getElem_map, List.getElem_range, UInt8.toNat_ofNat', Nat.toUInt8_eq]
  rw [digits_byte _ _ (Nat.mod_lt _ (by norm_num)), show (2 : ℕ) ^ digestBits = 256 ^ 20 by decide]
  set x := (keccakHash (m := Id) (idπ σ) (digestInput R P root msg key)).toNat
  set q := i.val / 4
  set r := 3 - i.val % 4 with hr
  have hr3 : r ≤ 3 := by omega
  have h18 : (256 : ℕ) ^ 20 = 256 ^ q * 256 ^ (20 - q) := by rw [← pow_add]; congr 1; omega
  have hK : (256 : ℕ) ^ (20 - q) = 4 ^ r * (4 * 4 ^ (3 - r) * 256 ^ (19 - q)) := by
    rw [show (256 : ℕ) = 4 ^ 4 by norm_num, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_add, ← pow_add]
    congr 1
    omega
  rw [h18, Nat.mod_mul_right_div_self, hK, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (Dvd.intro _ (mul_assoc _ _ _).symm)]

theorem sum_digitList (d : Digest) : (digitList d).sum = digitSum (digestDigits d : Encoding) := by
  rw [digitList, List.sum_ofFn, digitSum]

theorem valid_iff (d : Digest) : (digitList d).sum = T ↔ Codeword.Valid d := by
  rw [sum_digitList]
  rfl

theorem getD_digitList (d : Digest) (ci : ChainIndex) :
    (digitList d).getD ci.val 0 = (digestDigits d ci : WinternitzDigit).val := by
  rw [digitList, getD_eq_getElem' (by simp), List.getElem_ofFn]

/-! ## The randomizer search -/

/-- The proofs' randomizer search alone: the first trial `base + t` whose message digest is a
codeword, with the digest. -/
def firstCodeword (P root : Digest) (key : LeafIndex) (message : Message) (base : Randomizer) :
    ℕ → ℕ → Option (Randomizer × Digest)
  | 0, _ => none
  | a + 1, t =>
    if Codeword.Valid (messageDigest (m := Id) (idπ σ) P root key message
      (base + BitVec.ofNat digestBits t))
    then some (base + BitVec.ofNat digestBits t,
      messageDigest (m := Id) (idπ σ) P root key message (base + BitVec.ofNat digestBits t))
    else firstCodeword P root key message base a (t + 1)

/-- The chains of key `key` opened to the digits `enc`. -/
def openChains (P : PublicParameter) (key : LeafIndex) (s : MasterSeed) (enc : Encoding) :
    ChainIndex → Digest :=
  fun ci ↦ chainWalk (idπ σ) P key ci 0 (enc ci).val (otsSecrets (m := Id) (idπ σ) P key s ci)

theorem otsSignFrom_id (P root : Digest) (key : LeafIndex) (s : MasterSeed) (message : Message)
    (base : Randomizer) : ∀ a t : ℕ,
    otsSignFrom (m := Id) (idπ σ) P root key s message base a t =
      (firstCodeword σ P root key message base a t).map fun rd ↦
        (rd.1, openChains σ P key s (digestDigits rd.2))
  | 0, _ => rfl
  | a + 1, t => by
    simp only [otsSignFrom, id_bind, firstCodeword]
    unfold Codeword.decode
    split_ifs with hv
    · simp only [Option.map_some, sequenceFin_id]
      rfl
    · exact otsSignFrom_id P root key s message base a (t + 1)

theorem be_randomizer (base : Randomizer) (t : ℕ) :
    be N ((base.toNat + t) % 2 ^ (8 * N)) = encRandomizer (base + BitVec.ofNat digestBits t) := by
  rw [encRandomizer, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
  rfl

theorem runFixed_randomizer (P root : Digest) (key : LeafIndex) (message : Message)
    (base : Randomizer) : ∀ a t : ℕ,
    runFixed σ (randomizer (encDigest P) (encDigest root) key.val (encMessage message) base.toNat a t) =
      (firstCodeword σ P root key message base a t).map fun rd ↦
        (encRandomizer rd.1, digitList rd.2)
  | 0, _ => by simp [randomizer, firstCodeword]
  | a + 1, t => by
    simp only [randomizer, runFixed_bind, be_randomizer, runFixed_digits, firstCodeword]
    by_cases hv : Codeword.Valid (messageDigest (m := Id) (idπ σ) P root key message
      (base + BitVec.ofNat digestBits t))
    · rw [ite_eq_left hv]
      simp only [(valid_iff _).mpr hv, ↓reduceIte, runFixed_pure, Option.map_some]
    · have hv' : ¬(digitList (messageDigest (m := Id) (idπ σ) P root key message
          (base + BitVec.ofNat digestBits t))).sum = T := fun h ↦ hv ((valid_iff _).mp h)
      simp only [hv', hv, ↓reduceIte]
      exact runFixed_randomizer P root key message base a (t + 1)

end leanXMSS.Spec
