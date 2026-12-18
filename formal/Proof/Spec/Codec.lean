module

public import Proof.Spec.Bytes
public import Proof.Spec.LiftSpec
public import Proof.Spec.LiftRpm
public import Proof.Spec.Lists

@[expose] public section

/-!
# The byte encoding

The codec between the proofs' values (`Proof/Generic/Definitions.lean`) and the spec's bytes
(`Scheme/Spec.lean`): seeds, messages, leaf indices, hash values, public keys and signatures; and the
spec's addresses (`adrs`) as the proofs' (`addressBytes`), so that a hash of the spec under a fixed
permutation is the encoding of the proofs' hash (`runFixed_th_enc`), and SHAKE256's bytes as the
proofs' reading of them (`xofHash_id`, `encDigest_secretOf`).
-/

open OracleComp OracleSpec

namespace leanXMSS.Spec

open Model HashSig HashSig.OverPermutation Generic Generic.Verification Generic.KeyGenerationAndSigning

/-! ## Encoders and decoders -/

/-- A hash value as its 20 bytes. -/
def encDigest (d : Digest) : Bytes := le N d.toNat

/-- 20 bytes as a hash value. -/
def decDigest (l : Bytes) : Digest := ofBytes 20 l

/-- A public key as `P ‖ root`. -/
def encPublicKey (pk : PublicKey) : Bytes := encDigest pk.parameter ++ encDigest pk.root

/-- A 32-byte seed as the proofs' seed. -/
def decSeed (s : Vector UInt8 32) : MasterSeed := ofBytes 32 s.toList

/-- A 40-byte message as the proofs' message. -/
def decMessage (m : Vector UInt8 MSG_LEN) : Message := ofBytes 40 m.toList

/-- The proofs' message as its 40 bytes. -/
def encMessage (m : Message) : Bytes := le 40 m.toNat

/-- The pruning of `scheme b`: the proofs' key signs at the leaf indices below `2^b`. -/
@[reducible] def pruning (b : Fin (H + 1)) : Pruning := ⟨b.val, Nat.le_of_lt_succ b.isLt⟩

/-- A leaf index below `2^b` as the proofs' leaf index. -/
def decIndex {b : Fin (H + 1)} (e : Fin (2 ^ b.val)) : LeafIndex :=
  ⟨e.val, lt_of_lt_of_le e.isLt (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt_succ b.isLt))⟩

/-- A randomizer as its 20 bytes, big-endian. -/
def encRandomizer (r : Randomizer) : Bytes := be N r.toNat

/-- 20 bytes as a randomizer, big-endian. -/
def decRandomizer (l : Bytes) : Randomizer := BitVec.ofNat digestBits (toNat l)

/-- A signature as its 2,264 bytes: the leaf index, the randomizer, the chain values, the path. -/
def encSignature (s : Generic.Signature) : Bytes :=
  be 4 s.leafIndex.val ++ encRandomizer s.randomizer ++ (List.ofFn s.chainValues).flatMap encDigest ++
    (List.ofFn s.authenticationPath).flatMap encDigest

/-- Bytes as a signature: the inverse of `encSignature` on the 2,264-byte strings. -/
def decSignature (b : Bytes) : Generic.Signature where
  leafIndex := ⟨toNat (b.take 4) % 2 ^ 32, Nat.mod_lt _ (by decide)⟩
  randomizer := decRandomizer ((b.drop 4).take N)
  chainValues i := decDigest ((chunks ((b.drop (4 + N)).take (V * N)) N).getD i.val [])
  authenticationPath z := decDigest ((chunks (b.drop (4 + N + V * N)) N).getD z.val [])

/-! ## Hash values -/

theorem encDigest_length (d : Digest) : (encDigest d).length = N := le_length _ _

theorem encDigest_eq (d : Digest) : encDigest d = littleEndianBytes 20 d :=
  (littleEndianBytes_eq 20 d).symm

theorem encDigest_injective : Function.Injective encDigest := fun _ _ h ↦ le_toNat_inj h

theorem encDigest_decDigest {l : Bytes} (h : l.length = N) : encDigest (decDigest l) = l :=
  le_ofBytes h

theorem decDigest_encDigest (d : Digest) : decDigest (encDigest d) = d := ofBytes_le 20 d

theorem encMessage_eq (m : Message) : encMessage m = littleEndianBytes 40 m :=
  (littleEndianBytes_eq 40 m).symm

theorem encMessage_decMessage (m : Vector UInt8 MSG_LEN) : encMessage (decMessage m) = m.toList :=
  le_ofBytes (by rw [Vector.length_toList]; rfl)

theorem encRandomizer_eq (r : Randomizer) : encRandomizer r = bigEndianBytes 20 r :=
  (bigEndianBytes_eq 20 r).symm

theorem encRandomizer_length (r : Randomizer) : (encRandomizer r).length = N := be_length _ _

theorem encRandomizer_decRandomizer {l : Bytes} (h : l.length = N) :
    encRandomizer (decRandomizer l) = l := by
  rw [encRandomizer, decRandomizer, BitVec.toNat_ofNat, show (2 : ℕ) ^ digestBits = 256 ^ N by decide,
    be_mod, ← h, be_toNat]

theorem le_zero_eq (n : ℕ) : le n 0 = List.replicate n 0 := by
  simp [le, List.map_const']

theorem be_ofNat_eq (n x : ℕ) : bigEndianBytes n (BitVec.ofNat (8 * n) x) = be n x := by
  rw [bigEndianBytes_eq, BitVec.toNat_ofNat, pow256, be_mod]

/-- The spec's address is the proofs'. -/
theorem adrs_eq (typ keypair word2 word3 : ℕ) :
    adrs typ keypair word2 word3 = addressBytes (addressFields typ keypair word2 word3) := by
  simp only [adrs, addressBytes, addressFields]
  rw [show (0 : BitVec (8 * 1)) = BitVec.ofNat (8 * 1) 0 from rfl,
    show (0 : BitVec (8 * 8)) = BitVec.ofNat (8 * 8) 0 from rfl,
    be_ofNat_eq, be_ofNat_eq, show BitVec.ofNat 8 typ = BitVec.ofNat (8 * 1) typ from rfl, be_ofNat_eq,
    show BitVec.ofNat 32 keypair = BitVec.ofNat (8 * 4) keypair from rfl, be_ofNat_eq,
    show BitVec.ofNat 32 word2 = BitVec.ofNat (8 * 4) word2 from rfl, be_ofNat_eq,
    show BitVec.ofNat 32 word3 = BitVec.ofNat (8 * 4) word3 from rfl, be_ofNat_eq]

/-! ## The hash -/

theorem digestBytes_length (d : Keccak.Digest256) : (Keccak.digestBytes d).length = 32 := by
  simp [Keccak.digestBytes, Keccak.wordBytes, List.length_flatMap]

/-- The proofs' hash `H` read as the spec's 32 bytes. -/
theorem le_keccakHash (σ : Equiv.Perm KeccakState) (input : HashInput) :
    le 32 (keccakHash (m := Id) (idπ σ) input).toNat =
      runFixed σ (keccak256 input) := by
  simp only [keccakHash, keccak256, runFixed_map, runFixed_keccak256With, id_map]
  rw [BitVec.toNat_ofNat, show (2 : ℕ) ^ 256 = 256 ^ 32 by norm_num, le_mod]
  exact le_ofLe_of_length (digestBytes_length _)

theorem encDigest_truncateHash (output : HashOutput) :
    encDigest (truncateHash output) = (le 32 output.toNat).take N := by
  rw [take_le (by decide : N ≤ 32)]
  simp only [encDigest, truncateHash, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rw [show (2 : ℕ) ^ digestBits = 256 ^ N by decide, le_mod]

/-- The spec's hash under a fixed permutation is the encoding of the proofs'. -/
theorem runFixed_th_enc (σ : Equiv.Perm KeccakState) (P : PublicParameter) (fields : AddressFields)
    (payload : HashInput) :
    runFixed σ (th (encDigest P) (addressBytes fields) payload) =
      encDigest (Generic.th (m := Id) (idπ σ) P fields payload) := by
  simp only [th, runFixed_map, Generic.th, thInput, hasherInput, id_bind, id_pure, encDigest_eq]
  rw [← le_keccakHash]
  exact (encDigest_truncateHash _).symm.trans (encDigest_eq _)

/-! ## SHAKE256 -/

theorem shake256_length (σ : Equiv.Perm KeccakState) (data : Bytes) (length : ℕ) :
    (runFixed σ (shake256 data length)).length = length := by
  simp [shake256]

/-- The proofs' SHAKE256 in `Id` reads the spec's bytes. -/
theorem xofHash_id (σ : Equiv.Perm KeccakState) (input : HashInput) (read : XofRead) :
    xofHash (m := Id) (idπ σ) input read = xofReading (runFixed σ (shake256 input read.bytes)) := by
  simp only [xofHash, shake256, runFixed_map, runFixed_shake256With, id_map]

theorem xofReading_toNat {l : Bytes} (h : l.length ≤ xofBytes) : (xofReading l).toNat = ofLe l := by
  rw [xofReading, BitVec.toNat_ofNat, pow256]
  exact Nat.mod_eq_of_lt ((ofLe_lt l).trans_le (Nat.pow_le_pow_right (by decide) h))

/-- Bytes `20 i .. 20 i + 19` of a SHAKE256 output, read, are chunk `i`. -/
theorem encDigest_secretOf {c : ℕ} {l : Bytes} (hl : l.length = c * N) (hc : c * N ≤ xofBytes)
    {i : ℕ} (hi : i < c) : encDigest (secretOf i (xofReading l)) = (chunks l N).getD i [] := by
  rw [chunks, toChunks_mul N (by decide) c l hl, getD_eq_getElem' (by simpa using hi)]
  simp only [List.getElem_map, List.getElem_range]
  have hlen : ((l.drop (i * N)).take N).length = N := by
    rw [List.length_take, List.length_drop, hl]
    have : (i + 1) * N ≤ c * N := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at this
    omega
  rw [encDigest, secretOf, BitVec.extractLsb'_toNat, xofReading_toNat (hl ▸ hc),
    Nat.shiftRight_eq_div_pow, show (2 : ℕ) ^ digestBits = 256 ^ N by decide,
    show (2 : ℕ) ^ (digestBits * i) = 256 ^ (i * N) by
      rw [show digestBits * i = 8 * (i * N) by simp only [digestBits, N]; ring, pow256],
    ← ofLe_drop, ← ofLe_take, le_ofLe_of_length hlen]

/-- `P`, read, is the first 20 bytes of the keys' derivation. -/
theorem encDigest_keyParameter {l : Bytes} (hl : l.length = 52) :
    encDigest (keyParameter (xofReading l)) = l.take N := by
  rw [encDigest, keyParameter, BitVec.extractLsb'_toNat, xofReading_toNat (by rw [hl]; decide),
    Nat.shiftRight_zero, show (2 : ℕ) ^ digestBits = 256 ^ N by decide, ← ofLe_take,
    le_ofLe_of_length (by rw [List.length_take, hl]; decide)]

/-- `SK.prf`, read, is the last 32 bytes of the keys' derivation. -/
theorem le_keyPrf {l : Bytes} (hl : l.length = 52) :
    le 32 (keyPrf (xofReading l)).toNat = l.drop N := by
  rw [keyPrf, BitVec.extractLsb'_toNat, xofReading_toNat (by rw [hl]; decide),
    Nat.shiftRight_eq_div_pow, show (2 : ℕ) ^ 256 = 256 ^ 32 by norm_num,
    show (2 : ℕ) ^ digestBits = 256 ^ N by decide, le_mod, ← ofLe_drop,
    le_ofLe_of_length (by rw [List.length_drop, hl]; decide)]

end leanXMSS.Spec
