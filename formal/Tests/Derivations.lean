import Tests.Vectors
import Proof.Generic.Definitions

/-!
# The hash calls of the scheme, on fixed inputs

Every hash of the proofs' scheme (`Proof/Generic/Definitions.lean`), over Keccak-f[1600], on
`P = 00 01 … 13`, the seed `S = 80 81 … 9f`, the randomizer's secret `SK.prf = 60 61 … 7f`, the leaf
index `e = 0x89abcdef` and the message `m = a0 a1 … c7`: the keys `P ‖ SK.prf` of `S`, a one-time
key's chain starts, a chain step, a leaf, a surrogate of a pruned key, a node, the randomizer `R0`
and the message digest, with their inputs. An addressed input is `P ‖ A ‖ payload`, the address `A` FIPS 205's compressed one,
`layer (1) ‖ tree (8) ‖ type (1) ‖ key pair (4) ‖ word 2 (4) ‖ word 3 (4)`, big-endian, written
`A(type, key pair, word 2, word 3)`. The expected values are computed outside Lean by
`evm/xmss.py`, its Keccak-256 pycryptodome's and its SHAKE256 Python's `hashlib`.
-/

namespace Tests.Derivations

open leanXMSS leanXMSS.HashSig leanXMSS.Generic

/-- The whole tree, `2^32` leaves: the key of the vectors below. -/
@[reducible] def fullTree : Pruning := ⟨logLifetime, le_rfl⟩

/-- A key pruned to the leaf indices below `2^10`. -/
@[reducible] def pruned10 : Pruning := ⟨10, by decide⟩

attribute [local instance] fullTree

/-- Keccak-f[1600], in `Id`. -/
def keccakF : Model.KeccakState → Id Model.KeccakState := Keccak.keccakF1600

/-- The little-endian number of a list of bytes. -/
def ofBytes (n : ℕ) (bytes : List UInt8) : BitVec n :=
  BitVec.ofNat n (bytes.foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

/-- The bytes of a hash value. -/
def bytes (d : Digest) : List UInt8 := littleEndianBytes 20 d

/-- `P`, bytes `00 01 … 13`. -/
def parameter : PublicParameter := ofBytes _ (ramp 20)

/-- `S`, bytes `80 81 … 9f`. -/
def seed : MasterSeed := ofBytes _ ((ramp 32).map (· + 0x80))

/-- `SK.prf`, bytes `60 61 … 7f`. -/
def prfKey : PrfKey := ofBytes _ ((ramp 32).map (· + 0x60))

/-- `m`, bytes `a0 a1 … c7`. -/
def message : Message := ofBytes _ ((ramp 40).map (· + 0xa0))

/-- `e`, the leaf index `0x89abcdef`: its key-pair field is `89 ab cd ef`. -/
def key : LeafIndex := ⟨0x89abcdef, by decide⟩

def chain : ChainIndex := ⟨3, by decide⟩

/-- A hash value, bytes `20 21 … 33`. -/
def left : Digest := ofBytes _ ((ramp 20).map (· + 0x20))

/-- A hash value, bytes `40 41 … 53`. -/
def right : Digest := ofBytes _ ((ramp 20).map (· + 0x40))

/-- A randomizer, bytes `40 41 … 53`: a randomizer is laid out big-endian. -/
def rightRandomizer : Randomizer := ofBigEndianBytes 20 ((ramp 20).map (· + 0x40))

/-- The hash value whose 20 bytes all equal `i`. -/
def constant (i : ℕ) : Digest := ofBytes _ (List.replicate 20 i.toUInt8)

/-! ## The keys: `SHAKE256("leanXMSS" ‖ 0^4 ‖ BE_32(0) ‖ BE_32(2^32 - 1) ‖ A(9, 0, 0, 0) ‖ S)`, 74
bytes, read to 52 -/

#guard keysInput seed = hex (
  "6c65616e584d53530000000000000000ffffffff00000000000000000009000000000000000000000000" ++
  "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f")

/-- `P ‖ SK.prf` of `S`. -/
def keys : PublicParameter × PrfKey := Id.run (deriveKeys keccakF seed)

#guard bytes keys.1 = hex "059e25c0304ba30b49f4852322b20664943b6aee"

#guard littleEndianBytes 32 keys.2 =
  hex "f65d140aed2cbab3b4ce7a1927063ab6605a059aabc0c502d4e948f0818976d8"

/-! A key pruned to the leaf indices below `2^10` binds its last leaf index, `BE_32(2^10 - 1)`. -/

#guard (letI := pruned10; keysInput seed) = hex (
  "6c65616e584d53530000000000000000000003ff00000000000000000009000000000000000000000000" ++
  "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f")

#guard bytes (letI := pruned10; Id.run (deriveKeys keccakF seed)).1 =
  hex "249b3f5c33cb7304617e77b817102e1ce1ee1322"

#guard littleEndianBytes 32 (letI := pruned10; Id.run (deriveKeys keccakF seed)).2 =
  hex "dea44d72c73a816bb5083bc19d6691181afdc11f53b8c887f837f8bd3bc70b37"

/-! ## The chain starts: `SHAKE256(P ‖ A(5, e, 0, 0) ‖ S)`, 74 bytes, read to 1600 -/

#guard secretsInput parameter key seed =
  ramp 20 ++ hex "0000000000000000000589abcdef0000000000000000" ++ (ramp 32).map (· + 0x80)

/-- The starts of the 80 chains of key `e`. -/
def secrets : ChainIndex → Digest :=
  Id.run (KeyGenerationAndSigning.otsSecrets keccakF parameter key seed)

-- Chains 0, 3 and 79.
#guard bytes (secrets ⟨0, by decide⟩) = hex "6f923e64f55d9d89db801176e2fcbbffb4cb41f9"

#guard bytes (secrets chain) = hex "fdd1b589660589956e71f34361898ffe1f2c4a6d"

#guard bytes (secrets ⟨79, by decide⟩) = hex "2807a55de4ac03fc472e4b958ea284ac9362aebe"

/-! ## A chain step: `P ‖ A(0, e, i, t) ‖ x`, 62 bytes

Step `t = 1` of chain `i = 3` from `x = 20 21 … 33`. -/

#guard thInput parameter (hashDomainFields (.chain key chain ⟨1, by decide⟩)) (littleEndianBytes 20 left) =
  ramp 20 ++ hex "0000000000000000000089abcdef0000000300000001" ++ (ramp 20).map (· + 0x20)

#guard bytes (Id.run (Verification.chainWalk keccakF parameter key chain 1 1 left)) =
  hex "2f01d463af47c700d95e1f4be4e19c5e50b3a7fe"

-- The three steps from position 0 to the chain's end.
#guard bytes (Id.run (Verification.chainWalk keccakF parameter key chain 0 3 left)) =
  hex "abf8317a1acf20bd487d3407cac70d370dc5344a"

/-! ## A leaf: `P ‖ A(1, e, 0, 0) ‖ 00^20 ‖ 01^20 ‖ … ‖ 4f^20`, 1642 bytes -/

#guard thInput parameter (hashDomainFields (.leaf key)) (digestsPayload fun c : ChainIndex ↦ constant c.val) =
  ramp 20 ++ hex "0000000000000000000189abcdef0000000000000000" ++
    (List.range 80).flatMap fun i ↦ List.replicate 20 i.toUInt8

#guard bytes (Id.run (Verification.leafHash keccakF parameter key fun c ↦ constant c.val)) =
  hex "22c4a77d8beb23313c1f2b6f686dddc198adb96c"

/-! ## A surrogate: `SHAKE256(P ‖ A(8, 0, z, 1) ‖ S)`, 74 bytes, read to 20

Node `1` of level `z = 12`, for a key pruned below that level. -/

#guard surrogateInput parameter 12 seed =
  ramp 20 ++ hex "00000000000000000008000000000000000c00000001" ++ (ramp 32).map (· + 0x80)

#guard bytes (Id.run (KeyGenerationAndSigning.surrogate keccakF parameter seed 12)) =
  hex "d6476f8642948a56c44fa5b0ba9250a8f5506e3a"

/-! ## A node: `P ‖ A(2, 0, z, j) ‖ left ‖ right`, 82 bytes

Node `j = 5` of level `z = 3`, from `left = 20 21 … 33` and `right = 40 41 … 53`. -/

#guard thInput parameter (hashDomainFields (.node 3 5)) (HashSig.OverPermutation.nodePayload left right) =
  ramp 20 ++ hex "00000000000000000002000000000000000300000005" ++
    (ramp 20).map (· + 0x20) ++ (ramp 20).map (· + 0x40)

#guard bytes (Id.run (Verification.tweakableHash keccakF parameter (.node 3 5)
    (HashSig.OverPermutation.nodePayload left right))) =
  hex "f6a46e3f2cbd8596b18d76032896e8ba9a15524c"

/-! ## The randomizer `R0`: the first 20 bytes of `H(SK.prf ‖ P ‖ M' ‖ BE_32(e))`, 116 bytes, read
big-endian; `M' = 00 12 ‖ "leanXMSS:160-v1" ‖ 00 00 00 ‖ m` -/

#guard frame = hex "00126c65616e584d53533a3136302d7631000000"

#guard randomizerInput prfKey parameter message key =
  (ramp 32).map (· + 0x60) ++ ramp 20 ++ frame ++ (ramp 40).map (· + 0xa0) ++ hex "89abcdef"

/-- `R0`. -/
def randomizerBase : Randomizer :=
  Id.run (KeyGenerationAndSigning.randomizerBaseOf keccakF prfKey parameter message key)

#guard bigEndianBytes 20 randomizerBase = hex "7f9fb0a94c1d6d60eeaf2aa0f56f9a82057405d9"

/-! ## The message digest: the first 20 bytes of `H(R ‖ P ‖ root ‖ M' ‖ BE_32(e))`, 124 bytes

Under the root `left = 20 21 … 33`. -/

#guard digestInput rightRandomizer parameter left message key =
  (ramp 20).map (· + 0x40) ++ ramp 20 ++ (ramp 20).map (· + 0x20) ++ frame ++
    (ramp 40).map (· + 0xa0) ++ hex "89abcdef"

/-- The digest at `R = 40 41 … 53`. -/
def digest : Digest := Id.run (Verification.messageDigest keccakF parameter left key message rightRandomizer)

#guard bytes digest = hex "42219ffadbd0b88ec45b5758dec7489a24692298"

-- The 80 digits, two bits each, most significant first. Their sum is 117, not the target 160: `R`
-- does not make the digest a codeword.
def digits (d : Digest) : List ℕ := List.ofFn fun i : ChainIndex ↦ (digestDigits d i).val

#guard digits digest =
  [1, 0, 0, 2, 0, 2, 0, 1, 2, 1, 3, 3, 3, 3, 2, 2, 3, 1, 2, 3, 3, 1, 0, 0, 2, 3, 2, 0, 2, 0, 3, 2,
   3, 0, 1, 0, 1, 1, 2, 3, 1, 1, 1, 3, 1, 1, 2, 0, 3, 1, 3, 2, 3, 0, 1, 3, 1, 0, 2, 0, 2, 1, 2, 2,
   0, 2, 1, 0, 1, 2, 2, 1, 0, 2, 0, 2, 2, 1, 2, 0]

#guard (digits digest).sum = 117 ∧ (Codeword.decode digest).isNone

-- The signer's randomizer: `R0 + c` for the least `c`, here `204166`, whose digest is a codeword.
def randomizer : Randomizer := randomizerBase + 204166

#guard bigEndianBytes 20 randomizer = hex "7f9fb0a94c1d6d60eeaf2aa0f56f9a820577235f"

/-- The codeword. -/
def codeword : Digest :=
  Id.run (Verification.messageDigest keccakF parameter left key message randomizer)

#guard bytes codeword = hex "36ffdafb82eef61ffe736e561f7d7bfc9aa63eb2"

#guard (digits codeword).sum = 160 ∧ (Codeword.decode codeword).isSome

end Tests.Derivations
