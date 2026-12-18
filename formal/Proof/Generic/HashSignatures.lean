module

public import Proof.Transfer.SufCma
public import Scheme.Shake

/-!
# Hash values, serialization and the generic combinators

The sizes and types of leanXMSS's proof form; its byte orders, its tweakable hash's input and
truncation (`hasherInput`, `truncateHash`); what a SHAKE256 call reads (`XofRead`); and, over a
permutation `π` in any monad (namespace `leanXMSS.HashSig.OverPermutation`), the two hashes, Keccak-256
(`keccakHash`) and SHAKE256 (`xofHash`), the hash chains and Merkle paths (`walkChain`, `foldPath`) and
Merkle trees (`buildTree`).

A hash value is 20 bytes, laid out unpadded in hash inputs, as in `Scheme/Spec.lean`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace leanXMSS.HashSig

/-! ## The sizes and types -/

/-- `n`: a digest's bits (`160`, `20` bytes). -/
def digestBits : Nat := 160
/-- `w`: the bits of a Winternitz digit (`2`). -/
def winternitzBits : Nat := 2
def chainLength : Nat := 2 ^ winternitzBits
/-- The key's secret seed `S`, `256` bits. -/
abbrev MasterSeed := BitVec 256
/-- A digest: a tweakable hash's output, `n` bits (a chain value, a Merkle node, a root). -/
abbrev Digest := BitVec digestBits
/-- The hash `H`'s output, `256` bits, before truncation to a digest. -/
abbrev HashOutput := BitVec 256
/-- A message, `320` bits (`40` bytes). -/
abbrev Message := BitVec 320
/-- The public parameter `P`, `160` bits, the prefix of every addressed hash call. -/
abbrev PublicParameter := BitVec digestBits
/-- A randomizer, laid out big-endian: the signer counts up from `R0`. -/
abbrev Randomizer := Digest
/-- `SK.prf`, the randomizer's secret, `256` bits. -/
abbrev PrfKey := BitVec 256
/-- A Winternitz digit: a position on a hash chain. -/
abbrev WinternitzDigit := Fin chainLength
/-- A step along a chain, from position `t` to `t + 1`: `0` to `chainLength - 2`. -/
abbrev ChainStep := Fin (chainLength - 1)
abbrev HashInput := List UInt8

/-! ## What a SHAKE256 call reads -/

/-- The bytes of the longest SHAKE256 read, a one-time key's `80` chain starts: `1600`. -/
def xofBytes : Nat := 20 * 80

/-- An answer of SHAKE256 as a random oracle: `xofBytes` bytes, byte `i` its bits `8 i .. 8 i + 7`. -/
abbrev XofOutput := BitVec (8 * xofBytes)

/-- What a SHAKE256 call is read to: `P` and `SK.prf`, the chain starts of a one-time key, or a
surrogate. -/
inductive XofRead where
  | keys
  | chains
  | surrogate
deriving DecidableEq

/-- The bytes read: `20 + 32`, `20 · 80` and `20`. -/
def XofRead.bytes : XofRead → Nat
  | .keys => 52
  | .chains => xofBytes
  | .surrogate => 20

theorem XofRead.bytes_le (read : XofRead) : read.bytes ≤ xofBytes := by
  cases read <;> simp [XofRead.bytes, xofBytes]

/-- What a call reads of a SHAKE256 answer: its first `read.bytes` bytes, the others zeroed. -/
def xofPrefix (read : XofRead) (output : XofOutput) : XofOutput :=
  BitVec.ofNat (8 * xofBytes) (output.toNat % 2 ^ (8 * read.bytes))

/-- `Truncate_20`: keep the first 20 bytes of a hash output, the low 160 bits of the
little-endian bit vector. -/
def truncateHash (output : HashOutput) : Digest :=
  output.extractLsb' 0 digestBits

/-- leanXMSS's public key: its root and its parameter `P`, as bytes `P || root`. -/
structure PublicKey where
  /-- The Merkle root over the key's one-time public keys. -/
  root : Digest
  parameter : PublicParameter
deriving DecidableEq

/-! ## Byte orders -/

/-- `LE_{8 byteCount}(value)`: the `byteCount` bytes of `value`, least significant first. -/
def littleEndianBytes (byteCount : Nat) (value : BitVec (8 * byteCount)) : List UInt8 :=
  List.ofFn fun index : Fin byteCount =>
    UInt8.ofBitVec (value.extractLsb' (8 * index.val) 8)

/-- `BE_{8 byteCount}(value)`: the `byteCount` bytes of `value`, most significant first. -/
def bigEndianBytes (byteCount : Nat) (value : BitVec (8 * byteCount)) : List UInt8 :=
  List.ofFn fun index : Fin byteCount =>
    UInt8.ofBitVec (value.extractLsb' (8 * (byteCount - 1 - index.val)) 8)

/-- The bytes as a little-endian number: byte `i` is bits `8 i .. 8 i + 7`. -/
def ofLittleEndianBytes (byteCount : Nat) (bytes : List UInt8) : BitVec (8 * byteCount) :=
  BitVec.ofNat (8 * byteCount) (bytes.foldr (fun byte acc ↦ byte.toNat + 256 * acc) 0)

/-- The bytes as a big-endian number: the first byte most significant. -/
def ofBigEndianBytes (byteCount : Nat) (bytes : List UInt8) : BitVec (8 * byteCount) :=
  BitVec.ofNat (8 * byteCount) (bytes.foldl (fun acc byte ↦ 256 * acc + byte.toNat) 0)

/-- `P || root`, 40 bytes. -/
def PublicKey.toBytes (publicKey : PublicKey) : List UInt8 :=
  littleEndianBytes 20 publicKey.parameter ++ littleEndianBytes 20 publicKey.root

/-- `d_0 || ... || d_{n-1}`, 20 bytes each: a one-time key's chain ends, which its leaf hashes. -/
def digestsPayload {n : Nat} (digests : Fin n → Digest) : HashInput :=
  (List.ofFn digests).flatMap (littleEndianBytes 20)

/-- Digit `i` of a digest, as FIPS 205's `base_2b` reads it: the two bits of byte `i / 4` at
`6 - 2 (i % 4)`, each byte's most significant digit first; how far a WOTS+C signature opens chain
`i`. -/
def digestDigits {n : Nat} (digest : Digest) (i : Fin n) : WinternitzDigit :=
  (digest.extractLsb' (8 * (i.val / 4) + 6 - 2 * (i.val % 4)) winternitzBits).toFin

def digitSum {n : Nat} (word : Fin n → WinternitzDigit) : Nat := ∑ i, (word i).val

/- A test of a digit sum is decided by the sum, which the elaborator must not evaluate when it
compiles a match on a decoded digest (80 digits exceed its recursion depth). -/
attribute [irreducible] digitSum

/-- `prefix || address || payload`: the input of the tweakable hash
`Truncate_20(H(P || A || payload))`, `P` the public parameter. -/
def hasherInput (hashPrefix : PublicParameter) (address payload : HashInput) : HashInput :=
  littleEndianBytes 20 hashPrefix ++ address ++ payload

/-- Bytes `20 i .. 20 i + 19` of a SHAKE256 answer: the start of chain `i`. -/
def secretOf (i : Nat) (output : XofOutput) : Digest :=
  output.extractLsb' (digestBits * i) digestBits

/-- How the bytes read from SHAKE256 are read: as a little-endian number. -/
def xofReading (bytes : List UInt8) : XofOutput :=
  BitVec.ofNat (8 * xofBytes) (bytes.foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

noncomputable def sampleMasterSeed : ProbComp MasterSeed :=
  letI := SampleableType.ofFintype MasterSeed
  $ᵗ MasterSeed

namespace OverPermutation

open leanXMSS.Model (KeccakState)
open leanXMSS.Keccak (digestBytes keccak256With shake256With)

/-! ## Chains, Merkle paths and trees, and the two hashes, over a permutation `π` -/

/-- Run the `n` computations in index order and collect their results. Index `i` reads the first
result or the rest's at `i - 1` directly, as `Fin.cases` would, whose compiled form evaluates
every index below `i`. -/
def sequenceFin {m : Type → Type} [Monad m] {α : Type} {n : Nat}
    (computation : Fin n → m α) : m (Fin n → α) :=
  match n with
  | 0 => pure Fin.elim0
  | n + 1 => do
      let head ← computation 0
      let tail ← sequenceFin fun index : Fin n => computation index.succ
      return fun i => if h : i.val = 0 then head else tail ⟨i.val - 1, by omega⟩

/-- `steps` steps of a hash chain from position `start`: the step leaving position
`t < stepFunctionCount` is `step t`, and a walk past position `stepFunctionCount` gives `0`. -/
def walkChain {m : Type → Type} [Monad m] {stepFunctionCount : Nat}
    (step : Fin stepFunctionCount → Digest → m Digest) :
    Nat → Nat → Digest → m Digest
  | _, 0, value => pure value
  | start, steps + 1, value => do
      let previous ← walkChain step start steps value
      if h : start + steps < stepFunctionCount then step ⟨start + steps, h⟩ previous else pure 0

/-- `left || right`, 40 bytes. -/
def nodePayload (left right : Digest) : HashInput :=
  littleEndianBytes 20 left ++ littleEndianBytes 20 right

/-- Fold the leaf at index `leafIndex` and its path, the sibling at level `l` being
`siblingAtLevel l`, up `levels` levels: the node at level `l + 1` is
`node l (leafIndex / 2^(l + 1))` of its children in index order. -/
def foldPath {m : Type → Type} [Monad m] (node : Nat → Nat → HashInput → m Digest)
    (leafIndex : Nat) (siblingAtLevel : Nat → Digest) : Nat → Digest → m Digest
  | 0, value => pure value
  | l + 1, value => do
      let current ← foldPath node leafIndex siblingAtLevel l value
      node l (leafIndex / 2 ^ (l + 1))
        (if leafIndex.testBit l then nodePayload (siblingAtLevel l) current
          else nodePayload current (siblingAtLevel l))

/-- Node `index` at level `level` of the Merkle tree over the leaves `leaf i`, pruned to the leaves
below `2^kept`: node `1` of a level `z ≥ kept` is `surrogate z`, and otherwise the node at level
`l + 1` is `node l index` of its two children. From the root, the tree reaches the nodes above the
leaves below `2^kept` and, at each level `z` from `kept` up, node `0` and the surrogate at `1`;
with `kept` the height of the root, it is the whole tree. -/
def buildTree {m : Type → Type} [Monad m] (kept : Nat) (surrogate : Nat → m Digest)
    (leaf : Nat → m Digest) (node : Nat → Nat → HashInput → m Digest) : Nat → Nat → m Digest
  | 0, index => if kept = 0 ∧ index = 1 then surrogate 0 else leaf index
  | l + 1, index =>
      if kept ≤ l + 1 ∧ index = 1 then surrogate (l + 1) else do
        let left ← buildTree kept surrogate leaf node l (2 * index)
        let right ← buildTree kept surrogate leaf node l (2 * index + 1)
        node l index (nodePayload left right)

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The hash `H`**: Keccak-256 over the permutation `π` (`keccak256With`), its digest's 32 bytes
(`digestBytes`) read as a little-endian number. -/
def keccakHash (input : HashInput) : m HashOutput :=
  (fun digest ↦ BitVec.ofNat 256 ((digestBytes digest).foldr (fun b acc ↦ b.toNat + 256 * acc) 0))
    <$> keccak256With π input

/-- **SHAKE256** over the permutation `π` (`shake256With`), read to `read.bytes` bytes, the bytes
read as a little-endian number (`xofReading`). -/
def xofHash (input : HashInput) (read : XofRead) : m XofOutput :=
  (fun bytes ↦ xofReading bytes.toList) <$> shake256With π input read.bytes

end OverPermutation

end leanXMSS.HashSig

end
