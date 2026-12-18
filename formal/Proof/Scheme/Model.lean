module

public import Proof.ScanSigner.Reach

section

@[expose] public section

/-!
# The leanXMSS model

The scheme of `Proof/Generic/Definitions.lean` with precomputed keys: one Merkle tree of height 32 over
the `2^32` one-time keys. Every hash input is byte for byte the one of `leanXMSS.Generic` (and of
`Scheme/Spec.lean`): 20-byte values, unpadded; an addressed input `P || A || payload` with FIPS 205's
22-byte address, the message digest's `R || P || root || F || m || BE_32(idx)`.
-/

open OracleComp OracleSpec ENNReal

namespace leanXMSS.Security

/-! ## The instance: parameters, types, and hash-input layout -/

def digestBits : Nat := 160
/-- The bits of the random oracle's answer: the longest SHAKE256 read, `1600` bytes. Keccak-256's
answer is its low `256` bits. -/
def hashOutputBits : Nat := 12800
/-- The bits of a hash output above its digest, which the scheme never reads. -/
def residualBits : Nat := 12640

/- The widths of an oracle answer stay symbolic: the elaborator must never evaluate `2 ^ 12800`. -/
attribute [irreducible] hashOutputBits residualBits
def messageBits : Nat := 320
def publicParameterBits : Nat := 160
def randomnessBits : Nat := 160
/-- Encoding attempts per signature, `A_max`. -/
def signingAttemptLimit : Nat := 2 ^ 32
/-- The height `h` of the tree. -/
def treeHeight : Nat := 32
/-- Leaf indices `idx < 2^32`, the one-time keys. -/
def lifetime : Nat := 2 ^ treeHeight
def winternitzBits : Nat := 2
def chainLength : Nat := 2 ^ winternitzBits
def numChains : Nat := 80
def targetSum : Nat := 160

abbrev MasterSeed := BitVec 256

abbrev Digest := BitVec digestBits
/-- A hash output's bits above its digest. -/
abbrev Residual := BitVec residualBits
abbrev HashOutput := BitVec hashOutputBits
abbrev Message := BitVec messageBits
abbrev PublicParameter := BitVec publicParameterBits
abbrev Randomness := BitVec randomnessBits
/-- `idx < 2^32`, a one-time key. -/
abbrev LeafIndex := Fin lifetime
abbrev ChainIndex := Fin numChains
abbrev Digit := Fin chainLength
/-- A chain step; the address carries the step and the chain. -/
abbrev ChainStep := Fin (chainLength - 1)
/-- A level of the stored tree, `0` the leaves and `h` the root. -/
abbrev MerkleHeight := Fin (treeHeight + 1)
/-- A level of the authentication path, below the root; the tweak carries `level + 1`. -/
abbrev MerkleLevel := Fin treeHeight
/-- A node within a level. Level `ℓ` only uses the values below `2^(h - ℓ)`. -/
abbrev MerkleNode := Fin lifetime
abbrev Encoding := ChainIndex → Digit
abbrev HashInput := List UInt8

/-- Keep the first 160 output bits (20 bytes), the low bits of the little-endian bit vector. -/
def truncateHash (output : HashOutput) : Digest :=
  output.extractLsb' 0 digestBits

/-- The public key: its root and its parameter `P`, as bytes `P ‖ root` (`Spec.encPublicKey`). -/
structure PublicKey where
  root : Digest
  parameter : PublicParameter

/-- The public parameter and the root, cached chain starts, chain values and tree nodes. -/
structure SecretKey where
  parameter : PublicParameter
  root : Digest
  chainStart : LeafIndex → ChainIndex → Digest
  chainValue : LeafIndex → ChainIndex → Digit → Digest
  treeValue : MerkleHeight → MerkleNode → Digest

/-- The randomizer, the chain values and the path. The leaf index travels with the request and the
forgery. -/
structure Signature where
  randomness : Randomness
  chainValue : ChainIndex → Digest
  authPath : Fin treeHeight → Digest
deriving DecidableEq

/-- Serialize a bit vector into a fixed number of bytes, least significant byte first. -/
def bytesLE (byteCount : Nat) (value : BitVec (8 * byteCount)) : List UInt8 :=
  List.ofFn fun index : Fin byteCount =>
    UInt8.ofBitVec (value.extractLsb' (8 * index.val) 8)

/-- Serialize a bit vector into a fixed number of bytes, most significant byte first. -/
def bytesBE (byteCount : Nat) (value : BitVec (8 * byteCount)) : List UInt8 :=
  List.ofFn fun index : Fin byteCount =>
    UInt8.ofBitVec (value.extractLsb' (8 * (byteCount - 1 - index.val)) 8)

/-- The address of a hash call, FIPS 205's compressed address at layer and tree `0`: its type, its
key pair and two words. -/
structure TweakFields where
  type : BitVec 8
  keyPair : BitVec 32
  word2 : BitVec 32
  word3 : BitVec 32

/-- The 22 address bytes `0^8 || 0^64 || type || keyPair || word2 || word3`, big-endian. -/
def fieldBytes (fields : TweakFields) : List UInt8 :=
  bytesBE 1 0 ++ bytesBE 8 0 ++ bytesBE 1 fields.type ++ bytesBE 4 fields.keyPair ++
    bytesBE 4 fields.word2 ++ bytesBE 4 fields.word3

/-- Convert the four integer fields to their fixed widths. -/
def tweakFields (type keyPair word2 word3 : Nat) : TweakFields :=
  ⟨BitVec.ofNat 8 type, BitVec.ofNat 32 keyPair, BitVec.ofNat 32 word2, BitVec.ofNat 32 word3⟩

/-- The verification's addressed hash domains, FIPS 205's types `0` (a chain step), `1` (a leaf)
and `2` (a tree node). -/
inductive HashDomain where
  | chain (leafIndex : LeafIndex) (chain : ChainIndex) (step : ChainStep)
  | leaf (leafIndex : LeafIndex)
  | merkle (level : MerkleLevel) (node : MerkleNode)
deriving DecidableEq

/-- Serialize a typed hash domain into the fields of an address. -/
def hashDomainFields : HashDomain → TweakFields
  | .chain leafIndex chain step => tweakFields 0 leafIndex chain step
  | .leaf leafIndex => tweakFields 1 leafIndex 0 0
  | .merkle level node => tweakFields 2 0 (level.val + 1) node

/-- The exact 22 address bytes of a hash domain. -/
def tweakBytes (domain : HashDomain) : List UInt8 :=
  fieldBytes (hashDomainFields domain)

/-- The byte that tags a Keccak-256 input in the one random oracle that answers both hashes;
SHAKE256's inputs carry the byte `1`. -/
def keccakTag : HashInput := [0]

/-- The random-oracle input of every tweakable hash call: `P || A || payload`, tagged. -/
def tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    (message : HashInput) : HashInput :=
  keccakTag ++ bytesLE 20 parameter ++ tweakBytes domain ++ message

/-! ### The target-sum code

`v = 80` digits of `w = 2` bits, all `2v = 160` bits of the digest; the code is the words of digit sum `T = 160`. -/

namespace TargetSum

/-- The digit sum of a word. -/
def sum (x : Encoding) : Nat := ∑ i, (x i).val

/-- Membership in the code `C`: digit sum `T`. -/
def Valid (x : Encoding) : Prop := sum x = targetSum

instance : DecidablePred Valid :=
  fun x => inferInstanceAs (Decidable (sum x = targetSum))

/-- Offset of a two-bit digit, FIPS 205's `base_2b`: digit `i` is bits `6 - 2 (i mod 4)` and
`7 - 2 (i mod 4)` of byte `⌊i / 4⌋`. -/
def digitOffset (i : ChainIndex) : Nat := 8 * (i.val / 4) + 6 - 2 * (i.val % 4)

/-- `x_i`, the two bits of the digest at the digit's offset. -/
def digestEncoding (digest : Digest) : Encoding :=
  fun i => (digest.extractLsb' (digitOffset i) winternitzBits).toFin

/-- A digest is a codeword when its `v` digits sum to `T`. -/
def decodeDigest (digest : Digest) : Option Encoding :=
  if Valid (digestEncoding digest) then some (digestEncoding digest) else none

/- A test of `Valid` on a digest's digits is decided by their sum, which the elaborator must not
evaluate when it reduces a decoding. -/
attribute [irreducible] sum

end TargetSum

/-! ## The algorithms

`Concrete` contains the hash and verification routines; `Seeded` contains key generation and signing. Hashing routines work in any monad with access to `HashSpec`. The experiment samples the master seed and charges every hash call, including repeated calls. Out-of-range branches only make the definitions total; honest algorithms never reach them. -/

/-- A hash query takes an arbitrary byte string and returns 32 bytes. -/
abbrev HashSpec := HashInput →ₒ HashOutput

/-- Private uniform sampling and the shared hash oracle. Only hash calls count toward the query budget. -/
abbrev OracleWorld := unifSpec + HashSpec

/-- Enter a query log into a cache, in order. -/
def extendHashCacheWithLog (initialCache : QueryCache HashSpec) :
    QueryLog HashSpec → QueryCache HashSpec
  | [] => initialCache
  | ⟨input, output⟩ :: tail =>
      extendHashCacheWithLog (initialCache.cacheQuery input output) tail

/-- The cache a query log records. -/
def hashCacheOfLog (log : QueryLog HashSpec) : QueryCache HashSpec :=
  extendHashCacheWithLog ∅ log

namespace Concrete

/-- The signed context: the 18 bytes `leanXMSS:160-v1` followed by 3 zero bytes. -/
def encodingContext : HashInput :=
  [0x6c, 0x65, 0x61, 0x6e, 0x58, 0x4d, 0x53, 0x53, 0x3a, 0x31, 0x36, 0x30, 0x2d, 0x76, 0x31, 0x00,
    0x00, 0x00]

/-- `F = 0 || 18 || ctx`, FIPS 205's pure framing of the context, 20 bytes. -/
def encodingFrame : HashInput :=
  [0, 18] ++ encodingContext

/-- The digest's input `rho || P || root || F || m || BE_32(idx)`, 124 bytes, the randomizer
big-endian, tagged. Unaddressed, it is separated from every addressed input by its length. -/
def encodingHashInput (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex)
    (message : Message) (randomness : Randomness) : HashInput :=
  keccakTag ++ bytesBE 20 randomness ++ bytesLE 20 parameter ++ bytesLE 20 root ++ encodingFrame ++
    bytesLE 40 message ++ bytesBE 4 (BitVec.ofNat 32 leafIndex.val)

/-- A value's 20 bytes. -/
def valueBytes (value : Digest) : HashInput :=
  bytesLE 20 value

/-- `pk_0 || ... || pk_{v-1}`. -/
def leafPayload (endpoints : ChainIndex → Digest) : HashInput :=
  (List.ofFn endpoints).flatMap valueBytes

/-- The two children of a Merkle node. -/
def nodePayload (left right : Digest) : HashInput :=
  valueBytes left ++ valueBytes right

/-- Run the `n` computations in index order and collect their results. -/
def sequenceFin {α : Type _} {m : Type → Type} [Monad m] {n : Nat}
    (computation : Fin n → m α) : m (Fin n → α) :=
  match n with
  | 0 => pure Fin.elim0
  | n + 1 => do
      let head ← computation 0
      let tail ← sequenceFin fun index : Fin n => computation index.succ
      return Fin.cases head tail

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- One query to the random oracle `H`. -/
def oracleHash (input : HashInput) : m HashOutput :=
  HasQuery.query (spec := HashSpec) (m := m) input

/-- `Th(P, A, M) = Truncate_n(H(P || A || M))`. -/
def tweakableHash
    (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) : m Digest := do
  let output ← oracleHash (tweakableHashInput parameter domain payload)
  return truncateHash output

/-- The digest `D` of `IncEnc(P, root, m, rho, idx)`. -/
def encodingHash (parameter : PublicParameter) (root : Digest) (leafIndex : LeafIndex)
    (message : Message) (randomness : Randomness) : m Digest := do
  let output ← oracleHash (encodingHashInput parameter root leafIndex message randomness)
  return truncateHash output

/-- One chain step, at the address of chain `i` and step `step`. -/
def chainHash (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (step : ChainStep) (value : Digest) : m Digest :=
  tweakableHash parameter (.chain leafIndex chain step) (valueBytes value)

/-- `X_{0,idx}`, the hash of the `v` public values. -/
def leafHash (parameter : PublicParameter) (leafIndex : LeafIndex)
    (endpoints : ChainIndex → Digest) : m Digest :=
  tweakableHash parameter (.leaf leafIndex) (leafPayload endpoints)

/-- `X_{level+1,node}` from its two children. -/
def nodeHash (parameter : PublicParameter) (level : MerkleLevel) (node : MerkleNode)
    (left right : Digest) : m Digest :=
  tweakableHash parameter (.merkle level node) (nodePayload left right)

/-! ### Verification -/

/-- `A_level`, or `0` above the tree. -/
def signaturePath (signature : Signature) (level : Nat) : Digest :=
  if hlevel : level < treeHeight then signature.authPath ⟨level, hlevel⟩ else 0

/-- `Chain_{i,idx}(P, start, steps, value)`: the step onto position `start + steps + 1` carries chain `i` and step `start + steps` in its address. -/
def chainWalk (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex) :
    Nat → Nat → Digest → m Digest
  | _, 0, value => pure value
  | position, steps + 1, value => do
      let previous ← chainWalk parameter leafIndex chain position steps value
      if hposition : position + steps < chainLength - 1 then
        chainHash parameter leafIndex chain ⟨position + steps, hposition⟩ previous
      else
        pure 0

/-- The verifier's half of a chain: walk the remaining `2^w - 1 - x_i` steps. -/
def recoverChain (parameter : PublicParameter) (leafIndex : LeafIndex) (chain : ChainIndex)
    (digit : Digit) (value : Digest) : m Digest :=
  chainWalk parameter leafIndex chain digit.val (chainLength - 1 - digit.val) value

/-- `pk'_{idx,i}` for every chain. -/
def recoverEndpoints (parameter : PublicParameter) (leafIndex : LeafIndex)
    (encoding : Encoding) (signature : Signature) :
    m (ChainIndex → Digest) :=
  sequenceFin fun chain =>
    recoverChain parameter leafIndex chain (encoding chain) (signature.chainValue chain)

/-- The index of the Merkle node on the path of `leafIndex` one level above `level`. -/
def nodeIndex (leafIndex : LeafIndex) (level : Nat) : MerkleNode :=
  ⟨leafIndex.val / 2 ^ (level + 1), by
    have hle := Nat.div_le_self leafIndex.val (2 ^ (level + 1))
    exact hle.trans_lt leafIndex.isLt⟩

/-- `Z_{level+1}` from `Z_level` and `A_level`, in the order bit `level` of the leaf index dictates. -/
def authenticationNodeHash (parameter : PublicParameter) (leafIndex : LeafIndex)
    (level : Nat) (current sibling : Digest) : m Digest :=
  if hlevel : level < treeHeight then
    if leafIndex.val.testBit level then
      nodeHash parameter ⟨level, hlevel⟩ (nodeIndex leafIndex level) sibling current
    else
      nodeHash parameter ⟨level, hlevel⟩ (nodeIndex leafIndex level) current sibling
  else
    pure 0

/-- `Z_levels`, folded up from the leaf `Z_0`. -/
def authenticationRoot (parameter : PublicParameter) (leafIndex : LeafIndex)
    (signature : Signature) : Nat → Digest → m Digest
  | 0, leaf => pure leaf
  | levels + 1, leaf => do
      let current ← authenticationRoot parameter leafIndex signature levels leaf
      authenticationNodeHash parameter leafIndex levels current (signaturePath signature levels)

/-- Fold the leaf up to the root and compare it with the public key. -/
def verifyAfterLeaf
    (publicKey : PublicKey) (leafIndex : LeafIndex) (signature : Signature) (leaf : Digest) : m Bool := do
  let root ← authenticationRoot publicKey.parameter leafIndex signature treeHeight leaf
  return decide (root = publicKey.root)

/-- `Ver(pk, idx, m, sigma)`. -/
def verify (publicKey : PublicKey) (leafIndex : LeafIndex)
    (message : Message) (signature : Signature) : m Bool := do
  let digest ← encodingHash publicKey.parameter publicKey.root leafIndex message
    signature.randomness
  let some encoding := TargetSum.decodeDigest digest | return false
  let endpoints ← recoverEndpoints publicKey.parameter leafIndex encoding signature
  let leaf ← leafHash publicKey.parameter leafIndex endpoints
  verifyAfterLeaf publicKey leafIndex signature leaf

/-! ### Precomputed chains and tree -/

/-- `pk_{idx,i} = Chain(P, 0, 2^w - 1, sk_{idx,i})` for every chain. -/
def oneTimePublicKey (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex : LeafIndex) : m (ChainIndex → Digest) :=
  sequenceFin fun chain =>
    chainWalk parameter leafIndex chain 0 (chainLength - 1) (secret leafIndex chain)

/-- `X_{0,idx}` from the secrets. -/
def leafAt (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (leafIndex : LeafIndex) : m Digest := do
  let endpoints ← oneTimePublicKey parameter secret leafIndex
  leafHash parameter leafIndex endpoints

/-- A natural read as a node index. -/
def merkleNodeOfNat (value : Nat) : MerkleNode :=
  ⟨value % lifetime,
    Nat.mod_lt _ (by simp [lifetime])⟩

/-- `2j` or `2j + 1`. -/
def childNode (node : MerkleNode) (right : Bool) : MerkleNode :=
  merkleNodeOfNat (2 * node.val + if right then 1 else 0)

/-- Kernel-opaque wrapper: blocks kernel `whnf` reduction of large definitions (e.g. height-32 trees
or huge `Fintype` samplers) while exposing `kernelOpaque_eq` for equational proofs. -/
noncomputable def kernelOpaque {α : Sort*} (a : α) : α :=
  Classical.choose (⟨a, rfl⟩ : ∃ x, x = a)

theorem kernelOpaque_eq {α : Sort*} (a : α) : kernelOpaque a = a :=
  Classical.choose_spec (⟨a, rfl⟩ : ∃ x, x = a)

/-- Underlying structurally recursive definition of `treeNode`. -/
def treeNodeAux (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest) :
    Nat → MerkleNode → m Digest
  | 0, node => leafAt parameter secret node
  | levels + 1, node => do
      let left ← treeNodeAux parameter secret levels (childNode node false)
      let right ← treeNodeAux parameter secret levels (childNode node true)
      if hlevel : levels < treeHeight then
        nodeHash parameter ⟨levels, hlevel⟩ node left right
      else
        pure 0

/-- `X_{levels,node}`, the Merkle tree over the one-time leaves. -/
noncomputable def treeNode (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest) :
    Nat → MerkleNode → m Digest :=
  kernelOpaque (treeNodeAux (m := m) parameter secret)

/-- The public root is node `0` of level `h`. -/
def rootNode : MerkleNode :=
  ⟨0, by simp [lifetime]⟩

/-- The honest computation of key generation: the tree's root. -/
noncomputable def honestKeygen (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest) :
    m Digest :=
  treeNode parameter secret treeHeight rootNode

/-- Answer a hash query from a recorded query cache, and by 0 for an unrecorded input. -/
def replayHash (cache : QueryCache HashSpec) : QueryImpl HashSpec Id :=
  fun input => (cache input).getD 0

/-- Compute the stored chain values and nodes by replaying the key-generation query log. -/
noncomputable def precomputedSecretKey (parameter : PublicParameter) (root : Digest)
    (secret : LeafIndex → ChainIndex → Digest) (cache : QueryCache HashSpec) :
    SecretKey where
  parameter := parameter
  root := root
  chainStart := secret
  chainValue := fun leafIndex chain digit =>
    evalWithAnswerFn (replayHash cache)
      (chainWalk parameter leafIndex chain 0 digit.val (secret leafIndex chain) :
        OracleComp HashSpec Digest)
  treeValue := fun height node =>
    evalWithAnswerFn (replayHash cache)
      (treeNode parameter secret height.val node : OracleComp HashSpec Digest)

/-! ### Signing -/

/-- `floor(idx / 2^level) xor 1`, the sibling on the path. -/
def authenticationPathNode (leafIndex : LeafIndex) (level : MerkleLevel) : MerkleNode :=
  merkleNodeOfNat (Nat.xor (leafIndex.val / 2 ^ level.val) 1)

/-- The signature once the encoding is found. -/
def precomputedSignWithEncoding (secretKey : SecretKey) (leafIndex : LeafIndex)
    (randomness : Randomness) (encoding : Encoding) : Signature :=
  { randomness := randomness
    chainValue := fun chain => secretKey.chainValue leafIndex chain (encoding chain)
    authPath := fun level => secretKey.treeValue level.castSucc (authenticationPathNode leafIndex level) }

/-- One attempt: hash once, and sign if the digest encodes. -/
def precomputedSignAttempt (secretKey : SecretKey) (leafIndex : LeafIndex)
    (message : Message) (randomness : Randomness) : m (Option Signature) := do
  let digest ← encodingHash secretKey.parameter secretKey.root leafIndex message randomness
  let some encoding := TargetSum.decodeDigest digest | return none
  return some (precomputedSignWithEncoding secretKey leafIndex randomness encoding)

attribute [irreducible] verifyAfterLeaf treeNode

end Concrete

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

noncomputable def sampleMasterSeed : ProbComp MasterSeed :=
  letI := SampleableType.ofFintype MasterSeed
  $ᵗ MasterSeed

namespace Seeded

/-- The scheme's seed `S` and the chain and tree values computed during key generation. -/
structure SecretKey where
  seed : MasterSeed
  precomputed : leanXMSS.Security.SecretKey

/-- Try the randomizers `base + trial, base + trial + 1, ...`, stopping at the first admissible
encoding. -/
def signFrom (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message) (base : Randomness) :
    Nat → Nat → m (Option Signature)
  | 0, _ => pure none
  | attempts + 1, trial => do
      let randomness := base + BitVec.ofNat randomnessBits trial
      match ← Concrete.precomputedSignAttempt secretKey.precomputed leafIndex message randomness with
      | some signature => return some signature
      | none => signFrom secretKey leafIndex message base attempts (trial + 1)

end Seeded

end leanXMSS.Security
end

end
