module

public import Proof.Generic.HashSignatures

/-!
# leanXMSS, the proofs' form

The leanXMSS scheme (key generation, signing, verification, hashing with Keccak-256 and SHAKE256
over a permutation `π`) with structured keys and signatures (namespace `leanXMSS.Generic`), on the
types and combinators of `Proof/Generic/HashSignatures.lean`, and the internal SUF-CMA game of
`Proof/Transfer/SufCma.lean` instantiated with it (`RandomPermutationModel.sufCmaScheme`). Over a
fixed permutation it computes what `Scheme/Spec.lean` computes, byte for byte: the same hash inputs;
only the order of the calls differs (the tree is built depth first).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

/-!
## leanXMSS

The scheme of `Scheme/Spec.lean`: one Merkle tree of height 32 over WOTS+C one-time keys, pruned to
the leaf indices below `2^b` (`Pruning`, `b = keptHeight ≤ 32`). A leaf index `idx < 2^b` signs with
key `idx`; node `1` of each level `z ≥ b` is a surrogate, read from the seed.

* WOTS+C: 80 chains of 4 positions. A 20-byte digest is read as 80 base-4 digits, each byte's most
  significant digit first (FIPS 205's `base_2b`), one per chain; it is a codeword when they sum to
  160.
* Every addressed hash input is `P || A || X`: the 20-byte public parameter, FIPS 205's 22-byte
  compressed address `A` (`addressBytes`: layer and tree zero, then the type, the key pair and two
  words, big-endian), then the 20-byte values concatenated, or the seed. A chain step carries its
  key, chain and position, a leaf its key, a node its level and index.
* `H` is Keccak-256 over a permutation `π` of the Keccak state (`keccakHash`), and the secrets
  derive with SHAKE256 over the same `π` (`xofHash`).
* The secret key is the 32-byte seed `S` with what key generation derives from it.
  `P || SK.prf = SHAKE256(T || A_keys || S)` read to `20 + 32` bytes, `T` the scheme's name and the
  key's first and last leaf index, `0` and `2^b - 1` (`keysTag`); the starts of key `e`'s chains
  are `SHAKE256(P || A_prf(e) || S)` read to `20 · 80` bytes, and the surrogate of level `z` is
  `SHAKE256(P || A_surrogate(z) || S)` read to `20` bytes.
* The digest of `M` at leaf index `e` under the randomizer `R` is the first 20 bytes of
  `H(R || P || root || M' || BE_32(e))`, 124 bytes, `M'` FIPS 205's pure framing of `M` under the
  18-byte context (`frame`). Signing: `R0 = Truncate_20(H(SK.prf || P || M' || BE_32(e)))`, then
  the least `c < 2^32` such that the digest under `R0 + c mod 2^160`, both read big-endian, is a
  codeword.
-/

namespace leanXMSS.Generic

open leanXMSS.HashSig

/-! ### leanXMSS's parameters, types and hash-input layout -/

/-- `v`, the chains of a one-time key. -/
def chainCount : Nat := 80
/-- `T`, the sum of a codeword's `v` digits. -/
def targetSum : Nat := 160
/-- `h`, the height of the tree. -/
def logLifetime : Nat := 32
def lifetime : Nat := 2 ^ logLifetime

/-- The pruning of a key: it signs at the leaf indices below `2^keptHeight`, and the subtree at node
`1` of each level `z ≥ keptHeight` is a surrogate. `keptHeight = logLifetime` is the whole tree. -/
class Pruning where
  keptHeight : Nat
  keptHeight_le : keptHeight ≤ logLifetime

export Pruning (keptHeight keptHeight_le)
/-- Randomizer trials per one-time signature, `A_max`. -/
def randomizerAttemptLimit : Nat := 2 ^ 32

/-- `idx`, a leaf index: the one-time key that signs at it, and that key's leaf of the tree. -/
abbrev LeafIndex := Fin lifetime
/-- `i`, a chain of a one-time key. -/
abbrev ChainIndex := Fin chainCount
/-- The `v` digits a codeword assigns to the chains: how far each chain is opened. -/
abbrev Encoding := ChainIndex → WinternitzDigit

/-- The secret key: the seed `S`, from which every secret derives, and what key generation derived
from it, the public parameter `P`, the randomizer's secret `SK.prf` and the root. The deployed key
also holds levels from `min 10 b` up of the tree, hashes that this signer computes again. -/
structure SecretKey where
  seed : MasterSeed
  parameter : PublicParameter
  prfKey : PrfKey
  root : Digest

/-- The leaf index, the randomizer, the chain values, then the path: 2,264 bytes. -/
structure Signature where
  leafIndex : LeafIndex
  /-- The randomizer `R0 + c` that makes the message digest a codeword. -/
  randomizer : Randomizer
  /-- Chain `i` opened to its codeword digit. -/
  chainValues : ChainIndex → Digest
  /-- The siblings from the leaf up to the root, one per level. -/
  authenticationPath : Fin logLifetime → Digest
deriving DecidableEq

/-- A hash call's address `A`, field by field: FIPS 205's compressed address at layer `0` and
tree `0`; `addressBytes` lays it out in 22 bytes. -/
structure AddressFields where
  /-- The hash call's type, FIPS 205's numbering. -/
  type : BitVec 8
  /-- The key pair: a one-time key's leaf index. -/
  keyPair : BitVec 32
  word2 : BitVec 32
  word3 : BitVec 32
deriving DecidableEq

/-- The 22 address bytes
`BE_8(0) || BE_64(0) || BE_8(type) || BE_32(keyPair) || BE_32(word2) || BE_32(word3)`. -/
def addressBytes (fields : AddressFields) : HashInput :=
  bigEndianBytes 1 0 ++ bigEndianBytes 8 0 ++ bigEndianBytes 1 fields.type ++
    bigEndianBytes 4 fields.keyPair ++ bigEndianBytes 4 fields.word2 ++
    bigEndianBytes 4 fields.word3

def addressFields (type keyPair word2 word3 : Nat) : AddressFields :=
  ⟨BitVec.ofNat 8 type, BitVec.ofNat 32 keyPair, BitVec.ofNat 32 word2, BitVec.ofNat 32 word3⟩

def thInput (parameter : PublicParameter) (fields : AddressFields) (payload : HashInput) :
    HashInput :=
  hasherInput parameter (addressBytes fields) payload

/-- The verification's addressed hash domains. A node at `level` is node `nodeIndex` of tree level
`level`, above the leaf indices `idx` with `idx / 2^level = nodeIndex`. -/
inductive HashDomain where
  /-- Chain `chain` of key `key`, the step leaving position `step`. -/
  | chain (key : LeafIndex) (chain : ChainIndex) (step : ChainStep)
  /-- Key `key`'s leaf, the hash of its chain ends. -/
  | leaf (key : LeafIndex)
  | node (level : Nat) (nodeIndex : Nat)
deriving DecidableEq

/-- The types `0`, `1` and `2` are FIPS 205's: a chain step, a one-time key's leaf, a tree node. -/
def hashDomainFields : HashDomain → AddressFields
  | .chain key chain step => addressFields 0 key chain step
  | .leaf key => addressFields 1 key 0 0
  | .node level nodeIndex => addressFields 2 0 level nodeIndex

/-- `"leanXMSS" || 0^4 || BE_32(first) || BE_32(last)`, the 20 bytes that sit where `P` sits in
the keys' derivation: the scheme's name and the key's first and last leaf index, `0` and
`2^b - 1`. -/
def keysTag [Pruning] : HashInput :=
  [0x6c, 0x65, 0x61, 0x6e, 0x58, 0x4d, 0x53, 0x53, 0, 0, 0, 0] ++ bigEndianBytes 4 (BitVec.ofNat 32 0) ++
    bigEndianBytes 4 (BitVec.ofNat 32 (2 ^ keptHeight - 1))

/-- The secret seed's derivations: the keys `P || SK.prf`, the chain starts of a one-time key, and
the surrogate of node `1` of a level. -/
inductive KeygenDomain where
  | keys
  | oneTimeKey (key : LeafIndex)
  | surrogate (level : Nat)
deriving DecidableEq

/-- Type `9` is the keys'; type `5` is FIPS 205's chain start; type `8` a surrogate's, with its level
and node `1` in the two words. -/
def keygenDomainFields : KeygenDomain → AddressFields
  | .keys => addressFields 9 0 0 0
  | .oneTimeKey key => addressFields 5 key 0 0
  | .surrogate level => addressFields 8 0 level 1

/-- `keysTag || A_keys || S`, 74 bytes: the input of the keys' derivation. -/
def keysInput [Pruning] (seed : MasterSeed) : HashInput :=
  keysTag ++ addressBytes (keygenDomainFields .keys) ++ littleEndianBytes 32 seed

/-- `P || A_prf(e) || S`, 74 bytes: the input of the chain starts of key `e`. -/
def secretsInput (parameter : PublicParameter) (key : LeafIndex) (seed : MasterSeed) : HashInput :=
  thInput parameter (keygenDomainFields (.oneTimeKey key)) (littleEndianBytes 32 seed)

/-- `P || A_surrogate(z) || S`, 74 bytes: the input of the surrogate of level `z`. -/
def surrogateInput (parameter : PublicParameter) (level : Nat) (seed : MasterSeed) : HashInput :=
  thInput parameter (keygenDomainFields (.surrogate level)) (littleEndianBytes 32 seed)

/-- `P`, the first 20 bytes of the keys' derivation. -/
def keyParameter (keys : XofOutput) : PublicParameter := keys.extractLsb' 0 digestBits

/-- `SK.prf`, its next 32 bytes. -/
def keyPrf (keys : XofOutput) : PrfKey := keys.extractLsb' digestBits 256

/-- The signed context `ctx`: the 18 bytes `leanXMSS:160-v1` followed by 3 zero bytes. -/
def context : HashInput :=
  [0x6c, 0x65, 0x61, 0x6e, 0x58, 0x4d, 0x53, 0x53, 0x3a, 0x31, 0x36, 0x30, 0x2d, 0x76, 0x31, 0x00,
    0x00, 0x00]

/-- `BE_8(0) || BE_8(18) || ctx`, FIPS 205's pure framing before the message, 20 bytes. -/
def frame : HashInput := [0, 18] ++ context

/-- The message digest's input `R || P || root || M' || BE_32(e)`, 124 bytes. -/
def digestInput (randomizer : Randomizer) (parameter : PublicParameter) (root : Digest)
    (message : Message) (key : LeafIndex) : HashInput :=
  bigEndianBytes 20 randomizer ++ littleEndianBytes 20 parameter ++ littleEndianBytes 20 root ++
    frame ++ littleEndianBytes 40 message ++ bigEndianBytes 4 (BitVec.ofNat 32 key.val)

/-- The randomizer base's input `SK.prf || P || M' || BE_32(e)`, 116 bytes. -/
def randomizerInput (prfKey : PrfKey) (parameter : PublicParameter) (message : Message)
    (key : LeafIndex) : HashInput :=
  littleEndianBytes 32 prfKey ++ littleEndianBytes 20 parameter ++ frame ++
    littleEndianBytes 40 message ++ bigEndianBytes 4 (BitVec.ofNat 32 key.val)

/-- The first 20 bytes of a hash output read big-endian: a randomizer. -/
def randomizerOf (output : HashOutput) : Randomizer :=
  ofBigEndianBytes 20 ((littleEndianBytes 32 output).take 20)

section TweakableHash

open leanXMSS.Model (KeccakState)
open leanXMSS.HashSig.OverPermutation

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- `Th(P, A, M) = Truncate_20(H(P || A || M))`. -/
def th (parameter : PublicParameter) (fields : AddressFields) (payload : HashInput) : m Digest := do
  return truncateHash (← keccakHash π (thInput parameter fields payload))

/-- `P || SK.prf = SHAKE256(keysTag || A_keys || S)`, read to `20 + 32` bytes. -/
def deriveKeys [Pruning] (seed : MasterSeed) : m (PublicParameter × PrfKey) := do
  let keys ← xofHash π (keysInput seed) .keys
  return (keyParameter keys, keyPrf keys)

end TweakableHash

/-! #### The codeword -/

namespace Codeword

/-- A codeword: its `v = 80` digits (`digestDigits`), which are all of its bits, sum to `T`. -/
abbrev Valid (digest : Digest) : Prop :=
  digitSum (digestDigits digest : Encoding) = targetSum

def decode (digest : Digest) : Option Encoding :=
  if Valid digest then some (digestDigits digest) else none

end Codeword

/-! ### The algorithms, over a permutation `π` of the Keccak state in any monad -/

namespace Verification

open leanXMSS.Model (KeccakState)
open leanXMSS.HashSig.OverPermutation

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

abbrev tweakableHash (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    m Digest :=
  th π parameter (hashDomainFields domain) payload

/-! #### The one-time signature -/

/-- Chain `i` of a one-time key: the step leaving position `s` hashes the value at chain `i`'s
address of step `s`. -/
def chainWalk (parameter : PublicParameter) (key : LeafIndex) (chainIndex : ChainIndex) :
    Nat → Nat → Digest → m Digest :=
  walkChain fun step value ↦
    tweakableHash π parameter (.chain key chainIndex step) (littleEndianBytes 20 value)

/-- The verifier's half of a chain: walk the remaining `3 - x_i` steps. -/
def recoverChain (parameter : PublicParameter) (key : LeafIndex) (chainIndex : ChainIndex)
    (digit : WinternitzDigit) (value : Digest) : m Digest :=
  chainWalk π parameter key chainIndex digit.val (chainLength - 1 - digit.val) value

def leafHash (parameter : PublicParameter) (key : LeafIndex) (endpoints : ChainIndex → Digest) :
    m Digest :=
  tweakableHash π parameter (.leaf key) (digestsPayload endpoints)

/-- `D`, the first 20 bytes of `H(R || P || root || M' || BE_32(e))`. -/
def messageDigest (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (randomizer : Randomizer) : m Digest := do
  return truncateHash (← keccakHash π (digestInput randomizer parameter root message key))

/-- `Ots.leaf`: the leaf a claimed one-time signature recovers, or nothing if its
digest is not a codeword. -/
def otsLeaf (parameter : PublicParameter) (root : Digest) (key : LeafIndex) (message : Message)
    (randomizer : Randomizer) (values : ChainIndex → Digest) : m (Option Digest) := do
  let digest ← messageDigest π parameter root key message randomizer
  let some encoding := Codeword.decode digest | return none
  let endpoints ← sequenceFin fun chainIndex =>
    recoverChain π parameter key chainIndex (encoding chainIndex) (values chainIndex)
  let value ← leafHash π parameter key endpoints
  return some value

/-! #### The tree -/

/-- `Tree.fold`: fold a key's leaf and path up `levels` levels, into the root at `h`. -/
def treeFold (parameter : PublicParameter) (key : LeafIndex) (path : Fin logLifetime → Digest) :
    Nat → Digest → m Digest :=
  foldPath (fun level nodeIndex ↦ tweakableHash π parameter (.node (level + 1) nodeIndex))
    key.val fun level ↦ if h : level < logLifetime then path ⟨level, h⟩ else 0

/-! #### Verification -/

/-- `Ver(pk, m, sigma)`: recover the leaf of the signature's key from the message, fold it and the
path into a root, and compare it with the public key's. -/
def verify (publicKey : PublicKey) (message : Message) (signature : Signature) : m Bool := do
  let leafIndex := signature.leafIndex
  let some leaf ← otsLeaf π publicKey.parameter publicKey.root leafIndex message
      signature.randomizer signature.chainValues | return false
  let root ← treeFold π publicKey.parameter leafIndex signature.authenticationPath logLifetime leaf
  return decide (root = publicKey.root)

end Verification

/-- **leanXMSS verification as deployed**: over Keccak-f[1600], the hash Keccak-256. The leaf index
is the signature's. -/
def verifyWithKeccak (publicKey : PublicKey) (message : Message) (signature : Signature) : Bool :=
  Id.run (Verification.verify (m := Id) leanXMSS.Keccak.keccakF1600 publicKey message signature)

namespace KeyGenerationAndSigning

open Verification leanXMSS.HashSig.OverPermutation
open leanXMSS.Model (KeccakState)

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- The starts of the `v` chains of a one-time key, `SHAKE256(P || A_prf(e) || S)` read to `20 v`
bytes: chain `i` starts at bytes `20 i` to `20 i + 19`. -/
def otsSecrets (parameter : PublicParameter) (key : LeafIndex) (seed : MasterSeed) :
    m (ChainIndex → Digest) := do
  let output ← xofHash π (secretsInput parameter key seed) .chains
  return fun chainIndex ↦ secretOf chainIndex.val output

def oneTimePublicKey (parameter : PublicParameter) (key : LeafIndex) (seed : MasterSeed) :
    m (ChainIndex → Digest) := do
  let secrets ← otsSecrets π parameter key seed
  sequenceFin fun chainIndex =>
    chainWalk π parameter key chainIndex 0 (chainLength - 1) (secrets chainIndex)

def otsSignFrom (parameter : PublicParameter) (root : Digest) (key : LeafIndex) (seed : MasterSeed)
    (message : Message) (randomizerBase : Randomizer) :
    Nat → Nat → m (Option (Randomizer × (ChainIndex → Digest)))
  | 0, _ => pure none
  | attempts + 1, trial => do
      let randomizer := randomizerBase + BitVec.ofNat digestBits trial
      let digest ← messageDigest π parameter root key message randomizer
      match Codeword.decode digest with
      | some encoding => do
          let secrets ← otsSecrets π parameter key seed
          let values ← sequenceFin fun chainIndex =>
            chainWalk π parameter key chainIndex 0 (encoding chainIndex).val (secrets chainIndex)
          return some (randomizer, values)
      | none => otsSignFrom parameter root key seed message randomizerBase attempts (trial + 1)

/-- `R0 = Truncate_20(H(SK.prf || P || M' || BE_32(e)))`, read big-endian: the first randomizer of
a message at leaf index `e`. -/
def randomizerBaseOf (prfKey : PrfKey) (parameter : PublicParameter) (message : Message)
    (key : LeafIndex) : m Randomizer := do
  return randomizerOf (← keccakHash π (randomizerInput prfKey parameter message key))

/-- `Ots.sign`: derive `R0`, take the least admissible trial, then open the chains. -/
def otsSign (parameter : PublicParameter) (prfKey : PrfKey) (root : Digest) (key : LeafIndex)
    (seed : MasterSeed) (message : Message) :
    m (Option (Randomizer × (ChainIndex → Digest))) := do
  let randomizerBase ← randomizerBaseOf π prfKey parameter message key
  otsSignFrom π parameter root key seed message randomizerBase randomizerAttemptLimit 0

/-- The surrogate of node `1` of level `z`, `SHAKE256(P || A_surrogate(z) || S)` read to `20`
bytes. -/
def surrogate (parameter : PublicParameter) (seed : MasterSeed) (level : Nat) : m Digest := do
  let output ← xofHash π (surrogateInput parameter level seed) .surrogate
  return secretOf 0 output

/-- Node `nodeIndex` at level `level` of the pruned tree: the surrogate at node `1` of a level from
`b` up, and otherwise the node from the one-time keys below it: node `j` of level `level` is above
the leaf indices `idx` with `idx / 2^level = j`. -/
def treeNode [Pruning] (parameter : PublicParameter) (seed : MasterSeed) : Nat → Nat → m Digest :=
  buildTree keptHeight (surrogate π parameter seed) (fun nodeIndex ↦ do
      let key : LeafIndex := ⟨nodeIndex % lifetime, Nat.mod_lt _ (by decide)⟩
      leafHash π parameter key (← oneTimePublicKey π parameter key seed))
    fun level nodeIndex ↦ tweakableHash π parameter (.node (level + 1) nodeIndex)

/-- The path of key `e`: at each level, the sibling of the node above `e`. -/
def treePath [Pruning] (parameter : PublicParameter) (seed : MasterSeed) (key : LeafIndex) :
    m (Fin logLifetime → Digest) :=
  sequenceFin fun level =>
    treeNode π parameter seed level.val (Nat.xor (key.val / 2 ^ level.val) 1)

/-- `Gen`: derive `P` and `SK.prf` from the seed `S` and build the tree; the secret key keeps `S`,
`P`, `SK.prf` and the root. -/
def keygenFromSeed [Pruning] (seed : MasterSeed) : m (PublicKey × SecretKey) := do
  let (parameter, prfKey) ← deriveKeys π seed
  let root ← treeNode π parameter seed logLifetime 0
  return (⟨root, parameter⟩, ⟨seed, parameter, prfKey, root⟩)

/-- `Sign` at leaf index `idx < 2^b`: key `idx` signs `m`, and the signature carries the key's path.
At a leaf index from `2^b` on it returns nothing. -/
def sign [Pruning] (secretKey : SecretKey) (leafIndex : LeafIndex) (message : Message) :
    m (Option Signature) := do
  if 2 ^ keptHeight ≤ leafIndex.val then return none
  let some (randomizer, values) ← otsSign π secretKey.parameter secretKey.prfKey secretKey.root
      leafIndex secretKey.seed message | return none
  let path ← treePath π secretKey.parameter secretKey.seed leafIndex
  return some ⟨leafIndex, randomizer, values, path⟩

end KeyGenerationAndSigning

/-! ## Signing requests, forgeries and transcripts -/

structure SigningRequest where
  leafIndex : LeafIndex
  message : Message
deriving DecidableEq

/-- A claimed forgery: a message and a signature, which carries its leaf index. -/
structure Forgery where
  message : Message
  signature : Signature
deriving DecidableEq

abbrev SigningOracleSpec := SigningRequest →ₒ Option Signature

namespace SigningTranscript

abbrev NoLeafIndexReused (log : QueryLog SigningOracleSpec) : Prop :=
  (log.map fun entry => entry.1.leafIndex).Nodup

end SigningTranscript

/-! ## Security in the random-permutation model -/

namespace RandomPermutationModel

open leanXMSS.Model leanXMSS.Transfer leanXMSS.Transfer.SufCma

/-- leanXMSS in the generic SUF-CMA game, over `π` (`queryPermutation`): the seed, key generation,
the signer of a request, the verifier, and the winning condition: a valid transcript without the
forgery (`SignerReturnedForgery`). -/
noncomputable def sufCmaScheme [Pruning] :
    Scheme MasterSeed PublicKey SecretKey SigningRequest (Option Signature) Forgery where
  sampleSeed := sampleMasterSeed
  generateKeys := KeyGenerationAndSigning.keygenFromSeed queryPermutation
  sign sk request := KeyGenerationAndSigning.sign queryPermutation sk request.leafIndex
      request.message
  verify pk forgery := Verification.verify queryPermutation pk forgery.message forgery.signature
  winningCondition log forgery :=
    decide (SigningTranscript.NoLeafIndexReused log ∧
      ¬SignerReturnedForgery SigningRequest.message log forgery.message forgery.signature)

end RandomPermutationModel

end leanXMSS.Generic

end
