module

public import Proof.Generic.Definitions
public import Proof.Transfer.TwoHashes

@[expose] public section

/-!
# leanXMSS with its two hashes as queries

The algorithms of `Proof/Generic/Definitions.lean` with Keccak-256 a query of its own (`HashSpec`)
and SHAKE256 another, an input with what the call reads (`XofCallSpec`): random oracles answer them in
the random-oracle steps, the sponges over `π` in the random-permutation model
(`Proof/Generic/OverPermutation.lean`). The scheme in that form is `schemeWithHash`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanXMSS.Generic

open leanXMSS.HashSig

/-- Keccak-256: a byte string to 32 bytes. -/
abbrev HashSpec := HashInput →ₒ HashOutput

/-- A SHAKE256 call of the scheme: an input and what the call reads. Its answer is the first
`read.bytes` bytes of SHAKE256 of the input, the other bytes zero. -/
abbrev XofCallSpec := (HashInput × XofRead) →ₒ XofOutput

/-- The hash calls of the scheme's algorithms: Keccak-256 and SHAKE256 read to a length
(`leanXMSS.Transfer.TwoHashSpec`). -/
abbrev SchemeHashSpec := HashSpec + XofCallSpec

namespace Verification

open leanXMSS.HashSig.OverPermutation

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m]

/-- One query to the hash `H` (`HashSpec`), which the model answers. -/
def oracleHashWithHash (input : HashInput) : m HashOutput :=
  HasQuery.query (spec := HashSpec) (m := m) input

/-- `Th(P, A, M) = Truncate_20(H(P || A || M))` (`Spec.th`). -/
def thWithHash (parameter : PublicParameter) (fields : AddressFields) (payload : HashInput) :
    m Digest := do
  return truncateHash (← oracleHashWithHash (thInput parameter fields payload))

/-- The tweakable hash at a hash domain's address. -/
abbrev tweakableHashWithHash (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) : m Digest :=
  thWithHash parameter (hashDomainFields domain) payload

/-- Chain `i` of a one-time key; the step leaving position `s` carries chain `i` and step `s`. -/
def chainWalkWithHash (parameter : PublicParameter) (key : LeafIndex) (chainIdx : ChainIndex) :
    Nat → Nat → Digest → m Digest :=
  walkChain fun step value ↦
    tweakableHashWithHash parameter (.chain key chainIdx step) (littleEndianBytes 20 value)

/-- The verifier's half of a chain: walk the remaining `3 - x_i` steps. -/
def recoverChainWithHash (parameter : PublicParameter) (key : LeafIndex) (chainIdx : ChainIndex)
    (digit : WinternitzDigit) (value : Digest) : m Digest :=
  chainWalkWithHash parameter key chainIdx digit.val (chainLength - 1 - digit.val) value

/-- The one-time leaf: the hash of the `v` chain ends. -/
def leafHashWithHash (parameter : PublicParameter) (key : LeafIndex)
    (endpoints : ChainIndex → Digest) : m Digest :=
  tweakableHashWithHash parameter (.leaf key) (digestsPayload endpoints)

/-- `D`, the first 20 bytes of `H(R || P || root || M' || BE_32(e))` (`Spec.digits`). -/
def messageDigestWithHash (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (randomizer : Randomizer) : m Digest := do
  return truncateHash (← oracleHashWithHash (digestInput randomizer parameter root message key))

/-- `Ots.leaf`: the leaf a claimed one-time signature recovers, or nothing if its digest is not a
codeword. -/
def otsLeafWithHash (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (message : Message) (randomizer : Randomizer) (values : ChainIndex → Digest) :
    m (Option Digest) := do
  let digest ← messageDigestWithHash parameter root key message randomizer
  let some encoding := Codeword.decode digest | return none
  let endpoints ← sequenceFin fun chainIdx =>
    recoverChainWithHash parameter key chainIdx (encoding chainIdx) (values chainIdx)
  let value ← leafHashWithHash parameter key endpoints
  return some value

/-- `Tree.fold`: fold a key's leaf and path into the root. -/
def treeFoldWithHash (parameter : PublicParameter) (key : LeafIndex)
    (path : Fin logLifetime → Digest) : Nat → Digest → m Digest :=
  foldPath (fun level nodeIdx ↦ tweakableHashWithHash parameter (.node (level + 1) nodeIdx))
    key.val
    fun level ↦ if h : level < logLifetime then path ⟨level, h⟩ else 0

/-- `Ver(pk, m, sigma)`: recover the leaf of the signature's key from the message, fold it and the
path into a root, and compare it with the public key's. -/
def verifyWithHash (publicKey : PublicKey) (message : Message) (signature : Signature) :
    m Bool := do
  let index := signature.leafIndex
  let some leaf ← otsLeafWithHash publicKey.parameter publicKey.root index message
      signature.randomizer signature.chainValues | return false
  let root ← treeFoldWithHash publicKey.parameter index signature.authenticationPath logLifetime
    leaf
  return decide (root = publicKey.root)

end Verification

namespace KeyGenerationAndSigning

open Verification leanXMSS.HashSig.OverPermutation

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m] [HasQuery XofCallSpec m]

/-- One SHAKE256 call: the input, read to what the call reads. -/
def xofWithHash (input : HashInput) (read : XofRead) : m XofOutput :=
  HasQuery.query (spec := XofCallSpec) (m := m) (input, read)

/-- `P || SK.prf = SHAKE256(keysTag || A_keys || S)` (`Spec.keygen`). -/
def deriveKeysWithHash [Pruning] (seed : MasterSeed) : m (PublicParameter × PrfKey) := do
  let keys ← xofWithHash (keysInput seed) .keys
  return (keyParameter keys, keyPrf keys)

/-- The starts of the `v` chains of a one-time key, `SHAKE256(P || A_prf(e) || S)`
(`Spec.wotsSecrets`). -/
def otsSecretsWithHash (parameter : PublicParameter) (key : LeafIndex) (seed : MasterSeed) :
    m (ChainIndex → Digest) := do
  let output ← xofWithHash (secretsInput parameter key seed) .chains
  return fun chainIdx ↦ secretOf chainIdx.val output

/-- The chain ends of a one-time key. -/
def oneTimePublicKeyWithHash (parameter : PublicParameter) (key : LeafIndex) (seed : MasterSeed) :
    m (ChainIndex → Digest) := do
  let secrets ← otsSecretsWithHash parameter key seed
  sequenceFin fun chainIdx =>
    chainWalkWithHash parameter key chainIdx 0 (chainLength - 1) (secrets chainIdx)

/-- The randomizer trials `R0 + c, R0 + c + 1, ...`, stopping at the first codeword. -/
def otsSignFromWithHash (parameter : PublicParameter) (root : Digest) (key : LeafIndex)
    (seed : MasterSeed) (message : Message) (base : Randomizer) :
    Nat → Nat → m (Option (Randomizer × (ChainIndex → Digest)))
  | 0, _ => pure none
  | attempts + 1, trial => do
      let randomizer := base + BitVec.ofNat digestBits trial
      let digest ← messageDigestWithHash parameter root key message randomizer
      match Codeword.decode digest with
      | some encoding => do
          let secrets ← otsSecretsWithHash parameter key seed
          let values ← sequenceFin fun chainIdx =>
            chainWalkWithHash parameter key chainIdx 0 (encoding chainIdx).val (secrets chainIdx)
          return some (randomizer, values)
      | none => otsSignFromWithHash parameter root key seed message base attempts (trial + 1)

/-- `R0 = Truncate_20(H(SK.prf || P || M' || BE_32(e)))`, read big-endian. -/
def randomizerBaseWithHash (prfKey : PrfKey) (parameter : PublicParameter) (message : Message)
    (key : LeafIndex) : m Randomizer := do
  return randomizerOf (← oracleHashWithHash (randomizerInput prfKey parameter message key))

/-- `Ots.sign`: derive `R0`, take the least admissible trial, then open the chains. -/
def otsSignWithHash (parameter : PublicParameter) (prfKey : PrfKey) (root : Digest)
    (key : LeafIndex) (seed : MasterSeed) (message : Message) :
    m (Option (Randomizer × (ChainIndex → Digest))) := do
  let base ← randomizerBaseWithHash prfKey parameter message key
  otsSignFromWithHash parameter root key seed message base randomizerAttemptLimit 0

/-- The surrogate of node `1` of level `z`, `SHAKE256(P || A_surrogate(z) || S)` read to `20`
bytes (`Spec.surrogate`). -/
def surrogateWithHash (parameter : PublicParameter) (seed : MasterSeed) (level : Nat) :
    m Digest := do
  let output ← xofWithHash (surrogateInput parameter level seed) .surrogate
  return secretOf 0 output

/-- Node `nodeIdx` at tree level `level` of the pruned tree: the surrogate at node `1` of a level
from `b` up, and otherwise the node from the one-time keys below it: node `j` of level `level` is
above the leaf indices `idx` with `idx / 2^level = j`. -/
def treeNodeWithHash [Pruning] (parameter : PublicParameter) (seed : MasterSeed) :
    Nat → Nat → m Digest :=
  buildTree keptHeight (surrogateWithHash parameter seed) (fun nodeIdx ↦ do
      let key : LeafIndex := ⟨nodeIdx % lifetime, Nat.mod_lt _ (by decide)⟩
      leafHashWithHash parameter key (← oneTimePublicKeyWithHash parameter key seed))
    fun level nodeIdx ↦ tweakableHashWithHash parameter (.node (level + 1) nodeIdx)

/-- The authentication path of key `e`: at level `level`, the sibling of `e / 2^level`. -/
def treePathWithHash [Pruning] (parameter : PublicParameter) (seed : MasterSeed) (key : LeafIndex) :
    m (Fin logLifetime → Digest) :=
  sequenceFin fun level =>
    treeNodeWithHash parameter seed level.val (Nat.xor (key.val / 2 ^ level.val) 1)

/-- `Gen`: derive `P` and `SK.prf` from the seed `S` and build the tree. -/
def keygenFromSeedWithHash [Pruning] (seed : MasterSeed) : m (PublicKey × SecretKey) := do
  let (parameter, prfKey) ← deriveKeysWithHash seed
  let root ← treeNodeWithHash parameter seed logLifetime 0
  return (⟨root, parameter⟩, ⟨seed, parameter, prfKey, root⟩)

/-- `Sign` at leaf index `idx < 2^b`: key `idx` signs `m`, and the signature carries the key's path.
At a leaf index from `2^b` on it returns nothing. -/
def signWithHash [Pruning] (secretKey : SecretKey) (index : LeafIndex) (message : Message) :
    m (Option Signature) := do
  if 2 ^ keptHeight ≤ index.val then return none
  let some (randomizer, values) ← otsSignWithHash secretKey.parameter secretKey.prfKey
      secretKey.root index secretKey.seed message
    | return none
  let path ← treePathWithHash secretKey.parameter secretKey.seed index
  return some ⟨index, randomizer, values, path⟩

end KeyGenerationAndSigning

namespace RandomPermutationModel

open leanXMSS.Model leanXMSS.Transfer leanXMSS.Transfer.SufCma

/-- leanXMSS with its two hashes as queries: the seed, key generation, the signer of a request, the
verifier, and the winning condition: a valid transcript without the forgery
(`SignerReturnedForgery`). -/
noncomputable def schemeWithHash [Pruning] :
    SchemeWithTwoHashes HashOutput XofOutput XofRead MasterSeed PublicKey SecretKey SigningRequest
      (Option Signature) Forgery where
  sample := sampleMasterSeed
  keygen seed := KeyGenerationAndSigning.keygenFromSeedWithHash (m := OracleComp SchemeHashSpec) seed
  sign sk request :=
    KeyGenerationAndSigning.signWithHash (m := OracleComp SchemeHashSpec) sk request.leafIndex
        request.message
  verify pk forgery :=
    Verification.verifyWithHash (m := OracleComp SchemeHashSpec) pk forgery.message
      forgery.signature
  win log forgery :=
    decide (SigningTranscript.NoLeafIndexReused log ∧
      ¬SignerReturnedForgery SigningRequest.message log forgery.message forgery.signature)

end RandomPermutationModel

end leanXMSS.Generic

end
