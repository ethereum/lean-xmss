module

public import Scheme.Shake
public import Model.SignatureScheme

@[expose] public section

/-!
# leanXMSS

The scheme, over the model's permutation `π` (Keccak-f[1600]): every hash is Keccak-256 or SHAKE256,
the sponges of `Scheme/Keccak.lean` and `Scheme/Shake.lean` over `π`. Keys, messages and signatures
are byte strings.

One Merkle tree of height 32 over WOTS+C one-time keys, pruned to the leaf indices below `2^b`
(`b ≤ 32`): the key hashes the one-time keys of those leaf indices, and the subtree above the leaf
indices `2^z..2^(z+1) - 1`, for each level `z` from `b` to `31`, is replaced by a surrogate, a value
derived from the seed. With `b = 32` the key is the whole tree, over `2^32` one-time keys. The
signer signs with the key at the leaf index its caller gives, below `2^b`, and the caller must never
give one leaf index twice. The verifier does not depend on `b`. A seed makes one key: the caller
must never call `keygen` twice with one seed, not even with two different `b`.

`keygen` is the only key generation. A key over any other set of leaf indices is not a leanXMSS key,
and no theorem covers it; such keys serve only to make test vectors for `verify`, which accepts
their signatures.
-/

open OracleComp OracleSpec

namespace leanXMSS.Spec

open Model

abbrev Bytes := List UInt8

/-- A computation that calls the permutation. -/
abbrev Perm := OracleComp RandomPermutationOracles

/-! ### Parameters -/

/-- The bytes of a hash value. -/
def N : ℕ := 20
/-- WOTS+C: `V` chains of `W` positions, digits of sum `T`. -/
def V : ℕ := 80
def W : ℕ := 4
def T : ℕ := 160
/-- The height of the tree: `2^H` one-time keys, one per leaf index. -/
def H : ℕ := 32
/-- The secret key keeps the levels of the tree from `min CACHED b` up; the signer rebuilds the levels
below, under the signed leaf. -/
def CACHED : ℕ := 10
/-- The bytes of a message. -/
def MSG_LEN : ℕ := 40
/-- The bytes of a signature: the leaf index, the randomizer, the chain values and the path, 2,264. -/
def SIG : ℕ := 4 + N + V * N + H * N
/-- The signer's search stops after this many attempts. -/
def ATTEMPTS : ℕ := 2 ^ 32

def TAG : Bytes := "leanXMSS".toUTF8.toList
/-- The context of a message, 18 bytes: `leanXMSS:160-v1` padded with 3 zero bytes to match
leanSPHINCS's 18-byte context length. -/
def CONTEXT : Bytes := "leanXMSS:160-v1".toUTF8.toList ++ List.replicate 3 0
/-- FIPS 205's framing of a message under a context: `0x00 ‖ len(CONTEXT) ‖ CONTEXT`. -/
def FRAME : Bytes := [0x00, 0x12] ++ CONTEXT

/-! ### Address types: 0, 1, 2 and 5 are FIPS 205's -/

def CHAIN : ℕ := 0
def WOTS_PK : ℕ := 1
def TREE : ℕ := 2
def WOTS_PRF : ℕ := 5
def SURROGATE : ℕ := 8
def KEYS : ℕ := 9

/-! ### Hashes -/

/-- Keccak-256 over `π`. -/
def keccak256 (data : Bytes) : Perm Bytes :=
  Keccak.digestBytes <$> Keccak.keccak256With queryPermutation data

/-- SHAKE256 over `π`, read to `length` bytes. -/
def shake256 (data : Bytes) (length : ℕ) : Perm Bytes :=
  Vector.toList <$> Keccak.shake256With queryPermutation data length

/-- `x` on `width` bytes, big-endian. -/
def be (width x : ℕ) : Bytes :=
  (List.range width).reverse.map fun i ↦ (x / 256 ^ i).toUInt8

/-- The number of a byte string, big-endian. -/
def toNat (x : Bytes) : ℕ := x.foldl (fun n byte ↦ 256 * n + byte.toNat) 0

def chunks (x : Bytes) (size : ℕ) : List Bytes := x.toChunks size

/-- The 22-byte compressed address of FIPS 205 (`ADRSc`, Section 11.2) at layer 0 and tree 0: layer
(1 byte), tree (8), type (1), then the key pair and two words (4 each), big-endian. -/
def adrs (typ : ℕ) (keypair word2 word3 : ℕ := 0) : Bytes :=
  be 1 0 ++ be 8 0 ++ be 1 typ ++ be 4 keypair ++ be 4 word2 ++ be 4 word3

def th (P address x : Bytes) : Perm Bytes :=
  (·.take N) <$> keccak256 (P ++ address ++ x)

/-- `count` secrets from one SHAKE256 call, `N` bytes each, in order. -/
def secrets (P S : Bytes) (count : ℕ) (address : Bytes) : Perm (List Bytes) :=
  (chunks · N) <$> shake256 (P ++ address ++ S) (count * N)

/-- The levels of a tree of height `height` above `leaves`, the leaves from index `first` on, a
multiple of `2^height`: level `z` holds the nodes from `first / 2^z` on; `node z j x` hashes the two
children `x` of node `j` at height `z`. -/
def merkle (node : ℕ → ℕ → Bytes → Perm Bytes) (first : ℕ) :
    (height : ℕ) → List Bytes → Perm (List (List Bytes))
  | 0, leaves => pure [leaves]
  | height + 1, leaves => do
      let levels ← merkle node first height leaves
      let low := levels.getLastD []
      let high ← (List.range (low.length / 2)).mapM fun j ↦
        node (height + 1) (first / 2 ^ (height + 1) + j) (low.getD (2 * j) [] ++ low.getD (2 * j + 1) [])
      pure (levels ++ [high])

/-- The root from the leaf at index `e` and its siblings. -/
def climb (node : ℕ → ℕ → Bytes → Perm Bytes) (value : Bytes) (e : ℕ) (path : List Bytes) :
    Perm Bytes :=
  path.zipIdx.foldlM (fun value (sibling, z) ↦
    node (z + 1) (e / 2 ^ (z + 1))
      (if e / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value)) value

/-! ### WOTS+C: the one-time key at leaf index `e` -/

def chain (P : Bytes) (e i : ℕ) (value : Bytes) (start stop : ℕ) : Perm Bytes :=
  (List.range' start (stop - start)).foldlM (fun value j ↦ th P (adrs CHAIN e i j) value) value

/-- The `V` digits of the digest of `m` at leaf index `e` under the randomizer `R`, two bits each,
most significant first in each byte. -/
def digits (P root : Bytes) (e : ℕ) (m R : Bytes) : Perm (List ℕ) := do
  let d ← keccak256 (R ++ P ++ root ++ FRAME ++ m ++ be 4 e)
  pure ((List.range V).map fun i ↦ (d.getD (i / 4) 0).toNat / 4 ^ (3 - i % 4) % 4)

def wotsSecrets (P S : Bytes) (e : ℕ) : Perm (List Bytes) :=
  secrets P S V (adrs WOTS_PRF e)

def wotsPk (P S : Bytes) (e : ℕ) : Perm Bytes := do
  let starts ← wotsSecrets P S e
  let ends ← starts.zipIdx.mapM fun (x, i) ↦ chain P e i x 0 (W - 1)
  th P (adrs WOTS_PK e) ends.flatten

def wotsPkFromSig (P root : Bytes) (e : ℕ) (m R values : Bytes) : Perm (Option Bytes) := do
  let x ← digits P root e m R
  if x.sum ≠ T then pure none else do
    let ends ← (chunks values N).zipIdx.mapM fun (value, i) ↦ chain P e i value (x.getD i 0) (W - 1)
    some <$> th P (adrs WOTS_PK e) ends.flatten

def treeNode (P : Bytes) : ℕ → ℕ → Bytes → Perm Bytes :=
  fun z j x ↦ th P (adrs TREE 0 z j) x

/-! ### Key generation, signing, verification -/

/-- The surrogate of node `1` of level `z`: it stands for the subtree above the leaf indices
`2^z..2^(z+1) - 1`, which a key pruned to the leaf indices below `2^b`, `b ≤ z`, does not hold. -/
def surrogate (P S : Bytes) (z : ℕ) : Perm Bytes :=
  (·.getD 0 []) <$> secrets P S 1 (adrs SURROGATE 0 z 1)

/-- The rest of the tree of a pruned key, up to the root. Key generation first hashes the `2^b`
one-time keys into the subtree whose root `top` is node `0` of level `b`; `spine P S b top (H - b)`
then climbs from there to the root, one level at a time: at each level `z` from `b` to `H - 1` it
takes the surrogate of node `1` of level `z` (the subtree that the pruned key does not hold) and
hashes node `0` and that surrogate into node `0` of level `z + 1`.

In a call `spine P S z top k`, `top` is node `0` of level `z` and `k = H - z` levels remain up to
the root. It returns the levels `z` to `H`: `[node 0, surrogate]` for each level below `H`, and
`[root]` for level `H`. -/
def spine (P S : Bytes) (z : ℕ) (top : Bytes) : (k : ℕ) → Perm (List (List Bytes))
  | 0 => pure [[top]]
  | k + 1 => do
      let s ← surrogate P S z
      let up ← treeNode P (z + 1) 0 (top ++ s)
      pure ([top, s] :: (← spine P S (z + 1) up k))

/-- The secret key: the seed, the public parameter, the randomizer's secret, the root, `b` (the key
signs at the leaf indices below `2^b`), and the levels `min CACHED b` to `H` of the tree, level
`min CACHED b + k` at `upper[k]`: from level `b` to `H - 1`, the node at `0` and the surrogate at
`1`, and at level `H` the root. -/
structure SecretKey where
  S : Bytes
  P : Bytes
  prf : Bytes
  root : Bytes
  b : ℕ
  upper : List (List Bytes)

/-- The key of the seed `S` pruned to the leaf indices below `2^b`: `P` and the randomizer's secret
from one SHAKE256 call, whose input binds the key's first and last leaf index, `0` and `2^b - 1`;
the public key is `P ‖ root`. The `2^b` one-time keys are hashed into the tree's levels `0` to `b`,
and each level `z` from `b` to `H - 1` adds a surrogate at its node `1`. With `b = H` there is no
surrogate, and every one of the `2^H` one-time keys is hashed. Each seed `S` is used for one key,
at one `b`: never call `keygen` twice with the same `S`. -/
def keygen (S : Bytes) (b : Fin (H + 1)) : Perm (Bytes × SecretKey) := do
  let b : ℕ := b
  let o ← shake256 (TAG ++ List.replicate 4 0 ++ be 4 0 ++ be 4 (2 ^ b - 1) ++ adrs KEYS ++ S) (N + 32)
  let P := o.take N
  let prf := o.drop N
  let leaves ← (List.range (2 ^ b)).mapM fun e ↦ wotsPk P S e
  let kept ← merkle (treeNode P) 0 b leaves
  let levels := kept.dropLast ++ (← spine P S b ((kept.getD b []).getD 0 []) (H - b))
  let root := (levels.getD H []).getD 0 []
  pure (P ++ root, ⟨S, P, prf, root, b, levels.drop (min CACHED b)⟩)

/-- The least randomizer `R0 + c`, big-endian modulo `2^(8 N)`, `c` from `c` on, whose digits sum to
`T`, with the digits, in `attempts` tries. -/
def randomizer (P root : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) :
    (attempts c : ℕ) → Perm (Option (Bytes × List ℕ))
  | 0, _ => pure none
  | attempts + 1, c => do
      let R := be N ((R0 + c) % 2 ^ (8 * N))
      let x ← digits P root e m R
      if x.sum = T then pure (some (R, x)) else randomizer P root e m R0 attempts (c + 1)

/-- The path of leaf `e`: the levels below `c = min CACHED b` rebuilt from the `2^c` one-time keys
under the node of level `c` above `e`, the levels from `c` up read from the key. -/
def path (sk : SecretKey) (e : ℕ) : Perm (List Bytes) := do
  let c := min CACHED sk.b
  let first := e / 2 ^ c * 2 ^ c
  let leaves ← (List.range (2 ^ c)).mapM fun j ↦ wotsPk sk.P sk.S (first + j)
  let lower ← merkle (treeNode sk.P) first c leaves
  pure ((List.range H).map fun z ↦
    if z < c then (lower.getD z []).getD ((e / 2 ^ z).xor 1 - first / 2 ^ z) []
    else (sk.upper.getD (z - c) []).getD ((e / 2 ^ z).xor 1) [])

/-- The signature of `m` at leaf index `e`, none from `e = 2^b` on: `e` on 4 bytes, big-endian, the
least randomizer from `R0` on whose digits sum to `T`, the chains opened at its digits, the path. -/
def sign (sk : SecretKey) (e : ℕ) (m : Bytes) : Perm (Option Bytes) := do
  if m.length ≠ MSG_LEN ∨ 2 ^ sk.b ≤ e then pure none else do
    let o ← keccak256 (sk.prf ++ sk.P ++ FRAME ++ m ++ be 4 e)
    let some (R, x) ← randomizer sk.P sk.root e m (toNat (o.take N)) ATTEMPTS 0 | pure none
    let starts ← wotsSecrets sk.P sk.S e
    let values ← starts.zipIdx.mapM fun (start, i) ↦ chain sk.P e i start 0 (x.getD i 0)
    let path ← path sk e
    pure (some (be 4 e ++ R ++ values.flatten ++ path.flatten))

def verify (pk m sig : Bytes) : Perm Bool := do
  if pk.length ≠ 2 * N ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG then pure false else do
    let P := pk.take N
    let root := pk.drop N
    let e := toNat (sig.take 4)
    let some leaf ← wotsPkFromSig P root e m ((sig.drop 4).take N) ((sig.drop (4 + N)).take (V * N))
      | pure false
    let top ← climb (treeNode P) leaf e (chunks (sig.drop (4 + N + V * N)) N)
    pure (top == root)

/-! ### The scheme in the model -/

/-- leanXMSS pruned to the leaf indices below `2^b`, `b ≤ H`: a uniform 32-byte seed, leaf indices
below `2^b`, messages of `MSG_LEN` bytes, and signatures as bytes. `scheme (Fin.last H)` is the
whole tree. Only key generation and the type of leaf indices depend on `b`: the signer is `sign`
and the verifier `verify` for every `b`. -/
noncomputable def scheme (b : Fin (H + 1)) :
    SignatureScheme (Vector UInt8 32) Bytes SecretKey (Fin (2 ^ b.val)) (Vector UInt8 MSG_LEN) Bytes
    where
  sampleSeed := $ᵗ Vector UInt8 32
  generateKeys seed := keygen seed.toList b
  sign secretKey e message := sign secretKey e message.toList
  verify publicKey message signature := verify publicKey message.toList signature

end leanXMSS.Spec
