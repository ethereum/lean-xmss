module

public import Scheme.Shake
public import Model.SignatureScheme

@[expose] public section

/-!
# leanXMSS

The scheme, over the model's permutation `π` (Keccak-f[1600]): every hash is Keccak-256 or SHAKE256,
the sponges of `Scheme/Keccak.lean` and `Scheme/Shake.lean` over `π`. Keys, messages and signatures
are byte strings.

One Merkle tree of height 32 over `2^32` WOTS+C one-time keys: the signer signs with the key at the
leaf index its caller gives, and the caller must never give one leaf index twice.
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
/-- The secret key keeps the levels of the tree from `CACHED` up; the signer rebuilds the levels
below, under the signed leaf. -/
def CACHED : ℕ := 10
/-- The bytes of a message. -/
def MSG_LEN : ℕ := 40
/-- The bytes of a signature: the leaf index, the randomizer, the chain values and the path, 2,264. -/
def SIG : ℕ := 4 + N + V * N + H * N
/-- The signer's search stops after this many attempts. -/
def ATTEMPTS : ℕ := 2 ^ 32

def TAG : Bytes := "leanXMSS".toUTF8.toList
/-- The context of a message, 18 bytes: the scheme's name, the tree's height, `W` and `T`. It does not
name `N` or `V`: the hash inputs' lengths depend on `N`, and `V = 8 N / 2` for `W = 4`. -/
def CONTEXT : Bytes := "leanXMSS:h32w4T160".toUTF8.toList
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

/-- `x` on `width` bytes, little-endian. -/
def le (width x : ℕ) : Bytes :=
  (List.range width).map fun i ↦ (x / 256 ^ i).toUInt8

/-- The number of a byte string, big-endian. -/
def toNat (x : Bytes) : ℕ := x.foldl (fun n byte ↦ 256 * n + byte.toNat) 0

/-- The number of a byte string, little-endian. -/
def ofLe (x : Bytes) : ℕ := x.foldr (fun byte n ↦ byte.toNat + 256 * n) 0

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

/-- The secret key: the seed, the public parameter, the randomizer's secret, the root, and the
levels `CACHED` to `H` of the tree, level `CACHED + k` at `upper[k]`. -/
structure SecretKey where
  S : Bytes
  P : Bytes
  prf : Bytes
  root : Bytes
  upper : List (List Bytes)

/-- The key of the seed `S`: `P` and the randomizer's secret from one SHAKE256 call, whose input
binds the key's first and last leaf index, `0` and `2^H - 1`; the public key is `P ‖ root`. Every
one of the `2^H` one-time keys is hashed. -/
def keygen (S : Bytes) : Perm (Bytes × SecretKey) := do
  let o ← shake256 (TAG ++ List.replicate 4 0 ++ be 4 0 ++ be 4 (2 ^ H - 1) ++ adrs KEYS ++ S) (N + 32)
  let P := o.take N
  let prf := o.drop N
  let leaves ← (List.range (2 ^ H)).mapM fun e ↦ wotsPk P S e
  let levels ← merkle (treeNode P) 0 H leaves
  let root := (levels.getD H []).getD 0 []
  pure (P ++ root, ⟨S, P, prf, root, levels.drop CACHED⟩)

/-- The least randomizer `R0 + c`, big-endian modulo `2^(8 N)`, `c` from `c` on, whose digits sum to
`T`, with the digits, in `attempts` tries. -/
def randomizer (P root : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) :
    (attempts c : ℕ) → Perm (Option (Bytes × List ℕ))
  | 0, _ => pure none
  | attempts + 1, c => do
      let R := be N ((R0 + c) % 2 ^ (8 * N))
      let x ← digits P root e m R
      if x.sum = T then pure (some (R, x)) else randomizer P root e m R0 attempts (c + 1)

/-- The path of leaf `e`: the levels below `CACHED` rebuilt from the `2^CACHED` one-time keys under
the node of level `CACHED` above `e`, the levels from `CACHED` up read from the key. -/
def path (sk : SecretKey) (e : ℕ) : Perm (List Bytes) := do
  let first := e / 2 ^ CACHED * 2 ^ CACHED
  let leaves ← (List.range (2 ^ CACHED)).mapM fun j ↦ wotsPk sk.P sk.S (first + j)
  let lower ← merkle (treeNode sk.P) first CACHED leaves
  pure ((List.range H).map fun z ↦
    if z < CACHED then (lower.getD z []).getD ((e / 2 ^ z).xor 1 - first / 2 ^ z) []
    else (sk.upper.getD (z - CACHED) []).getD ((e / 2 ^ z).xor 1) [])

/-- The signature of `m` at leaf index `e`: `e` on 4 bytes, little-endian, the least randomizer from
`R0` on whose digits sum to `T`, the chains opened at its digits, the path. -/
def sign (sk : SecretKey) (e : ℕ) (m : Bytes) : Perm (Option Bytes) := do
  if m.length ≠ MSG_LEN ∨ 2 ^ H ≤ e then pure none else do
    let o ← keccak256 (sk.prf ++ sk.P ++ FRAME ++ m ++ be 4 e)
    let some (R, x) ← randomizer sk.P sk.root e m (toNat (o.take N)) ATTEMPTS 0 | pure none
    let starts ← wotsSecrets sk.P sk.S e
    let values ← starts.zipIdx.mapM fun (start, i) ↦ chain sk.P e i start 0 (x.getD i 0)
    let path ← path sk e
    pure (some (le 4 e ++ R ++ values.flatten ++ path.flatten))

def verify (pk m sig : Bytes) : Perm Bool := do
  if pk.length ≠ 2 * N ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG then pure false else do
    let P := pk.take N
    let root := pk.drop N
    let e := ofLe (sig.take 4)
    let some leaf ← wotsPkFromSig P root e m ((sig.drop 4).take N) ((sig.drop (4 + N)).take (V * N))
      | pure false
    let top ← climb (treeNode P) leaf e (chunks (sig.drop (4 + N + V * N)) N)
    pure (top == root)

/-! ### The scheme in the model -/

/-- leanXMSS: a uniform 32-byte seed, leaf indices below `2^H`, messages of `MSG_LEN` bytes, and
signatures as bytes. -/
noncomputable def scheme :
    SignatureScheme (Vector UInt8 32) Bytes SecretKey (Fin (2 ^ H)) (Vector UInt8 MSG_LEN) Bytes where
  sampleSeed := $ᵗ Vector UInt8 32
  generateKeys seed := keygen seed.toList
  sign secretKey e message := sign secretKey e message.toList
  verify publicKey message signature := verify publicKey message.toList signature

end leanXMSS.Spec
