module

public import Scheme.Shake
public import Model.SignatureScheme

@[expose] public section

/-!
# leanXMSS

The scheme, over the model's permutation `π` (Keccak-f[1600]): every hash is Keccak-256 or SHAKE256,
the sponges of `Scheme/Keccak.lean` and `Scheme/Shake.lean` over `π`. Keys, messages and signatures
are byte strings.

One Merkle tree of height 32 over `2^32` WOTS+C one-time keys, optionally pruned to a range
`first..=last` (`LeafRange`) whose subtrees outside the range are replaced by surrogate nodes. The
signer signs with the key at the leaf index its caller gives, and the caller must never give one
leaf index twice.
-/

open OracleComp OracleSpec

namespace leanXMSS.Spec

open Model

abbrev Bytes := List UInt8

/-- A computation that calls the permutation. -/
abbrev Perm := OracleComp RandomPermutationOracles

/-! ### Parameters -/

/-- The bytes of a hash value. -/
def N : ℕ := 18
/-- WOTS+C: `V` chains of `W` positions, digits of sum `T`. -/
def V : ℕ := 72
def W : ℕ := 4
def T : ℕ := 147
/-- The height of the tree: `2^H` one-time keys, one per leaf index. -/
def H : ℕ := 32
/-- The secret key keeps the levels of the tree from `CACHED` up; the signer rebuilds the levels
below, under the signed leaf. -/
def CACHED : ℕ := 10
/-- The bytes of a message. -/
def MSG_LEN : ℕ := 36
/-- The bytes of a signature: the randomizer, the chain values and the path, 1,890. -/
def SIG : ℕ := N + V * N + H * N
/-- The signer's search stops after this many attempts. -/
def ATTEMPTS : ℕ := 2 ^ 32

def TAG : Bytes := "leanXMSS".toUTF8.toList
/-- The context of a message, 26 bytes: the parameter set. -/
def CONTEXT : Bytes := "leanXMSS:n18:h32:w4v72T147".toUTF8.toList
/-- FIPS 205's framing of a message under a context: `0x00 ‖ len(CONTEXT) ‖ CONTEXT`. -/
def FRAME : Bytes := [0x00, 0x1a] ++ CONTEXT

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

/-- A range of leaf indices `first..=last` that a key can sign at (`0 ≤ first ≤ last < 2^H`).
The full key has `first = 0` and `last = 2^H - 1`; any smaller range prunes the subtrees outside it,
replacing each with a surrogate node derived from the seed. -/
structure LeafRange where
  first : ℕ
  last : ℕ
  first_le_last : first ≤ last
  last_lt : last < 2 ^ H
deriving DecidableEq

/-- The full tree: all `2^H` leaf indices `0..=2^H - 1`. -/
def LeafRange.full : LeafRange := ⟨0, 2 ^ H - 1, by decide, by decide⟩

/-- Whether a leaf index `e` lies in the active leaf range `r`: `r.first ≤ e ≤ r.last`. -/
def LeafRange.contains (r : LeafRange) (e : Fin (2 ^ H)) : Prop :=
  r.first ≤ e.val ∧ e.val ≤ r.last

instance (r : LeafRange) : DecidablePred r.contains := fun e ↦
  inferInstanceAs (Decidable (r.first ≤ e.val ∧ e.val ≤ r.last))

/-- The calls of `π` of key generation for a leaf range `r`: `1` for `P ‖ SK.prf`, `236` per
active one-time key, and for each level `z < H`, the active internal nodes at level `z + 1` plus
the left/right surrogate calls at level `z`. For `LeafRange.full` this is `1,017,907,249,152`. -/
def keygenCalls (r : LeafRange) : ℕ :=
  1 + (r.last + 1 - r.first) * 236 +
    ((List.range H).map fun z ↦
      (r.last / 2 ^ (z + 1) + 1 - r.first / 2 ^ (z + 1)) +
      (if r.first / 2 ^ z % 2 = 1 then 1 else 0) +
      (if r.last / 2 ^ z % 2 = 0 then 1 else 0)).sum

/-- `count` secrets from one SHAKE256 call, `N` bytes each, in order. -/
def secrets (P S : Bytes) (count : ℕ) (address : Bytes) : Perm (List Bytes) :=
  (chunks · N) <$> shake256 (P ++ address ++ S) (count * N)

/-- A surrogate node `(z, j)` for a pruned subtree outside the key's leaf range. -/
def surrogate (P S : Bytes) (z j : ℕ) : Perm Bytes :=
  (·.getD 0 []) <$> secrets P S 1 (adrs SURROGATE 0 z j)

/-- The levels `0` to `height` of a tree above `leaves`, the leaves from index `first` on: level `z`
holds the nodes from `first / 2^z` to `(first + leaves.length - 1) / 2^z`; `node z j x` hashes the
two children `x` of node `j` at height `z`, and `other z c` supplies any child outside the slice. -/
def merkle (node : ℕ → ℕ → Bytes → Perm Bytes) (other : ℕ → ℕ → Perm Bytes) (first : ℕ) :
    (height : ℕ) → List Bytes → Perm (List (List Bytes))
  | 0, leaves => pure [leaves]
  | height + 1, leaves => do
      let levels ← merkle node other first height leaves
      let low := levels.getLastD []
      let lowBase := first / 2 ^ height
      let highBase := first / 2 ^ (height + 1)
      let highLast := (first + leaves.length - 1) / 2 ^ (height + 1)
      let child (c : ℕ) : Perm Bytes :=
        if lowBase ≤ c ∧ c < lowBase + low.length then pure (low.getD (c - lowBase) [])
        else other height c
      let high ← (List.range' highBase (highLast + 1 - highBase)).mapM fun j ↦ do
        let l ← child (2 * j)
        let r ← child (2 * j + 1)
        node (height + 1) j (l ++ r)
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

/-- The secret key: the seed, the public parameter, the randomizer's secret, the root, the key's
active leaf range `first..=last`, and the active nodes of levels `CACHED` to `H` of the tree,
level `CACHED + k` at `upper[k]` indexed from `first / 2^(CACHED + k)`. -/
structure SecretKey where
  S : Bytes
  P : Bytes
  prf : Bytes
  root : Bytes
  first : ℕ
  last : ℕ
  upper : List (List Bytes)

/-- The key of the 32-byte seed `S` over the leaf range `first..=last` (preconditions:
`S.length = 32` and `first ≤ last < 2 ^ H`): `P` and the randomizer's secret from one SHAKE256 call
whose input binds `first` and `last`; the public key is `root ‖ P`. Every one-time key in
`first..=last` is hashed, and subtrees outside the range are replaced by surrogate nodes. -/
def keygen (S : Bytes) (first : ℕ := 0) (last : ℕ := 2 ^ H - 1) : Perm (Bytes × SecretKey) := do
  let o ← shake256 (TAG ++ List.replicate 2 0 ++ be 4 first ++ be 4 last ++ adrs KEYS ++ S) (N + 32)
  let P := o.take N
  let prf := o.drop N
  let leaves ← (List.range' first (last + 1 - first)).mapM fun e ↦ wotsPk P S e
  let levels ← merkle (treeNode P) (surrogate P S) first H leaves
  let root := (levels.getD H []).getD 0 []
  pure (root ++ P, ⟨S, P, prf, root, first, last, levels.drop CACHED⟩)

/-- The least randomizer `R0 + c`, big-endian modulo `2^(8 N)`, `c` from `c` on, whose digits sum to
`T`, with the digits, in `attempts` tries. -/
def randomizer (P root : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) :
    (attempts c : ℕ) → Perm (Option (Bytes × List ℕ))
  | 0, _ => pure none
  | attempts + 1, c => do
      let R := be N ((R0 + c) % 2 ^ (8 * N))
      let x ← digits P root e m R
      if x.sum = T then pure (some (R, x)) else randomizer P root e m R0 attempts (c + 1)

/-- The path of leaf `e`: the active levels below `CACHED` rebuilt from the active one-time keys in
the `2^CACHED`-leaf block containing `e`, the active levels from `CACHED` up read from the key, and
any sibling outside the key's leaf range derived as a surrogate node. -/
def path (sk : SecretKey) (e : ℕ) : Perm (List Bytes) := do
  let block := e / 2 ^ CACHED * 2 ^ CACHED
  let bFirst := max sk.first block
  let bLast := min sk.last (block + 2 ^ CACHED - 1)
  let leaves ← (List.range' bFirst (bLast + 1 - bFirst)).mapM fun idx ↦ wotsPk sk.P sk.S idx
  let lower ← merkle (treeNode sk.P) (surrogate sk.P sk.S) bFirst CACHED leaves
  (List.range H).mapM fun z ↦ do
    let sib := (e / 2 ^ z).xor 1
    if sk.first / 2 ^ z ≤ sib ∧ sib ≤ sk.last / 2 ^ z then
      if z < CACHED then pure ((lower.getD z []).getD (sib - bFirst / 2 ^ z) [])
      else pure ((sk.upper.getD (z - CACHED) []).getD (sib - sk.first / 2 ^ z) [])
    else
      surrogate sk.P sk.S z sib

/-- The signature of `m` at leaf index `e`: the least randomizer from `R0` on whose digits sum to
`T`, the chains opened at its digits, the path. -/
def sign (sk : SecretKey) (e : ℕ) (m : Bytes) : Perm (Option Bytes) := do
  if m.length ≠ MSG_LEN ∨ e < sk.first ∨ sk.last < e ∨ 2 ^ H ≤ e then pure none else do
    let o ← keccak256 (sk.prf ++ sk.P ++ FRAME ++ m ++ be 4 e)
    let some (R, x) ← randomizer sk.P sk.root e m (toNat (o.take N)) ATTEMPTS 0 | pure none
    let starts ← wotsSecrets sk.P sk.S e
    let values ← starts.zipIdx.mapM fun (start, i) ↦ chain sk.P e i start 0 (x.getD i 0)
    let path ← path sk e
    pure (some (R ++ values.flatten ++ path.flatten))

def verify (pk : Bytes) (e : ℕ) (m sig : Bytes) : Perm Bool := do
  if pk.length ≠ 2 * N ∨ 2 ^ H ≤ e ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG then pure false else do
    let root := pk.take N
    let P := pk.drop N
    let some leaf ← wotsPkFromSig P root e m (sig.take N) ((sig.drop N).take (V * N))
      | pure false
    let top ← climb (treeNode P) leaf e (chunks (sig.drop (N + V * N)) N)
    pure (top == root)

/-! ### The scheme in the model -/

/-- leanXMSS: a uniform 32-byte seed, key generation parametrized by any contiguous leaf range
`r : LeafRange`, leaf indices below `2^H` (with signing active on `r.contains` and returning `none`
outside it, while verification accepts any leaf index below `2^H`), messages of `MSG_LEN` bytes, and
signatures as bytes. -/
noncomputable def scheme :
    SignatureScheme (Vector UInt8 32) LeafRange Bytes SecretKey (Fin (2 ^ H))
      (Vector UInt8 MSG_LEN) Bytes where
  sampleSeed := $ᵗ Vector UInt8 32
  inRange r e := r.contains e
  generateKeys seed r := keygen seed.toList r.first r.last
  sign secretKey e message := sign secretKey e.val message.toList
  verify publicKey e message signature := verify publicKey e.val message.toList signature

end leanXMSS.Spec
