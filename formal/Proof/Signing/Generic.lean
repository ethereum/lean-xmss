module

public import Proof.Spec.Costs
public import Proof.Generic.HashSignatures

@[expose] public section

/-!
# The scheme over any two hashes

The algorithms of `Scheme/Spec.lean`, written over any monad `M`, any hash `kh : Bytes → M Bytes`
(Keccak-256) and any extendable-output hash `sh : Bytes → XofRead → M Bytes` (SHAKE256, read to the
call's length) (`Gen`): with `M` the model's computations and the two sponges over `π` they are the
specification's algorithms (`keygen_eq`, `signTries_eq`, `verify_eq`); with `M` the computations
that query two hash oracles they are the oracle form of the random-oracle steps; with `M = Id` they
are the scheme under a fixed permutation. A map of monads that keeps `pure` and `>>=` commutes with
every algorithm (`MonadMap`, `MonadMap.keygen`, …), which relates the three.
-/

open OracleComp OracleSpec

namespace leanXMSS.Spec.Gen

open HashSig (XofRead)

section Algorithms

variable {M : Type → Type} [Monad M] (kh : Bytes → M Bytes) (sh : Bytes → XofRead → M Bytes)

def th (P address x : Bytes) : M Bytes :=
  (·.take N) <$> kh (P ++ address ++ x)

def chain (P : Bytes) (e i : ℕ) (value : Bytes) (start stop : ℕ) : M Bytes :=
  (List.range' start (stop - start)).foldlM (fun value j ↦ th kh P (adrs CHAIN e i j) value) value

/-- The `V` digits of a digest, two bits each, most significant first in each byte. -/
def digitsOf (d : Bytes) : List ℕ :=
  (List.range V).map fun i ↦ (d.getD (i / 4) 0).toNat / 4 ^ (3 - i % 4) % 4

/-- The input of the digest of `m` at leaf index `e` under the randomizer `R`. -/
def digestInput (P root : Bytes) (e : ℕ) (m R : Bytes) : Bytes :=
  R ++ P ++ root ++ FRAME ++ m ++ be 4 e

def digits (P root : Bytes) (e : ℕ) (m R : Bytes) : M (List ℕ) := do
  let d ← kh (digestInput P root e m R)
  pure (digitsOf d)

def wotsSecrets (P S : Bytes) (e : ℕ) : M (List Bytes) :=
  (chunks · N) <$> sh (P ++ adrs WOTS_PRF e ++ S) .chains

def wotsPk (P S : Bytes) (e : ℕ) : M Bytes := do
  let starts ← wotsSecrets sh P S e
  let ends ← starts.zipIdx.mapM fun (x, i) ↦ chain kh P e i x 0 (W - 1)
  th kh P (adrs WOTS_PK e) ends.flatten

def wotsPkFromSig (P root : Bytes) (e : ℕ) (m R values : Bytes) : M (Option Bytes) := do
  let x ← digits kh P root e m R
  if x.sum ≠ T then pure none else do
    let ends ← (chunks values N).zipIdx.mapM fun (value, i) ↦ chain kh P e i value (x.getD i 0) (W - 1)
    some <$> th kh P (adrs WOTS_PK e) ends.flatten

def surrogate (P S : Bytes) (z j : ℕ) : M Bytes :=
  (·.getD 0 []) <$> (chunks · N) <$> sh (P ++ adrs SURROGATE 0 z j ++ S) .surrogate

def treeNode (P : Bytes) : ℕ → ℕ → Bytes → M Bytes :=
  fun z j x ↦ th kh P (adrs TREE 0 z j) x

def merkle (node : ℕ → ℕ → Bytes → M Bytes) (other : ℕ → ℕ → M Bytes) (first : ℕ) :
    (height : ℕ) → List Bytes → M (List (List Bytes))
  | 0, leaves => pure [leaves]
  | height + 1, leaves => do
      let levels ← merkle node other first height leaves
      let low := levels.getLastD []
      let lowBase := first / 2 ^ height
      let highBase := first / 2 ^ (height + 1)
      let highLast := (first + leaves.length - 1) / 2 ^ (height + 1)
      let child (c : ℕ) : M Bytes :=
        if lowBase ≤ c ∧ c < lowBase + low.length then pure (low.getD (c - lowBase) [])
        else other height c
      let high ← (List.range' highBase (highLast + 1 - highBase)).mapM fun j ↦ do
        let l ← child (2 * j)
        let r ← child (2 * j + 1)
        node (height + 1) j (l ++ r)
      pure (levels ++ [high])

def climb (node : ℕ → ℕ → Bytes → M Bytes) (value : Bytes) (e : ℕ) (path : List Bytes) :
    M Bytes :=
  path.zipIdx.foldlM (fun value (sibling, z) ↦
    node (z + 1) (e / 2 ^ (z + 1))
      (if e / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value)) value

/-- The input of the SHAKE256 call of the keys for leaf range `first..=last`. -/
def keysInput (first last : ℕ) (S : Bytes) : Bytes :=
  TAG ++ List.replicate 2 0 ++ be 4 first ++ be 4 last ++ adrs KEYS ++ S

/-- Key generation over leaf range `first..=last`, a tree of height `h`, the levels from `c` up
kept (the scheme's: `r.first`, `r.last`, `H`, `CACHED`). -/
def keygenWith (first last h c : ℕ) (S : Bytes) : M (Bytes × SecretKey) := do
  let o ← sh (keysInput first last S) .keys
  let P := o.take N
  let prf := o.drop N
  let leaves ← (List.range' first (last + 1 - first)).mapM fun e ↦ wotsPk kh sh P S e
  let levels ← merkle (treeNode kh P) (surrogate sh P S) first h leaves
  let root := (levels.getD h []).getD 0 []
  pure (root ++ P, ⟨S, P, prf, root, first, last, levels.drop c⟩)

def keygen (first last : ℕ) (S : Bytes) : M (Bytes × SecretKey) :=
  keygenWith kh sh first last H CACHED S

def randomizerTries (P root : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) :
    (attempts c : ℕ) → M (Option (Bytes × List ℕ) × ℕ)
  | 0, _ => pure (none, 0)
  | attempts + 1, c => do
      let R := be N ((R0 + c) % 2 ^ (8 * N))
      let x ← digits kh P root e m R
      if x.sum = T then pure (some (R, x), 1)
      else (fun r ↦ (r.1, r.2 + 1)) <$> randomizerTries P root e m R0 attempts (c + 1)

/-- The path, the levels below `c` rebuilt, in a tree of height `h` (the scheme's: `CACHED`,
`H`). -/
def pathWith (c h : ℕ) (sk : SecretKey) (e : ℕ) : M (List Bytes) := do
  let block := e / 2 ^ c * 2 ^ c
  let bFirst := max sk.first block
  let bLast := min sk.last (block + 2 ^ c - 1)
  let leaves ← (List.range' bFirst (bLast + 1 - bFirst)).mapM fun idx ↦ wotsPk kh sh sk.P sk.S idx
  let lower ← merkle (treeNode kh sk.P) (surrogate sh sk.P sk.S) bFirst c leaves
  (List.range h).mapM fun z ↦ do
    let sib := (e / 2 ^ z).xor 1
    if sk.first / 2 ^ z ≤ sib ∧ sib ≤ sk.last / 2 ^ z then
      if z < c then pure ((lower.getD z []).getD (sib - bFirst / 2 ^ z) [])
      else pure ((sk.upper.getD (z - c) []).getD (sib - sk.first / 2 ^ z) [])
    else
      surrogate sh sk.P sk.S z sib

def path (sk : SecretKey) (e : ℕ) : M (List Bytes) := pathWith kh sh CACHED H sk e

/-- The input of `R0`. -/
def prfInput (sk : SecretKey) (e : ℕ) (m : Bytes) : Bytes :=
  sk.prf ++ sk.P ++ FRAME ++ m ++ be 4 e

/-- The signer with `A` attempts, the path of `pathWith c h`, leaf indices in `sk.first..=sk.last`
and below `B` (the scheme's: `ATTEMPTS`, `CACHED`, `H`, `2^H`). -/
def signTriesWith (A c h B : ℕ) (sk : SecretKey) (e : ℕ) (m : Bytes) : M (Option Bytes × ℕ) := do
  if m.length ≠ MSG_LEN ∨ e < sk.first ∨ sk.last < e ∨ B ≤ e then pure (none, 0) else do
    let o ← kh (prfInput sk e m)
    let r ← randomizerTries kh sk.P sk.root e m (toNat (o.take N)) A 0
    match r with
    | (none, tries) => pure (none, tries)
    | (some (R, x), tries) => do
      let starts ← wotsSecrets sh sk.P sk.S e
      let values ← starts.zipIdx.mapM fun (start, i) ↦ chain kh sk.P e i start 0 (x.getD i 0)
      let path ← pathWith kh sh c h sk e
      pure (some (R ++ values.flatten ++ path.flatten), tries)

def signTries (sk : SecretKey) (e : ℕ) (m : Bytes) : M (Option Bytes × ℕ) :=
  signTriesWith kh sh ATTEMPTS CACHED H (2 ^ H) sk e m

def verify (pk : Bytes) (e : ℕ) (m sig : Bytes) : M Bool := do
  if pk.length ≠ 2 * N ∨ 2 ^ H ≤ e ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG then pure false else do
    let root := pk.take N
    let P := pk.drop N
    let some leaf ← wotsPkFromSig kh P root e m (sig.take N) ((sig.drop N).take (V * N))
      | pure false
    let top ← climb (treeNode kh P) leaf e (chunks (sig.drop (N + V * N)) N)
    pure (top == root)

end Algorithms

/-! ### The specification is the scheme over Keccak-256 and SHAKE256 -/

/-- SHAKE256 over `π`, read to the length of a call. -/
def shake (d : Bytes) (k : XofRead) : Perm Bytes := shake256 d k.bytes

theorem merkle_eq (P S : Bytes) (first : ℕ) :
    ∀ height leaves, Spec.merkle (Spec.treeNode P) (Spec.surrogate P S) first height leaves =
      merkle (treeNode keccak256 P) (surrogate shake P S) first height leaves
  | 0, _ => rfl
  | height + 1, leaves => by
    rw [Spec.merkle, merkle, merkle_eq P S first height leaves]
    rfl

theorem randomizerTries_eq (P root : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) :
    ∀ attempts c, Spec.randomizerTries P root e m R0 attempts c =
      randomizerTries keccak256 P root e m R0 attempts c
  | 0, _ => rfl
  | attempts + 1, c => by
    rw [Spec.randomizerTries, randomizerTries]
    simp only [randomizerTries_eq P root e m R0 attempts (c + 1)]
    rfl

theorem keygen_eq (S : Bytes) (first last : ℕ) :
    Spec.keygen S first last = keygen keccak256 shake first last S := by
  unfold Spec.keygen keygen keygenWith
  simp only [merkle_eq]
  rfl

theorem path_eq (sk : SecretKey) (e : ℕ) : Spec.path sk e = path keccak256 shake sk e := by
  unfold Spec.path path pathWith
  simp only [merkle_eq]
  rfl

theorem signTries_eq (sk : SecretKey) (e : ℕ) (m : Bytes) :
    Spec.signTries sk e m = signTries keccak256 shake sk e m := by
  unfold Spec.signTries signTries signTriesWith
  simp only [randomizerTries_eq, path_eq]
  rfl

theorem verify_eq (pk : Bytes) (e : ℕ) (m sig : Bytes) :
    Spec.verify pk e m sig = verify keccak256 pk e m sig := rfl

/-! ### Maps of monads -/

/-- A map of monads: it keeps `pure` and `>>=`. -/
structure MonadMap (M M' : Type → Type) [Monad M] [Monad M'] where
  app : ∀ {α : Type}, M α → M' α
  app_pure : ∀ {α : Type} (a : α), app (pure a) = pure a
  app_bind : ∀ {α β : Type} (x : M α) (f : α → M β), app (x >>= f) = app x >>= fun a ↦ app (f a)

namespace MonadMap

variable {M M' : Type → Type} [Monad M] [Monad M'] [LawfulMonad M] [LawfulMonad M']
  (φ : MonadMap M M') {α β γ : Type}

theorem app_map (f : α → β) (x : M α) : φ.app (f <$> x) = f <$> φ.app x := by
  rw [← bind_pure_comp, φ.app_bind, ← bind_pure_comp]
  simp only [φ.app_pure]

theorem app_mapM (f : α → M β) : ∀ l : List α, φ.app (l.mapM f) = l.mapM fun a ↦ φ.app (f a)
  | [] => by simp only [List.mapM_nil, φ.app_pure]
  | a :: l => by
    simp only [List.mapM_cons, φ.app_bind, φ.app_pure, app_mapM f l]

omit [LawfulMonad M] [LawfulMonad M'] in
theorem app_foldlM (f : β → α → M β) : ∀ (l : List α) (b : β),
    φ.app (l.foldlM f b) = l.foldlM (fun b a ↦ φ.app (f b a)) b
  | [], b => by simp only [List.foldlM_nil, φ.app_pure]
  | a :: l, b => by
    simp only [List.foldlM_cons, φ.app_bind, app_foldlM f l]

omit [LawfulMonad M] [LawfulMonad M'] in
theorem app_ite (p : Prop) [Decidable p] (x y : M α) :
    φ.app (if p then x else y) = if p then φ.app x else φ.app y := by
  split <;> rfl

variable (kh : Bytes → M Bytes) (sh : Bytes → XofRead → M Bytes)

local notation "kh'" => fun d ↦ φ.app (kh d)
local notation "sh'" => fun d k ↦ φ.app (sh d k)

theorem th (P address x : Bytes) :
    φ.app (Gen.th kh P address x) = Gen.th (kh') P address x := by
  simp only [Gen.th, app_map]

theorem chain (P : Bytes) (e i : ℕ) (value : Bytes) (start stop : ℕ) :
    φ.app (Gen.chain kh P e i value start stop) = Gen.chain (kh') P e i value start stop := by
  simp only [Gen.chain, app_foldlM, th]

theorem digits (P root : Bytes) (e : ℕ) (m R : Bytes) :
    φ.app (Gen.digits kh P root e m R) = Gen.digits (kh') P root e m R := by
  simp only [Gen.digits, φ.app_bind, φ.app_pure]

theorem wotsSecrets (P S : Bytes) (e : ℕ) :
    φ.app (Gen.wotsSecrets sh P S e) = Gen.wotsSecrets (sh') P S e := by
  simp only [Gen.wotsSecrets, app_map]

theorem wotsPk (P S : Bytes) (e : ℕ) :
    φ.app (Gen.wotsPk kh sh P S e) = Gen.wotsPk (kh') (sh') P S e := by
  simp only [Gen.wotsPk, φ.app_bind, app_mapM, th, chain, wotsSecrets]

theorem wotsPkFromSig (P root : Bytes) (e : ℕ) (m R values : Bytes) :
    φ.app (Gen.wotsPkFromSig kh P root e m R values) =
      Gen.wotsPkFromSig (kh') P root e m R values := by
  simp only [Gen.wotsPkFromSig, φ.app_bind, digits, app_ite, φ.app_pure, app_mapM, chain, app_map,
    th]

theorem surrogate (P S : Bytes) (z j : ℕ) :
    φ.app (Gen.surrogate sh P S z j) = Gen.surrogate (sh') P S z j := by
  simp only [Gen.surrogate, app_map]

theorem merkle (node : ℕ → ℕ → Bytes → M Bytes) (other : ℕ → ℕ → M Bytes) (first : ℕ) :
    ∀ height leaves,
    φ.app (Gen.merkle node other first height leaves) =
      Gen.merkle (fun z j x ↦ φ.app (node z j x)) (fun z c ↦ φ.app (other z c)) first height leaves
  | 0, _ => by simp only [Gen.merkle, φ.app_pure]
  | height + 1, leaves => by
    simp only [Gen.merkle, φ.app_bind, φ.app_pure, app_mapM, app_ite,
      merkle node other first height leaves]

theorem treeNode (P : Bytes) :
    (fun z j x ↦ φ.app (Gen.treeNode kh P z j x)) = Gen.treeNode (kh') P := by
  funext z j x
  exact th φ kh _ _ _

theorem surrogate_fn (P S : Bytes) :
    (fun z c ↦ φ.app (Gen.surrogate sh P S z c)) = Gen.surrogate (sh') P S := by
  funext z c
  exact surrogate φ sh P S z c

theorem climb (node : ℕ → ℕ → Bytes → M Bytes) (value : Bytes) (e : ℕ) (path : List Bytes) :
    φ.app (Gen.climb node value e path) = Gen.climb (fun z j x ↦ φ.app (node z j x)) value e path := by
  simp only [Gen.climb, app_foldlM]

theorem keygenWith (first last h c : ℕ) (S : Bytes) :
    φ.app (Gen.keygenWith kh sh first last h c S) = Gen.keygenWith (kh') (sh') first last h c S := by
  simp only [Gen.keygenWith, φ.app_bind, φ.app_pure, app_mapM, wotsPk, merkle, treeNode,
    surrogate_fn]

theorem keygen (first last : ℕ) (S : Bytes) :
    φ.app (Gen.keygen kh sh first last S) = Gen.keygen (kh') (sh') first last S :=
  keygenWith φ kh sh first last _ _ S

theorem randomizerTries (P root : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) : ∀ attempts c,
    φ.app (Gen.randomizerTries kh P root e m R0 attempts c) =
      Gen.randomizerTries (kh') P root e m R0 attempts c
  | 0, _ => by simp only [Gen.randomizerTries, φ.app_pure]
  | attempts + 1, c => by
    simp only [Gen.randomizerTries, φ.app_bind, digits, app_ite, φ.app_pure, app_map,
      randomizerTries P root e m R0 attempts (c + 1)]

theorem pathWith (c h : ℕ) (sk : SecretKey) (e : ℕ) :
    φ.app (Gen.pathWith kh sh c h sk e) = Gen.pathWith (kh') (sh') c h sk e := by
  simp only [Gen.pathWith, φ.app_bind, φ.app_pure, app_mapM, app_ite, wotsPk, merkle, treeNode,
    surrogate]

theorem signTriesWith (A c h B : ℕ) (sk : SecretKey) (e : ℕ) (m : Bytes) :
    φ.app (Gen.signTriesWith kh sh A c h B sk e m) =
      Gen.signTriesWith (kh') (sh') A c h B sk e m := by
  unfold Gen.signTriesWith
  rw [app_ite, φ.app_pure, φ.app_bind]
  congr 1
  refine bind_congr fun o ↦ ?_
  rw [φ.app_bind, randomizerTries]
  refine bind_congr fun r ↦ ?_
  rcases r with ⟨_ | ⟨R, x⟩, tries⟩
  · exact φ.app_pure _
  · simp only [φ.app_bind, φ.app_pure, app_mapM, wotsSecrets, chain, pathWith]

theorem signTries (sk : SecretKey) (e : ℕ) (m : Bytes) :
    φ.app (Gen.signTries kh sh sk e m) = Gen.signTries (kh') (sh') sk e m :=
  signTriesWith φ kh sh _ _ _ _ sk e m

theorem verify (pk : Bytes) (e : ℕ) (m sig : Bytes) :
    φ.app (Gen.verify kh pk e m sig) = Gen.verify (kh') pk e m sig := by
  unfold Gen.verify
  simp only [app_ite, φ.app_pure, φ.app_bind, wotsPkFromSig]
  congr 1
  refine bind_congr fun leaf ↦ ?_
  rcases leaf with _ | leaf
  · exact φ.app_pure _
  · simp only [φ.app_bind, φ.app_pure, climb, treeNode]

end MonadMap

/-- `simulateQ` is a map of monads. -/
noncomputable def simulateMap {ι : Type} {spec : OracleSpec ι} {M' : Type → Type} [Monad M']
    [LawfulMonad M'] (impl : QueryImpl spec M') : MonadMap (OracleComp spec) M' where
  app x := simulateQ impl x
  app_pure a := simulateQ_pure impl a
  app_bind x f := simulateQ_bind impl x f

/-- `pure` from `Id` is a map of monads. -/
def pureMap (M' : Type → Type) [Monad M'] [LawfulMonad M'] : MonadMap Id M' where
  app x := pure x.run
  app_pure _ := rfl
  app_bind x f := by simp

end leanXMSS.Spec.Gen
