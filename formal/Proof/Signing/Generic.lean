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

def treeNode (P : Bytes) : ℕ → ℕ → Bytes → M Bytes :=
  fun z j x ↦ th kh P (adrs TREE 0 z j) x

def merkle (node : ℕ → ℕ → Bytes → M Bytes) (first : ℕ) :
    (height : ℕ) → List Bytes → M (List (List Bytes))
  | 0, leaves => pure [leaves]
  | height + 1, leaves => do
      let levels ← merkle node first height leaves
      let low := levels.getLastD []
      let high ← (List.range (low.length / 2)).mapM fun j ↦
        node (height + 1) (first / 2 ^ (height + 1) + j) (low.getD (2 * j) [] ++ low.getD (2 * j + 1) [])
      pure (levels ++ [high])

def climb (node : ℕ → ℕ → Bytes → M Bytes) (value : Bytes) (e : ℕ) (path : List Bytes) :
    M Bytes :=
  path.zipIdx.foldlM (fun value (sibling, z) ↦
    node (z + 1) (e / 2 ^ (z + 1))
      (if e / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value)) value

/-- The input of the SHAKE256 call of the keys pruned to the leaf indices below `2^b`. -/
def keysInput (S : Bytes) (b : ℕ) : Bytes :=
  TAG ++ List.replicate 4 0 ++ be 4 0 ++ be 4 (2 ^ b - 1) ++ adrs KEYS ++ S

def surrogate (P S : Bytes) (z : ℕ) : M Bytes :=
  (·.getD 0 []) <$> ((chunks · N) <$> sh (P ++ adrs SURROGATE 0 z 1 ++ S) .surrogate)

def spine (P S : Bytes) (z : ℕ) (top : Bytes) : (k : ℕ) → M (List (List Bytes))
  | 0 => pure [[top]]
  | k + 1 => do
      let s ← surrogate sh P S z
      let up ← treeNode kh P (z + 1) 0 (top ++ s)
      pure ([top, s] :: (← spine P S (z + 1) up k))

/-- Key generation pruned to the leaf indices below `2^b`, the levels from `min c b` up kept (the
scheme's: `c = CACHED`). -/
def keygenWith (b c : ℕ) (S : Bytes) : M (Bytes × SecretKey) := do
  let o ← sh (keysInput S b) .keys
  let P := o.take N
  let prf := o.drop N
  let leaves ← (List.range (2 ^ b)).mapM fun e ↦ wotsPk kh sh P S e
  let kept ← merkle (treeNode kh P) 0 b leaves
  let levels := kept.dropLast ++ (← spine kh sh P S b ((kept.getD b []).getD 0 []) (H - b))
  let root := (levels.getD H []).getD 0 []
  pure (P ++ root, ⟨S, P, prf, root, b, levels.drop (min c b)⟩)

def keygen (S : Bytes) (b : ℕ) : M (Bytes × SecretKey) := keygenWith kh sh b CACHED S

def randomizerTries (P root : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) :
    (attempts c : ℕ) → M (Option (Bytes × List ℕ) × ℕ)
  | 0, _ => pure (none, 0)
  | attempts + 1, c => do
      let R := be N ((R0 + c) % 2 ^ (8 * N))
      let x ← digits kh P root e m R
      if x.sum = T then pure (some (R, x), 1)
      else (fun r ↦ (r.1, r.2 + 1)) <$> randomizerTries P root e m R0 attempts (c + 1)

/-- The path, the levels below `min c b` rebuilt, in a tree of height `h` (the scheme's: `CACHED`,
`H`). -/
def pathWith (c h : ℕ) (sk : SecretKey) (e : ℕ) : M (List Bytes) := do
  let c := min c sk.b
  let first := e / 2 ^ c * 2 ^ c
  let leaves ← (List.range (2 ^ c)).mapM fun j ↦ wotsPk kh sh sk.P sk.S (first + j)
  let lower ← merkle (treeNode kh sk.P) first c leaves
  pure ((List.range h).map fun z ↦
    if z < c then (lower.getD z []).getD ((e / 2 ^ z).xor 1 - first / 2 ^ z) []
    else (sk.upper.getD (z - c) []).getD ((e / 2 ^ z).xor 1) [])

def path (sk : SecretKey) (e : ℕ) : M (List Bytes) := pathWith kh sh CACHED H sk e

/-- The input of `R0`. -/
def prfInput (sk : SecretKey) (e : ℕ) (m : Bytes) : Bytes :=
  sk.prf ++ sk.P ++ FRAME ++ m ++ be 4 e

/-- The signer with `A` attempts, the path of `pathWith c h`, leaf indices below `B` (the scheme's:
`ATTEMPTS`, `CACHED`, `H`, `2^b`). -/
def signTriesWith (A c h B : ℕ) (sk : SecretKey) (e : ℕ) (m : Bytes) : M (Option Bytes × ℕ) := do
  if m.length ≠ MSG_LEN ∨ B ≤ e then pure (none, 0) else do
    let o ← kh (prfInput sk e m)
    let r ← randomizerTries kh sk.P sk.root e m (toNat (o.take N)) A 0
    match r with
    | (none, tries) => pure (none, tries)
    | (some (R, x), tries) => do
      let starts ← wotsSecrets sh sk.P sk.S e
      let values ← starts.zipIdx.mapM fun (start, i) ↦ chain kh sk.P e i start 0 (x.getD i 0)
      let path ← pathWith kh sh c h sk e
      pure (some (be 4 e ++ R ++ values.flatten ++ path.flatten), tries)

def signTries (sk : SecretKey) (e : ℕ) (m : Bytes) : M (Option Bytes × ℕ) :=
  signTriesWith kh sh ATTEMPTS CACHED H (2 ^ sk.b) sk e m

def verify (pk m sig : Bytes) : M Bool := do
  if pk.length ≠ 2 * N ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG then pure false else do
    let P := pk.take N
    let root := pk.drop N
    let e := toNat (sig.take 4)
    let some leaf ← wotsPkFromSig kh P root e m ((sig.drop 4).take N) ((sig.drop (4 + N)).take (V * N))
      | pure false
    let top ← climb (treeNode kh P) leaf e (chunks (sig.drop (4 + N + V * N)) N)
    pure (top == root)

end Algorithms

/-! ### The specification is the scheme over Keccak-256 and SHAKE256 -/

/-- SHAKE256 over `π`, read to the length of a call. -/
def shake (d : Bytes) (k : XofRead) : Perm Bytes := shake256 d k.bytes

theorem merkle_eq (P : Bytes) (first : ℕ) :
    ∀ height leaves, Spec.merkle (Spec.treeNode P) first height leaves =
      merkle (treeNode keccak256 P) first height leaves
  | 0, _ => rfl
  | height + 1, leaves => by
    rw [Spec.merkle, merkle, merkle_eq P first height leaves]
    rfl

theorem randomizerTries_eq (P root : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) :
    ∀ attempts c, Spec.randomizerTries P root e m R0 attempts c =
      randomizerTries keccak256 P root e m R0 attempts c
  | 0, _ => rfl
  | attempts + 1, c => by
    rw [Spec.randomizerTries, randomizerTries]
    simp only [randomizerTries_eq P root e m R0 attempts (c + 1)]
    rfl

theorem spine_eq (P S : Bytes) : ∀ z top k, Spec.spine P S z top k = spine keccak256 shake P S z top k
  | _, _, 0 => rfl
  | z, top, k + 1 => by
    rw [Spec.spine, spine]
    simp only [spine_eq P S (z + 1)]
    rfl

theorem keygen_eq (S : Bytes) (b : Fin (H + 1)) : Spec.keygen S b = keygen keccak256 shake S b := by
  unfold Spec.keygen keygen keygenWith
  simp only [merkle_eq, spine_eq]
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

theorem verify_eq (pk m sig : Bytes) : Spec.verify pk m sig = verify keccak256 pk m sig := rfl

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

theorem merkle (node : ℕ → ℕ → Bytes → M Bytes) (first : ℕ) : ∀ height leaves,
    φ.app (Gen.merkle node first height leaves) =
      Gen.merkle (fun z j x ↦ φ.app (node z j x)) first height leaves
  | 0, _ => by simp only [Gen.merkle, φ.app_pure]
  | height + 1, leaves => by
    simp only [Gen.merkle, φ.app_bind, φ.app_pure, app_mapM, merkle node first height leaves]

theorem treeNode (P : Bytes) :
    (fun z j x ↦ φ.app (Gen.treeNode kh P z j x)) = Gen.treeNode (kh') P := by
  funext z j x
  exact th φ kh _ _ _

theorem climb (node : ℕ → ℕ → Bytes → M Bytes) (value : Bytes) (e : ℕ) (path : List Bytes) :
    φ.app (Gen.climb node value e path) = Gen.climb (fun z j x ↦ φ.app (node z j x)) value e path := by
  simp only [Gen.climb, app_foldlM]

theorem surrogate (P S : Bytes) (z : ℕ) :
    φ.app (Gen.surrogate sh P S z) = Gen.surrogate (sh') P S z := by
  simp only [Gen.surrogate, app_map]

theorem spine (P S : Bytes) : ∀ z top k,
    φ.app (Gen.spine kh sh P S z top k) = Gen.spine (kh') (sh') P S z top k
  | _, _, 0 => by simp only [Gen.spine, φ.app_pure]
  | z, top, k + 1 => by
    simp only [Gen.spine, φ.app_bind, φ.app_pure, surrogate, th, Gen.treeNode,
      spine P S (z + 1)]

theorem keygenWith (b c : ℕ) (S : Bytes) :
    φ.app (Gen.keygenWith kh sh b c S) = Gen.keygenWith (kh') (sh') b c S := by
  simp only [Gen.keygenWith, φ.app_bind, φ.app_pure, app_mapM, wotsPk, merkle, treeNode, spine]

theorem keygen (S : Bytes) (b : ℕ) : φ.app (Gen.keygen kh sh S b) = Gen.keygen (kh') (sh') S b :=
  keygenWith φ kh sh _ _ S

theorem randomizerTries (P root : Bytes) (e : ℕ) (m : Bytes) (R0 : ℕ) : ∀ attempts c,
    φ.app (Gen.randomizerTries kh P root e m R0 attempts c) =
      Gen.randomizerTries (kh') P root e m R0 attempts c
  | 0, _ => by simp only [Gen.randomizerTries, φ.app_pure]
  | attempts + 1, c => by
    simp only [Gen.randomizerTries, φ.app_bind, digits, app_ite, φ.app_pure, app_map,
      randomizerTries P root e m R0 attempts (c + 1)]

theorem pathWith (c h : ℕ) (sk : SecretKey) (e : ℕ) :
    φ.app (Gen.pathWith kh sh c h sk e) = Gen.pathWith (kh') (sh') c h sk e := by
  simp only [Gen.pathWith, φ.app_bind, φ.app_pure, app_mapM, wotsPk, merkle, treeNode]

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

theorem verify (pk m sig : Bytes) :
    φ.app (Gen.verify kh pk m sig) = Gen.verify (kh') pk m sig := by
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
