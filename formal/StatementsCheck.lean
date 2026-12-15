import leanXMSS

/-!
This file checks the headline theorem types, model definitions, and the listed scheme definitions and
parameters against recorded values. It adds no axioms.
-/

/-! ## The headline theorems -/

/--
info: leanXMSS.security : leanXMSS.Model.StronglyUnforgeable leanXMSS.Spec.scheme
  {leanXMSS.Model.QueryKind.direct, leanXMSS.Model.QueryKind.verifier} 159
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.security

/--
info: leanXMSS.fixedCosts : leanXMSS.Model.CostsAtMost leanXMSS.Spec.scheme 1142461300736 126
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.fixedCosts

/--
info: leanXMSS.signingCost : leanXMSS.Model.SignsWithin leanXMSS.Spec.scheme 9627535 fun q =>
  (↑q + 1) * 2⁻¹ ^ 160
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.signingCost

/--
info: leanXMSS.correctness : leanXMSS.Model.Correct leanXMSS.Spec.scheme fun q => (↑q + 2 ^ 41) ^ 2 * 2⁻¹ ^ 508
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.correctness

/--
info: @leanXMSS.randomPermutationModelEquiv : ∀ {α : Type}
  (game : OracleComp leanXMSS.Model.RandomPermutationOracles α),
  leanXMSS.Model.runWithRandomPermutation game =ᵈ do
    let σ ← leanXMSS.Model.uniformPermutation
    simulateQ (leanXMSS.Model.permutationImpl σ) game
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.randomPermutationModelEquiv

/--
info: @leanXMSS.randomPermutationModelEquiv_prEvent : ∀ {α : Type}
  (game : OracleComp leanXMSS.Model.RandomPermutationOracles α) (p : α → Prop),
  Pr{let x ← leanXMSS.Model.runWithRandomPermutation game}[p x] =
    Pr{let x ←
          do
            let σ ← leanXMSS.Model.uniformPermutation
            simulateQ (leanXMSS.Model.permutationImpl σ) game}[p x]
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.randomPermutationModelEquiv_prEvent

/-! ## The scheme of the theorems is the one of `Scheme/Spec.lean` -/

/--
info: def leanXMSS.Spec.scheme : leanXMSS.Model.SignatureScheme (Vector UInt8 32) leanXMSS.Spec.Bytes leanXMSS.Spec.SecretKey
  (Fin (2 ^ leanXMSS.Spec.H)) (Vector UInt8 leanXMSS.Spec.MSG_LEN) leanXMSS.Spec.Bytes :=
{ sampleSeed := $ᵗ Vector UInt8 32, generateKeys := fun seed => leanXMSS.Spec.keygen seed.toList,
  sign := fun secretKey e message => leanXMSS.Spec.sign secretKey (↑e) message.toList,
  verify := fun publicKey e message signature => leanXMSS.Spec.verify publicKey (↑e) message.toList signature }
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.scheme

example : leanXMSS.Spec.scheme.generateKeys = fun seed ↦ leanXMSS.Spec.keygen seed.toList := rfl
example : leanXMSS.Spec.scheme.sign =
    fun sk (e : Fin (2 ^ leanXMSS.Spec.H)) (m : Vector UInt8 leanXMSS.Spec.MSG_LEN) ↦ leanXMSS.Spec.sign sk e m.toList :=
  rfl
example : leanXMSS.Spec.scheme.verify =
    fun pk (e : Fin (2 ^ leanXMSS.Spec.H)) (m : Vector UInt8 leanXMSS.Spec.MSG_LEN) signature ↦
      leanXMSS.Spec.verify pk e m.toList signature :=
  rfl

/-! The key generation: the derivation of `P` and `SK.prf` (the tag, its padding to `N` bytes, the first and last
leaf index), the one-time keys and the tree. -/

/--
info: def leanXMSS.Spec.keygen : leanXMSS.Spec.Bytes → leanXMSS.Spec.Perm (leanXMSS.Spec.Bytes × leanXMSS.Spec.SecretKey) :=
fun S => do
  let o ←
    leanXMSS.Spec.shake256
        (leanXMSS.Spec.TAG ++ List.replicate 4 0 ++ leanXMSS.Spec.be 4 0 ++
              leanXMSS.Spec.be 4 (2 ^ leanXMSS.Spec.H - 1) ++
            leanXMSS.Spec.adrs leanXMSS.Spec.KEYS ++
          S)
        (leanXMSS.Spec.N + 32)
  have P : List UInt8 := List.take leanXMSS.Spec.N o
  have prf : List UInt8 := List.drop leanXMSS.Spec.N o
  let leaves ← List.mapM (fun e => leanXMSS.Spec.wotsPk P S e) (List.range (2 ^ leanXMSS.Spec.H))
  let levels ← leanXMSS.Spec.merkle (leanXMSS.Spec.treeNode P) 0 leanXMSS.Spec.H leaves
  have root : leanXMSS.Spec.Bytes := (levels.getD leanXMSS.Spec.H []).getD 0 []
  pure (root ++ P, { S := S, P := P, prf := prf, root := root, upper := List.drop leanXMSS.Spec.CACHED levels })
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.keygen

example : leanXMSS.Spec.TAG = "leanXMSS".toUTF8.toList := rfl
example : leanXMSS.Spec.TAG.length + 4 + 4 + 4 = leanXMSS.Spec.N := by decide +kernel

/-! Signing and the equations of its randomizer search. -/

/--
info: def leanXMSS.Spec.sign : leanXMSS.Spec.SecretKey →
  ℕ → leanXMSS.Spec.Bytes → leanXMSS.Spec.Perm (Option leanXMSS.Spec.Bytes) :=
fun sk e m =>
  if List.length m ≠ leanXMSS.Spec.MSG_LEN ∨ 2 ^ leanXMSS.Spec.H ≤ e then pure none
  else do
    let o ← leanXMSS.Spec.keccak256 (sk.prf ++ sk.P ++ leanXMSS.Spec.FRAME ++ m ++ leanXMSS.Spec.be 4 e)
    let __x ←
      leanXMSS.Spec.randomizer sk.P sk.root e m (leanXMSS.Spec.toNat (List.take leanXMSS.Spec.N o))
          leanXMSS.Spec.ATTEMPTS 0
    match __x with
      | some (R, x) => do
        let starts ← leanXMSS.Spec.wotsSecrets sk.P sk.S e
        let values ←
          List.mapM
              (fun x_1 =>
                match x_1 with
                | (start, i) => leanXMSS.Spec.chain sk.P e i start 0 (x.getD i 0))
              starts.zipIdx
        let path ← leanXMSS.Spec.path sk e
        pure (some (R ++ values.flatten ++ path.flatten))
      | x => pure none
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.sign

/--
info: leanXMSS.Spec.randomizer.eq_1 : ∀ (P root : leanXMSS.Spec.Bytes) (e : ℕ) (m : leanXMSS.Spec.Bytes) (R0 x : ℕ),
  leanXMSS.Spec.randomizer P root e m R0 0 x = pure none
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.Spec.randomizer.eq_1

/--
info: leanXMSS.Spec.randomizer.eq_2 : ∀ (P root : leanXMSS.Spec.Bytes) (e : ℕ) (m : leanXMSS.Spec.Bytes) (R0 x attempts : ℕ),
  leanXMSS.Spec.randomizer P root e m R0 attempts.succ x = do
    let x_1 ← leanXMSS.Spec.digits P root e m (leanXMSS.Spec.be leanXMSS.Spec.N ((R0 + x) % 2 ^ (8 * leanXMSS.Spec.N)))
    if x_1.sum = leanXMSS.Spec.T then
        pure (some (leanXMSS.Spec.be leanXMSS.Spec.N ((R0 + x) % 2 ^ (8 * leanXMSS.Spec.N)), x_1))
      else leanXMSS.Spec.randomizer P root e m R0 attempts (x + 1)
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.Spec.randomizer.eq_2

/--
info: def leanXMSS.Spec.path : leanXMSS.Spec.SecretKey → ℕ → leanXMSS.Spec.Perm (List leanXMSS.Spec.Bytes) :=
fun sk e =>
  have first := e / 2 ^ leanXMSS.Spec.CACHED * 2 ^ leanXMSS.Spec.CACHED;
  do
  let leaves ← List.mapM (fun j => leanXMSS.Spec.wotsPk sk.P sk.S (first + j)) (List.range (2 ^ leanXMSS.Spec.CACHED))
  let lower ← leanXMSS.Spec.merkle (leanXMSS.Spec.treeNode sk.P) first leanXMSS.Spec.CACHED leaves
  pure
      (List.map
        (fun z =>
          if z < leanXMSS.Spec.CACHED then (lower.getD z []).getD ((e / 2 ^ z).xor 1 - first / 2 ^ z) []
          else (sk.upper.getD (z - leanXMSS.Spec.CACHED) []).getD ((e / 2 ^ z).xor 1) [])
        (List.range leanXMSS.Spec.H))
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.path

/-! Verification: the lengths it accepts, the split of the signature, the one-time key and the root. -/

/--
info: def leanXMSS.Spec.verify : leanXMSS.Spec.Bytes →
  ℕ → leanXMSS.Spec.Bytes → leanXMSS.Spec.Bytes → leanXMSS.Spec.Perm Bool :=
fun pk e m sig =>
  if
      List.length pk ≠ 2 * leanXMSS.Spec.N ∨
        2 ^ leanXMSS.Spec.H ≤ e ∨ List.length m ≠ leanXMSS.Spec.MSG_LEN ∨ List.length sig ≠ leanXMSS.Spec.SIG then
    pure false
  else
    have root := List.take leanXMSS.Spec.N pk;
    have P := List.drop leanXMSS.Spec.N pk;
    do
    let __x ←
      leanXMSS.Spec.wotsPkFromSig P root e m (List.take leanXMSS.Spec.N sig)
          (List.take (leanXMSS.Spec.V * leanXMSS.Spec.N) (List.drop leanXMSS.Spec.N sig))
    match __x with
      | some leaf => do
        let top ←
          leanXMSS.Spec.climb (leanXMSS.Spec.treeNode P) leaf e
              (leanXMSS.Spec.chunks (List.drop (leanXMSS.Spec.N + leanXMSS.Spec.V * leanXMSS.Spec.N) sig)
                leanXMSS.Spec.N)
        pure (top == root)
      | x => pure false
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.verify

/--
info: def leanXMSS.Spec.wotsPkFromSig : leanXMSS.Spec.Bytes →
  leanXMSS.Spec.Bytes →
    ℕ →
      leanXMSS.Spec.Bytes →
        leanXMSS.Spec.Bytes → leanXMSS.Spec.Bytes → leanXMSS.Spec.Perm (Option leanXMSS.Spec.Bytes) :=
fun P root e m R values => do
  let x ← leanXMSS.Spec.digits P root e m R
  if x.sum ≠ leanXMSS.Spec.T then pure none
    else do
      let ends ←
        List.mapM
            (fun x_1 =>
              match x_1 with
              | (value, i) => leanXMSS.Spec.chain P e i value (x.getD i 0) (leanXMSS.Spec.W - 1))
            (leanXMSS.Spec.chunks values leanXMSS.Spec.N).zipIdx
      some <$> leanXMSS.Spec.th P (leanXMSS.Spec.adrs leanXMSS.Spec.WOTS_PK e) ends.flatten
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.wotsPkFromSig

/--
info: def leanXMSS.Spec.climb : (ℕ → ℕ → leanXMSS.Spec.Bytes → leanXMSS.Spec.Perm leanXMSS.Spec.Bytes) →
  leanXMSS.Spec.Bytes → ℕ → List leanXMSS.Spec.Bytes → leanXMSS.Spec.Perm leanXMSS.Spec.Bytes :=
fun node value e path =>
  List.foldlM
    (fun value x =>
      match x with
      | (sibling, z) =>
        node (z + 1) (e / 2 ^ (z + 1)) (if e / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value))
    value path.zipIdx
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.climb

/-! WOTS+C and the tree: the digest's input and its digits, the secrets, the chains and the nodes (`merkle`
and `parents`, structural recursions: their equations). -/

/--
info: def leanXMSS.Spec.digits : leanXMSS.Spec.Bytes →
  leanXMSS.Spec.Bytes → ℕ → leanXMSS.Spec.Bytes → leanXMSS.Spec.Bytes → leanXMSS.Spec.Perm (List ℕ) :=
fun P root e m R => do
  let d ← leanXMSS.Spec.keccak256 (R ++ P ++ root ++ leanXMSS.Spec.FRAME ++ m ++ leanXMSS.Spec.be 4 e)
  pure (List.map (fun i => (List.getD d (i / 4) 0).toNat / 4 ^ (3 - i % 4) % 4) (List.range leanXMSS.Spec.V))
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.digits

/--
info: def leanXMSS.Spec.wotsPk : leanXMSS.Spec.Bytes → leanXMSS.Spec.Bytes → ℕ → leanXMSS.Spec.Perm leanXMSS.Spec.Bytes :=
fun P S e => do
  let starts ← leanXMSS.Spec.wotsSecrets P S e
  let ends ←
    List.mapM
        (fun x =>
          match x with
          | (x, i) => leanXMSS.Spec.chain P e i x 0 (leanXMSS.Spec.W - 1))
        starts.zipIdx
  leanXMSS.Spec.th P (leanXMSS.Spec.adrs leanXMSS.Spec.WOTS_PK e) ends.flatten
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.wotsPk

/--
info: def leanXMSS.Spec.wotsSecrets : leanXMSS.Spec.Bytes →
  leanXMSS.Spec.Bytes → ℕ → leanXMSS.Spec.Perm (List leanXMSS.Spec.Bytes) :=
fun P S e => leanXMSS.Spec.secrets P S leanXMSS.Spec.V (leanXMSS.Spec.adrs leanXMSS.Spec.WOTS_PRF e)
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.wotsSecrets

/--
info: def leanXMSS.Spec.secrets : leanXMSS.Spec.Bytes →
  leanXMSS.Spec.Bytes → ℕ → leanXMSS.Spec.Bytes → leanXMSS.Spec.Perm (List leanXMSS.Spec.Bytes) :=
fun P S count address =>
  (fun x => leanXMSS.Spec.chunks x leanXMSS.Spec.N) <$>
    leanXMSS.Spec.shake256 (P ++ address ++ S) (count * leanXMSS.Spec.N)
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.secrets

/--
info: def leanXMSS.Spec.chain : leanXMSS.Spec.Bytes →
  ℕ → ℕ → leanXMSS.Spec.Bytes → ℕ → ℕ → leanXMSS.Spec.Perm leanXMSS.Spec.Bytes :=
fun P e i value start stop =>
  List.foldlM (fun value j => leanXMSS.Spec.th P (leanXMSS.Spec.adrs leanXMSS.Spec.CHAIN e i j) value) value
    (List.range' start (stop - start))
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.chain

/--
info: def leanXMSS.Spec.treeNode : leanXMSS.Spec.Bytes →
  ℕ → ℕ → leanXMSS.Spec.Bytes → leanXMSS.Spec.Perm leanXMSS.Spec.Bytes :=
fun P z j x => leanXMSS.Spec.th P (leanXMSS.Spec.adrs leanXMSS.Spec.TREE 0 z j) x
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.treeNode

/--
info: leanXMSS.Spec.merkle.eq_1 : ∀ (node : ℕ → ℕ → leanXMSS.Spec.Bytes → leanXMSS.Spec.Perm leanXMSS.Spec.Bytes) (first : ℕ)
  (x : List leanXMSS.Spec.Bytes), leanXMSS.Spec.merkle node first 0 x = pure [x]
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.Spec.merkle.eq_1

/--
info: leanXMSS.Spec.merkle.eq_2 : ∀ (node : ℕ → ℕ → leanXMSS.Spec.Bytes → leanXMSS.Spec.Perm leanXMSS.Spec.Bytes) (first : ℕ)
  (x : List leanXMSS.Spec.Bytes) (height : ℕ),
  leanXMSS.Spec.merkle node first height.succ x = do
    let levels ← leanXMSS.Spec.merkle node first height x
    let high ← leanXMSS.Spec.parents (node (height + 1)) (first / 2 ^ (height + 1)) (levels.getLastD [])
    pure (levels ++ [high])
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.Spec.merkle.eq_2

/--
info: leanXMSS.Spec.parents.eq_1 : ∀ (node : ℕ → leanXMSS.Spec.Bytes → leanXMSS.Spec.Perm leanXMSS.Spec.Bytes) (x : ℕ)
  (left right : leanXMSS.Spec.Bytes) (children : List leanXMSS.Spec.Bytes),
  leanXMSS.Spec.parents node x (left :: right :: children) = do
    let parent ← node x (left ++ right)
    let rest ← leanXMSS.Spec.parents node (x + 1) children
    pure (parent :: rest)
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.Spec.parents.eq_1

/--
info: leanXMSS.Spec.parents.eq_2 : ∀ (node : ℕ → leanXMSS.Spec.Bytes → leanXMSS.Spec.Perm leanXMSS.Spec.Bytes) (x : ℕ)
  (x_1 : List leanXMSS.Spec.Bytes),
  (∀ (left right : leanXMSS.Spec.Bytes) (children : List leanXMSS.Spec.Bytes),
      x_1 = left :: right :: children → False) →
    leanXMSS.Spec.parents node x x_1 = pure []
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.Spec.parents.eq_2

/-! Address tags, byte encodings and sponge entry points. `Tests/` checks the sponges against known answers. -/

/--
info: def leanXMSS.Spec.th : leanXMSS.Spec.Bytes →
  leanXMSS.Spec.Bytes → leanXMSS.Spec.Bytes → leanXMSS.Spec.Perm leanXMSS.Spec.Bytes :=
fun P address x => (fun x => List.take leanXMSS.Spec.N x) <$> leanXMSS.Spec.keccak256 (P ++ address ++ x)
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.th

/--
info: def leanXMSS.Spec.adrs : ℕ → optParam ℕ 0 → optParam ℕ 0 → optParam ℕ 0 → leanXMSS.Spec.Bytes :=
fun typ keypair word2 word3 =>
  leanXMSS.Spec.be 1 0 ++ leanXMSS.Spec.be 8 0 ++ leanXMSS.Spec.be 1 typ ++ leanXMSS.Spec.be 4 keypair ++
      leanXMSS.Spec.be 4 word2 ++
    leanXMSS.Spec.be 4 word3
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.adrs

/--
info: def leanXMSS.Spec.CHAIN : ℕ :=
0
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.CHAIN

/--
info: def leanXMSS.Spec.WOTS_PK : ℕ :=
1
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.WOTS_PK

/--
info: def leanXMSS.Spec.TREE : ℕ :=
2
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.TREE

/--
info: def leanXMSS.Spec.WOTS_PRF : ℕ :=
5
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.WOTS_PRF

/--
info: def leanXMSS.Spec.KEYS : ℕ :=
9
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.KEYS

/--
info: def leanXMSS.Spec.be : ℕ → ℕ → leanXMSS.Spec.Bytes :=
fun width x => List.map (fun i => (x / 256 ^ i).toUInt8) (List.range width).reverse
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.be

/--
info: def leanXMSS.Spec.toNat : leanXMSS.Spec.Bytes → ℕ :=
fun x => List.foldl (fun n byte => 256 * n + byte.toNat) 0 x
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.toNat

/--
info: def leanXMSS.Spec.chunks : leanXMSS.Spec.Bytes → ℕ → List leanXMSS.Spec.Bytes :=
fun x size => List.toChunks size x
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.chunks

/--
info: def leanXMSS.Spec.keccak256 : leanXMSS.Spec.Bytes → leanXMSS.Spec.Perm leanXMSS.Spec.Bytes :=
fun data => leanXMSS.Keccak.digestBytes <$> leanXMSS.Keccak.keccak256With leanXMSS.Model.queryPermutation data
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.keccak256

/--
info: def leanXMSS.Spec.shake256 : leanXMSS.Spec.Bytes → ℕ → leanXMSS.Spec.Perm leanXMSS.Spec.Bytes :=
fun data length => Vector.toList <$> leanXMSS.Keccak.shake256With leanXMSS.Model.queryPermutation data length
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.shake256

/-! The byte strings, the computations over the permutation and the secret key. -/

/--
info: @[reducible] def leanXMSS.Spec.Bytes : Type :=
List UInt8
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.Bytes

/--
info: @[reducible] def leanXMSS.Spec.Perm.{u_1} : Type u_1 → Type u_1 :=
OracleComp leanXMSS.Model.RandomPermutationOracles
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.Perm

/--
info: structure leanXMSS.Spec.SecretKey : Type
number of parameters: 0
fields:
  leanXMSS.Spec.SecretKey.S : leanXMSS.Spec.Bytes
  leanXMSS.Spec.SecretKey.P : leanXMSS.Spec.Bytes
  leanXMSS.Spec.SecretKey.prf : leanXMSS.Spec.Bytes
  leanXMSS.Spec.SecretKey.root : leanXMSS.Spec.Bytes
  leanXMSS.Spec.SecretKey.upper : List (List leanXMSS.Spec.Bytes)
constructor:
  leanXMSS.Spec.SecretKey.mk (S P prf root : leanXMSS.Spec.Bytes) (upper : List (List leanXMSS.Spec.Bytes)) :
    leanXMSS.Spec.SecretKey
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.SecretKey

/-! ## The parameters (`Scheme/Spec.lean`) -/

example : leanXMSS.Spec.N = 20 := rfl
example : leanXMSS.Spec.V = 80 := rfl
example : leanXMSS.Spec.W = 4 := rfl
example : leanXMSS.Spec.T = 160 := rfl
example : leanXMSS.Spec.H = 32 := rfl
example : leanXMSS.Spec.CACHED = 10 := rfl
example : leanXMSS.Spec.MSG_LEN = 40 := rfl
example : leanXMSS.Spec.SIG = 2260 := rfl
example : leanXMSS.Spec.ATTEMPTS = 4294967296 := rfl
example : leanXMSS.Spec.CONTEXT = "leanXMSS:h32w4T160".toUTF8.toList := rfl
example : leanXMSS.Spec.FRAME =
    [0x00, 0x12, 0x6c, 0x65, 0x61, 0x6e, 0x58, 0x4d, 0x53, 0x53, 0x3a, 0x68, 0x33, 0x32, 0x77, 0x34, 0x54, 0x31, 0x36, 0x30] := by
  decide +kernel


/-! ## The model

The random permutation model (`Model/RandomPermutationModel.lean`), stateful signature schemes over it
(`Model/SignatureScheme.lean`), correctness (`Model/Correctness.lean`), strong unforgeability
(`Model/SufCma.lean`) and the costs of the honest parties, the adaptive cost of signing included
(`Model/Costs.lean`). -/

/--
info: @[reducible] def leanXMSS.Model.KeccakState : Type :=
Vector UInt64 25
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.KeccakState

/--
info: inductive leanXMSS.Model.PermutationQuery : Type → Type
number of parameters: 1
constructors:
leanXMSS.Model.PermutationQuery.forward : {S : Type} → S → leanXMSS.Model.PermutationQuery S
leanXMSS.Model.PermutationQuery.inverse : {S : Type} → S → leanXMSS.Model.PermutationQuery S
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.PermutationQuery

/--
info: @[reducible] def leanXMSS.Model.permutationOracleSpec : (S : Type) → OracleSpec (leanXMSS.Model.PermutationQuery S) :=
fun S => OracleSpec.ofFn fun x => S
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.permutationOracleSpec

/--
info: @[reducible] def leanXMSS.Model.PermutationEdges : Type → Type :=
fun S => List (S × S)
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.PermutationEdges

/--
info: @leanXMSS.Model.forwardLookup : {S : Type} → [DecidableEq S] → leanXMSS.Model.PermutationEdges S → S → Option S
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.Model.forwardLookup

example {S : Type} [DecidableEq S] (x : S) : leanXMSS.Model.forwardLookup ([] : leanXMSS.Model.PermutationEdges S) x = none := rfl
example {S : Type} [DecidableEq S] (a b : S) (E : leanXMSS.Model.PermutationEdges S) (x : S) :
    leanXMSS.Model.forwardLookup ((a, b) :: E) x = if a = x then some b else leanXMSS.Model.forwardLookup E x := rfl

/--
info: @leanXMSS.Model.inverseLookup : {S : Type} → [DecidableEq S] → leanXMSS.Model.PermutationEdges S → S → Option S
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.Model.inverseLookup

example {S : Type} [DecidableEq S] (y : S) : leanXMSS.Model.inverseLookup ([] : leanXMSS.Model.PermutationEdges S) y = none := rfl
example {S : Type} [DecidableEq S] (a b : S) (E : leanXMSS.Model.PermutationEdges S) (y : S) :
    leanXMSS.Model.inverseLookup ((a, b) :: E) y = if b = y then some a else leanXMSS.Model.inverseLookup E y := rfl

/--
info: def leanXMSS.Model.uniformAvoiding : {S : Type} →
  [DecidableEq S] → [Fintype S] → [SampleableType S] → List S → ProbComp S :=
fun {S} [DecidableEq S] [Fintype S] [SampleableType S] excludedPoints =>
  if h : ∃ y, y ∉ excludedPoints then Subtype.val <$> ($ᵗ { y // y ∉ excludedPoints }) else $ᵗ S
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.uniformAvoiding

/--
info: def leanXMSS.Model.lazyRandomPermutation : {S : Type} →
  [DecidableEq S] →
    [Fintype S] →
      [SampleableType S] →
        QueryImpl (leanXMSS.Model.permutationOracleSpec S) (StateT (leanXMSS.Model.PermutationEdges S) ProbComp) :=
fun {S} [DecidableEq S] [Fintype S] [SampleableType S] x =>
  match x with
  | leanXMSS.Model.PermutationQuery.forward x =>
    StateT.mk fun E =>
      match leanXMSS.Model.forwardLookup E x with
      | some y => pure (y, E)
      | none => (fun y => (y, (x, y) :: E)) <$> leanXMSS.Model.uniformAvoiding (List.map Prod.snd E)
  | leanXMSS.Model.PermutationQuery.inverse y =>
    StateT.mk fun E =>
      match leanXMSS.Model.inverseLookup E y with
      | some x => pure (x, E)
      | none => (fun x => (x, (x, y) :: E)) <$> leanXMSS.Model.uniformAvoiding (List.map Prod.fst E)
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.lazyRandomPermutation

/--
info: def leanXMSS.Model.QueryCostAtMost : {ι : Type} →
  {spec : OracleSpec ι} → {α : Type} → OracleComp spec α → (ι → ℕ) → ℕ → Prop :=
fun {ι} {spec} {α} oa cost Q => oa.IsQueryBound Q (fun t b => cost t ≤ b) fun t b => b - cost t
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.QueryCostAtMost

/--
info: @[reducible] def leanXMSS.Model.RandomPermutationOracles : OracleSpec
  (ℕ ⊕ leanXMSS.Model.PermutationQuery leanXMSS.Model.KeccakState) :=
unifSpec + leanXMSS.Model.permutationOracleSpec leanXMSS.Model.KeccakState
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.RandomPermutationOracles

/--
info: def leanXMSS.Model.permutationCallCost : leanXMSS.Model.RandomPermutationOracles.Domain → ℕ :=
fun x =>
  match x with
  | Sum.inl val => 0
  | Sum.inr val => 1
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.permutationCallCost

/--
info: def leanXMSS.Model.queryPermutation : leanXMSS.Model.KeccakState →
  OracleComp leanXMSS.Model.RandomPermutationOracles leanXMSS.Model.KeccakState :=
fun x => liftM (OracleSpec.query (Sum.inr (leanXMSS.Model.PermutationQuery.forward x)))
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.queryPermutation

/--
info: def leanXMSS.Model.lazyRandomPermutationOracles : QueryImpl leanXMSS.Model.RandomPermutationOracles
  (StateT (leanXMSS.Model.PermutationEdges leanXMSS.Model.KeccakState) ProbComp) :=
fun x =>
  match x with
  | Sum.inl n => liftM (liftM (OracleSpec.query n))
  | Sum.inr q => leanXMSS.Model.lazyRandomPermutation q
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.lazyRandomPermutationOracles

/--
info: def leanXMSS.Model.runWithRandomPermutation : {α : Type} →
  OracleComp leanXMSS.Model.RandomPermutationOracles α → ProbComp α :=
fun {α} game => (simulateQ leanXMSS.Model.lazyRandomPermutationOracles game).run' []
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.runWithRandomPermutation

/--
info: def leanXMSS.Model.permutationImpl : Equiv.Perm leanXMSS.Model.KeccakState →
  QueryImpl leanXMSS.Model.RandomPermutationOracles ProbComp :=
fun σ x =>
  match x with
  | Sum.inl n => liftM (liftM (OracleSpec.query n))
  | Sum.inr (leanXMSS.Model.PermutationQuery.forward x) => pure (σ x)
  | Sum.inr (leanXMSS.Model.PermutationQuery.inverse y) => pure ((Equiv.symm σ) y)
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.permutationImpl

/--
info: def leanXMSS.Model.uniformPermutation : ProbComp (Equiv.Perm leanXMSS.Model.KeccakState) :=
$ᵗ Equiv.Perm leanXMSS.Model.KeccakState
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.uniformPermutation

/--
info: structure leanXMSS.Model.SignatureScheme (Seed PublicKey SecretKey Index Message Signature : Type) : Type
number of parameters: 6
fields:
  leanXMSS.Model.SignatureScheme.sampleSeed : ProbComp Seed
  leanXMSS.Model.SignatureScheme.generateKeys : Seed →
      OracleComp leanXMSS.Model.RandomPermutationOracles (PublicKey × SecretKey)
  leanXMSS.Model.SignatureScheme.sign : SecretKey →
      Index → Message → OracleComp leanXMSS.Model.RandomPermutationOracles (Option Signature)
  leanXMSS.Model.SignatureScheme.verify : PublicKey →
      Index → Message → Signature → OracleComp leanXMSS.Model.RandomPermutationOracles Bool
constructor:
  leanXMSS.Model.SignatureScheme.mk {Seed PublicKey SecretKey Index Message Signature : Type}
    (sampleSeed : ProbComp Seed)
    (generateKeys : Seed → OracleComp leanXMSS.Model.RandomPermutationOracles (PublicKey × SecretKey))
    (sign : SecretKey → Index → Message → OracleComp leanXMSS.Model.RandomPermutationOracles (Option Signature))
    (verify : PublicKey → Index → Message → Signature → OracleComp leanXMSS.Model.RandomPermutationOracles Bool) :
    leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.SignatureScheme

/--
info: def leanXMSS.Model.correctnessGame : {Seed PublicKey SecretKey Index Message Signature : Type} →
  leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
    OracleComp leanXMSS.Model.RandomPermutationOracles (Seed × Index × Message) →
      OracleComp leanXMSS.Model.RandomPermutationOracles Bool :=
fun {Seed PublicKey SecretKey Index Message Signature} scheme adversary => do
  let __x ← adversary
  match __x with
    | (seed, index, message) => do
      let __x ← scheme.generateKeys seed
      match __x with
        | (publicKey, secretKey) => do
          let response ← scheme.sign secretKey index message
          match response with
            | some signature => scheme.verify publicKey index message signature
            | none => pure false
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.correctnessGame

/--
info: def leanXMSS.Model.Correct : {Seed PublicKey SecretKey Index Message Signature : Type} →
  leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature → (ℕ → ENNReal) → Prop :=
fun {Seed PublicKey SecretKey Index Message Signature} scheme failure =>
  ∀ (q : ℕ) (adversary : OracleComp leanXMSS.Model.RandomPermutationOracles (Seed × Index × Message)),
    leanXMSS.Model.QueryCostAtMost adversary leanXMSS.Model.permutationCallCost q →
      Pr{let accepted ←
              leanXMSS.Model.runWithRandomPermutation
                  (leanXMSS.Model.correctnessGame scheme adversary)}[accepted = false] ≤
        failure q
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.Correct

/--
info: inductive leanXMSS.Model.QueryKind : Type
number of parameters: 0
constructors:
leanXMSS.Model.QueryKind.sign : leanXMSS.Model.QueryKind
leanXMSS.Model.QueryKind.direct : leanXMSS.Model.QueryKind
leanXMSS.Model.QueryKind.keygen : leanXMSS.Model.QueryKind
leanXMSS.Model.QueryKind.signer : leanXMSS.Model.QueryKind
leanXMSS.Model.QueryKind.verifier : leanXMSS.Model.QueryKind
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.QueryKind

/--
info: @[reducible] def leanXMSS.Model.QueryCounts : Type :=
leanXMSS.Model.QueryKind → ℕ
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.QueryCounts

/--
info: def leanXMSS.Model.QueryCounts.single : leanXMSS.Model.QueryKind → ℕ → leanXMSS.Model.QueryCounts :=
fun kind n => Pi.single kind n
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.QueryCounts.single

/--
info: @[reducible] def leanXMSS.Model.SigningOracle : (Index Message : Type) → Type → OracleSpec (Index × Message) :=
fun Index Message Signature => OracleSpec.ofFn fun x => Option Signature
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.SigningOracle

/--
info: def leanXMSS.Model.countedOracles : {Seed PublicKey SecretKey Index Message Signature : Type} →
  leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
    SecretKey →
      QueryImpl (leanXMSS.Model.RandomPermutationOracles + leanXMSS.Model.SigningOracle Index Message Signature)
        (StateT ((leanXMSS.Model.SigningOracle Index Message Signature).QueryLog × leanXMSS.Model.QueryCounts)
          (OracleComp leanXMSS.Model.RandomPermutationOracles)) :=
fun {Seed PublicKey SecretKey Index Message Signature} scheme secretKey x =>
  match x with
  | Sum.inl t => do
    modify fun state =>
        (state.1,
          state.2 +
            leanXMSS.Model.QueryCounts.single leanXMSS.Model.QueryKind.direct (leanXMSS.Model.permutationCallCost t))
    liftM (OracleSpec.query t)
  | Sum.inr request => do
    let __x ←
      liftM
          (leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost (scheme.sign secretKey request.1 request.2))
    match __x with
      | (answer, calls) => do
        modify fun state =>
            (state.1 ++ [⟨request, answer⟩],
              state.2 + leanXMSS.Model.QueryCounts.single leanXMSS.Model.QueryKind.sign 1 +
                leanXMSS.Model.QueryCounts.single leanXMSS.Model.QueryKind.signer calls)
        pure answer
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.countedOracles

/--
info: @[reducible] def leanXMSS.Model.NoIndexReused : {Index Message Signature : Type} →
  [DecidableEq Index] → (leanXMSS.Model.SigningOracle Index Message Signature).QueryLog → Prop :=
fun {Index Message Signature} [DecidableEq Index] log => (List.map (fun entry => entry.fst.1) log).Nodup
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.NoIndexReused

/--
info: def leanXMSS.Model.forgeryGame : {Seed PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    [DecidableEq Message] →
      [DecidableEq Signature] →
        leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
          (PublicKey →
              OracleComp
                (leanXMSS.Model.RandomPermutationOracles + leanXMSS.Model.SigningOracle Index Message Signature)
                (Index × Message × Signature)) →
            OracleComp leanXMSS.Model.RandomPermutationOracles (Bool × leanXMSS.Model.QueryCounts) :=
fun {Seed PublicKey SecretKey Index Message Signature} [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    scheme adversary =>
  do
  let seed ← liftM scheme.sampleSeed
  let __x ← leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost (scheme.generateKeys seed)
  match __x with
    | ((publicKey, secretKey), keygenCalls) => do
      let __x ← (simulateQ (leanXMSS.Model.countedOracles scheme secretKey) (adversary publicKey)).run ([], 0)
      match __x with
        | ((index, message, signature), log, counts) => do
          let __x ←
            leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost
                (scheme.verify publicKey index message signature)
          match __x with
            | (verified, verifierCalls) =>
              pure
                (verified && decide (leanXMSS.Model.NoIndexReused log) &&
                    decide ¬∃ entry ∈ log, entry.fst = (index, message) ∧ entry.snd = some signature,
                  counts + leanXMSS.Model.QueryCounts.single leanXMSS.Model.QueryKind.keygen keygenCalls +
                    leanXMSS.Model.QueryCounts.single leanXMSS.Model.QueryKind.verifier verifierCalls)
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.forgeryGame

/--
info: def leanXMSS.Model.advantage : {Seed PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    [DecidableEq Message] →
      [DecidableEq Signature] →
        leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
          (PublicKey →
              OracleComp
                (leanXMSS.Model.RandomPermutationOracles + leanXMSS.Model.SigningOracle Index Message Signature)
                (Index × Message × Signature)) →
            ENNReal :=
fun {Seed PublicKey SecretKey Index Message Signature} [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    scheme adversary =>
  Pr{let result ←
        leanXMSS.Model.runWithRandomPermutation (leanXMSS.Model.forgeryGame scheme adversary)}[result.1 = true]
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.advantage

/--
info: def leanXMSS.Model.HasQueryBound : {Seed PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    [DecidableEq Message] →
      [DecidableEq Signature] →
        leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
          Finset leanXMSS.Model.QueryKind →
            (PublicKey →
                OracleComp
                  (leanXMSS.Model.RandomPermutationOracles + leanXMSS.Model.SigningOracle Index Message Signature)
                  (Index × Message × Signature)) →
              ℕ → Prop :=
fun {Seed PublicKey SecretKey Index Message Signature} [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    scheme mode adversary q =>
  Pr{let result ←
          leanXMSS.Model.runWithRandomPermutation
              (leanXMSS.Model.forgeryGame scheme adversary)}[∑ kind ∈ mode, result.2 kind ≤ q] =
    1
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.HasQueryBound

/--
info: def leanXMSS.Model.StronglyUnforgeable : {Seed PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    [DecidableEq Message] →
      [DecidableEq Signature] →
        leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
          Finset leanXMSS.Model.QueryKind → ℕ → Prop :=
fun {Seed PublicKey SecretKey Index Message Signature} [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    scheme mode securityBits =>
  ∀ (q : ℕ),
    1 ≤ q →
      ∀
        (adversary :
          PublicKey →
            OracleComp (leanXMSS.Model.RandomPermutationOracles + leanXMSS.Model.SigningOracle Index Message Signature)
              (Index × Message × Signature)),
        leanXMSS.Model.HasQueryBound scheme mode adversary q →
          leanXMSS.Model.advantage scheme adversary ≤ ↑q * 2⁻¹ ^ securityBits
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.StronglyUnforgeable

/--
info: def leanXMSS.Model.withQueryCost : {ι : Type} →
  {spec : OracleSpec ι} → {α : Type} → (ι → ℕ) → OracleComp spec α → OracleComp spec (α × ℕ) :=
fun {ι} {spec} {α} cost oa =>
  OracleComp.construct (fun a => pure (a, 0))
    (fun t x next => do
      let u ← liftM (OracleSpec.query t)
      let r ← next u
      pure (r.1, cost t + r.2))
    oa
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.withQueryCost

/--
info: def leanXMSS.Model.ownCalls : {Index Message : Type} →
  leanXMSS.Model.RandomPermutationOracles.Domain ⊕ Index × Message → ℕ :=
fun {Index Message} x =>
  match x with
  | Sum.inl t => leanXMSS.Model.permutationCallCost t
  | Sum.inr val => 0
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.ownCalls

/--
info: def leanXMSS.Model.signingOracles : {Seed PublicKey SecretKey Index Message Signature : Type} →
  leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
    SecretKey →
      QueryImpl (leanXMSS.Model.RandomPermutationOracles + leanXMSS.Model.SigningOracle Index Message Signature)
        (StateT (leanXMSS.Model.SigningOracle Index Message Signature).QueryLog
          (OracleComp leanXMSS.Model.RandomPermutationOracles)) :=
fun {Seed PublicKey SecretKey Index Message Signature} scheme secretKey x =>
  match x with
  | Sum.inl t => liftM (OracleSpec.query t)
  | Sum.inr request => do
    let answer ← liftM (scheme.sign secretKey request.1 request.2)
    modify fun log => log ++ [⟨request, answer⟩]
    pure answer
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.signingOracles

/--
info: def leanXMSS.Model.signingCostGame : {Seed PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
      (PublicKey →
          OracleComp (leanXMSS.Model.RandomPermutationOracles + leanXMSS.Model.SigningOracle Index Message Signature)
            (Index × Message)) →
        OracleComp leanXMSS.Model.RandomPermutationOracles (Bool × Option Signature × ℕ) :=
fun {Seed PublicKey SecretKey Index Message Signature} [DecidableEq Index] scheme adversary => do
  let seed ← liftM scheme.sampleSeed
  let __x ← scheme.generateKeys seed
  match __x with
    | (publicKey, secretKey) => do
      let __x ← (simulateQ (leanXMSS.Model.signingOracles scheme secretKey) (adversary publicKey)).run []
      match __x with
        | ((index, message), log) => do
          let __x ←
            leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost (scheme.sign secretKey index message)
          match __x with
            | (answer, calls) =>
              pure (decide (leanXMSS.Model.NoIndexReused (log ++ [⟨(index, message), answer⟩])), answer, calls)
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.signingCostGame

/--
info: def leanXMSS.Model.SignsWithin : {Seed PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature → ℕ → (ℕ → ENNReal) → Prop :=
fun {Seed PublicKey SecretKey Index Message Signature} [DecidableEq Index] scheme calls failure =>
  ∀ (q : ℕ)
    (adversary :
      PublicKey →
        OracleComp (leanXMSS.Model.RandomPermutationOracles + leanXMSS.Model.SigningOracle Index Message Signature)
          (Index × Message)),
    (∀ (publicKey : PublicKey), leanXMSS.Model.QueryCostAtMost (adversary publicKey) leanXMSS.Model.ownCalls q) →
      Pr{let out ←
              leanXMSS.Model.runWithRandomPermutation
                  (leanXMSS.Model.signingCostGame scheme
                    adversary)}[out.1 = true ∧ (out.2.1 = none ∨ calls < out.2.2)] ≤
        failure q
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.SignsWithin

/--
info: structure leanXMSS.Model.CostsAtMost {Seed PublicKey SecretKey Index Message Signature : Type}
  (scheme : leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature)
  (keygenCalls verifyCalls : ℕ) : Prop
number of parameters: 9
fields:
  leanXMSS.Model.CostsAtMost.keygen : ∀ (seed : Seed),
      Pr{let out ←
              leanXMSS.Model.runWithRandomPermutation
                  (leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost
                    (scheme.generateKeys seed))}[keygenCalls < out.2] =
        0
  leanXMSS.Model.CostsAtMost.verify : ∀ (publicKey : PublicKey) (index : Index) (message : Message) (signature : Signature),
      Pr{let out ←
              leanXMSS.Model.runWithRandomPermutation
                  (leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost
                    (scheme.verify publicKey index message signature))}[verifyCalls < out.2] =
        0
constructor:
  leanXMSS.Model.CostsAtMost.mk {Seed PublicKey SecretKey Index Message Signature : Type}
    {scheme : leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature}
    {keygenCalls verifyCalls : ℕ}
    (keygen :
      ∀ (seed : Seed),
        Pr{let out ←
                leanXMSS.Model.runWithRandomPermutation
                    (leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost
                      (scheme.generateKeys seed))}[keygenCalls < out.2] =
          0)
    (verify :
      ∀ (publicKey : PublicKey) (index : Index) (message : Message) (signature : Signature),
        Pr{let out ←
                leanXMSS.Model.runWithRandomPermutation
                    (leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost
                      (scheme.verify publicKey index message signature))}[verifyCalls < out.2] =
          0) :
    leanXMSS.Model.CostsAtMost scheme keygenCalls verifyCalls
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.CostsAtMost


/-! ## The kernel checks every proof

The command fails if the options of `lakefile.toml`, or the command line, turn the kernel's type checking
off. -/

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "debug.skipKernelTC is set: the kernel does not check the proofs"
