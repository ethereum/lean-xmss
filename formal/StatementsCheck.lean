import leanXMSS

/-!
A check, not an assumption: this file adds no axiom and no declaration. It fails to build if a headline
theorem (`Statements/`), a definition of the model (`Model/`) or a parameter of the scheme (`Scheme/Spec.lean`)
is not the one written here.
-/

/-! ## The headline theorems -/

/--
info: leanXMSS.unforgeability : ∀ (b : Fin 33),
  have maxSignings := 2 ^ 32;
  leanXMSS.Model.StronglyUnforgeable (leanXMSS.Spec.scheme b) 1 maxSignings
    {leanXMSS.Model.QueryKind.direct, leanXMSS.Model.QueryKind.verifier} 159
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.unforgeability

/--
info: leanXMSS.unforgeabilityMultiUser : ∀ (b : Fin 33),
  have maxUsers := 2 ^ 40;
  have maxSignings := 2 ^ 32;
  leanXMSS.Model.StronglyUnforgeable (leanXMSS.Spec.scheme b) maxUsers maxSignings
    {leanXMSS.Model.QueryKind.direct, leanXMSS.Model.QueryKind.signingRequests, leanXMSS.Model.QueryKind.verifier} 158
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.unforgeabilityMultiUser

/--
info: leanXMSS.qrpmUnforgeability : ∀ (b : Fin 33) (q depth : ℕ),
  have maxSignings := 2 ^ 32;
  leanXMSS.Model.Quantum.StronglyUnforgeable (leanXMSS.Spec.scheme b) 1 depth maxSignings maxSignings
      {leanXMSS.Model.Quantum.QueryKind.direct} q (↑(1400 * q * depth + 2 ^ 28 * q) / 2 ^ 160 + 1 / 2 ^ 86) ∧
    (depth ≤ 2 ^ 40 →
      q ≤ 2 ^ 109 →
        leanXMSS.Model.Quantum.StronglyUnforgeable (leanXMSS.Spec.scheme b) 1 depth maxSignings maxSignings
          {leanXMSS.Model.Quantum.QueryKind.direct} q (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.qrpmUnforgeability

/--
info: leanXMSS.multiUserQrpmUnforgeability : ∀ (b : Fin 33) (q depth : ℕ),
  have maxUsers := 2 ^ 40;
  have maxSignings := 2 ^ 32;
  leanXMSS.Model.Quantum.StronglyUnforgeable (leanXMSS.Spec.scheme b) maxUsers depth maxSignings
      (maxUsers * maxSignings) {leanXMSS.Model.Quantum.QueryKind.direct} q
      (↑(1400 * q * depth + 2 ^ 28 * q) / 2 ^ 160 + 1 / 2 ^ 46) ∧
    (depth ≤ 2 ^ 40 →
      q ≤ 2 ^ 109 →
        leanXMSS.Model.Quantum.StronglyUnforgeable (leanXMSS.Spec.scheme b) maxUsers depth maxSignings
          (maxUsers * maxSignings) {leanXMSS.Model.Quantum.QueryKind.direct} q (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.multiUserQrpmUnforgeability

/--
info: leanXMSS.fixedCosts : ∀ (b : Fin 33),
  leanXMSS.Model.CostsAtMost (leanXMSS.Spec.scheme b) (266 * 2 ^ ↑b + 2 * (32 - ↑b)) 126
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.fixedCosts

/--
info: leanXMSS.signingCost : ∀ (b : Fin 33),
  leanXMSS.Model.SignsWithin (leanXMSS.Spec.scheme b) 9627535 fun q => (↑q + 1) * 2⁻¹ ^ 160
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.signingCost

/--
info: leanXMSS.correctness : ∀ (b : Fin 33),
  leanXMSS.Model.Correct (leanXMSS.Spec.scheme b) fun q => (↑q + 2 ^ 41) ^ 2 * 2⁻¹ ^ 508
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
info: def leanXMSS.Spec.scheme : (b : Fin (leanXMSS.Spec.H + 1)) →
  leanXMSS.Model.SignatureScheme (Vector UInt8 32) leanXMSS.Spec.Bytes leanXMSS.Spec.SecretKey (Fin (2 ^ ↑b))
    (Vector UInt8 leanXMSS.Spec.MSG_LEN) leanXMSS.Spec.Bytes :=
fun b =>
  { sampleSeed := $ᵗ Vector UInt8 32, generateKeys := fun seed => leanXMSS.Spec.keygen seed.toList b,
    sign := fun secretKey e message => leanXMSS.Spec.sign secretKey (↑e) message.toList,
    verify := fun publicKey message signature => leanXMSS.Spec.verify publicKey message.toList signature }
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.scheme

example (b : Fin (leanXMSS.Spec.H + 1)) :
    (leanXMSS.Spec.scheme b).generateKeys = fun seed ↦ leanXMSS.Spec.keygen seed.toList b := rfl
example (b : Fin (leanXMSS.Spec.H + 1)) : (leanXMSS.Spec.scheme b).sign =
    fun sk (e : Fin (2 ^ b.val)) (m : Vector UInt8 leanXMSS.Spec.MSG_LEN) ↦ leanXMSS.Spec.sign sk e m.toList :=
  rfl
example (b : Fin (leanXMSS.Spec.H + 1)) :
    (leanXMSS.Spec.scheme b).verify = fun pk m signature ↦ leanXMSS.Spec.verify pk m.toList signature := rfl
-- The verifier is the same for every pruning.
example (b b' : Fin (leanXMSS.Spec.H + 1)) : (leanXMSS.Spec.scheme b).verify = (leanXMSS.Spec.scheme b').verify :=
  rfl

/-! The key generation, pruned to the leaf indices below `2^b`: the derivation of `P` and `SK.prf` (the tag, its
padding to `N` bytes, the first and last leaf index), the `2^b` one-time keys and the tree above them, and from level
`b` up the spine: at each level the surrogate of node `1` and the node above. -/

/--
info: def leanXMSS.Spec.keygen : leanXMSS.Spec.Bytes →
  Fin (leanXMSS.Spec.H + 1) → leanXMSS.Spec.Perm (leanXMSS.Spec.Bytes × leanXMSS.Spec.SecretKey) :=
fun S b =>
  have b := ↑b;
  do
  let o ←
    leanXMSS.Spec.shake256
        (leanXMSS.Spec.TAG ++ List.replicate 4 0 ++ leanXMSS.Spec.be 4 0 ++ leanXMSS.Spec.be 4 (2 ^ b - 1) ++
            leanXMSS.Spec.adrs leanXMSS.Spec.KEYS ++
          S)
        (leanXMSS.Spec.N + 32)
  have P : List UInt8 := List.take leanXMSS.Spec.N o
  have prf : List UInt8 := List.drop leanXMSS.Spec.N o
  let leaves ← List.mapM (fun e => leanXMSS.Spec.wotsPk P S e) (List.range (2 ^ b))
  let kept ← leanXMSS.Spec.merkle (leanXMSS.Spec.treeNode P) 0 b leaves
  let __do_lift ← leanXMSS.Spec.spine P S b ((kept.getD b []).getD 0 []) (leanXMSS.Spec.H - b)
  have levels : List (List leanXMSS.Spec.Bytes) := kept.dropLast ++ __do_lift
  have root : leanXMSS.Spec.Bytes := (levels.getD leanXMSS.Spec.H []).getD 0 []
  pure
      (P ++ root,
        { S := S, P := P, prf := prf, root := root, b := b, upper := List.drop (min leanXMSS.Spec.CACHED b) levels })
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.keygen

/--
info: def leanXMSS.Spec.surrogate : leanXMSS.Spec.Bytes → leanXMSS.Spec.Bytes → ℕ → leanXMSS.Spec.Perm leanXMSS.Spec.Bytes :=
fun P S z => (fun x => x.getD 0 []) <$> leanXMSS.Spec.secrets P S 1 (leanXMSS.Spec.adrs leanXMSS.Spec.SURROGATE 0 z 1)
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.surrogate

example (P S : leanXMSS.Spec.Bytes) (z : ℕ) (top : leanXMSS.Spec.Bytes) :
    leanXMSS.Spec.spine P S z top 0 = pure [[top]] := rfl
example (P S : leanXMSS.Spec.Bytes) (z : ℕ) (top : leanXMSS.Spec.Bytes) (k : ℕ) :
    leanXMSS.Spec.spine P S z top (k + 1) = (do
      let s ← leanXMSS.Spec.surrogate P S z
      let up ← leanXMSS.Spec.treeNode P (z + 1) 0 (top ++ s)
      return [top, s] :: (← leanXMSS.Spec.spine P S (z + 1) up k)) := rfl

example : leanXMSS.Spec.TAG.length + 4 + 4 + 4 = leanXMSS.Spec.N := by decide +kernel

/-! The signer refuses the leaf indices of a pruned key from `2^b` up. -/

example (sk : leanXMSS.Spec.SecretKey) (e : ℕ) (m : leanXMSS.Spec.Bytes) (h : 2 ^ sk.b ≤ e) :
    leanXMSS.Spec.sign sk e m = pure none := by
  simp [leanXMSS.Spec.sign, h]

/-! ## The parameters (`Scheme/Spec.lean`) -/

example : leanXMSS.Spec.N = 20 := rfl
example : leanXMSS.Spec.V = 80 := rfl
example : leanXMSS.Spec.W = 4 := rfl
example : leanXMSS.Spec.T = 160 := rfl
example : leanXMSS.Spec.H = 32 := rfl
example : leanXMSS.Spec.CACHED = 10 := rfl
example : leanXMSS.Spec.MSG_LEN = 40 := rfl
example : leanXMSS.Spec.SIG = 2264 := rfl
example : leanXMSS.Spec.ATTEMPTS = 4294967296 := rfl
example : leanXMSS.Spec.TAG = "leanXMSS".toUTF8.toList := rfl
example : leanXMSS.Spec.CONTEXT = "leanXMSS:160-v1".toUTF8.toList ++ List.replicate 3 0 := rfl
example : leanXMSS.Spec.FRAME =
    [0x00, 0x12, 0x6c, 0x65, 0x61, 0x6e, 0x58, 0x4d, 0x53, 0x53, 0x3a, 0x31, 0x36, 0x30, 0x2d, 0x76, 0x31, 0x00, 0x00, 0x00] := by
  decide +kernel
example : leanXMSS.Spec.CHAIN = 0 := rfl
example : leanXMSS.Spec.WOTS_PK = 1 := rfl
example : leanXMSS.Spec.TREE = 2 := rfl
example : leanXMSS.Spec.WOTS_PRF = 5 := rfl
example : leanXMSS.Spec.SURROGATE = 8 := rfl
example : leanXMSS.Spec.KEYS = 9 := rfl


/-! ## The model

The random permutation model (`Model/RandomPermutationModel.lean`), stateful signature schemes over it
(`Model/SignatureScheme.lean`), correctness (`Model/Correctness.lean`), strong unforgeability with up to
`maxUsers` users (`Model/SufCma.lean`) and the costs of the honest parties, the adaptive cost of signing
included (`Model/Costs.lean`). -/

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
      Message → Signature → OracleComp leanXMSS.Model.RandomPermutationOracles Bool
constructor:
  leanXMSS.Model.SignatureScheme.mk {Seed PublicKey SecretKey Index Message Signature : Type}
    (sampleSeed : ProbComp Seed)
    (generateKeys : Seed → OracleComp leanXMSS.Model.RandomPermutationOracles (PublicKey × SecretKey))
    (sign : SecretKey → Index → Message → OracleComp leanXMSS.Model.RandomPermutationOracles (Option Signature))
    (verify : PublicKey → Message → Signature → OracleComp leanXMSS.Model.RandomPermutationOracles Bool) :
    leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.SignatureScheme

/--
info: def leanXMSS.Model.correctnessGame : {Seed PublicKey SecretKey Index Message Signature : Type} →
  leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
    OracleComp leanXMSS.Model.RandomPermutationOracles (Seed × Index × Message) →
      OracleComp leanXMSS.Model.RandomPermutationOracles (Bool × ℕ) :=
fun {Seed PublicKey SecretKey Index Message Signature} scheme adversary => do
  let __x ← leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost adversary
  match __x with
    | ((seed, index, message), calls) => do
      let __x ← scheme.generateKeys seed
      match __x with
        | (publicKey, secretKey) => do
          let response ← scheme.sign secretKey index message
          match response with
            | some signature => do
              let __do_lift ← scheme.verify publicKey message signature
              pure (__do_lift, calls)
            | none => pure (false, calls)
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.correctnessGame

/--
info: def leanXMSS.Model.Correct : {Seed PublicKey SecretKey Index Message Signature : Type} →
  leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature → (ℕ → ENNReal) → Prop :=
fun {Seed PublicKey SecretKey Index Message Signature} scheme failure =>
  ∀ (q : ℕ) (adversary : OracleComp leanXMSS.Model.RandomPermutationOracles (Seed × Index × Message)),
    Pr{let z ← leanXMSS.Model.runWithRandomPermutation (leanXMSS.Model.correctnessGame scheme adversary)}[match z with
        | (accepted, adversaryCalls) => accepted = false ∧ adversaryCalls ≤ q] ≤
      failure q
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.Correct

/--
info: inductive leanXMSS.Model.QueryKind : Type
number of parameters: 0
constructors:
leanXMSS.Model.QueryKind.signingRequests : leanXMSS.Model.QueryKind
leanXMSS.Model.QueryKind.targetSigningRequests : leanXMSS.Model.QueryKind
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
info: def leanXMSS.Model.QueryCounts.work : leanXMSS.Model.QueryCounts → Finset leanXMSS.Model.QueryKind → ℕ :=
fun counts countingMode => ∑ kind ∈ countingMode, counts kind
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.QueryCounts.work

/--
info: @[reducible] def leanXMSS.Model.SigningOracle : (numUsers : ℕ) →
  (Index Message : Type) → Type → OracleSpec (Fin numUsers × Index × Message) :=
fun numUsers Index Message Signature => OracleSpec.ofFn fun x => Option Signature
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.SigningOracle

/--
info: @[reducible] def leanXMSS.Model.Adversary : ℕ → Type → Type → Type → Type → Type :=
fun numUsers PublicKey Index Message Signature =>
  (Fin numUsers → PublicKey) →
    OracleComp (leanXMSS.Model.RandomPermutationOracles + leanXMSS.Model.SigningOracle numUsers Index Message Signature)
      (Fin numUsers × Message × Signature)
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.Adversary

/--
info: @[reducible] def leanXMSS.Model.NoIndexReused : {Index Message Signature : Type} →
  [DecidableEq Index] →
    {numUsers : ℕ} → Fin numUsers → (leanXMSS.Model.SigningOracle numUsers Index Message Signature).QueryLog → Prop :=
fun {Index Message Signature} [DecidableEq Index] {numUsers} user log =>
  (List.map (fun entry => entry.fst.2.1) (List.filter (fun entry => decide (entry.fst.1 = user)) log)).Nodup
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.NoIndexReused

/--
info: structure leanXMSS.Model.GameResult : Type
number of parameters: 0
fields:
  leanXMSS.Model.GameResult.won : Bool
  leanXMSS.Model.GameResult.counts : leanXMSS.Model.QueryCounts
constructor:
  leanXMSS.Model.GameResult.mk (won : Bool) (counts : leanXMSS.Model.QueryCounts) : leanXMSS.Model.GameResult
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.GameResult

/--
info: def leanXMSS.Model.countedOracles : {Seed PublicKey SecretKey Index Message Signature : Type} →
  {numUsers : ℕ} →
    leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
      (Fin numUsers → SecretKey) →
        QueryImpl
          (leanXMSS.Model.RandomPermutationOracles + leanXMSS.Model.SigningOracle numUsers Index Message Signature)
          (StateT
            ((leanXMSS.Model.SigningOracle numUsers Index Message Signature).QueryLog × leanXMSS.Model.QueryCounts)
            (OracleComp leanXMSS.Model.RandomPermutationOracles)) :=
fun {Seed PublicKey SecretKey Index Message Signature} {numUsers} scheme secretKeys x =>
  match x with
  | Sum.inl t => do
    modify fun state =>
        (state.1,
          state.2 +
            leanXMSS.Model.QueryCounts.single leanXMSS.Model.QueryKind.direct (leanXMSS.Model.permutationCallCost t))
    liftM (OracleSpec.query t)
  | Sum.inr (user, index, message) => do
    let __x ←
      liftM
          (leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost
            (scheme.sign (secretKeys user) index message))
    match __x with
      | (answer, calls) => do
        modify fun state =>
            (state.1 ++ [⟨(user, index, message), answer⟩],
              state.2 + leanXMSS.Model.QueryCounts.single leanXMSS.Model.QueryKind.signingRequests 1 +
                leanXMSS.Model.QueryCounts.single leanXMSS.Model.QueryKind.signer calls)
        pure answer
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.countedOracles

/--
info: def leanXMSS.Model.forgeryGame : {Seed PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    [DecidableEq Message] →
      [DecidableEq Signature] →
        {numUsers : ℕ} →
          leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
            leanXMSS.Model.Adversary numUsers PublicKey Index Message Signature →
              OracleComp leanXMSS.Model.RandomPermutationOracles leanXMSS.Model.GameResult :=
fun {Seed PublicKey SecretKey Index Message Signature} [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    {numUsers} scheme adversary =>
  do
  let keys ←
    Fin.mOfFn numUsers fun x => do
        let seed ← liftM scheme.sampleSeed
        leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost (scheme.generateKeys seed)
  have publicKeys : Fin numUsers → PublicKey := fun user => (keys user).1.1
  have secretKeys : Fin numUsers → SecretKey := fun user => (keys user).1.2
  let __x ← (simulateQ (leanXMSS.Model.countedOracles scheme secretKeys) (adversary publicKeys)).run ([], 0)
  match __x with
    | ((user, message, signature), log, counts) => do
      let __x ←
        leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost
            (scheme.verify (publicKeys user) message signature)
      match __x with
        | (verified, verifierCalls) =>
          pure
            {
              won :=
                verified && decide (leanXMSS.Model.NoIndexReused user log) &&
                  decide ¬∃ entry ∈ log, entry.fst.1 = user ∧ entry.fst.2.2 = message ∧ entry.snd = some signature,
              counts :=
                counts + leanXMSS.Model.QueryCounts.single leanXMSS.Model.QueryKind.keygen (∑ user, (keys user).2) +
                    leanXMSS.Model.QueryCounts.single leanXMSS.Model.QueryKind.targetSigningRequests
                      (List.countP (fun entry => decide (entry.fst.1 = user)) log) +
                  leanXMSS.Model.QueryCounts.single leanXMSS.Model.QueryKind.verifier verifierCalls }
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.forgeryGame

/--
info: def leanXMSS.Model.advantage : {Seed PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    [DecidableEq Message] →
      [DecidableEq Signature] →
        {numUsers : ℕ} →
          leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
            ℕ →
              Finset leanXMSS.Model.QueryKind →
                ℕ → leanXMSS.Model.Adversary numUsers PublicKey Index Message Signature → ENNReal :=
fun {Seed PublicKey SecretKey Index Message Signature} [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    {numUsers} scheme maxSignings countingMode q adversary =>
  Pr{let result ←
        leanXMSS.Model.runWithRandomPermutation
            (leanXMSS.Model.forgeryGame scheme
              adversary)}[result.won = true ∧
      result.counts.work countingMode ≤ q ∧ result.counts leanXMSS.Model.QueryKind.targetSigningRequests ≤ maxSignings]
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.advantage

/--
info: def leanXMSS.Model.StronglyUnforgeable : {Seed PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    [DecidableEq Message] →
      [DecidableEq Signature] →
        leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
          ℕ → ℕ → Finset leanXMSS.Model.QueryKind → ℕ → Prop :=
fun {Seed PublicKey SecretKey Index Message Signature} [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    scheme maxUsers maxSignings countingMode securityBits =>
  ∀ (numUsers : ℕ),
    1 ≤ numUsers →
      numUsers ≤ maxUsers →
        ∀ (q : ℕ),
          1 ≤ q →
            ∀ (adversary : leanXMSS.Model.Adversary numUsers PublicKey Index Message Signature),
              leanXMSS.Model.advantage scheme maxSignings countingMode q adversary ≤ ↑q * 2⁻¹ ^ securityBits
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
      QueryImpl (leanXMSS.Model.RandomPermutationOracles + OracleSpec.ofFn fun x => Option Signature)
        (StateT (OracleSpec.ofFn fun x => Option Signature).QueryLog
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
          OracleComp (leanXMSS.Model.RandomPermutationOracles + OracleSpec.ofFn fun x => Option Signature)
            (Index × Message)) →
        OracleComp leanXMSS.Model.RandomPermutationOracles (Bool × Option Signature × ℕ × ℕ) :=
fun {Seed PublicKey SecretKey Index Message Signature} [DecidableEq Index] scheme adversary => do
  let seed ← liftM scheme.sampleSeed
  let __x ← scheme.generateKeys seed
  match __x with
    | (publicKey, secretKey) => do
      let __x ←
        (simulateQ (leanXMSS.Model.signingOracles scheme secretKey)
                (leanXMSS.Model.withQueryCost leanXMSS.Model.ownCalls (adversary publicKey))).run
            []
      match __x with
        | (((index, message), adversaryCalls), log) => do
          let __x ←
            leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost (scheme.sign secretKey index message)
          match __x with
            | (answer, calls) =>
              let requests := log ++ [⟨(index, message), answer⟩];
              pure (decide (List.map (fun entry => entry.fst.1) requests).Nodup, answer, calls, adversaryCalls)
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
        OracleComp (leanXMSS.Model.RandomPermutationOracles + OracleSpec.ofFn fun x => Option Signature)
          (Index × Message)),
    Pr{let z ← leanXMSS.Model.runWithRandomPermutation (leanXMSS.Model.signingCostGame scheme adversary)}[match z with
        | (fresh, answer, signerCalls, adversaryCalls) =>
          fresh = true ∧ (answer = none ∨ calls < signerCalls) ∧ adversaryCalls ≤ q] ≤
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
      Pr{let z ←
              leanXMSS.Model.runWithRandomPermutation
                  (leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost
                    (scheme.generateKeys seed))}[match z with
          | (_keys, calls) => keygenCalls < calls] =
        0
  leanXMSS.Model.CostsAtMost.verify : ∀ (publicKey : PublicKey) (message : Message) (signature : Signature),
      Pr{let z ←
              leanXMSS.Model.runWithRandomPermutation
                  (leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost
                    (scheme.verify publicKey message signature))}[match z with
          | (_accepted, calls) => verifyCalls < calls] =
        0
constructor:
  leanXMSS.Model.CostsAtMost.mk {Seed PublicKey SecretKey Index Message Signature : Type}
    {scheme : leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature}
    {keygenCalls verifyCalls : ℕ}
    (keygen :
      ∀ (seed : Seed),
        Pr{let z ←
                leanXMSS.Model.runWithRandomPermutation
                    (leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost
                      (scheme.generateKeys seed))}[match z with
            | (_keys, calls) => keygenCalls < calls] =
          0)
    (verify :
      ∀ (publicKey : PublicKey) (message : Message) (signature : Signature),
        Pr{let z ←
                leanXMSS.Model.runWithRandomPermutation
                    (leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost
                      (scheme.verify publicKey message signature))}[match z with
            | (_accepted, calls) => verifyCalls < calls] =
          0) :
    leanXMSS.Model.CostsAtMost scheme keygenCalls verifyCalls
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.CostsAtMost

/-! ## The quantum SUF-CMA model (`Model/Quantum/SufCma.lean`) -/

/--
info: inductive leanXMSS.Model.Quantum.QueryKind : Type
number of parameters: 0
constructors:
leanXMSS.Model.Quantum.QueryKind.signingRequests : leanXMSS.Model.Quantum.QueryKind
leanXMSS.Model.Quantum.QueryKind.targetSigningRequests : leanXMSS.Model.Quantum.QueryKind
leanXMSS.Model.Quantum.QueryKind.direct : leanXMSS.Model.Quantum.QueryKind
leanXMSS.Model.Quantum.QueryKind.keygen : leanXMSS.Model.Quantum.QueryKind
leanXMSS.Model.Quantum.QueryKind.signer : leanXMSS.Model.Quantum.QueryKind
leanXMSS.Model.Quantum.QueryKind.verifier : leanXMSS.Model.Quantum.QueryKind
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.Quantum.QueryKind

/--
info: @[reducible] def leanXMSS.Model.Quantum.QueryCounts : Type :=
leanXMSS.Model.Quantum.QueryKind → ℕ
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.Quantum.QueryCounts

/--
info: def leanXMSS.Model.Quantum.QueryCounts.work : leanXMSS.Model.Quantum.QueryCounts →
  Finset leanXMSS.Model.Quantum.QueryKind → ℕ :=
fun counts countingMode => ∑ kind ∈ countingMode, counts kind
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.Quantum.QueryCounts.work

/--
info: @[reducible] def leanXMSS.Model.Quantum.SigningOracle : ℕ → Type → Type → Type → Quantum.QuantumOracleSpec :=
fun numUsers Index Message Signature =>
  leanXMSS.Model.Quantum.classicalOracle (Fin numUsers × Index × Message) (Option Signature)
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.Quantum.SigningOracle

/--
info: @[reducible] def leanXMSS.Model.Quantum.Adversary : ℕ → Type → Type → Type → Type → Type 1 :=
fun numUsers PublicKey Index Message Signature =>
  (Fin numUsers → PublicKey) →
    leanXMSS.Model.Quantum.QuantumOracleComp
      (leanXMSS.Model.Quantum.QuantumPermutationOracles +
        leanXMSS.Model.Quantum.SigningOracle numUsers Index Message Signature)
      (Fin numUsers × Message × Signature)
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.Quantum.Adversary

/--
info: structure leanXMSS.Model.Quantum.GameResult : Type
number of parameters: 0
fields:
  leanXMSS.Model.Quantum.GameResult.won : Bool
  leanXMSS.Model.Quantum.GameResult.depth : ℕ
  leanXMSS.Model.Quantum.GameResult.counts : leanXMSS.Model.Quantum.QueryCounts
constructor:
  leanXMSS.Model.Quantum.GameResult.mk (won : Bool) (depth : ℕ) (counts : leanXMSS.Model.Quantum.QueryCounts) :
    leanXMSS.Model.Quantum.GameResult
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.Quantum.GameResult

/--
info: @[reducible] def leanXMSS.Model.Quantum.SigningLog : ℕ → Type → Type → Type → Type :=
fun numUsers Index Message Signature => List ((Fin numUsers × Index × Message) × Option Signature)
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.Quantum.SigningLog

/--
info: @[reducible] def leanXMSS.Model.Quantum.NoTargetIndexReused : {Index Message Signature : Type} →
  [DecidableEq Index] →
    {numUsers : ℕ} → Fin numUsers → leanXMSS.Model.Quantum.SigningLog numUsers Index Message Signature → Prop :=
fun {Index Message Signature} [DecidableEq Index] {numUsers} user log =>
  (List.map (fun entry => entry.1.2.1) (List.filter (fun entry => decide (entry.1.1 = user)) log)).Nodup
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.Quantum.NoTargetIndexReused

/--
info: def leanXMSS.Model.Quantum.runAdversary : {Seed PublicKey SecretKey Index Message Signature : Type} →
  {numUsers : ℕ} →
    leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
      (Fin numUsers → SecretKey) →
        leanXMSS.Model.Quantum.QuantumOracleComp
            (leanXMSS.Model.Quantum.QuantumPermutationOracles +
              leanXMSS.Model.Quantum.SigningOracle numUsers Index Message Signature)
            (Fin numUsers × Message × Signature) →
          leanXMSS.Model.Quantum.QuantumOracleComp leanXMSS.Model.Quantum.QuantumRandomPermutationOracles
            ((Fin numUsers × Message × Signature) ×
              leanXMSS.Model.Quantum.SigningLog numUsers Index Message Signature × ℕ × ℕ × ℕ) :=
fun {Seed PublicKey SecretKey Index Message Signature} {numUsers} scheme secretKeys program =>
  leanXMSS.Model.Quantum.runAdversary.go scheme secretKeys program [] 0 0 0
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.Quantum.runAdversary

/--
info: def leanXMSS.Model.Quantum.runAdversary.go : {Seed PublicKey SecretKey Index Message Signature : Type} →
  {numUsers : ℕ} →
    leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
      (Fin numUsers → SecretKey) →
        {A : Quantum.QReg} →
          Quantum.QComp
              (leanXMSS.Model.Quantum.QuantumPermutationOracles +
                leanXMSS.Model.Quantum.SigningOracle numUsers Index Message Signature)
              A leanXMSS.Model.Quantum.UnitRegister (Fin numUsers × Message × Signature) →
            leanXMSS.Model.Quantum.SigningLog numUsers Index Message Signature →
              ℕ →
                ℕ →
                  ℕ →
                    Quantum.QComp leanXMSS.Model.Quantum.QuantumRandomPermutationOracles A
                      leanXMSS.Model.Quantum.UnitRegister
                      ((Fin numUsers × Message × Signature) ×
                        leanXMSS.Model.Quantum.SigningLog numUsers Index Message Signature × ℕ × ℕ × ℕ) :=
fun {Seed PublicKey SecretKey Index Message Signature} {numUsers} scheme secretKeys {A} a a_1 a_2 a_3 a_4 =>
  IPFunctor.IFreeM.brecOn (motive := fun {A} a =>
    leanXMSS.Model.Quantum.SigningLog numUsers Index Message Signature →
      ℕ →
        ℕ →
          ℕ →
            Quantum.QComp leanXMSS.Model.Quantum.QuantumRandomPermutationOracles A leanXMSS.Model.Quantum.UnitRegister
              ((Fin numUsers × Message × Signature) ×
                leanXMSS.Model.Quantum.SigningLog numUsers Index Message Signature × ℕ × ℕ × ℕ))
    a
    (@leanXMSS.Model.Quantum.runAdversary.go._f Seed PublicKey SecretKey Index Message Signature numUsers scheme
      secretKeys)
    a_1 a_2 a_3 a_4
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.Quantum.runAdversary.go

/--
info: @[reducible] def leanXMSS.Model.Quantum.runAdversary.go._f : {Seed PublicKey SecretKey Index Message Signature : Type} →
  {numUsers : ℕ} →
    leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
      (Fin numUsers → SecretKey) →
        {A : Quantum.QReg} →
          (a :
              Quantum.QComp
                (leanXMSS.Model.Quantum.QuantumPermutationOracles +
                  leanXMSS.Model.Quantum.SigningOracle numUsers Index Message Signature)
                A leanXMSS.Model.Quantum.UnitRegister (Fin numUsers × Message × Signature)) →
            IPFunctor.IFreeM.below (motive := fun {A} a =>
                leanXMSS.Model.Quantum.SigningLog numUsers Index Message Signature →
                  ℕ →
                    ℕ →
                      ℕ →
                        Quantum.QComp leanXMSS.Model.Quantum.QuantumRandomPermutationOracles A
                          leanXMSS.Model.Quantum.UnitRegister
                          ((Fin numUsers × Message × Signature) ×
                            leanXMSS.Model.Quantum.SigningLog numUsers Index Message Signature × ℕ × ℕ × ℕ))
                a →
              leanXMSS.Model.Quantum.SigningLog numUsers Index Message Signature →
                ℕ →
                  ℕ →
                    ℕ →
                      Quantum.QComp leanXMSS.Model.Quantum.QuantumRandomPermutationOracles A
                        leanXMSS.Model.Quantum.UnitRegister
                        ((Fin numUsers × Message × Signature) ×
                          leanXMSS.Model.Quantum.SigningLog numUsers Index Message Signature × ℕ × ℕ × ℕ) :=
fun {Seed PublicKey SecretKey Index Message Signature} {numUsers} scheme secretKeys {A} a f a_1 a_2 a_3 a_4 =>
  (match (motive :=
      (x : Quantum.QReg) →
        (x_1 :
            Quantum.QComp
              (leanXMSS.Model.Quantum.QuantumPermutationOracles +
                leanXMSS.Model.Quantum.SigningOracle numUsers Index Message Signature)
              x leanXMSS.Model.Quantum.UnitRegister (Fin numUsers × Message × Signature)) →
          leanXMSS.Model.Quantum.SigningLog numUsers Index Message Signature →
            ℕ →
              ℕ →
                ℕ →
                  IPFunctor.IFreeM.below (motive := fun {A} a =>
                      leanXMSS.Model.Quantum.SigningLog numUsers Index Message Signature →
                        ℕ →
                          ℕ →
                            ℕ →
                              Quantum.QComp leanXMSS.Model.Quantum.QuantumRandomPermutationOracles A
                                leanXMSS.Model.Quantum.UnitRegister
                                ((Fin numUsers × Message × Signature) ×
                                  leanXMSS.Model.Quantum.SigningLog numUsers Index Message Signature × ℕ × ℕ × ℕ))
                      x_1 →
                    Quantum.QComp leanXMSS.Model.Quantum.QuantumRandomPermutationOracles x
                      leanXMSS.Model.Quantum.UnitRegister
                      ((Fin numUsers × Message × Signature) ×
                        leanXMSS.Model.Quantum.SigningLog numUsers Index Message Signature × ℕ × ℕ × ℕ))
      A, a, a_1, a_2, a_3, a_4 with
    | .(leanXMSS.Model.Quantum.UnitRegister), IPFunctor.IFreeM.pure ⟨⋯, forgery⟩, log, depth, totalSlots, signerCalls =>
      fun x => Quantum.QuantumComp₂.pure (forgery, log, depth, totalSlots, signerCalls)
    | A, IPFunctor.IFreeM.liftBind (Quantum.QuantumComp.Cmd.prim op) next, log, depth, totalSlots, signerCalls =>
      fun x =>
      IPFunctor.IFreeM.liftBind (Quantum.QuantumComp.Cmd.prim op) fun resp =>
        (x resp).1 log depth totalSlots signerCalls
    | A, IPFunctor.IFreeM.liftBind (Quantum.QuantumComp.Cmd.query (Sum.inl width) E ℓ) next, log, depth, totalSlots,
      signerCalls => fun x =>
      IPFunctor.IFreeM.liftBind (Quantum.QuantumComp.Cmd.query (Sum.inl width) E ℓ) fun resp =>
        (x resp).1 log (depth + 1) (totalSlots + width) signerCalls
    | A, IPFunctor.IFreeM.liftBind (Quantum.QuantumComp.Cmd.query (Sum.inr req) E ℓ) next, log, depth, totalSlots,
      signerCalls => fun x =>
      Quantum.QuantumComp₂.bind
        (leanXMSS.Model.Quantum.runClassical
          (leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost
            (scheme.sign (secretKeys req.1) req.2.1 req.2.2)))
        fun signed =>
        Quantum.QuantumComp₂.bind (Quantum.QComp.act (Quantum.SubInstrument.relabel ℓ)) fun x_1 =>
          (x { down := signed.1 }).1 (log ++ [(req, signed.1)]) depth totalSlots (signerCalls + signed.2))
    f
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.Quantum.runAdversary.go._f

/--
info: def leanXMSS.Model.Quantum.forgeryGame : {Seed PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    [DecidableEq Message] →
      [DecidableEq Signature] →
        {numUsers : ℕ} →
          leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
            leanXMSS.Model.Quantum.Adversary numUsers PublicKey Index Message Signature →
              leanXMSS.Model.Quantum.QuantumOracleComp leanXMSS.Model.Quantum.QuantumRandomPermutationOracles
                leanXMSS.Model.Quantum.GameResult :=
fun {Seed PublicKey SecretKey Index Message Signature} [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    {numUsers} scheme adversary =>
  do
  let keys ←
    Quantum.QComp.pi fun x => do
        let seed ← leanXMSS.Model.Quantum.runProb scheme.sampleSeed
        leanXMSS.Model.Quantum.runClassical
            (leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost (scheme.generateKeys seed))
  have publicKeys : Fin numUsers → PublicKey := fun user => (keys user).1.1
  have secretKeys : Fin numUsers → SecretKey := fun user => (keys user).1.2
  let __x ← leanXMSS.Model.Quantum.runAdversary scheme secretKeys (adversary publicKeys)
  match __x with
    | ((user, message, signature), log, depth, totalSlots, signerCalls) => do
      let __x ←
        leanXMSS.Model.Quantum.runClassical
            (leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost
              (scheme.verify (publicKeys user) message signature))
      match __x with
        | (verified, verifierCalls) =>
          pure
            {
              won :=
                verified && decide (leanXMSS.Model.Quantum.NoTargetIndexReused user log) &&
                  decide ¬∃ entry ∈ log, entry.1.1 = user ∧ entry.1.2.2 = message ∧ entry.2 = some signature,
              depth := depth,
              counts := fun kind =>
                match kind with
                | leanXMSS.Model.Quantum.QueryKind.direct => totalSlots
                | leanXMSS.Model.Quantum.QueryKind.signingRequests => List.length log
                | leanXMSS.Model.Quantum.QueryKind.targetSigningRequests =>
                  List.countP (fun entry => decide (entry.1.1 = user)) log
                | leanXMSS.Model.Quantum.QueryKind.keygen => ∑ user, (keys user).2
                | leanXMSS.Model.Quantum.QueryKind.signer => signerCalls
                | leanXMSS.Model.Quantum.QueryKind.verifier => verifierCalls }
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.Quantum.forgeryGame

/--
info: def leanXMSS.Model.Quantum.advantage : {Seed PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    [DecidableEq Message] →
      [DecidableEq Signature] →
        {numUsers : ℕ} →
          leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
            ℕ →
              ℕ →
                ℕ →
                  Finset leanXMSS.Model.Quantum.QueryKind →
                    ℕ → leanXMSS.Model.Quantum.Adversary numUsers PublicKey Index Message Signature → ENNReal :=
fun {Seed PublicKey SecretKey Index Message Signature} [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    {numUsers} scheme depth maxSignings maxTotalSignings countingMode q adversary =>
  leanXMSS.Model.Quantum.runWithRandomPermutation (leanXMSS.Model.Quantum.forgeryGame scheme adversary)
    {r |
      r.won = true ∧
        r.depth ≤ depth ∧
          r.counts.work countingMode ≤ q ∧
            r.counts leanXMSS.Model.Quantum.QueryKind.targetSigningRequests ≤ maxSignings ∧
              r.counts leanXMSS.Model.Quantum.QueryKind.signingRequests ≤ maxTotalSignings}
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.Quantum.advantage

/--
info: def leanXMSS.Model.Quantum.StronglyUnforgeable : {Seed PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    [DecidableEq Message] →
      [DecidableEq Signature] →
        leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
          ℕ → ℕ → ℕ → ℕ → Finset leanXMSS.Model.Quantum.QueryKind → ℕ → ENNReal → Prop :=
fun {Seed PublicKey SecretKey Index Message Signature} [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    scheme maxUsers depth maxSignings maxTotalSignings countingMode q bound =>
  ∀ (numUsers : ℕ),
    1 ≤ numUsers →
      numUsers ≤ maxUsers →
        ∀ (adversary : leanXMSS.Model.Quantum.Adversary numUsers PublicKey Index Message Signature),
          leanXMSS.Model.Quantum.advantage scheme depth maxSignings maxTotalSignings countingMode q adversary ≤ bound
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.Quantum.StronglyUnforgeable

/-! ## The kernel checks every proof

The command fails if the options of `lakefile.toml`, or the command line, turn the kernel's type checking
off (`leanXMSS.lean` carries the same guard, and `lake comparator` replays every proof through the kernel
in a sandbox independently of `lakefile.toml` or per-file options). -/

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "debug.skipKernelTC is set: the kernel does not check the proofs"
