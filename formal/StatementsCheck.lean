import leanXMSS

/-!
A check, not an assumption: this file adds no axiom and no declaration. It fails to build if a headline
theorem (`Statements/`), a definition of the model (`Model/`) or a parameter of the scheme (`Scheme/Spec.lean`)
is not the one written here.
-/

/-! ## The headline theorems -/

/--
info: leanXMSS.security : leanXMSS.Model.StronglyUnforgeable leanXMSS.Spec.scheme
  {leanXMSS.Model.QueryKind.direct, leanXMSS.Model.QueryKind.verifier} 159
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.security

/--
info: leanXMSS.qrpmUnforgeability : ∀ (P q : ℕ),
  leanXMSS.Model.Quantum.StronglyUnforgeable leanXMSS.Spec.scheme 1 P {leanXMSS.Model.Quantum.QueryKind.direct} q
      (↑(2187 * P * q ^ 2 + 432000000 * P * q) / 2 ^ 160 + 3 / 2 ^ 84) ∧
    (q ≤ 2 ^ 40 →
      P * q ≤ 2 ^ 109 →
        leanXMSS.Model.Quantum.StronglyUnforgeable leanXMSS.Spec.scheme 1 P {leanXMSS.Model.Quantum.QueryKind.direct} q
          (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.qrpmUnforgeability

/--
info: leanXMSS.multiUserQrpmUnforgeability : ∀ (P q : ℕ),
  1 ≤ P →
    leanXMSS.Model.Quantum.StronglyUnforgeable leanXMSS.Spec.scheme (2 ^ 40) P
        {leanXMSS.Model.Quantum.QueryKind.direct, leanXMSS.Model.Quantum.QueryKind.sign} q
        (↑(2187 * P * q ^ 2 + 432000000 * P * q) / 2 ^ 160 + 3 / 2 ^ 40) ∧
      (q ≤ 2 ^ 40 →
        P * q ≤ 2 ^ 109 →
          leanXMSS.Model.Quantum.StronglyUnforgeable leanXMSS.Spec.scheme (2 ^ 40) P
            {leanXMSS.Model.Quantum.QueryKind.direct, leanXMSS.Model.Quantum.QueryKind.sign} q (1 / 2))
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.multiUserQrpmUnforgeability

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
  verify := fun publicKey message signature => leanXMSS.Spec.verify publicKey message.toList signature }
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.scheme

example : leanXMSS.Spec.scheme.generateKeys = fun seed ↦ leanXMSS.Spec.keygen seed.toList := rfl
example : leanXMSS.Spec.scheme.sign =
    fun sk (e : Fin (2 ^ leanXMSS.Spec.H)) (m : Vector UInt8 leanXMSS.Spec.MSG_LEN) ↦ leanXMSS.Spec.sign sk e m.toList :=
  rfl
example : leanXMSS.Spec.scheme.verify = fun pk m signature ↦ leanXMSS.Spec.verify pk m.toList signature := rfl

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
  pure (P ++ root, { S := S, P := P, prf := prf, root := root, upper := List.drop leanXMSS.Spec.CACHED levels })
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.keygen

example : leanXMSS.Spec.TAG = "leanXMSS".toUTF8.toList := rfl
example : leanXMSS.Spec.TAG.length + 4 + 4 + 4 = leanXMSS.Spec.N := by decide +kernel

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
example : leanXMSS.Spec.CONTEXT = "leanXMSS:160-v1".toUTF8.toList ++ List.replicate 3 0 := rfl
example : leanXMSS.Spec.FRAME =
    [0x00, 0x12, 0x6c, 0x65, 0x61, 0x6e, 0x58, 0x4d, 0x53, 0x53, 0x3a, 0x31, 0x36, 0x30, 0x2d, 0x76, 0x31, 0x00, 0x00, 0x00] := by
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
            | some signature => scheme.verify publicKey message signature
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
                (Message × Signature)) →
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
        | ((message, signature), log, counts) => do
          let __x ←
            leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost (scheme.verify publicKey message signature)
          match __x with
            | (verified, verifierCalls) =>
              pure
                (verified && decide (leanXMSS.Model.NoIndexReused log) &&
                    decide ¬∃ entry ∈ log, entry.fst.2 = message ∧ entry.snd = some signature,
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
                (Message × Signature)) →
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
                  (Message × Signature)) →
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
              (Message × Signature)),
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
  leanXMSS.Model.CostsAtMost.verify : ∀ (publicKey : PublicKey) (message : Message) (signature : Signature),
      Pr{let out ←
              leanXMSS.Model.runWithRandomPermutation
                  (leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost
                    (scheme.verify publicKey message signature))}[verifyCalls < out.2] =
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
      ∀ (publicKey : PublicKey) (message : Message) (signature : Signature),
        Pr{let out ←
                leanXMSS.Model.runWithRandomPermutation
                    (leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost
                      (scheme.verify publicKey message signature))}[verifyCalls < out.2] =
          0) :
    leanXMSS.Model.CostsAtMost scheme keygenCalls verifyCalls
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.CostsAtMost

/-! ## The quantum SUF-CMA model (`Model/Quantum/SufCma.lean`) -/

/--
info: def leanXMSS.Model.Quantum.forgeryGame : {Seed PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    [DecidableEq Message] →
      [DecidableEq Signature] →
        {numUsers : ℕ} →
          leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
            (width : ℕ) →
              leanXMSS.Model.Quantum.Adversary numUsers width PublicKey Index Message Signature →
                leanXMSS.Model.Quantum.QuantumOracleComp (leanXMSS.Model.Quantum.QuantumRandomPermutationOracles width)
                  leanXMSS.Model.Quantum.GameResult :=
fun {Seed PublicKey SecretKey Index Message Signature} [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    {numUsers} scheme width adversary =>
  do
  let keys ←
    Quantum.QComp.pi fun x => do
        let seed ← leanXMSS.Model.Quantum.runProb scheme.sampleSeed
        leanXMSS.Model.Quantum.runClassical (scheme.generateKeys seed)
  have publicKeys : Fin numUsers → PublicKey := fun user => (keys user).1
  have secretKeys : Fin numUsers → SecretKey := fun user => (keys user).2
  let __x ← leanXMSS.Model.Quantum.runAdversary scheme secretKeys (adversary publicKeys)
  match __x with
    | ((user, message, signature), log, rounds) => do
      let verified ← leanXMSS.Model.Quantum.runClassical (scheme.verify (publicKeys user) message signature)
      pure
          {
            won :=
              verified && decide (leanXMSS.Model.Quantum.NoTargetIndexReused user log) &&
                decide ¬∃ entry ∈ log, entry.1.1 = user ∧ entry.1.2.2 = message ∧ entry.2 = some signature,
            counts := fun kind =>
              match kind with
              | leanXMSS.Model.Quantum.QueryKind.direct => rounds
              | leanXMSS.Model.Quantum.QueryKind.sign => List.length log }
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
            (width : ℕ) →
              Finset leanXMSS.Model.Quantum.QueryKind →
                ℕ → leanXMSS.Model.Quantum.Adversary numUsers width PublicKey Index Message Signature → ENNReal :=
fun {Seed PublicKey SecretKey Index Message Signature} [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    {numUsers} scheme width countingMode q adversary =>
  leanXMSS.Model.Quantum.runWithRandomPermutation width (leanXMSS.Model.Quantum.forgeryGame scheme width adversary)
    {r | r.won = true ∧ r.counts.work countingMode ≤ q}
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.Quantum.advantage

/--
info: def leanXMSS.Model.Quantum.StronglyUnforgeable : {Seed PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    [DecidableEq Message] →
      [DecidableEq Signature] →
        leanXMSS.Model.SignatureScheme Seed PublicKey SecretKey Index Message Signature →
          ℕ → ℕ → Finset leanXMSS.Model.Quantum.QueryKind → ℕ → ENNReal → Prop :=
fun {Seed PublicKey SecretKey Index Message Signature} [DecidableEq Index] [DecidableEq Message] [DecidableEq Signature]
    scheme maxUsers width countingMode q bound =>
  ∀ (numUsers : ℕ),
    1 ≤ numUsers →
      numUsers ≤ maxUsers →
        ∀ (adversary : leanXMSS.Model.Quantum.Adversary numUsers width PublicKey Index Message Signature),
          leanXMSS.Model.Quantum.advantage scheme width countingMode q adversary ≤ bound
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.Quantum.StronglyUnforgeable


/-! ## The kernel checks every proof

The command fails if the options of `lakefile.toml`, or the command line, turn the kernel's type checking
off. -/

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "debug.skipKernelTC is set: the kernel does not check the proofs"
