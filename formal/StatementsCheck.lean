import leanXMSS

/-!
A check, not an assumption: this file adds no axiom and no declaration. It fails to build if a headline
theorem (`Statements/`), a definition of the model (`Model/`) or a parameter of the scheme (`Scheme/Spec.lean`)
is not the one written here.
-/

/-! ## The headline theorems -/

/--
info: leanXMSS.security : leanXMSS.Model.StronglyUnforgeable leanXMSS.Spec.scheme
  {leanXMSS.Model.QueryKind.direct, leanXMSS.Model.QueryKind.verifier} 143
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.security

/--
info: leanXMSS.fixedCosts : leanXMSS.Model.CostsAtMost leanXMSS.Spec.scheme leanXMSS.Spec.keygenCalls 112
-/
#guard_msgs (whitespace := lax) in
#check @leanXMSS.fixedCosts

example : leanXMSS.Spec.keygenCalls leanXMSS.Spec.LeafRange.full = 1017907249152 := rfl

/--
info: leanXMSS.signingCost : leanXMSS.Model.SignsWithin leanXMSS.Spec.scheme 13214408 fun q => (↑q + 1) * 2⁻¹ ^ 144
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
info: structure leanXMSS.Spec.LeafRange : Type
number of parameters: 0
fields:
  leanXMSS.Spec.LeafRange.first : ℕ
  leanXMSS.Spec.LeafRange.last : ℕ
  leanXMSS.Spec.LeafRange.first_le_last : self.first ≤ self.last
  leanXMSS.Spec.LeafRange.last_lt : self.last < 2 ^ leanXMSS.Spec.H
constructor:
  leanXMSS.Spec.LeafRange.mk (first last : ℕ) (first_le_last : first ≤ last) (last_lt : last < 2 ^ leanXMSS.Spec.H) :
    leanXMSS.Spec.LeafRange
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.LeafRange

/--
info: def leanXMSS.Spec.LeafRange.contains : leanXMSS.Spec.LeafRange → Fin (2 ^ leanXMSS.Spec.H) → Prop :=
fun r e => r.first ≤ ↑e ∧ ↑e ≤ r.last
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.LeafRange.contains

/--
info: def leanXMSS.Spec.keygenCalls : leanXMSS.Spec.LeafRange → ℕ :=
fun r =>
  1 + (r.last + 1 - r.first) * 236 +
    (List.map
        (fun z =>
          (r.last / 2 ^ (z + 1) + 1 - r.first / 2 ^ (z + 1) + if r.first / 2 ^ z % 2 = 1 then 1 else 0) +
            if r.last / 2 ^ z % 2 = 0 then 1 else 0)
        (List.range leanXMSS.Spec.H)).sum
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.keygenCalls

/--
info: def leanXMSS.Spec.scheme : leanXMSS.Model.SignatureScheme (Vector UInt8 32) leanXMSS.Spec.LeafRange leanXMSS.Spec.Bytes
  leanXMSS.Spec.SecretKey (Fin (2 ^ leanXMSS.Spec.H)) (Vector UInt8 leanXMSS.Spec.MSG_LEN) leanXMSS.Spec.Bytes :=
{ sampleSeed := $ᵗ Vector UInt8 32, inRange := fun r e => r.contains e,
  generateKeys := fun seed r => leanXMSS.Spec.keygen seed.toList r.first r.last,
  sign := fun secretKey e message => leanXMSS.Spec.sign secretKey (↑e) message.toList,
  verify := fun publicKey e message signature => leanXMSS.Spec.verify publicKey (↑e) message.toList signature }
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Spec.scheme

example : leanXMSS.Spec.scheme.inRange = fun r e ↦ r.contains e := rfl
example : leanXMSS.Spec.scheme.generateKeys = fun seed r ↦ leanXMSS.Spec.keygen seed.toList r.first r.last := rfl
example : leanXMSS.Spec.scheme.sign =
    fun sk (e : Fin (2 ^ leanXMSS.Spec.H)) (m : Vector UInt8 leanXMSS.Spec.MSG_LEN) ↦
      leanXMSS.Spec.sign sk e m.toList :=
  rfl
example : leanXMSS.Spec.scheme.verify =
    fun pk (e : Fin (2 ^ leanXMSS.Spec.H)) (m : Vector UInt8 leanXMSS.Spec.MSG_LEN) signature ↦
      leanXMSS.Spec.verify pk e m.toList signature :=
  rfl

/-! ## The parameters (`Scheme/Spec.lean`) -/

example : leanXMSS.Spec.N = 18 := rfl
example : leanXMSS.Spec.V = 72 := rfl
example : leanXMSS.Spec.W = 4 := rfl
example : leanXMSS.Spec.T = 147 := rfl
example : leanXMSS.Spec.H = 32 := rfl
example : leanXMSS.Spec.CACHED = 10 := rfl
example : leanXMSS.Spec.MSG_LEN = 36 := rfl
example : leanXMSS.Spec.SIG = 1890 := rfl
example : leanXMSS.Spec.ATTEMPTS = 4294967296 := rfl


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
info: structure leanXMSS.Model.SignatureScheme (Seed Range PublicKey SecretKey Index Message Signature : Type) : Type
number of parameters: 7
fields:
  leanXMSS.Model.SignatureScheme.sampleSeed : ProbComp Seed
  leanXMSS.Model.SignatureScheme.inRange : Range → Index → Prop
  leanXMSS.Model.SignatureScheme.generateKeys : Seed →
      Range → OracleComp leanXMSS.Model.RandomPermutationOracles (PublicKey × SecretKey)
  leanXMSS.Model.SignatureScheme.sign : SecretKey →
      Index → Message → OracleComp leanXMSS.Model.RandomPermutationOracles (Option Signature)
  leanXMSS.Model.SignatureScheme.verify : PublicKey →
      Index → Message → Signature → OracleComp leanXMSS.Model.RandomPermutationOracles Bool
constructor:
  leanXMSS.Model.SignatureScheme.mk {Seed Range PublicKey SecretKey Index Message Signature : Type}
    (sampleSeed : ProbComp Seed) (inRange : Range → Index → Prop)
    (generateKeys : Seed → Range → OracleComp leanXMSS.Model.RandomPermutationOracles (PublicKey × SecretKey))
    (sign : SecretKey → Index → Message → OracleComp leanXMSS.Model.RandomPermutationOracles (Option Signature))
    (verify : PublicKey → Index → Message → Signature → OracleComp leanXMSS.Model.RandomPermutationOracles Bool) :
    leanXMSS.Model.SignatureScheme Seed Range PublicKey SecretKey Index Message Signature
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.SignatureScheme

/--
info: def leanXMSS.Model.correctnessGame : {Seed Range PublicKey SecretKey Index Message Signature : Type} →
  leanXMSS.Model.SignatureScheme Seed Range PublicKey SecretKey Index Message Signature →
    OracleComp leanXMSS.Model.RandomPermutationOracles (Seed × Range × Index × Message) →
      OracleComp leanXMSS.Model.RandomPermutationOracles Bool :=
fun {Seed Range PublicKey SecretKey Index Message Signature} scheme adversary => do
  let __x ← adversary
  match __x with
    | (seed, range, index, message) => do
      let __x ← scheme.generateKeys seed range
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
info: def leanXMSS.Model.Correct : {Seed Range PublicKey SecretKey Index Message Signature : Type} →
  leanXMSS.Model.SignatureScheme Seed Range PublicKey SecretKey Index Message Signature → (ℕ → ENNReal) → Prop :=
fun {Seed Range PublicKey SecretKey Index Message Signature} scheme failure =>
  ∀ (q : ℕ) (adversary : OracleComp leanXMSS.Model.RandomPermutationOracles (Seed × Range × Index × Message)),
    leanXMSS.Model.QueryCostAtMost adversary leanXMSS.Model.permutationCallCost q →
      (∀ out ∈ support adversary, scheme.inRange out.2.1 out.2.2.1) →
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
info: @[reducible] def leanXMSS.Model.ForgeryAdversary : Type → Type → Type → Type → Type → Type :=
fun Range PublicKey Index Message Signature =>
  OracleComp leanXMSS.Model.RandomPermutationOracles
    (Range ×
      (PublicKey →
        OracleComp (leanXMSS.Model.RandomPermutationOracles + leanXMSS.Model.SigningOracle Index Message Signature)
          (Index × Message × Signature)))
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.ForgeryAdversary

/--
info: def leanXMSS.Model.countedOracles : {Seed Range PublicKey SecretKey Index Message Signature : Type} →
  leanXMSS.Model.SignatureScheme Seed Range PublicKey SecretKey Index Message Signature →
    SecretKey →
      QueryImpl (leanXMSS.Model.RandomPermutationOracles + leanXMSS.Model.SigningOracle Index Message Signature)
        (StateT ((leanXMSS.Model.SigningOracle Index Message Signature).QueryLog × leanXMSS.Model.QueryCounts)
          (OracleComp leanXMSS.Model.RandomPermutationOracles)) :=
fun {Seed Range PublicKey SecretKey Index Message Signature} scheme secretKey x =>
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
info: def leanXMSS.Model.forgeryGame : {Seed Range PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    [DecidableEq Message] →
      [DecidableEq Signature] →
        leanXMSS.Model.SignatureScheme Seed Range PublicKey SecretKey Index Message Signature →
          leanXMSS.Model.ForgeryAdversary Range PublicKey Index Message Signature →
            OracleComp leanXMSS.Model.RandomPermutationOracles (Bool × leanXMSS.Model.QueryCounts) :=
fun {Seed Range PublicKey SecretKey Index Message Signature} [DecidableEq Index] [DecidableEq Message]
    [DecidableEq Signature] scheme adversary =>
  do
  let __x ← leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost adversary
  match __x with
    | ((range, cont), preCalls) => do
      let seed ← liftM scheme.sampleSeed
      let __x ← leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost (scheme.generateKeys seed range)
      match __x with
        | ((publicKey, secretKey), keygenCalls) => do
          let __x ←
            (simulateQ (leanXMSS.Model.countedOracles scheme secretKey) (cont publicKey)).run
                ([], leanXMSS.Model.QueryCounts.single leanXMSS.Model.QueryKind.direct preCalls)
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
info: def leanXMSS.Model.advantage : {Seed Range PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    [DecidableEq Message] →
      [DecidableEq Signature] →
        leanXMSS.Model.SignatureScheme Seed Range PublicKey SecretKey Index Message Signature →
          leanXMSS.Model.ForgeryAdversary Range PublicKey Index Message Signature → ENNReal :=
fun {Seed Range PublicKey SecretKey Index Message Signature} [DecidableEq Index] [DecidableEq Message]
    [DecidableEq Signature] scheme adversary =>
  Pr{let result ←
        leanXMSS.Model.runWithRandomPermutation (leanXMSS.Model.forgeryGame scheme adversary)}[result.1 = true]
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.advantage

/--
info: def leanXMSS.Model.HasQueryBound : {Seed Range PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    [DecidableEq Message] →
      [DecidableEq Signature] →
        leanXMSS.Model.SignatureScheme Seed Range PublicKey SecretKey Index Message Signature →
          Finset leanXMSS.Model.QueryKind →
            leanXMSS.Model.ForgeryAdversary Range PublicKey Index Message Signature → ℕ → Prop :=
fun {Seed Range PublicKey SecretKey Index Message Signature} [DecidableEq Index] [DecidableEq Message]
    [DecidableEq Signature] scheme mode adversary q =>
  Pr{let result ←
          leanXMSS.Model.runWithRandomPermutation
              (leanXMSS.Model.forgeryGame scheme adversary)}[∑ kind ∈ mode, result.2 kind ≤ q] =
    1
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.HasQueryBound

/--
info: def leanXMSS.Model.StronglyUnforgeable : {Seed Range PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    [DecidableEq Message] →
      [DecidableEq Signature] →
        leanXMSS.Model.SignatureScheme Seed Range PublicKey SecretKey Index Message Signature →
          Finset leanXMSS.Model.QueryKind → ℕ → Prop :=
fun {Seed Range PublicKey SecretKey Index Message Signature} [DecidableEq Index] [DecidableEq Message]
    [DecidableEq Signature] scheme mode securityBits =>
  ∀ (q : ℕ),
    1 ≤ q →
      ∀ (adversary : leanXMSS.Model.ForgeryAdversary Range PublicKey Index Message Signature),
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
info: @[reducible] def leanXMSS.Model.SigningCostAdversary : Type → Type → Type → Type → Type → Type :=
fun Range PublicKey Index Message Signature =>
  OracleComp leanXMSS.Model.RandomPermutationOracles
    (Range ×
      (PublicKey →
        OracleComp (leanXMSS.Model.RandomPermutationOracles + leanXMSS.Model.SigningOracle Index Message Signature)
          (Index × Message)))
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.SigningCostAdversary

/--
info: def leanXMSS.Model.TwoPhaseQueryCostAtMost : {Range PublicKey Index Message Signature Out : Type} →
  OracleComp leanXMSS.Model.RandomPermutationOracles
      (Range ×
        (PublicKey →
          OracleComp (leanXMSS.Model.RandomPermutationOracles + leanXMSS.Model.SigningOracle Index Message Signature)
            Out)) →
    ℕ → Prop :=
fun {Range PublicKey Index Message Signature Out} adversary q =>
  OracleComp.construct (fun out rem => ∀ (publicKey : PublicKey), leanXMSS.Model.QueryCostAtMost (out.2 publicKey) leanXMSS.Model.ownCalls rem)
    (fun t x next rem => leanXMSS.Model.permutationCallCost t ≤ rem ∧ ∀ (u : leanXMSS.Model.RandomPermutationOracles.Range t), next u (rem - leanXMSS.Model.permutationCallCost t))
    adversary q
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.TwoPhaseQueryCostAtMost

/--
info: def leanXMSS.Model.signingOracles : {Seed Range PublicKey SecretKey Index Message Signature : Type} →
  leanXMSS.Model.SignatureScheme Seed Range PublicKey SecretKey Index Message Signature →
    SecretKey →
      QueryImpl (leanXMSS.Model.RandomPermutationOracles + leanXMSS.Model.SigningOracle Index Message Signature)
        (StateT (leanXMSS.Model.SigningOracle Index Message Signature).QueryLog
          (OracleComp leanXMSS.Model.RandomPermutationOracles)) :=
fun {Seed Range PublicKey SecretKey Index Message Signature} scheme secretKey x =>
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
info: def leanXMSS.Model.signingCostGame : {Seed Range PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    leanXMSS.Model.SignatureScheme Seed Range PublicKey SecretKey Index Message Signature →
      leanXMSS.Model.SigningCostAdversary Range PublicKey Index Message Signature →
        OracleComp leanXMSS.Model.RandomPermutationOracles (Bool × Option Signature × ℕ) :=
fun {Seed Range PublicKey SecretKey Index Message Signature} [DecidableEq Index] scheme adversary => do
  let __x ← adversary
  match __x with
    | (range, cont) => do
      let seed ← liftM scheme.sampleSeed
      let __x ← scheme.generateKeys seed range
      match __x with
        | (publicKey, secretKey) => do
          let __x ← (simulateQ (leanXMSS.Model.signingOracles scheme secretKey) (cont publicKey)).run []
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
info: def leanXMSS.Model.SignsWithin : {Seed Range PublicKey SecretKey Index Message Signature : Type} →
  [DecidableEq Index] →
    leanXMSS.Model.SignatureScheme Seed Range PublicKey SecretKey Index Message Signature → ℕ → (ℕ → ENNReal) → Prop :=
fun {Seed Range PublicKey SecretKey Index Message Signature} [DecidableEq Index] scheme calls failure =>
  ∀ (q : ℕ) (adversary : leanXMSS.Model.SigningCostAdversary Range PublicKey Index Message Signature),
    leanXMSS.Model.TwoPhaseQueryCostAtMost adversary q →
      (∀ pair ∈ support adversary,
          ∀ (publicKey : PublicKey), ∀ out ∈ support (pair.2 publicKey), scheme.inRange pair.1 out.1) →
        Pr{let out ←
                leanXMSS.Model.runWithRandomPermutation
                    (leanXMSS.Model.signingCostGame scheme
                      adversary)}[out.1 = true ∧ (out.2.1 = none ∨ calls < out.2.2)] ≤
          failure q
-/
#guard_msgs (whitespace := lax) in
#print leanXMSS.Model.SignsWithin

/--
info: structure leanXMSS.Model.CostsAtMost {Seed Range PublicKey SecretKey Index Message Signature : Type}
  (scheme : leanXMSS.Model.SignatureScheme Seed Range PublicKey SecretKey Index Message Signature)
  (keygenCalls : Range → ℕ) (verifyCalls : ℕ) : Prop
number of parameters: 10
fields:
  leanXMSS.Model.CostsAtMost.keygen : ∀ (seed : Seed) (range : Range),
      Pr{let out ←
              leanXMSS.Model.runWithRandomPermutation
                  (leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost
                    (scheme.generateKeys seed range))}[keygenCalls range < out.2] =
        0
  leanXMSS.Model.CostsAtMost.verify : ∀ (publicKey : PublicKey) (index : Index) (message : Message)
      (signature : Signature),
      Pr{let out ←
              leanXMSS.Model.runWithRandomPermutation
                  (leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost
                    (scheme.verify publicKey index message signature))}[verifyCalls < out.2] =
        0
constructor:
  leanXMSS.Model.CostsAtMost.mk {Seed Range PublicKey SecretKey Index Message Signature : Type}
    {scheme : leanXMSS.Model.SignatureScheme Seed Range PublicKey SecretKey Index Message Signature}
    {keygenCalls : Range → ℕ} {verifyCalls : ℕ}
    (keygen :
      ∀ (seed : Seed) (range : Range),
        Pr{let out ←
                leanXMSS.Model.runWithRandomPermutation
                    (leanXMSS.Model.withQueryCost leanXMSS.Model.permutationCallCost
                      (scheme.generateKeys seed range))}[keygenCalls range < out.2] =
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
