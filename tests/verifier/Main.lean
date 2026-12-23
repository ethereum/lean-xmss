import Tests.Vectors
import Scheme.Spec
import Hedgehog

open Hedgehog OracleComp OracleSpec
open leanXMSS leanXMSS.Model leanXMSS.Spec

abbrev Trace := Array KeccakState

/-- Record each permutation input, including continuation blocks. -/
def recordBlock {m : Type → Type} [Monad m] [MonadState Trace m]
    (x : KeccakState) : m KeccakState := do
  modify (·.push x)
  return Keccak.keccakF1600 x

def logged : QueryImpl RandomPermutationOracles (StateT Trace (Except String))
  | .inl _ => throw "unexpected random draw during verification"
  | .inr (.forward x) => recordBlock x
  | .inr (.inverse _) => throw "unexpected inverse permutation during verification"

/-- Absorb the EVM's KECCAK256 inputs with the same padding as the spec. -/
def replay (inputs : List String) : StateM Trace Unit := do
  for input in inputs do
    discard <| Keccak.keccak256With recordBlock (Tests.hex input)

def encode (bytes : Bytes) : String :=
  let digit (n : Nat) := Char.ofNat (if n < 10 then 48 + n else 87 + n)
  String.ofList (bytes.flatMap fun b => [digit (b.toNat / 16), digit (b.toNat % 16)])

structure Oracle where
  stdin : IO.FS.Handle
  stdout : IO.FS.Handle

def Oracle.ask (o : Oracle) (request : String) : TestT IO (List String) := do
  -- Propagate process failures without shrinking the input.
  let response ← liftM (m := IO) do
    o.stdin.putStrLn request
    o.stdin.flush
    let response ← o.stdout.getLine
    if response.isEmpty then throw (IO.userError "oracle closed its output")
    return response.trimAscii.toString
  let fields := response.splitOn " "
  if fields.head? == some "error" then failWith response
  return fields

def compareCase (o : Oracle) (pk msg sig : Bytes) (expected : Bool)
    (hashes : Nat) : TestT IO Unit := do
  let (accepted, states) ← match (simulateQ logged (verify pk msg sig)).run #[] with
    | .ok result => pure result
    | .error reason => failWith reason
  accepted === expected
  let python :: output :: inputs ←
    o.ask s!"verify 0x{encode pk} 0x{encode msg} 0x{encode sig}"
    | failWith "missing verdicts"
  python === toString accepted
  -- The specification rejects a wrong length; the EVM verifier reverts on it.
  let sized := pk.length == 2 * N && msg.length == MSG_LEN && sig.length == SIG
  output === (if sized then encode (be 32 (if accepted then 1 else 0)) else "revert")
  inputs.length === hashes
  let (_, actual) := (replay inputs).run #[]
  actual.size === states.size
  for i in [:states.size] do
    ensure (actual[i]? == states[i]?) s!"Keccak permutation {i} differs"

-- One digest, 80 chain steps, one leaf and 32 tree nodes.
def fullPath : Nat := 1 + V * (W - 1) - T + 1 + H

def checkRows (o : Oracle) (rows : List String) (count : Nat) : TestT IO Unit := do
  let mut rest := rows
  for _ in [:count] do
    let name :: expected :: depth :: pk :: msg :: sig :: tail := rest
      | failWith "incomplete verifier case"
    rest := tail
    let hashes ← match depth with
      | "size" => pure 0
      | "digest" => pure 1
      | "root" => pure fullPath
      | _ => failWith s!"unknown depth for {name}"
    let decode := fun (s : String) => Tests.hex (s.drop 2).toString
    ensure (expected == "true" || expected == "false") "invalid verdict"
    try
      compareCase o (decode pk) (decode msg) (decode sig) (expected == "true") hashes
    catch err =>
      failWith s!"{name}: {err.message}"
  rest === []

def corpus (o : Oracle) : Property IO := propertyM do
  pure do
    (← o.ask "count") === ["333"]
    for i in [:333] do
      checkRows o (← o.ask s!"vector {i}") 1

def octets (n : Nat) : Gen Bytes :=
  Gen.list (.singleton n) (Gen.integral (.constant (0 : UInt8) 255))

def below (n : Nat) : Gen Nat := Gen.nat (.constant 0 (n - 1))

def leafIndex : Gen Nat := Gen.frequency [
  (1, pure 0),
  (1, (fun i => 2 ^ i) <$> below H),
  (1, (fun i => 2 ^ H - 1 - 2 ^ i) <$> below H),
  (1, (fun i => 2 ^ (i + 1) - 1) <$> below (H - 1)),
  (1, Gen.element [1, 0xffff, 0x10000, 0x7fffffff, 0x80000000,
                   0xfffffffe, 0xffffffff]),
  (3, below (2 ^ H))]

def differential (o : Oracle) : Property IO := propertyM do
  let leaf ← forAll leafIndex
  let target ← forAll (Gen.element [159, 161, 128, 144, 152, 96, 80, 100])
  let rootBit ← forAll (below (8 * N))
  let sigBit ← forAll (below (8 * SIG))
  let chain ← forAll (below V)
  let first ← forAll (below (1 + V + H))
  let offset ← forAll (Gen.nat (.constant 1 (V + H)))
  let keyBit ← forAll (below (16 * N))
  let msgBit ← forAll (below (8 * MSG_LEN))
  let param ← forAllWith encode (Gen.frequency [
    (1, pure (List.replicate N 0)), (1, pure (List.replicate N 255)),
    (14, octets N)])
  let msg ← forAllWith encode (octets MSG_LEN)
  let seed ← forAllWith encode (octets 32)
  pure do
    let args := [target, rootBit, sigBit, chain, first, offset, keyBit, msgBit]
    let request := s!"batch {encode seed} {leaf} {encode msg} {encode param} " ++
      String.intercalate " " (args.map toString)
    checkRows o (← o.ask request) 18

def windows (o : Oracle) : Property IO := propertyM do
  let seed ← forAllWith encode (octets 32)
  pure do
    checkRows o (← o.ask s!"windows {encode seed}") 32

def generated (o : Oracle) : Property IO := propertyM do
  let leaf ← forAll leafIndex
  let msg ← forAllWith encode (octets MSG_LEN)
  let bit ← forAll (Gen.nat (.constant 0 (H * N * 8 - 1)))
  pure do
    let [key, signature] ← o.ask s!"sign {leaf} {encode msg}"
      | failWith "missing signature"
    let pk := Tests.hex key
    let sig := Tests.hex signature
    cover 10 "even leaf" (leaf % 2 == 0)
    cover 10 "odd leaf" (leaf % 2 == 1)
    cover 10 "upper half" (leaf ≥ 2 ^ (H - 1))
    annotate "unchanged"
    compareCase o pk msg sig true fullPath
    annotate "truncated"
    compareCase o pk msg sig.dropLast false 0
    -- A changed sibling leaves the digest intact and exercises the whole path.
    annotate "changed sibling"
    let pos := SIG - H * N + bit / 8
    let changed := sig.modify pos (· ^^^ (1 <<< (bit % 8).toUInt8))
    compareCase o pk msg changed false fullPath

def main (args : List String) : IO UInt32 := do
  let parsed := match args with
    | [] => some (20, 6)
    | [n] => n.toNat?.map (·, 6)
    | [n, r] => Prod.mk <$> n.toNat? <*> r.toNat?
    | _ => none
  let some (count, rounds) := parsed
    | throw (IO.userError "usage: verifier [examples [rounds]]")
  if count == 0 || rounds == 0 then
    throw (IO.userError "counts must be positive")
  let selection ← Selection.fromEnv
  let child ← IO.Process.spawn {
    cmd := "python3", args := #["-I", "oracle.py"],
    stdin := .piped, stdout := .piped }
  let (stdin, child) ← child.takeStdin
  let o : Oracle := ⟨stdin, child.stdout⟩
  let properties := [
    ("333 vectors", (corpus o).withTests 1),
    ("differential", (differential o).withTests rounds),
    ("windows", (windows o).withTests 1),
    ("generated", ((generated o).withTests count).withCoverFrom 100)
  ]
  unless properties.any (fun p => selection.selects p.1) do
    throw (IO.userError "HEDGEHOG_ONLY matches no property")
  let runSeed ← IO.getEnv "LEANXMSS_SEED"
  if let some seed := runSeed then IO.println s!"LEANXMSS_SEED={seed}"
  let mut ok := true
  for (name, p) in properties do
    unless selection.selects name do continue
    let p := p.withShrinkTries (selection.shrinkTries.getD 30)
    let report ← match selection.recheck, runSeed with
      | some (size, seed), _ => p.recheck size seed
      | none, some seed => p.report (Seed.ofNat (hash (seed, name)).toNat)
      | none, none => p.report (← Seed.random)
    IO.println (report.render name)
    ok := ok && report.ok
  let status ← child.wait
  return if ok && status == 0 then 0 else 1
