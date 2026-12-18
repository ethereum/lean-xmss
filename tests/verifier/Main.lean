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

def Oracle.ask (o : Oracle) (request : String) : TestT IO (List String) :=
  evalIO do
    o.stdin.putStrLn request
    o.stdin.flush
    let response ← o.stdout.getLine
    if response.isEmpty then throw (IO.userError "oracle closed its output")
    return response.trimAscii.toString.splitOn " "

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
  output === encode (be 32 (if accepted then 1 else 0))
  inputs.length === hashes
  let (_, actual) := (replay inputs).run #[]
  actual.size === states.size
  for i in [:states.size] do
    ensure (actual[i]? == states[i]?) s!"Keccak permutation {i} differs"

-- One digest, 80 chain steps, one leaf and 32 tree nodes.
def fullPath : Nat := 1 + V * (W - 1) - T + 1 + H

def corpus (o : Oracle) : Property IO := propertyM do
  pure do
    (← o.ask "count") === ["333"]
    for i in [:333] do
      let [name, expected, depth, pk, msg, sig] ← o.ask s!"vector {i}"
        | failWith "invalid vector"
      let hashes ← match depth with
        | "size" => pure 0
        | "digest" => pure 1
        | "root" => pure fullPath
        | _ => failWith s!"unknown depth for {name}"
      let decode := fun (s : String) => Tests.hex (s.drop 2).toString
      annotate name
      compareCase o (decode pk) (decode msg) (decode sig) (expected == "true") hashes

def generated (o : Oracle) : Property IO := propertyM do
  let leaf ← forAll (Gen.choice [
    Gen.element [0, 1, 0x7fffffff, 0x80000000, 0xfffffffe, 0xffffffff],
    Gen.nat (.constant 0 (2 ^ H - 1))])
  let msg ← forAllWith encode (Gen.list (.singleton MSG_LEN)
    (Gen.integral (.constant (0 : UInt8) 255)))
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
    | [] => some 20
    | [n] => n.toNat?
    | _ => none
  let some count := parsed | throw (IO.userError "usage: verifier [count]")
  if count == 0 then throw (IO.userError "count must be positive")
  let selection ← Selection.fromEnv
  let child ← IO.Process.spawn {
    cmd := "python3", args := #["-I", "oracle.py"],
    stdin := .piped, stdout := .piped }
  let (stdin, child) ← child.takeStdin
  let o : Oracle := ⟨stdin, child.stdout⟩
  let properties := [
    ("333 vectors", (corpus o).withTests 1),
    ("generated", (((generated o).withTests count).withCoverFrom 100).withShrinkTries 30)
  ]
  unless properties.any (fun p => selection.selects p.1) do
    throw (IO.userError "HEDGEHOG_ONLY matches no property")
  let ok ← checkGroup "leanXMSS" properties selection
  let status ← child.wait
  return if ok && status == 0 then 0 else 1
