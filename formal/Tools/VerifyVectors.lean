module

import Scheme.Spec
import Lean.Data.Json
import Std.Data.HashSet

/-!
# Normative Lean 4 Vector Verification Oracle (`verify-vectors`)

Evaluates canonical JSONL verification cases directly against `leanXMSS.Spec.verify` in
`formal/Scheme/Spec.lean`, plus a counterfactual walk classifying `size`, `codeword`, and `root`
failures. Sits outside `leanXMSS` library roots so it never enters `AxiomsCheck` or the proof TCB.

Usage:
  lake exe verify-vectors <file-or-dir>...               # verify expected + fails + witnesses
  lake exe verify-vectors --eval <in.jsonl> <out.jsonl>  # evaluate batch for differential fuzzing
-/

open leanXMSS leanXMSS.Spec leanXMSS.Model OracleComp OracleSpec

namespace Tools.VerifyVectors

/-- Strict forward-only Keccak-f[1600] interpreter: rejects coin or inverse permutation queries. -/
private def keccakF : QueryImpl RandomPermutationOracles (Except String)
  | .inl n => throw s!"unexpected coin query ({n}) during deterministic verification"
  | .inr (.forward x) => pure (Keccak.keccakF1600 x)
  | .inr (.inverse _) => throw "unexpected inverse permutation query during deterministic verification"

private def runPerm {α : Type} (x : Perm α) : Except String α :=
  simulateQ keccakF x

/-- Counterfactual evaluation on well-shaped inputs (`40 / 40 / 2264 B`), returning `(digitSum, reachedRoot)`. -/
private def diagnoseWellShaped (pk m sig : Bytes) : Perm (ℕ × Bytes) := do
  let P := pk.take N
  let e := toNat (sig.take 4)
  let x ← digits P (pk.drop N) e m ((sig.drop 4).take N)
  let values := chunks ((sig.drop (4 + N)).take (V * N)) N
  let ends ← values.zipIdx.mapM fun (value, i) ↦ chain P e i value (x.getD i 0) (W - 1)
  let leaf ← th P (adrs WOTS_PK e) ends.flatten
  let top ← climb (treeNode P) leaf e (chunks (sig.drop (4 + N + V * N)) N)
  pure (x.sum, top)

private structure CaseInput where
  id : String
  pk : Bytes
  msg : Bytes
  sig : Bytes

private structure CaseExpectation where
  expected : Bool
  fails : Array String
  digitSum : Option Nat
  rootXor : Option Bytes
  reachedRoot : Option Bytes

private structure EvalResult where
  expected : Bool
  fails : Array String
  digitSum : Option Nat
  reachedRoot : Option Bytes

private structure Stats where
  total : Nat := 0
  failed : Nat := 0
  precond : Nat := 0
  offSum : Nat := 0
  fullPath : Nat := 0
  elapsedNs : Nat := 0

private def Stats.add (a b : Stats) : Stats :=
  { total := a.total + b.total
    failed := a.failed + b.failed
    precond := a.precond + b.precond
    offSum := a.offSum + b.offSum
    fullPath := a.fullPath + b.fullPath
    elapsedNs := a.elapsedNs + b.elapsedNs }

private def evaluateCase (inp : CaseInput) : Except String EvalResult := do
  let ok ← runPerm (verify inp.pk inp.msg inp.sig)
  let res ←
    if inp.pk.length ≠ 2 * N || inp.msg.length ≠ MSG_LEN || inp.sig.length ≠ SIG then
      pure { expected := ok, fails := #["size"], digitSum := none, reachedRoot := none }
    else
      let (dSum, top) ← runPerm (diagnoseWellShaped inp.pk inp.msg inp.sig)
      let mut fails : Array String := #[]
      if dSum ≠ T then fails := fails.push "codeword"
      if top ≠ inp.pk.drop N then fails := fails.push "root"
      pure { expected := ok, fails := fails, digitSum := some dSum, reachedRoot := some top }
  if res.fails.isEmpty ≠ ok then
    throw s!"internal mismatch: Spec.verify={ok} but counterfactual fails={res.fails}"
  pure res

/-! ### Exact Hex & JSON Parsing -/

private def hexNibble (c : Char) : Option UInt8 :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10).toUInt8
  else none

private def unhex (s : String) : Except String Bytes := do
  match s.toList with
  | '0' :: 'x' :: rest =>
    let rec go (cs : List Char) (acc : Array UInt8) : Except String Bytes :=
      match cs with
      | [] => pure acc.toList
      | a :: b :: tail =>
        match hexNibble a, hexNibble b with
        | some hi, some lo => go tail (acc.push (hi * 16 + lo))
        | _, _ => throw s!"invalid lowercase hex digit in: {s}"
      | _ => throw s!"odd-length hex string: {s}"
    go rest #[]
  | _ => throw s!"hex string missing 0x prefix: {s}"

private def toHex (bs : Bytes) : String :=
  let hexChar (n : UInt8) : Char :=
    let v := n.toNat
    if v < 10 then Char.ofNat ('0'.toNat + v) else Char.ofNat ('a'.toNat + (v - 10))
  String.ofList (bs.foldl (fun acc b ↦ (acc.push (hexChar (b / 16))).push (hexChar (b % 16))) #['0', 'x']).toList

private def xorBytes (a b : Bytes) : Except String Bytes :=
  if a.length ≠ b.length then throw s!"xorBytes length mismatch: {a.length} vs {b.length}"
  else pure (List.zipWith (· ^^^ ·) a b)

private def getField (obj : Lean.Json) (field : String) : Except String Lean.Json :=
  match obj.getObjVal? field with
  | .ok v => pure v
  | .error e => throw s!"missing field '{field}': {e}"

private def asNonEmptyStr (field : String) : Lean.Json → Except String String
  | .str s => if s.isEmpty then throw s!"field '{field}' must be non-empty" else pure s
  | _ => throw s!"field '{field}' is not a string"

private def asBool (field : String) : Lean.Json → Except String Bool
  | .bool b => pure b
  | _ => throw s!"field '{field}' is not a bool"

private def asExactNat (field : String) : Lean.Json → Except String Nat
  | .num n =>
    if n.exponent == 0 && n.mantissa ≥ 0 then pure n.mantissa.toNat
    else throw s!"field '{field}' must be a non-negative exact integer, got {n}"
  | _ => throw s!"field '{field}' is not a number"

private def asHex (field : String) : Lean.Json → Except String Bytes
  | .str s => unhex s
  | _ => throw s!"field '{field}' is not a string"

private def getOptional {α : Type} (obj : Lean.Json) (field : String) (parse : Lean.Json → Except String α) :
    Except String (Option α) :=
  match obj.getObjVal? field with
  | .error _ => pure none
  | .ok .null => throw s!"field '{field}' must be omitted rather than null"
  | .ok v => some <$> parse v

private def parseCaseInput (obj : Lean.Json) : Except String CaseInput := do
  pure
    { id := ← asNonEmptyStr "id" (← getField obj "id")
      pk := ← asHex "public_key" (← getField obj "public_key")
      msg := ← asHex "message" (← getField obj "message")
      sig := ← asHex "signature" (← getField obj "signature") }

private def parseCaseExpectation (obj : Lean.Json) : Except String CaseExpectation := do
  let ver ← asExactNat "schema_version" (← getField obj "schema_version")
  if ver ≠ 1 then throw s!"unsupported schema_version {ver}"
  let _ ← asNonEmptyStr "suite" (← getField obj "suite")
  let _ ← asNonEmptyStr "family" (← getField obj "family")
  let keyKind ← asNonEmptyStr "key_kind" (← getField obj "key_kind")
  if !(["lean_spec", "pruned", "range", "built"].contains keyKind) then
    throw s!"unsupported key_kind '{keyKind}'"
  let fails ← match ← getField obj "fails" with
    | .arr xs => xs.mapM (asNonEmptyStr "fails")
    | _ => throw "field 'fails' is not an array"
  pure
    { expected := ← asBool "expected" (← getField obj "expected")
      fails := fails
      digitSum := ← getOptional obj "expected_digit_sum" (asExactNat "expected_digit_sum")
      rootXor := ← getOptional obj "expected_root_xor" (asHex "expected_root_xor")
      reachedRoot := ← getOptional obj "expected_reached_root" (asHex "expected_reached_root") }

/-! ### Shared JSONL Loader, Verification & Evaluation -/

private def readJsonlCases {α : Type} (file : System.FilePath) (seen : Std.HashSet String)
    (parseExtra : Lean.Json → Except String α) :
    IO (Array (Nat × CaseInput × α) × Std.HashSet String) := do
  let contents ← IO.FS.readFile file
  let mut rows : Array (Nat × CaseInput × α) := #[]
  let mut seenIds := seen
  let mut lineNo : Nat := 0
  for rawLine in contents.splitOn "\n" do
    lineNo := lineNo + 1
    let line := rawLine.trimAscii.toString
    if line.isEmpty then continue
    let obj ← match Lean.Json.parse line with
      | .ok j => pure j
      | .error e => throw (IO.userError s!"{file}:{lineNo}: invalid JSON: {e}")
    let (inp, extra) ← match (do pure (← parseCaseInput obj, ← parseExtra obj)) with
      | .ok v => pure v
      | .error err => throw (IO.userError s!"{file}:{lineNo}: {err}")
    if seenIds.contains inp.id then
      throw (IO.userError s!"{file}:{lineNo}: duplicate vector id '{inp.id}'")
    seenIds := seenIds.insert inp.id
    rows := rows.push (lineNo, inp, extra)
  if rows.isEmpty then
    throw (IO.userError s!"{file}: contained 0 cases")
  return (rows, seenIds)

private def collectJsonlFiles (paths : List String) : IO (Array System.FilePath) := do
  let mut files : Array System.FilePath := #[]
  for p in paths do
    let fp : System.FilePath := p
    if ← fp.isDir then
      for entry in (← System.FilePath.readDir fp).qsort (·.fileName < ·.fileName) do
        if entry.fileName.endsWith ".jsonl" then files := files.push entry.path
    else if ← fp.pathExists then
      files := files.push fp
    else
      throw (IO.userError s!"path does not exist: {p}")
  return files

private def verifyFile (file : System.FilePath) (seenIds : Std.HashSet String) : IO (Stats × Std.HashSet String) := do
  let (rows, seen) ← readJsonlCases file seenIds parseCaseExpectation
  let mut st : Stats := {}
  for (lineNo, inp, exp) in rows do
    let t0 ← IO.monoNanosNow
    let res ← match evaluateCase inp with
      | .ok r => pure r
      | .error err => throw (IO.userError s!"{file}:{lineNo} ({inp.id}): {err}")
    let dt := (← IO.monoNanosNow) - t0
    st := { st with
      total := st.total + 1
      elapsedNs := st.elapsedNs + dt
      precond := st.precond + if res.digitSum.isNone then 1 else 0
      offSum := st.offSum + if res.digitSum.isSome && res.fails.contains "codeword" then 1 else 0
      fullPath := st.fullPath + if res.digitSum.isSome && !res.fails.contains "codeword" then 1 else 0 }
    let mut errs : Array String := #[]
    if res.expected ≠ exp.expected then errs := errs.push s!"expected={exp.expected}, got={res.expected}"
    if res.fails ≠ exp.fails then errs := errs.push s!"fails={exp.fails}, got={res.fails}"
    if let some wantSum := exp.digitSum then
      if res.digitSum ≠ some wantSum then errs := errs.push s!"expected_digit_sum={wantSum}, got={res.digitSum}"
    if let some wantXor := exp.rootXor then
      match res.reachedRoot with
      | none => errs := errs.push "expected_root_xor set, but case did not reach root evaluation"
      | some reached =>
        match xorBytes (inp.pk.drop N) reached with
        | .error xe => errs := errs.push xe
        | .ok gotXor => if gotXor ≠ wantXor then errs := errs.push s!"expected_root_xor={toHex wantXor}, got={toHex gotXor}"
    if let some wantReached := exp.reachedRoot then
      if res.reachedRoot ≠ some wantReached then
        errs := errs.push s!"expected_reached_root={toHex wantReached}, got={res.reachedRoot.map toHex}"
    if !errs.isEmpty then
      st := { st with failed := st.failed + 1 }
      IO.eprintln s!"FAIL {inp.id} ({file}:{lineNo}): {", ".intercalate errs.toList}"
  IO.println s!"{file}: {st.total} cases ({st.failed} failed) in {st.elapsedNs / 1000000} ms [precond={st.precond}, off_sum={st.offSum}, full_path={st.fullPath}]"
  return (st, seen)

private def evalBatch (inPath outPath : System.FilePath) : IO UInt32 := do
  let (rows, _) ← readJsonlCases inPath {} (fun _ ↦ pure ())
  let mut outLines : Array String := #[]
  for (lineNo, inp, _) in rows do
    let res ← match evaluateCase inp with
      | .ok r => pure r
      | .error err => throw (IO.userError s!"{inPath}:{lineNo} ({inp.id}): {err}")
    let mut fields : List (String × Lean.Json) := [
      ("id", Lean.Json.str inp.id),
      ("expected", Lean.Json.bool res.expected),
      ("fails", Lean.Json.arr (res.fails.map Lean.Json.str))
    ]
    if let some dSum := res.digitSum then fields := fields ++ [("digit_sum", Lean.Json.num dSum)]
    if let some reached := res.reachedRoot then fields := fields ++ [("reached_root", Lean.Json.str (toHex reached))]
    outLines := outLines.push (Lean.Json.compress (Lean.Json.mkObj fields))
  IO.FS.writeFile outPath ("\n".intercalate outLines.toList ++ "\n")
  IO.println s!"evaluated {outLines.size} cases -> {outPath}"
  return 0

end Tools.VerifyVectors

public def main (args : List String) : IO UInt32 := do
  match args with
  | ["--eval", inPath, outPath] =>
    Tools.VerifyVectors.evalBatch inPath outPath
  | [] =>
    IO.eprintln "usage: verify-vectors <file-or-dir>... | verify-vectors --eval <in.jsonl> <out.jsonl>"
    return 2
  | paths =>
    let files ← Tools.VerifyVectors.collectJsonlFiles paths
    if files.isEmpty then
      IO.eprintln "error: no .jsonl vector files found"
      return 1
    let mut total : Tools.VerifyVectors.Stats := {}
    let mut seenIds : Std.HashSet String := {}
    for f in files do
      let (st, nextSeen) ← Tools.VerifyVectors.verifyFile f seenIds
      seenIds := nextSeen
      total := total.add st
    IO.println s!"summary: {total.total} cases, {total.failed} failed in {total.elapsedNs / 1000000} ms [precond={total.precond}, off_sum={total.offSum}, full_path={total.fullPath}]"
    return if total.total == 0 || total.failed ≠ 0 then 1 else 0
