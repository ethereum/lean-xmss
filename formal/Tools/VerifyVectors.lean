module

import Scheme.Spec
import Lean.Data.Json
import Std.Data.HashSet

/-!
# Normative Lean 4 Vector Verification Oracle (`verify-vectors`)

Evaluates canonical JSONL verification test cases directly against the normative
`leanXMSS.Spec.verify` specification in `formal/Scheme/Spec.lean`, plus a counterfactual
diagnostic classifying `size`, `codeword`, and `root` failures.

This module sits outside the `leanXMSS` library roots (`Model`, `Scheme`, `Statements`,
`Proof`), so it never enters `AxiomsCheck` or the proof trusted computing base.

Usage:
  lake exe verify-vectors <file-or-dir>...               # verify expected + fails + witness invariants
  lake exe verify-vectors --eval <in.jsonl> <out.jsonl>  # evaluate batch for differential fuzzing
-/

open leanXMSS leanXMSS.Spec leanXMSS.Model OracleComp OracleSpec

namespace Tools.VerifyVectors

/-- Strict forward-only Keccak-f[1600] oracle interpreter: fails explicitly if verification ever
issues a coin query or inverse permutation query. -/
private def keccakF : QueryImpl RandomPermutationOracles (Except String)
  | .inl n => throw s!"unexpected coin query ({n}) during deterministic verification"
  | .inr (.forward x) => pure (Keccak.keccakF1600 x)
  | .inr (.inverse _) => throw "unexpected inverse permutation query during deterministic verification"

private def runPerm {α : Type} (x : Perm α) : Except String α :=
  simulateQ keccakF x

/-- Counterfactual evaluation on well-shaped inputs (`pk=40B, m=40B, sig=2264B`):
returns `(digitSum, reachedRoot)` regardless of whether `digitSum == T`. -/
private def diagnoseWellShaped (pk m sig : Bytes) : Perm (ℕ × Bytes) := do
  let P := pk.take N
  let root := pk.drop N
  let e := toNat (sig.take 4)
  let x ← digits P root e m ((sig.drop 4).take N)
  let values := chunks ((sig.drop (4 + N)).take (V * N)) N
  let ends ← values.zipIdx.mapM fun (value, i) ↦ chain P e i value (x.getD i 0) (W - 1)
  let leaf ← th P (adrs WOTS_PK e) ends.flatten
  let top ← climb (treeNode P) leaf e (chunks (sig.drop (4 + N + V * N)) N)
  pure (x.sum, top)

private structure EvalResult where
  expected : Bool
  fails : Array String
  digitSum : Option Nat
  reachedRoot : Option Bytes

private def evaluateCase (pk m sig : Bytes) : Except String EvalResult := do
  let ok ← runPerm (verify pk m sig)
  let res ←
    if pk.length ≠ 2 * N || m.length ≠ MSG_LEN || sig.length ≠ SIG then
      pure { expected := ok, fails := #["size"], digitSum := none, reachedRoot := none }
    else
      let (dSum, top) ← runPerm (diagnoseWellShaped pk m sig)
      let mut fails : Array String := #[]
      if dSum ≠ T then
        fails := fails.push "codeword"
      if top ≠ pk.drop N then
        fails := fails.push "root"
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
    if rest.length % 2 ≠ 0 then
      throw s!"odd-length hex string: {s}"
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

private def hexChar (n : UInt8) : Char :=
  let v := n.toNat
  if v < 10 then Char.ofNat ('0'.toNat + v)
  else Char.ofNat ('a'.toNat + (v - 10))

private def toHex (bs : Bytes) : String :=
  let chars := bs.foldl (fun acc b ↦ (acc.push (hexChar (b / 16))).push (hexChar (b % 16))) #['0', 'x']
  String.ofList chars.toList

private def xorBytes (a b : Bytes) : Except String Bytes := do
  if a.length ≠ b.length then
    throw s!"xorBytes length mismatch: {a.length} vs {b.length}"
  pure (List.zipWith (· ^^^ ·) a b)

private def getRequiredString (obj : Lean.Json) (field : String) : Except String String :=
  match obj.getObjVal? field with
  | .ok (.str s) => pure s
  | .ok _ => throw s!"field '{field}' is not a string"
  | .error e => throw s!"missing field '{field}': {e}"

private def getRequiredBool (obj : Lean.Json) (field : String) : Except String Bool :=
  match obj.getObjVal? field with
  | .ok (.bool b) => pure b
  | .ok _ => throw s!"field '{field}' is not a bool"
  | .error e => throw s!"missing field '{field}': {e}"

/-- Parses a non-negative exact integer JSON number without floating-point narrowing. -/
private def getExactNat (obj : Lean.Json) (field : String) : Except String Nat :=
  match obj.getObjVal? field with
  | .ok (.num n) =>
    if n.exponent == 0 && n.mantissa ≥ 0 then
      pure n.mantissa.toNat
    else
      throw s!"field '{field}' must be a non-negative exact integer, got {n}"
  | .ok _ => throw s!"field '{field}' is not a number"
  | .error e => throw s!"missing field '{field}': {e}"

private def getOptionalExactNat (obj : Lean.Json) (field : String) : Except String (Option Nat) :=
  match obj.getObjVal? field with
  | .error _ => pure none
  | .ok .null => throw s!"field '{field}' must be omitted rather than null"
  | .ok (.num n) =>
    if n.exponent == 0 && n.mantissa ≥ 0 then
      pure (some n.mantissa.toNat)
    else
      throw s!"field '{field}' must be a non-negative exact integer, got {n}"
  | .ok _ => throw s!"field '{field}' is not a number"

private def getOptionalHex (obj : Lean.Json) (field : String) : Except String (Option Bytes) :=
  match obj.getObjVal? field with
  | .error _ => pure none
  | .ok .null => throw s!"field '{field}' must be omitted rather than null"
  | .ok (.str s) => some <$> unhex s
  | .ok _ => throw s!"field '{field}' is not a string"

private def getStringArray (obj : Lean.Json) (field : String) : Except String (Array String) :=
  match obj.getObjVal? field with
  | .ok (.arr xs) =>
    xs.mapM fun item ↦
      match item with
      | .str s => pure s
      | _ => throw s!"field '{field}' contains a non-string entry"
  | .ok _ => throw s!"field '{field}' is not an array"
  | .error e => throw s!"missing field '{field}': {e}"

/-! ### Batch Verification & Evaluation -/

private structure Stats where
  total : Nat := 0
  failed : Nat := 0
  precondCount : Nat := 0
  precondNs : Nat := 0
  offSumCount : Nat := 0
  offSumNs : Nat := 0
  fullPathCount : Nat := 0
  fullPathNs : Nat := 0

private def collectJsonlFiles (paths : List String) : IO (Array System.FilePath) := do
  let mut files : Array System.FilePath := #[]
  for p in paths do
    let fp : System.FilePath := p
    if ← fp.isDir then
      let entries := (← System.FilePath.readDir fp).qsort (·.fileName < ·.fileName)
      for entry in entries do
        if entry.fileName.endsWith ".jsonl" then
          files := files.push entry.path
    else if ← fp.pathExists then
      files := files.push fp
    else
      throw (IO.userError s!"path does not exist: {p}")
  return files

private def verifyFile (file : System.FilePath) (seenIds : Std.HashSet String) : IO (Stats × Std.HashSet String) := do
  let contents ← IO.FS.readFile file
  let lines := contents.splitOn "\n"
  let mut st : Stats := {}
  let mut seen := seenIds
  let mut lineNo : Nat := 0
  for rawLine in lines do
    lineNo := lineNo + 1
    let line := rawLine.trimAscii.toString
    if line.isEmpty then continue
    let obj ← match Lean.Json.parse line with
      | .ok j => pure j
      | .error e => throw (IO.userError s!"{file}:{lineNo}: invalid JSON: {e}")
    let parsed : Except String (String × Bytes × Bytes × Bytes × Bool × Array String × Option Nat × Option Bytes × Option Bytes) := do
      let ver ← getExactNat obj "schema_version"
      if ver ≠ 1 then throw s!"unsupported schema_version {ver}"
      let cid ← getRequiredString obj "id"
      if cid.isEmpty then throw "field 'id' must be non-empty"
      let suite ← getRequiredString obj "suite"
      if suite.isEmpty then throw "field 'suite' must be non-empty"
      let family ← getRequiredString obj "family"
      if family.isEmpty then throw "field 'family' must be non-empty"
      let keyKind ← getRequiredString obj "key_kind"
      if !(["lean_spec", "pruned", "range", "built"].contains keyKind) then
        throw s!"unsupported key_kind '{keyKind}'"
      let pk ← unhex (← getRequiredString obj "public_key")
      let m ← unhex (← getRequiredString obj "message")
      let sig ← unhex (← getRequiredString obj "signature")
      let exp ← getRequiredBool obj "expected"
      let expFails ← getStringArray obj "fails"
      let expSum ← getOptionalExactNat obj "expected_digit_sum"
      let expXor ← getOptionalHex obj "expected_root_xor"
      let expReached ← getOptionalHex obj "expected_reached_root"
      pure (cid, pk, m, sig, exp, expFails, expSum, expXor, expReached)
    let (cid, pk, m, sig, exp, expFails, expSum, expXor, expReached) ← match parsed with
      | .ok v => pure v
      | .error err => throw (IO.userError s!"{file}:{lineNo}: {err}")
    if seen.contains cid then
      throw (IO.userError s!"{file}:{lineNo}: duplicate vector id '{cid}'")
    seen := seen.insert cid
    st := { st with total := st.total + 1 }
    let t0 ← IO.monoNanosNow
    let res ← match evaluateCase pk m sig with
      | .ok r => pure r
      | .error err => throw (IO.userError s!"{file}:{lineNo} ({cid}): {err}")
    let dt := (← IO.monoNanosNow) - t0
    if res.digitSum.isNone then
      st := { st with precondCount := st.precondCount + 1, precondNs := st.precondNs + dt }
    else if res.fails.contains "codeword" then
      st := { st with offSumCount := st.offSumCount + 1, offSumNs := st.offSumNs + dt }
    else
      st := { st with fullPathCount := st.fullPathCount + 1, fullPathNs := st.fullPathNs + dt }
    let mut errs : Array String := #[]
    if res.expected ≠ exp then
      errs := errs.push s!"expected={exp}, got={res.expected}"
    if res.fails ≠ expFails then
      errs := errs.push s!"fails={expFails}, got={res.fails}"
    if let some wantSum := expSum then
      if res.digitSum ≠ some wantSum then
        errs := errs.push s!"expected_digit_sum={wantSum}, got={res.digitSum}"
    if let some wantXor := expXor then
      match res.reachedRoot with
      | none => errs := errs.push "expected_root_xor set, but case did not reach root evaluation"
      | some reached =>
        match xorBytes (pk.drop N) reached with
        | .error xe => errs := errs.push xe
        | .ok gotXor =>
          if gotXor ≠ wantXor then
            errs := errs.push s!"expected_root_xor={toHex wantXor}, got={toHex gotXor}"
    if let some wantReached := expReached then
      if res.reachedRoot ≠ some wantReached then
        errs := errs.push s!"expected_reached_root={toHex wantReached}, got={res.reachedRoot.map toHex}"
    if !errs.isEmpty then
      st := { st with failed := st.failed + 1 }
      IO.eprintln s!"FAIL {cid} ({file}:{lineNo}): {", ".intercalate errs.toList}"
  if st.total == 0 then
    throw (IO.userError s!"{file}: contained 0 cases")
  let totalMs := (st.precondNs + st.offSumNs + st.fullPathNs) / 1000000
  IO.println s!"{file}: {st.total} cases ({st.failed} failed) in {totalMs} ms [precond={st.precondCount}, off_sum={st.offSumCount}, full_path={st.fullPathCount}]"
  return (st, seen)

private def evalBatch (inPath outPath : System.FilePath) : IO UInt32 := do
  let contents ← IO.FS.readFile inPath
  let lines := contents.splitOn "\n"
  let mut outLines : Array String := #[]
  let mut seen : Std.HashSet String := {}
  let mut lineNo : Nat := 0
  for rawLine in lines do
    lineNo := lineNo + 1
    let line := rawLine.trimAscii.toString
    if line.isEmpty then continue
    let obj ← match Lean.Json.parse line with
      | .ok j => pure j
      | .error e => throw (IO.userError s!"{inPath}:{lineNo}: invalid JSON: {e}")
    let parsed : Except String (String × Bytes × Bytes × Bytes) := do
      let cid ← getRequiredString obj "id"
      if cid.isEmpty then throw "field 'id' must be non-empty"
      let pk ← unhex (← getRequiredString obj "public_key")
      let m ← unhex (← getRequiredString obj "message")
      let sig ← unhex (← getRequiredString obj "signature")
      pure (cid, pk, m, sig)
    let (cid, pk, m, sig) ← match parsed with
      | .ok v => pure v
      | .error err => throw (IO.userError s!"{inPath}:{lineNo}: {err}")
    if seen.contains cid then
      throw (IO.userError s!"{inPath}:{lineNo}: duplicate eval id '{cid}'")
    seen := seen.insert cid
    let res ← match evaluateCase pk m sig with
      | .ok r => pure r
      | .error err => throw (IO.userError s!"{inPath}:{lineNo} ({cid}): {err}")
    let mut fields : List (String × Lean.Json) := [
      ("id", Lean.Json.str cid),
      ("expected", Lean.Json.bool res.expected),
      ("fails", Lean.Json.arr (res.fails.map Lean.Json.str))
    ]
    if let some dSum := res.digitSum then
      fields := fields ++ [("digit_sum", Lean.Json.num dSum)]
    if let some reached := res.reachedRoot then
      fields := fields ++ [("reached_root", Lean.Json.str (toHex reached))]
    outLines := outLines.push (Lean.Json.compress (Lean.Json.mkObj fields))
  if outLines.isEmpty then
    throw (IO.userError s!"{inPath}: contained 0 cases")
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
    let mut total : Nat := 0
    let mut failed : Nat := 0
    let mut precondCount : Nat := 0
    let mut precondNs : Nat := 0
    let mut offSumCount : Nat := 0
    let mut offSumNs : Nat := 0
    let mut fullPathCount : Nat := 0
    let mut fullPathNs : Nat := 0
    let mut seenIds : Std.HashSet String := {}
    for f in files do
      let (st, nextSeen) ← Tools.VerifyVectors.verifyFile f seenIds
      seenIds := nextSeen
      total := total + st.total
      failed := failed + st.failed
      precondCount := precondCount + st.precondCount
      precondNs := precondNs + st.precondNs
      offSumCount := offSumCount + st.offSumCount
      offSumNs := offSumNs + st.offSumNs
      fullPathCount := fullPathCount + st.fullPathCount
      fullPathNs := fullPathNs + st.fullPathNs
    IO.println s!"summary: {total} cases, {failed} failed (precond={precondCount} in {precondNs / 1000000} ms, off_sum={offSumCount} in {offSumNs / 1000000} ms, full_path={fullPathCount} in {fullPathNs / 1000000} ms)"
    if total == 0 || failed ≠ 0 then
      return 1
    return 0
