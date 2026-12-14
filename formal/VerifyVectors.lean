import Scheme.Spec

/-!
Non-default native Lean 4 vector oracle (`lake build verify_vectors`).

Imports only `Scheme.Spec` (never `Tests.*` or proof modules), instantiates `RandomPermutationOracles`
with `Keccak.keccakF1600`, strictly parses v1 `cases.json` (canonical unsigned integers, no duplicate
keys, exact allowed schema keys) and every `data.yaml`, walks the directory tree rejecting symlinks
and special files before opening any case, verifies all cases against `leanXMSS.Spec.verify`, checks
exact bidirectional directory bijection and `base` references, and probes out-of-domain leaf indices
`e >= 2^32`.
-/

namespace VerifyVectors

open leanXMSS leanXMSS.Spec leanXMSS.Model OracleComp OracleSpec

/-- Answers `RandomPermutationOracles` with `Keccak.keccakF1600` (same `QueryImpl` as `Tests/Spec.lean`). -/
def keccakF : QueryImpl RandomPermutationOracles Id
  | .inl n => (0 : Fin (n + 1))
  | .inr (.forward x) => Keccak.keccakF1600 x
  | .inr (.inverse y) => y

/-- Evaluates a `Perm` computation over `Keccak.keccakF1600`. -/
def run {α : Type} (x : Perm α) : α := Id.run (simulateQ keccakF x)

def leafLimit : Nat := 2 ^ H
def u64Limit : Nat := 2 ^ 64
def maxJsonDepth : Nat := 32

/-! ### Strict v1 JSON parser (unsigned decimal integers, no duplicate object keys) -/

inductive JVal where
  | null
  | bool (b : Bool)
  | nat (n : Nat)
  | str (s : String)
  | arr (items : Array JVal)
  | obj (fields : Array (String × JVal))
  deriving Inhabited

structure JParser where
  buf : Array Char
  pos : Nat

abbrev JParseM := StateT JParser (Except String)

private def jErr (msg : String) : JParseM α := do
  let st ← get
  throw s!"{msg} at char {st.pos}"

private def jPeek : JParseM (Option Char) := do
  let st ← get
  return st.buf[st.pos]?

private def jAdvance (n : Nat := 1) : JParseM Unit :=
  modify fun st => { st with pos := st.pos + n }

private partial def jSkipWs : JParseM Unit := do
  match ← jPeek with
  | some c =>
    if c == ' ' || c == '\n' || c == '\r' || c == '\t' then
      jAdvance
      jSkipWs
  | none => pure ()

private def jTakeWord (word : String) : JParseM Bool := do
  let st ← get
  let cs := word.toList.toArray
  if st.pos + cs.size > st.buf.size then
    return false
  for i in [0:cs.size] do
    if st.buf[st.pos + i]! != cs[i]! then
      return false
  jAdvance cs.size
  return true

private def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def jUnicodeEscape : JParseM Char := do
  let mut code : Nat := 0
  for _ in [0:4] do
    let some c ← jPeek | jErr "unterminated \\u escape"
    let some d := hexDigit? c | jErr "invalid hex digit in \\u escape"
    jAdvance
    code := code * 16 + d
  if 0xD800 ≤ code && code ≤ 0xDFFF then
    jErr "surrogate code point in \\u escape"
  return Char.ofNat code

private partial def jParseString : JParseM String := do
  let some '"' ← jPeek | jErr "expected '\"'"
  jAdvance
  let mut out : Array Char := #[]
  while true do
    let some c ← jPeek | jErr "unterminated string"
    jAdvance
    if c == '"' then
      return String.ofList out.toList
    else if c == '\\' then
      let some esc ← jPeek | jErr "unterminated escape"
      jAdvance
      let decoded ← match esc with
        | '"' => pure '"'
        | '\\' => pure '\\'
        | '/' => pure '/'
        | 'b' => pure (Char.ofNat 0x08)
        | 'f' => pure (Char.ofNat 0x0c)
        | 'n' => pure '\n'
        | 'r' => pure '\r'
        | 't' => pure '\t'
        | 'u' => jUnicodeEscape
        | _ => jErr s!"invalid escape '\\{esc}'"
      out := out.push decoded
    else if c.toNat < 0x20 then
      jErr "unescaped control character in string"
    else
      out := out.push c
  return ""

private def jParseNat : JParseM Nat := do
  let start := (← get).pos
  let mut val : Nat := 0
  let mut count : Nat := 0
  let mut firstZero : Bool := false
  while true do
    match ← jPeek with
    | some c =>
      if '0' ≤ c && c ≤ '9' then
        if count == 0 && c == '0' then
          firstZero := true
        val := val * 10 + (c.toNat - '0'.toNat)
        count := count + 1
        jAdvance
        if val ≥ u64Limit then
          jErr "integer exceeds 64 bits"
      else
        break
    | none => break
  if count == 0 then
    jErr s!"expected digit at {start}"
  if count > 1 && firstZero then
    jErr "leading zero in integer"
  match ← jPeek with
  | some '.' | some 'e' | some 'E' => jErr "non-integer JSON number"
  | _ => pure ()
  return val

private partial def jParseValue (depth : Nat) : JParseM JVal := do
  if depth > maxJsonDepth then
    jErr "JSON nesting too deep"
  jSkipWs
  match ← jPeek with
  | some '{' => jParseObject (depth + 1)
  | some '[' => jParseArray (depth + 1)
  | some '"' => return .str (← jParseString)
  | some c =>
    if '0' ≤ c && c ≤ '9' then
      return .nat (← jParseNat)
    else if ← jTakeWord "true" then
      return .bool true
    else if ← jTakeWord "false" then
      return .bool false
    else if ← jTakeWord "null" then
      return .null
    else
      jErr s!"unexpected token '{c}'"
  | none => jErr "unexpected end of JSON"
where
  jParseArray (depth : Nat) : JParseM JVal := do
    jAdvance -- '['
    jSkipWs
    if (← jPeek) == some ']' then
      jAdvance
      return .arr #[]
    let mut items : Array JVal := #[]
    while true do
      items := items.push (← jParseValue depth)
      jSkipWs
      match ← jPeek with
      | some ']' =>
        jAdvance
        return .arr items
      | some ',' =>
        jAdvance
      | _ => jErr "expected ',' or ']' in array"
    return .arr items

  jParseObject (depth : Nat) : JParseM JVal := do
    jAdvance -- '{'
    jSkipWs
    if (← jPeek) == some '}' then
      jAdvance
      return .obj #[]
    let mut fields : Array (String × JVal) := #[]
    while true do
      jSkipWs
      if (← jPeek) != some '"' then
        jErr "expected object field name"
      let key ← jParseString
      if fields.any (fun (k, _) => k == key) then
        jErr s!"duplicate JSON key '{key}'"
      jSkipWs
      if (← jPeek) != some ':' then
        jErr s!"expected ':' after key '{key}'"
      jAdvance
      let val ← jParseValue depth
      fields := fields.push (key, val)
      jSkipWs
      match ← jPeek with
      | some '}' =>
        jAdvance
        return .obj fields
      | some ',' =>
        jAdvance
      | _ => jErr "expected ',' or '}' in object"
    return .obj fields

def parseJsonStrict (text : String) : Except String JVal := do
  let init : JParser := { buf := text.toList.toArray, pos := 0 }
  let (val, finalSt) ← (do
    let v ← jParseValue 0
    jSkipWs
    return v).run init
  if finalSt.pos ≠ finalSt.buf.size then
    throw s!"trailing data at char {finalSt.pos}"
  return val

/-! ### Schema helpers -/

def isPlainIdent (s : String) : Bool :=
  !s.isEmpty && s.toList.all fun c =>
    ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '_'

def parseCanonicalCasePath (path : String) : Option (String × String) :=
  match path.splitOn "/" with
  | ["verify", suite, name] =>
    if isPlainIdent suite && isPlainIdent name then some (suite, name) else none
  | _ => none

def checkObjKeys (val : JVal) (required allowed : List String) (whereAt : String) :
    Except String (Array (String × JVal)) := do
  match val with
  | .obj fields =>
    for (k, _) in fields do
      if !allowed.contains k then
        throw s!"{whereAt}: unknown field '{k}'"
    for req in required do
      if !fields.any (fun (k, _) => k == req) then
        throw s!"{whereAt}: missing required field '{req}'"
    return fields
  | _ => throw s!"{whereAt}: expected JSON object"

def findField? (fields : Array (String × JVal)) (key : String) : Option JVal :=
  (fields.find? (fun (k, _) => k == key)).map Prod.snd

def getFieldStr (fields : Array (String × JVal)) (key whereAt : String) : Except String String :=
  match findField? fields key with
  | some (.str s) => return s
  | _ => throw s!"{whereAt}: field '{key}' must be a string"

def getFieldBool (fields : Array (String × JVal)) (key whereAt : String) : Except String Bool :=
  match findField? fields key with
  | some (.bool b) => return b
  | _ => throw s!"{whereAt}: field '{key}' must be a boolean"

def getFieldNat (fields : Array (String × JVal)) (key whereAt : String) : Except String Nat :=
  match findField? fields key with
  | some (.nat n) => return n
  | _ => throw s!"{whereAt}: field '{key}' must be an unsigned integer"

def getFieldU32 (fields : Array (String × JVal)) (key whereAt : String) : Except String Nat := do
  let n ← getFieldNat fields key whereAt
  if n < leafLimit then return n
  else throw s!"{whereAt}: field '{key}' out of uint32 range: {n}"

def getFieldArr (fields : Array (String × JVal)) (key whereAt : String) : Except String (Array JVal) :=
  match findField? fields key with
  | some (.arr items) => return items
  | _ => throw s!"{whereAt}: field '{key}' must be an array"

def validFailsPattern : List String → Bool
  | [] => true
  | ["size"] => true
  | ["codeword"] => true
  | ["root"] => true
  | ["codeword", "root"] => true
  | _ => false

/-! ### Strict v1 `data.yaml` parser -/

def nibble (c : Char) : Option UInt8 :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10).toUInt8
  else none

/-- Decodes a lowercase even-length `0x...` hex string into `List UInt8`. -/
def unhex (text : String) : Option Bytes := do
  let digits ← match text.toList with
    | '0' :: 'x' :: rest => some rest.toArray
    | _ => none
  if digits.size % 2 ≠ 0 then none
  let mut out : Array UInt8 := Array.mkEmpty (digits.size / 2)
  for i in [0:digits.size / 2] do
    let hi ← nibble digits[2 * i]!
    let lo ← nibble digits[2 * i + 1]!
    out := out.push (hi * 16 + lo)
  return out.toList

/-- Parses a canonical unsigned decimal `uint32` (`0` or `[1-9][0-9]*`, `< 2^32`). -/
def parseCanonicalU32 (text : String) : Option Nat := do
  let cs := text.toList
  if cs.isEmpty then none
  if !cs.all Char.isDigit then none
  if cs.length > 1 && cs.head? == some '0' then none
  let val ← text.toNat?
  if val < leafLimit && toString val == text then some val else none

def stripPrefix? (text pref : String) : Option String :=
  if text.startsWith pref then some (text.drop pref.length).toString else none

def stripSuffix? (text suff : String) : Option String :=
  if text.endsWith suff then
    some (String.ofList (text.toList.take (text.length - suff.length)))
  else
    none

def parseQuotedHex (line pref : String) : Option Bytes := do
  let rest ← stripPrefix? line pref
  let inner ← stripPrefix? rest "'"
  let hexStr ← stripSuffix? inner "'"
  unhex hexStr

/-- Strictly parses a v1 `data.yaml` file (exact 6 LF lines, trailing newline, strict types). -/
def parseDataYaml (text : String) : Option (Bytes × Nat × Bytes × Bytes × Bool) := do
  if text.contains '\r' then none
  let body ← stripSuffix? text "\n"
  match body.splitOn "\n" with
  | [l0, l1, l2, l3, l4, l5] =>
    if l0 ≠ "input:" then none
    let pk ← parseQuotedHex l1 "  public_key: "
    let leafStr ← stripPrefix? l2 "  leaf_index: "
    let leaf ← parseCanonicalU32 leafStr
    let msg ← parseQuotedHex l3 "  message: "
    let sig ← parseQuotedHex l4 "  signature: "
    let output ← match l5 with
      | "output: true" => some true
      | "output: false" => some false
      | _ => none
    return (pk, leaf, msg, sig, output)
  | _ => none

/-! ### Symlink-free directory walk -/

def requireRegularFile (path : System.FilePath) : IO Unit := do
  let md ← path.symlinkMetadata
  match md.type with
  | .file => pure ()
  | .symlink => throw (IO.userError s!"{path}: symlink is not allowed")
  | _ => throw (IO.userError s!"{path}: expected a regular file")

def requireRealDir (path : System.FilePath) : IO Unit := do
  let md ← path.symlinkMetadata
  match md.type with
  | .dir => pure ()
  | .symlink => throw (IO.userError s!"{path}: symlink directory is not allowed")
  | _ => throw (IO.userError s!"{path}: expected a directory")

/-- Recursively walks `root` using `symlinkMetadata`, rejecting every symlink or special file,
and returns every relative directory path containing a regular `data.yaml`. -/
partial def findCases (root : System.FilePath) (rel : String) : IO (Array String) := do
  let dir := if rel.isEmpty then root else root / rel
  requireRealDir dir
  let entries := (← dir.readDir).qsort (·.fileName < ·.fileName)
  let mut acc : Array String := #[]
  for entry in entries do
    let md ← entry.path.symlinkMetadata
    match md.type with
    | .symlink =>
      throw (IO.userError s!"{entry.path}: symlink is not allowed")
    | .dir =>
      let child := if rel.isEmpty then entry.fileName else s!"{rel}/{entry.fileName}"
      acc := acc ++ (← findCases root child)
    | .file =>
      if entry.fileName == "data.yaml" then
        acc := acc.push rel
    | .other =>
      throw (IO.userError s!"{entry.path}: special file is not allowed")
  return acc

def runOutOfDomainProbes (pk : Bytes) (validLeaf : Nat) (msg sig : Bytes) : IO Nat := do
  let mut wrong := 0
  let probes : List (String × Nat) := [
    ("e = 2^32", leafLimit),
    ("e = 2^32 + 7", leafLimit + 7),
    ("e = validLeaf + 2^32", validLeaf + leafLimit),
    ("e = validLeaf + 2^64", validLeaf + 2 ^ 64)
  ]
  for (label, badLeaf) in probes do
    let got := run (verify pk badLeaf msg sig)
    if got then
      wrong := wrong + 1
      IO.eprintln s!"out-of-domain probe {label} ({badLeaf}) unexpectedly verified"
  return wrong

def checkCasesJson (casesFile : System.FilePath) : IO UInt32 := do
  requireRegularFile casesFile
  let root : System.FilePath :=
    match casesFile.parent with
    | some p => if p.toString.isEmpty then "." else p
    | none => "."
  requireRealDir root

  let text ← IO.FS.readFile casesFile
  let json ← IO.ofExcept (parseJsonStrict text)
  let topFields ← IO.ofExcept (checkObjKeys json ["version", "cases"] ["version", "cases"] "cases.json")
  let version ← IO.ofExcept (getFieldNat topFields "version" "cases.json")
  if version ≠ 1 then
    throw (IO.userError s!"{casesFile}: expected version 1, got {version}")
  let entries ← IO.ofExcept (getFieldArr topFields "cases" "cases.json")
  if entries.isEmpty then
    throw (IO.userError s!"{casesFile}: 'cases' is empty")

  -- Walk the real directory tree BEFORE reading any case files, rejecting symlinks/special files.
  let diskCases := (← findCases root "").qsort (· < ·)

  let requiredRowKeys := ["path", "suite", "family", "leaf", "key", "output", "fails"]
  let allowedRowKeys := requiredRowKeys ++ ["base"]
  let validKeys := ["pruned", "range", "built"]

  let mut seen : Array String := #[]
  let mut outputs : Array (String × Bool) := #[]
  let mut bases : Array (String × String) := #[]
  let mut wrong : Nat := 0
  let mut probeTarget : Option (Bytes × Nat × Bytes × Bytes) := none

  for idx in [0:entries.size] do
    let whereAt := s!"cases[{idx}]"
    let rowFields ← IO.ofExcept (checkObjKeys entries[idx]! requiredRowKeys allowedRowKeys whereAt)
    let path ← IO.ofExcept (getFieldStr rowFields "path" whereAt)
    let some (pathSuite, _) := parseCanonicalCasePath path
      | throw (IO.userError s!"{whereAt}: non-canonical path '{path}'")
    if seen.contains path then
      throw (IO.userError s!"{whereAt}: duplicate path '{path}'")
    seen := seen.push path

    let suite ← IO.ofExcept (getFieldStr rowFields "suite" path)
    if suite ≠ pathSuite then
      throw (IO.userError s!"{path}: suite '{suite}' does not match path suite '{pathSuite}'")
    let family ← IO.ofExcept (getFieldStr rowFields "family" path)
    if !isPlainIdent family then
      throw (IO.userError s!"{path}: invalid family '{family}'")
    let keyKind ← IO.ofExcept (getFieldStr rowFields "key" path)
    if !validKeys.contains keyKind then
      throw (IO.userError s!"{path}: invalid key kind '{keyKind}'")
    let entryLeaf ← IO.ofExcept (getFieldU32 rowFields "leaf" path)
    let entryOutput ← IO.ofExcept (getFieldBool rowFields "output" path)

    let failsArr ← IO.ofExcept (getFieldArr rowFields "fails" path)
    let mut failList : List String := []
    for item in failsArr do
      match item with
      | .str s => failList := failList ++ [s]
      | _ => throw (IO.userError s!"{path}: fails entry must be a string")
    if !validFailsPattern failList then
      throw (IO.userError s!"{path}: invalid fails array {failList}")
    if entryOutput ≠ failList.isEmpty then
      throw (IO.userError s!"{path}: output={entryOutput} disagrees with fails={failList}")

    match findField? rowFields "base" with
    | some (.str basePath) =>
      if (parseCanonicalCasePath basePath).isNone then
        throw (IO.userError s!"{path}: non-canonical base path '{basePath}'")
      bases := bases.push (path, basePath)
    | some _ => throw (IO.userError s!"{path}: field 'base' must be a string")
    | none => pure ()

    if !diskCases.contains path then
      throw (IO.userError s!"{path}: listed case missing from verified directory inventory")

    let yamlPath := root / path / "data.yaml"
    requireRegularFile yamlPath
    let yamlText ← IO.FS.readFile yamlPath
    let some (pk, yamlLeaf, msg, sig, yamlOutput) := parseDataYaml yamlText
      | throw (IO.userError s!"{path}: malformed v1 data.yaml at {yamlPath}")
    if yamlLeaf ≠ entryLeaf then
      wrong := wrong + 1
      IO.eprintln s!"{path}: data.yaml leaf_index {yamlLeaf} != cases.json leaf {entryLeaf}"
    if yamlOutput ≠ entryOutput then
      wrong := wrong + 1
      IO.eprintln s!"{path}: data.yaml output {yamlOutput} != cases.json output {entryOutput}"

    let got := run (verify pk yamlLeaf msg sig)
    if got ≠ entryOutput then
      wrong := wrong + 1
      IO.eprintln s!"{path}: leanXMSS.Spec.verify returned {got}, expected {entryOutput}"

    outputs := outputs.push (path, got)
    if entryOutput && probeTarget.isNone then
      probeTarget := some (pk, yamlLeaf, msg, sig)

  -- Check base links resolve to valid cases.
  for (path, basePath) in bases do
    match outputs.find? (fun (p, _) => p == basePath) with
    | some (_, true) => pure ()
    | _ =>
      wrong := wrong + 1
      IO.eprintln s!"{path}: base '{basePath}' is missing or does not verify"

  -- Check exact bidirectional directory bijection.
  let sortedSeen := seen.qsort (· < ·)
  if diskCases ≠ sortedSeen then
    throw (IO.userError s!"{casesFile}: directory bijection failed (disk={diskCases.size}, listed={sortedSeen.size})")

  let some (pk, validLeaf, msg, sig) := probeTarget
    | throw (IO.userError s!"{casesFile}: no valid case found for out-of-domain probes")
  wrong := wrong + (← runOutOfDomainProbes pk validLeaf msg sig)

  if wrong ≠ 0 then
    IO.eprintln s!"error: Lean oracle found {wrong} mismatch(es) across {entries.size} cases"
    return 1
  IO.println s!"ok: leanXMSS.Spec.verify matched all {entries.size} cases + 4 out-of-domain probes"
  return 0

end VerifyVectors

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] => VerifyVectors.checkCasesJson path
  | _ =>
    IO.eprintln "usage: verify_vectors <path/to/vectors/cases.json>"
    return 2
