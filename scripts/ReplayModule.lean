import Lean

/-!
Replays the declarations of one module into Lean's kernel, for the kernel replay of
`.github/workflows/formal.yml`. The module is the value of the environment variable `REPLAY_MODULE`,
and its `.olean` files are the ones `lake build` wrote.

The replay checks every declaration of the module again, proof bodies included, so it rejects a
declaration that entered the environment without the kernel check, whatever route added it. It uses the
same kernel as Lean, so it does not check the kernel itself.

A `module` file is elaborated against the exported part of its imports, and the replay loads them at
that level too. `leanchecker` loads every import at the private level instead: the kernel then sees
definition bodies that the build did not, and on some of these proofs it runs out of memory.
-/

open Lean

unsafe def replayModule (module : Name) : IO Unit := do
  initSearchPath (← findSysroot)
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module {module} does not exist"
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
  let (mod, _) := parts[0]
  let level : OLeanLevel := if mod.isModule then .exported else .private
  let (_, s) ← importModulesCore mod.imports (globalLevel := level) |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (level := level) (isModule := mod.isModule)
  -- The last part of the module data holds every declaration of the module.
  let mut constants : Std.HashMap Name ConstantInfo := {}
  for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
    constants := constants.insert name ci
  discard <| env.toKernelEnv.replay constants
  IO.println s!"{module}: {constants.size} declarations replayed"

unsafe def main : IO Unit := do
  let some module ← IO.getEnv "REPLAY_MODULE" | throw <| IO.userError "REPLAY_MODULE is not set"
  replayModule module.toName
