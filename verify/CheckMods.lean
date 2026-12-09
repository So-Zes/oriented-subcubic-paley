module

public import Lean

@[expose] public section

open Lean

/-!
Kernel re-check of compiled modules (the method of lean4checker, applied to a batch).

Run as `lake env lean --run CheckMods.lean <file with module names, one per line>`.
The batch must be a contiguous segment of a topological order of the imports
(every import of a batch module is either in the batch or before the batch),
so the imports from outside the batch never bring a batch module in again.

It reads the compiled data of every batch module directly (for a `module` file all three parts,
see `readFull`), imports exactly the imports from outside
the batch (their constants are re-checked in their own batches), and replays every constant
of the batch through the kernel on top of them (dependencies inside the batch first).
It prints one line per module, `OK <module> <constants> <milliseconds of the batch> ...`,
or `FAILED <module> <message>` for every module of a failed batch, and exits 1 on failure.
One process per batch: the compacted regions of the imports cannot be loaded twice in one process.

Auxiliary declarations (equation lemmas `f.eq_1`, congruence lemmas `f.congr_simp` and the like)
are made on demand, so two modules that do not import each other may both contain one under the
same name.  Lean's own import accepts such a pair.  Here a second copy is skipped only when it is
identical to the first (same kind, universe parameters, type and value), so the one checked copy
is that very declaration; a theorem with the same statement but a different proof is checked too,
under a fresh name; any other clash is a failure.
-/

def kindOf : ConstantInfo → Nat
  | .axiomInfo _ => 0 | .defnInfo _ => 1 | .thmInfo _ => 2 | .opaqueInfo _ => 3
  | .quotInfo _ => 4 | .inductInfo _ => 5 | .ctorInfo _ => 6 | .recInfo _ => 7

def valueOf : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

/-- Identical declarations: only definitions, theorems and opaque constants qualify. -/
def identical (a b : ConstantInfo) : Bool :=
  (valueOf a).isSome && kindOf a == kindOf b && a.levelParams == b.levelParams &&
    a.type == b.type && valueOf a == valueOf b

/-- The same statement proved twice: the second proof, renamed, to be checked as well. -/
def secondProof (a b : ConstantInfo) (fresh : Name) : Option ConstantInfo :=
  match a, b with
  | .thmInfo ta, .thmInfo tb =>
    if ta.type == tb.type && ta.levelParams == tb.levelParams then
      some (.thmInfo { ta with name := fresh, all := [fresh] })
    else none
  | _, _ => none

/-- The compiled data of a module with every one of its kernel constants.  A `module` file is
compiled into three parts: `.olean` holds only what the module exports (there a theorem may be
weakened to an axiom), `.olean.server` adds what the language server needs, and `.olean.private`
holds every constant of the kernel environment with its value.  The parts are read together,
in this order, as Lean itself reads them; the last one is returned.  A plain file has one part. -/
def readFull (olean : System.FilePath) : IO ModuleData := do
  let priv := OLeanLevel.private.adjustFileName olean
  unless (← priv.pathExists) do
    return (← readModuleData olean).1
  let parts ← readModuleDataParts #[olean, OLeanLevel.server.adjustFileName olean, priv]
  match parts.back? with
  | some (mod, _) => return mod
  | none => throw <| IO.userError s!"no data in {olean}"

unsafe def main (args : List String) : IO UInt32 := do
  let [listFile] := args | do IO.println "usage: CheckMods.lean <module list>"; return 2
  initSearchPath (← findSysroot)
  let names := ((← IO.FS.lines listFile).filter (· ≠ "")).map String.toName
  let failAll (msg : String) : IO UInt32 := do
    for m in names do IO.println s!"FAILED {m} {msg}"
    return 1
  let inBatch : NameSet := names.foldl (·.insert ·) {}
  let t0 ← IO.monoMsNow
  let mut consts : Std.HashMap Name ConstantInfo := {}
  let mut counts : Array (Name × Nat) := #[]
  let mut imps : Array Import := #[]
  let mut seenImp : NameSet := {}
  let mut skipped : Nat := 0
  let mut renamed : Nat := 0
  for m in names do
    let olean ← findOLean m
    unless (← olean.pathExists) do return (← failAll s!"no olean for {m} at {olean}")
    let mod ← readFull olean
    for c in mod.constants do
      match consts.get? c.name with
      | none => consts := consts.insert c.name c
      | some d =>
        if identical c d then
          skipped := skipped + 1
        else
          renamed := renamed + 1
          match secondProof c d (Name.mkNum `_checkmods_second_proof renamed) with
          | some c' => consts := consts.insert c'.name c'
          | none => return (← failAll s!"{c.name} is declared twice in the batch, differently")
    counts := counts.push (m, mod.constants.size)
    for i in mod.imports do
      unless inBatch.contains i.module || seenImp.contains i.module do
        seenImp := seenImp.insert i.module
        imps := imps.push i
  let base ← importModules imps {} (trustLevel := 0) (loadExts := false)
  for m in names do
    if (base.getModuleIdx? m).isSome then
      return (← failAll s!"the imports from outside the batch bring {m} in (not a topological segment)")
  for (n, c) in consts.toList do
    if let some d := base.find? n then
      -- the copy from the imports is re-checked in the batch of its own module
      consts := consts.erase n
      if identical c d then
        skipped := skipped + 1
      else
        renamed := renamed + 1
        match secondProof c d (Name.mkNum `_checkmods_second_proof renamed) with
        | some c' => consts := consts.insert c'.name c'
        | none => return (← failAll s!"{n} is already declared by the imports, differently")
  try
    discard <| Kernel.Environment.replay consts base.toKernelEnv
  catch e =>
    return (← failAll s!"{e}")
  let dt := (← IO.monoMsNow) - t0
  for (m, n) in counts do
    IO.println s!"OK {m} {n} {dt} (batch: {skipped} identical copies skipped, {renamed} second proofs checked)"
  return 0
