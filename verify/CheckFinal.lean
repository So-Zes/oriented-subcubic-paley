module

public import Lean

@[expose] public section

open Lean

/-!
Statements and axioms of the final theorems, run as
`lake env lean --run CheckFinal.lean core_step ObstructionTheorem->CoreStep core_all CoreAll ...`
(pairs of a theorem in the root namespace and a statement of `Seven.Stmt`).

Checks, for several theorems at once:
1. each `Seven.Stmt.<statement>` is a definition of type `Prop` declared in `Draft.Parts.Contract`,
2. the theorem states exactly `Seven.Stmt.<statement>` (an implication for `A->B`),
3. the axioms the theorem depends on are listed.
The kernel re-check of all Draft declarations is done separately, module by module (CheckMods.lean).
-/

partial def visit (env : Environment) (n : Name) : StateM (NameSet × Array Name) Unit := do
  if (← get).1.contains n then return
  modify fun (s, a) => (s.insert n, a)
  match env.find? n with
  | none => modify fun (s, a) => (s, a.push (`unknown_constant ++ n))
  | some ci =>
    if ci matches .axiomInfo _ then
      modify fun (s, a) => (s, a.push n)
    for c in ci.type.getUsedConstants do visit env c
    if let some v := ci.value? (allowOpaque := true) then
      for c in v.getUsedConstants do visit env c
    match ci with
    | .inductInfo v => for c in v.ctors do visit env c
    | .ctorInfo v => visit env v.induct
    | .recInfo v => for c in v.all do visit env c
    | _ => pure ()

def checkOne (env : Environment) (thm stmt : String) : IO Bool := do
  let fail (msg : String) : IO Bool := do
    IO.println s!"CHECK FAILED: {thm}: {msg}"; return false
  let parts := stmt.splitOn "->"
  let mut names : Array Name := #[]
  for p in parts do
    let specName := Name.str `Seven.Stmt p
    let some spec := env.find? specName | return (← fail s!"{specName} not found")
    unless spec matches .defnInfo _ do return (← fail s!"{specName} is not a definition")
    unless spec.type == .sort .zero do return (← fail s!"{specName} is not a Prop")
    match env.getModuleIdxFor? specName with
    | some idx =>
      unless env.header.moduleNames[idx.toNat]! == `Draft.Parts.Contract do
        return (← fail s!"{specName} is not declared in Draft.Parts.Contract")
    | none => return (← fail s!"{specName} has no module")
    names := names.push specName
  let thmName := Name.mkSimple thm
  let some ci := env.find? thmName | return (← fail "not found")
  unless ci matches .thmInfo _ do return (← fail "not a theorem")
  unless ci.levelParams.isEmpty do return (← fail "has universe parameters")
  let some last := names.back? | return (← fail "empty statement")
  let expected : Expr :=
    (names.pop).foldr (fun a b => Expr.forallE `h (mkConst a) b .default) (mkConst last)
  let sameType :=
    ci.type == expected ||
      (match Kernel.isDefEq env {} ci.type expected with
       | .ok b => b
       | .error _ => false)
  unless sameType do return (← fail s!"does not have the type {stmt}")
  let ((), (_, axs)) := (visit env thmName).run ({}, #[])
  IO.println s!"STATEMENT OK {thm} : Seven.Stmt.{stmt}"
  IO.println s!"AXIOMS {thm}: {axs.toList}"
  return true

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Draft.Parts.Contract }, { module := `Draft.Milestones }] {}
    (trustLevel := 0) (loadExts := false)
  let rec pairs : List String → List (String × String)
    | a :: b :: rest => (a, b) :: pairs rest
    | _ => []
  let ps := pairs args
  if ps.isEmpty then
    IO.println "usage: CheckFinal.lean <theorem> <statement> ..."; return 2
  let mut ok := true
  for (t, s) in ps do
    ok := (← checkOne env t s) && ok
  return (if ok then 0 else 1)
