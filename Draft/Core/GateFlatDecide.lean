module

public meta import Lean

@[expose] public section

/-! # Deciding goals about long stored lists

The stored certificates write long lists as `l₁ ++ l₂ ++ ⋯ ++ lₙ`, which parses to the left:
`((l₁ ++ l₂) ++ ⋯) ++ lₙ`.  The kernel produces each element of such a list through every
enclosing append and keeps all of these reductions, so one decision over a list of a few
hundred blocks needs many gigabytes.  `flat_decide` first unfolds the stored lists of the goal
(closed definitions of the project whose values contain appends, and the abbreviations that
name them), re-associates the appends to the right with `List.append_assoc` (an ordinary
rewriting proof, checked by the kernel), and then decides the goal in the kernel. -/

open Lean Meta Elab Tactic

namespace Seven.FlatDecide

/-- Closed definitions of the project that are, or name, stored lists with appends. -/
meta partial def collect (env : Environment) (e : Expr) : StateM (NameSet × NameSet) Unit := do
  for c in e.getUsedConstants do
    visit c
where
  visit (c : Name) : StateM (NameSet × NameSet) Unit := do
    let (seen, _) ← get
    if seen.contains c then return
    modify fun (s, r) => (s.insert c, r)
    unless (`Seven).isPrefixOf c do return
    let some (.defnInfo d) := env.find? c | return
    if d.type.isForall then return
    let direct := (d.value.find? fun x => x.isConstOf ``HAppend.hAppend).isSome
    for c' in d.value.getUsedConstants do
      visit c'
    let (_, r) ← get
    let leads := d.value.getUsedConstants.any r.contains
    if direct || leads then
      modify fun (s, r) => (s, r.insert c)

/-- Unfold the stored lists of the goal and re-associate their appends to the right. -/
elab "flat_unfold" : tactic => do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let ((), (_, found)) := (collect (← getEnv) ty).run ({}, {})
  if found.isEmpty then throwError "flat_unfold: no stored list with appends in the goal"
  let lemmas : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ←
    found.toList.toArray.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident)
  evalTactic (← `(tactic| simp only [$lemmas,*, List.append_assoc]))

/-- Decide in the kernel after re-associating the stored lists of the goal. -/
macro "flat_decide" : tactic => `(tactic| ((try flat_unfold) <;> decide +kernel))

end Seven.FlatDecide
