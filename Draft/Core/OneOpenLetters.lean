module

public import Draft.Core.OneOpenMasks
public import Draft.Core.WordColours

@[expose] public section

/-! # Reading single-arm letters on a physical path -/

namespace Seven.OneOpen

open Finset CleanWindow PathWord

abbrev Front := Slot → PathWord.Colours

/-- Physical evolution of the three fronts. The local letter has the same
palette for each of the three possible colours of the open arm. -/
def advance (t : Bool) (l : Letter) (U : Front) : Front :=
  fun j => PathWord.spread (!t) (U j ∩ view (palette t l))

def start (t : Bool) (M : PathWord.Colours) : Front :=
  fun j => PathWord.spread t (PathWord.row true (arm j) ∩ M)

def Legal : Bool → List Letter → Prop
  | _,[] => True
  | p,l :: ls => (p = false ∨ pinned l = false) ∧ Legal (pinned l) ls

def scan (t : Bool) (U : Front) : List Letter → Bool × Front
  | [] => (t,U)
  | l :: ls => scan (!t) (advance t l U) ls

/-- Each original bond has its alternating sign, and the actual contact
palette contains the palette of its physical M or P letter. -/
def Reads (L : ℕ → PathWord.Colours) : Bool → List (ℕ × Bool) → List Letter → Prop
  | _,[],[] => True
  | t,(v,sg) :: xs,l :: ls => sg = !t ∧ view (palette t l) ⊆ L v ∧ Reads L (!t) xs ls
  | _,_,_ => False

end Seven.OneOpen
