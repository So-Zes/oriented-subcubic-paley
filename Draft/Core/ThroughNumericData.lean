module

public import Draft.Core.ThroughNumericCharts

@[expose] public section

/-! Finite checks for retained edges and exposed contacts of a through-pentagon. -/

namespace Seven.Through.Frame.Numeric

abbrev Edge := Fin 8 × Fin 8

def shape0 : List Edge := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def shape1 : List Edge := [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3)]
def shape2 : List Edge := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,5),(3,5)]
def shape3 : List Edge := [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,5),(3,5)]
def shape4 : List Edge := [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,5),(4,5)]
def shape5 : List Edge := [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,6),(4,7),(5,6),(5,7),(6,7)]
def shape6 : List Edge := [(0,1),(0,2),(0,4),(1,3),(1,5),(2,3),(2,6),(3,7),(4,5),(4,6),(5,7),(6,7)]

def selectionsAux {α β : Type} : Nat → List α → (List α → β) → List β → List β
  | 0, _, f, rest => f [] :: rest
  | _ + 1, [], _, rest => rest
  | n + 1, a :: l, f, rest =>
    selectionsAux (n + 1) l f (selectionsAux n l (f ∘ List.cons a) rest)

def rows (l : List Edge) :=
  (List.range 4).flatMap fun k => selectionsAux k l id []

def ends (ms : List Edge) := ms.flatMap fun e => [e.1,e.2]

def pack : List Edge → Nat
  | [] => 0
  | e :: l => (2^(16*e.1.val+e.2.val)) ||| pack l

def oldMask (l ms : List Edge) := pack (l.filter fun e => e ∉ ms)

def patchMask : Nat := 0x100100008000400220000000000000000000000000000000000

inductive Certificate where
  | intact (key : Nat)
  | contacts (rules : List Pattern.Rule)
  deriving Inhabited

def Certificate.check (c : Certificate) (keys : Nat → Nat) (count : Nat) (l ms : List Edge) : Bool :=
  if (ends ms).Nodup then
    match c with
    | .intact k => decide (k < count) && ((keys k &&& oldMask l ms) == keys k)
    | .contacts rules =>
      let xs := (ends ms).map Fin.val
      let fixed := oldMask l ms ||| patchMask
      if (ends ms).length = 4 then
        Pattern.cover rules keys count fixed (2^360-1) xs Pattern.chart4 == 2^360-1
      else if (ends ms).length = 6 then
        Pattern.cover rules keys count fixed (2^720-1) xs Pattern.chart6 == 2^720-1
      else false
  else true

end Seven.Through.Frame.Numeric
