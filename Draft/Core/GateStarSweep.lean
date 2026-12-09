module

public import Draft.Core.GateBits

@[expose] public section

/-!
# Testing a three-star gate on the 343 possible labels of its shared vertices

A profile records the possible triples at the three common neighbours of
a star. Once two profiles are fixed, one hub triple can settle many
boundary assignments of the third star at once.
-/

namespace Seven.GateStar

structure Shape where
  a : Nat
  b : Nat
  c : Nat
deriving Inhabited

def states (tag : Nat) (normal : Bool) : Nat :=
  match tag%3 with
  | 0 => 1
  | 1 => if normal then 2 else 14
  | _ => if normal then 7 else 49

/-- The first non-direct edge of a normalized star has first label zero. -/
def Shape.bases (s : Shape) (normal : Bool) : List Nat :=
  [states s.a normal, states s.b (normal && (s.a%3==0)), states s.c (normal && (s.a%3==0) && (s.b%3==0))]

def labels (tag center hub : Nat) : Nat :=
  let x := if tag < 3 then hub else center
  let y := if tag < 3 then center else hub
  match tag%3 with
  | 0 => (Slice.arcT.testBit (7*x+y)).toNat
  | 1 => GateTable.marks[7*x+y]!
  | _ => GateTable.runs[7*x+y]!

def stretch (tag d : Nat) (normal : Bool) : Nat :=
  if normal && tag%3==1 then 7*d else d

def lane (tag d center : Nat) : Nat :=
  (List.range 7).foldr (fun x acc => if (labels tag center x).testBit d then (1 <<< x) ||| acc else acc) 0

def columns (j tag : Nat) (normal : Bool) : Array Nat :=
  ((List.range (7 * states tag normal)).map fun i =>
    Slice.dig [7,7,7] j (lane tag (stretch tag (i/7) normal) (i%7))).toArray

structure Axes where
  first : Array Nat
  second : Array Nat
  last : Array Nat

def Shape.axes (s : Shape) (normal : Bool) : Axes :=
  ⟨columns 0 s.a normal,columns 1 s.b (normal && (s.a%3==0)),columns 2 s.c (normal && (s.a%3==0) && (s.b%3==0))⟩

def Axes.profile (c : Axes) (rad : List Nat) (w : Nat) : Nat :=
  let a := 7 * GateTable.fetch rad w 0
  let b := 7 * GateTable.fetch rad w 1
  let d := 7 * GateTable.fetch rad w 2
  (List.range 7).foldr (fun i v => v ||| (c.first[a+i]! &&& c.second[b+i]! &&& c.last[d+i]!)) 0

def Shape.profiles (s : Shape) (normal : Bool) : List Nat :=
  let c := s.axes normal
  let rad := s.bases normal
  (List.range (Slice.size rad)).map (c.profile rad)

/-- All exteriors of the third star compatible with one hub triple. -/
def Shape.view (s : Shape) (h : Nat) : Nat :=
  let a := GateTable.fetch [7,7,7] h 0
  let b := GateTable.fetch [7,7,7] h 1
  let d := GateTable.fetch [7,7,7] h 2
  let x := states s.a false
  let y := states s.b false
  let z := states s.c false
  (List.range 7).foldr (fun i acc =>
    let tail := Slice.copies z (labels s.c i d) (labels s.b i b) y
    acc ||| Slice.copies (y*z) tail (labels s.a i a) x) 0

/-- Until every third-star assignment has a witness, choose a common hub
tuple at a remaining assignment, then remove its entire covered set. -/
def sweep (c : Axes) (rad : List Nat) (top picks : Nat) (view : Array Nat) : Nat → Nat → Bool
  | 0, needed => needed==0
  | fuel+1, needed =>
    if needed=0 then true else
      let h := (picks &&& c.profile rad needed.log2).log2
      if picks.testBit h then sweep c rad top picks view fuel (needed &&& (top ^^^ view[h]!)) else false

def verify (a b c : Shape) (fuel : Nat) : Bool :=
  let xs := a.profiles true
  let ys := b.profiles false
  let third := c.axes false
  let rad := c.bases false
  let top := Slice.ones rad
  let view := ((List.range 343).map c.view).toArray
  xs.all fun p => ys.all fun q => sweep third rad top (p &&& q) view fuel top

end Seven.GateStar
