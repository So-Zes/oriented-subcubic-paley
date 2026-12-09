module

public import Draft.Core.GateStarSweep

@[expose] public section

/-! # Factored three-axis views shared by all biclique rectangles -/

namespace Seven.GateStar

def squeeze (tag : Nat) (normal : Bool) (bits : Nat) : Nat :=
  if !normal then bits else match tag%3 with
  | 0 => bits
  | 1 => (bits &&& 1) ||| ((bits >>> 6) &&& 2)
  | _ => bits &&& 127

/-- Each table contains only 49 entries. The multiplier spaces out one
slot's allowed digits to their places in the mixed-radix integer. -/
def CorrectPlane (v : Array Nat) (tag : Nat) (normal : Bool) (stride : Nat) : Prop :=
  ∀ i h : Fin 7, v[7*i.val+h.val]! = Slice.copies stride 1 (squeeze tag normal (labels tag i.val h.val)) (states tag normal)

instance (v : Array Nat) (tag : Nat) (normal : Bool) (stride : Nat) : Decidable (CorrectPlane v tag normal stride) :=
  inferInstanceAs (Decidable (∀ i h : Fin 7,
    v[7*i.val+h.val]! = Slice.copies stride 1 (squeeze tag normal (labels tag i.val h.val)) (states tag normal)))

structure Projection where
  first : Array Nat
  second : Array Nat
  last : Array Nat

def Shape.middleNormal (s : Shape) (normal : Bool) := normal && (s.a%3==0)
def Shape.lastNormal (s : Shape) (normal : Bool) := s.middleNormal normal && (s.b%3==0)

def Projection.Matches (v : Projection) (s : Shape) (normal : Bool) : Prop :=
  let y := states s.b (s.middleNormal normal)
  let z := states s.c (s.lastNormal normal)
  CorrectPlane v.first s.a normal (y*z) ∧ CorrectPlane v.second s.b (s.middleNormal normal) z ∧
    CorrectPlane v.last s.c (s.lastNormal normal) 1

def Projection.view (p : Projection) (h : Nat) : Nat :=
  let u := GateTable.fetch [7,7,7] h
  (List.range 7).foldr (fun i acc => acc ||| (p.first[7*i+u 0]! * p.second[7*i+u 1]! * p.last[7*i+u 2]!)) 0

structure Rectangle where
  first : Nat
  second : Nat
  hubs : List Nat

def Rectangle.valid (r : Rectangle) (a b c : Projection) (top : Nat) : Bool :=
  r.hubs.all (fun h => decide (h < 343) && (r.first &&& a.view h)==r.first && (r.second &&& b.view h)==r.second) &&
    ((r.hubs.foldr (fun h acc => acc ||| c.view h) 0)==top)

def Rectangle.coverAt (rs : List Rectangle) (x : Nat) : Nat :=
  rs.foldr (fun r acc => if r.first.testBit x then acc ||| r.second else acc) 0

end Seven.GateStar
