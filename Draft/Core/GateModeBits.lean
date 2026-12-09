module

public import Draft.Parts.Kernel.Slice

@[expose] public section

/-!
# Bit-sliced budget and cycle screening of ternary gate placements

At most three run buckets and seven effective-edge buckets are needed.
Every bit position represents a full ternary placement, including direct
edges. A guard can constrain just the edges of its forbidden cycles.
-/

namespace Seven.GateModeBits

def rad (n : Nat) := List.replicate n 3

def full (n : Nat) : Nat := Slice.ones (rad n)

/-- The printed edge at index zero contributes the least significant trit. -/
def axis (n j d : Nat) : Nat := Slice.dig (rad n) (n-1-j) (1 <<< d)

def flags (n mark run : Nat) : List Nat × List Nat :=
  let js := List.range n
  (js.map (fun j => axis n j 2),js.map (fun j =>
    (if mark.testBit j then axis n j 1 else 0) ||| (if run.testBit j then axis n j 2 else 0)))

def join : List Nat → Nat
  | [] => 0
  | h::t => h ||| join t

/-- One bitset for each exact count from zero to the stated limit. -/
def buckets (top lim : Nat) : List Nat → List Nat
  | [] => (List.range (lim+1)).map fun k => if k=0 then top else 0
  | f::fs =>
    let old := buckets top lim fs
    (List.range (lim+1)).map fun k => (old.getD k 0 &&& (top ^^^ f)) |||
      (if k=0 then 0 else old.getD (k-1) 0 &&& f)

def budget (n mark run : Nat) : Nat :=
  let top := full n
  let input := flags n mark run
  let rs := buckets top 2 input.1
  let gs := buckets top 6 input.2
  let r0 := rs.getD 0 0
  let r1 := rs.getD 1 0
  let r2 := rs.getD 2 0
  let g3 := gs.getD 0 0 ||| gs.getD 1 0 ||| gs.getD 2 0 ||| gs.getD 3 0
  let g4 := gs.getD 4 0
  let g5 := gs.getD 5 0
  let g6 := gs.getD 6 0
  ((r0 ||| r1) &&& (g3 ||| g4)) ||| ((top ^^^ (r0 ||| r1)) &&& g3) |||
    (r0 &&& (g5 ||| g6)) ||| (r1 &&& g5) ||| (r2 &&& g4)

def required (g j : Nat) := (g >>> (2*j)) &&& 3

def mask (n g : Nat) : Nat :=
  (List.range n).foldr (fun j a =>
    let d := required g j
    if d=0 then a else a &&& axis n j (d-1)) (full n)

def records : List Nat → Nat
  | [] => 0
  | w::ws => (1 <<< w) ||| records ws

/-- Every survivor has a printed colour row. Unused row numbers need no
extra proof. The finite screen needs one bit per ternary word. -/
def covers (n mark run : Nat) (guards rows : List Nat) : Bool :=
  let top := full n
  (budget n mark run &&& (top ^^^ join (guards.map (mask n))) &&& (top ^^^ records rows)) == 0

end Seven.GateModeBits
