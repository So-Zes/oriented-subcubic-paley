module

public import Draft.Core.GateDigits

@[expose] public section

/-!
# Mixed-radix products for small gate certificates

For fixed signs an ordinary contact has seven possible exterior colours.
With signs free it has fourteen. The first exterior colour is always zero.
The numerical checker uses only the kernel bit algebra and the three
local tables for tip, ordinary and paired contacts.
-/

namespace Seven.GateBits

open GateTable

structure Cell where
  kind : Kind
  left : Nat
  right : Nat

def value (word vertex : Nat) : Nat := ((word >>> (3*vertex)) &&& 7)%7

def Cell.base (c : Cell) (signs : Option Nat) (j : Nat) : Nat :=
  if c.kind=.run then (if j=0 then 7 else 49)
  else if signs.isSome then (if j=0 then 1 else 7) else (if j=0 then 2 else 14)

def Cell.local (c : Cell) (word : Nat) : Nat :=
  let x := value word c.left
  let y := value word c.right
  match c.kind with
  | .tip => tips[x]!
  | .mark => marks[7*x+y]!
  | .run => runs[7*x+y]!

def Cell.allowed (c : Cell) (signs : Option Nat) (j word : Nat) : Nat :=
  let m := c.local word
  if c.kind=.run then (if j=0 then m &&& 127 else m) else
  match signs with
  | none => if j=0 then (m &&& 1) ||| ((m >>> 6) &&& 2) else m
  | some s => (m >>> (7*(s.testBit j).toNat)) &&& (if j=0 then 1 else 127)

def bases (signs : Option Nat) (j : Nat) : List Cell → List Nat
  | [] => []
  | c::cs => c.base signs j :: bases signs (j+1) cs

def rectangle (signs : Option Nat) (word j : Nat) : List Cell → Nat
  | [] => 1
  | c::cs => Slice.copies (Slice.size (bases signs (j+1) cs)) (rectangle signs word (j+1) cs)
      (c.allowed signs j word) (c.base signs j)

def direct (edges : List (Nat × Nat)) (word : Nat) : Bool :=
  edges.all fun e => Slice.arcT.testBit (7*value word e.1+value word e.2)

def covering (signs : Option Nat) (edges : List (Nat × Nat)) (cs : List Cell) : List Nat → Nat
  | [] => 0
  | w::ws => (if direct edges w then rectangle signs w 0 cs else 0) ||| covering signs edges cs ws

def errors : List Nat → Nat
  | [] => 0
  | j::js => (1 <<< j) ||| errors js

def full (signs : Option Nat) (cells : List Cell) := Slice.ones (bases signs 0 cells)

end Seven.GateBits
