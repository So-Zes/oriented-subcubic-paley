module

public import Draft.Core.GateModels
public import Draft.Core.GateStencil

@[expose] public section

/-! # Ternary codes for the signed edge subdivisions of an elementary gate -/

namespace Seven.GateCore

open GateTable PairTable

def symbol : Mode → ℕ
  | .direct => 0
  | .mark => 1
  | .run => 2

def fromDigit (k : ℕ) : Mode := if k=0 then .direct else if k=1 then .mark else .run

def pack {α : Type*} (st : α → Mode) : List α → ℕ
  | [] => 0
  | e :: es => symbol (st e) + 3*pack st es

def unpack {α : Type*} [DecidableEq α] : List α → ℕ → α → Mode
  | [], _, _ => .direct
  | e :: es, k, v => if e=v then fromDigit (k%3) else unpack es (k/3) v

def packedStencil (j : Tag) (w : ℕ) : Stencil := ⟨tips j,numbers j,unpack (numbers j) w⟩

def packedMode (j : Tag) (w : ℕ) (e : Edge) : Mode := unpack (numbers j) w (e.1.val,e.2.val)

end Seven.GateCore
