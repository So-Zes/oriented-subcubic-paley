module

public import Draft.Core.GateChunkBits
public import Draft.Core.GateStarPlaneRead

@[expose] public section

/-! # Factoring each centre-word rectangle into shared slot weights -/

namespace Seven.GateBits

open GateTable

def cellRadix (k : Kind) (first : Bool) : Nat :=
  if k=.run then (if first then 7 else 49) else (if first then 2 else 14)

def cellMask (k : Kind) (first : Bool) (x y : Nat) : Nat :=
  let mask := match k with
    | .tip => tips[x]!
    | .mark => marks[7*x+y]!
    | .run => runs[7*x+y]!
  if first then (if k=.run then mask &&& 127 else (mask &&& 1) ||| ((mask >>> 6) &&& 2))
  else mask

def cellKey (k : Kind) (x y : Nat) : Nat := if k=.tip then x else 7*x+y

/-- An ordinary tip table has seven entries; marks and runs use 49. The
stride is the product of the radices strictly after the current slot. -/
def FitsCell (v : Array Nat) (k : Kind) (first : Bool) (stride : Nat) : Prop :=
  ∀ x y : Fin 7, v[cellKey k x.val y.val]! = Slice.copies stride 1 (cellMask k first x.val y.val) (cellRadix k first)

instance (v : Array Nat) (k : Kind) (first : Bool) (stride : Nat) : Decidable (FitsCell v k first stride) :=
  inferInstanceAs (Decidable (∀ x y : Fin 7, v[cellKey k x.val y.val]! =
    Slice.copies stride 1 (cellMask k first x.val y.val) (cellRadix k first)))

theorem FitsCell.mark {v : Array Nat} {first : Bool} {stride : Nat}
    (h : GateStar.CorrectPlane v 4 first stride) : FitsCell v .mark first stride := by
  intro x y
  cases first <;> exact h x y

theorem FitsCell.run {v : Array Nat} {first : Bool} {stride : Nat}
    (h : GateStar.CorrectPlane v 5 first stride) : FitsCell v .run first stride := by
  intro x y
  cases first <;> exact h x y

inductive Factors : List Cell → Nat → List (Array Nat) → Prop where
  | nil (j : Nat) : Factors [] j []
  | cons {c : Cell} {cs : List Cell} {j : Nat} {v : Array Nat} {vs : List (Array Nat)}
      (weight : FitsCell v c.kind (decide (j=0)) (Slice.size (bases none (j+1) cs)))
      (rest : Factors cs (j+1) vs) : Factors (c::cs) j (v::vs)

def product (word : Nat) : List Cell → List (Array Nat) → Nat
  | [], [] => 1
  | c::cs, v::vs =>
    v[cellKey c.kind (value word c.left) (value word c.right)]! * product word cs vs
  | _, _ => 0

theorem Cell.mask_value (c : Cell) (j w : Nat) :
    c.allowed none j w=cellMask c.kind (decide (j=0)) (value w c.left) (value w c.right) := by
  cases c with
  | mk k x y =>
    cases k <;> by_cases zero : j=0 <;> simp [Cell.allowed,Cell.local,cellMask,zero]

private theorem Cell.radix_value (c : Cell) (j : Nat) : c.base none j=cellRadix c.kind (decide (j=0)) := by
  cases c with
  | mk k x y =>
    cases k <;> by_cases zero : j=0 <;> simp [Cell.base,cellRadix,zero]

theorem Factors.product_eq {cs : List Cell} {j : Nat} {vs : List (Array Nat)} (f : Factors cs j vs) (w : Nat) :
    product w cs vs=rectangle none w j cs := by
  induction f with
  | nil => rfl
  | @cons c cs j v vs weight _ ih =>
    have small (i : Nat) : value w i < 7 := Nat.mod_lt _ (by decide)
    have slot := weight ⟨value w c.left,small _⟩ ⟨value w c.right,small _⟩
    rw [product,rectangle,ih,GateStar.copies_mul,slot,Cell.mask_value,Cell.radix_value,Nat.mul_comm]

end Seven.GateBits
