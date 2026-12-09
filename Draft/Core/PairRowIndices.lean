module

public import Draft.Core.TwoOpenMasks

@[expose] public section

/-! # State indices and closing ports of the five nine-row families -/

namespace Seven.TwoOpen

open CleanWindow

def size : Family → ℕ := ![164,4628,3903,3479,3481]
abbrev Index (g : Family) := Fin (size g)

def delta : OneOpen.Slot → Colour := ![3,5,6]

def third : Fin 6 → OneOpen.Slot := fun i => ⟨i.val%3,Nat.mod_lt _ (by decide)⟩

def fromFirst (i : Fin 6) : Bool := decide (i.val < 3)

end Seven.TwoOpen
