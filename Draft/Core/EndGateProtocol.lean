module

public import Draft.Core.EndGateDiagrams
public import Draft.Core.EndGateDiagonals

@[expose] public section

/-! # The count verified for every signed diagram and boundary view -/

namespace Seven.EndGate
open Compute

def verifyView (d : Diagram) (v : Fin 12) : Bool :=
  if v.val<3 then Diagonal.check d.long d.back (passOf v) (unpack d.code)
  else if d.long then Profile.check (modeOf v) d.back (passOf v) (unpack d.code)
  else true

abbrev Certificate (d : Diagram) (v : Fin 12) : Prop := verifyView d v = true

theorem views : ∀ i : Fin 12, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by decide +kernel

def Rows : Prop := ∀ (i : Fin 112) (v : Fin 12), Certificate (diagram i) v

end Seven.EndGate
