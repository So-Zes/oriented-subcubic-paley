module

public import Draft.Parts.Basic
public import Draft.Parts.Kernel.Slice

@[expose] public section

/-! Read a bit in the Paley arc table in graph modules which also use arc-set transport. -/

namespace Seven

theorem palette_arc_iff : ∀ a b : Fin 7, Slice.Arc a.val b.val ↔ paley a b := by
  unfold Slice.Arc Slice.arcT paley
  decide +kernel

end Seven
