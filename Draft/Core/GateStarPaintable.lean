module

public import Draft.Core.GateStarProfiles

@[expose] public section

/-! # The simultaneous exterior-colouring criterion for three stars -/

namespace Seven.GateStar

/-- Every triple of exterior inputs admits three private colours agreeing
on the same three shared labels. -/
def AllLabels (a b c : Shape) : Prop :=
  ∀ {x y w : Nat}, x < Slice.size (a.bases true) → y < Slice.size (b.bases false) → w < Slice.size (c.bases false) →
    ∃ h < 343, (∃ i < 7, a.Local true x h i) ∧ (∃ i < 7, b.Local false y h i) ∧ ∃ i < 7, c.Local false w h i

end Seven.GateStar
