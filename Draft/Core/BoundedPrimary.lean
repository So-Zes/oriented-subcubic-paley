module

public import Draft.Core.BoundedMenuMasks
public import Draft.Core.SquareMaskPhysical

@[expose] public section

/-! Every bounded exterior palette of order at least six meets the requested square. -/

namespace Seven.Bounded
open SquareMasks

theorem Menu.primary (m : Menu) (large : m.data.2=false) (p : Fin 24) (o : Fin 256) :
    ∃ j ∈ m.data.1, ∃ a, Fits o.val a (reindex p j) := by
  obtain ⟨j,mem,hit⟩ := Menu.growth_meets (PrimarySquare.meet m large p o)
  rw [SquareValues.lookup_eq] at hit
  exact ⟨j,mem,SquareGrow.square_of_hit o.val (reindex p j) hit⟩

end Seven.Bounded
