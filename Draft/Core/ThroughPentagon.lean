module

public import Draft.Core.ThroughGeometry
public import Draft.Core.ThroughModelTable
public import Draft.Core.ThroughColourTable

@[expose] public section

/-! # Nonadjacent through sites on a pentagon force their outer arms to block -/

namespace Seven.Through

theorem blocks {n : ℕ} {G : Finset (ℕ × ℕ)} (h : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (girth : Girth5 G) (sep : NoSharedPentagon G) : PentagonBlocks G :=
  blocks_of_tables LimbMasks.library Colour.choices (@Frame.all_models) h theoremS girth sep

end Seven.Through
