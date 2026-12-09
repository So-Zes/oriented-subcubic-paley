module

public import Draft.Core.PhysicalInduction
public import Draft.Core.PhysicalWordRows
public import Draft.Core.EndGateAllRows

@[expose] public section

/-! # Excluding the large closed tree using its physical boundary -/

namespace Seven

/-- Each legal selection of legs carries the word read on its actual cut. -/
theorem physical_word_theorem : PhysicalWordTheorem := by
  intro n G K failure theoremS ends _ _ _ u w mid br legs girth ctx d clean inside sel
  let T := LegCut.catalog sel ctx d clean
  exact fun legal bound same =>
    LegCut.physical_word_rows T ctx d clean inside legal bound same failure theoremS ends

/-- The selected path and both of its ends extend. The elementary table
supplies the remaining cluster extensions on the same cut. -/
theorem CoreFailure.no_large_tree_of_elementary_table {n G K} (failure : CoreFailure n G)
    (small : Stmt.ObstructionTheorem) (elementary : GateCore.ElementaryTable)
    (girth : Girth5 G) (apart : NoSharedPentagon G) (blocks : PentagonBlocks G)
    (tree : ClosedBlockingTree G K) (inside : K ⊆ supp G) (large : 3 ≤ K.card) : False :=
  failure.no_long_tree small obstructionNoMap obstructionCut obstruction_directed_pivot.named
    short_after_erase obstruction_tip_square girth apart blocks tree inside large
    (treeTables_of_physical_word physical_word_theorem elementary EndGate.end_rows)

end Seven
