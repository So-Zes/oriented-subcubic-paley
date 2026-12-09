module

public import Draft.Core.FailureTree
public import Draft.Core.PhysicalLargeTree

@[expose] public section

/-! # The geometric induction step from the physical tables of a closed tree -/

namespace Seven

/-- The colour extensions along the selected path and across the two ends
leave the finite elementary obstruction gates as the only table input. -/
theorem coreStep_of_elementary_table (s : Stmt.ObstructionTheorem)
    (elementary : GateCore.ElementaryTable) : Stmt.CoreStep := by
  apply coreStep_of_no_failure
  intro n G h
  obtain ⟨girth, apart, blocks, K, inside, large, tree⟩ := h.large_blocking_source s
  exact h.no_large_tree_of_elementary_table s elementary girth apart blocks tree inside large

end Seven
