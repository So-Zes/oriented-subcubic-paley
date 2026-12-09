module

public import Draft.Core.WordTables.B1Page5_0
public import Draft.Core.WordTables.B1Page5_2
public import Draft.Core.WordTables.B1Page5_4

@[expose] public section

/-! All 224 states in paired-path block 5. -/

namespace Seven.TwoOpen.B1

private theorem checked5 (rank : Fin 7) :
    CheckedRows.block 1 profiles answers5 5 rank = true := by
  fin_cases rank
  exacts [page5_0 0, page5_0 1, page5_2 0, page5_2 1, page5_4 0, page5_4 1, page5_4 2]

theorem block5 (i : Fin 224) :
    ∃ u v, RowCheck 1 profiles (index 1 (224 * 5 + i.val)) u v :=
  CheckedRows.read_block checked5 i

end Seven.TwoOpen.B1
