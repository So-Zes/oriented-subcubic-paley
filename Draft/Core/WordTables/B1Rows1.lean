module

public import Draft.Core.WordTables.B1Page1_0
public import Draft.Core.WordTables.B1Page1_2
public import Draft.Core.WordTables.B1Page1_4

@[expose] public section

/-! All 224 states in paired-path block 1. -/

namespace Seven.TwoOpen.B1

private theorem checked1 (rank : Fin 7) :
    CheckedRows.block 1 profiles answers1 1 rank = true := by
  fin_cases rank
  exacts [page1_0 0, page1_0 1, page1_2 0, page1_2 1, page1_4 0, page1_4 1, page1_4 2]

theorem block1 (i : Fin 224) :
    ∃ u v, RowCheck 1 profiles (index 1 (224 * 1 + i.val)) u v :=
  CheckedRows.read_block checked1 i

end Seven.TwoOpen.B1
