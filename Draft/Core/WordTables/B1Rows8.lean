module

public import Draft.Core.WordTables.B1Page8_0
public import Draft.Core.WordTables.B1Page8_2
public import Draft.Core.WordTables.B1Page8_4

@[expose] public section

/-! All 224 states in paired-path block 8. -/

namespace Seven.TwoOpen.B1

private theorem checked8 (rank : Fin 7) :
    CheckedRows.block 1 profiles answers8 8 rank = true := by
  fin_cases rank
  exacts [page8_0 0, page8_0 1, page8_2 0, page8_2 1, page8_4 0, page8_4 1, page8_4 2]

theorem block8 (i : Fin 224) :
    ∃ u v, RowCheck 1 profiles (index 1 (224 * 8 + i.val)) u v :=
  CheckedRows.read_block checked8 i

end Seven.TwoOpen.B1
