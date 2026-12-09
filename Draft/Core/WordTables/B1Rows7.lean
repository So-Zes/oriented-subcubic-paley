module

public import Draft.Core.WordTables.B1Page7_0
public import Draft.Core.WordTables.B1Page7_2
public import Draft.Core.WordTables.B1Page7_4

@[expose] public section

/-! All 224 states in paired-path block 7. -/

namespace Seven.TwoOpen.B1

private theorem checked7 (rank : Fin 7) :
    CheckedRows.block 1 profiles answers7 7 rank = true := by
  fin_cases rank
  exacts [page7_0 0, page7_0 1, page7_2 0, page7_2 1, page7_4 0, page7_4 1, page7_4 2]

theorem block7 (i : Fin 224) :
    ∃ u v, RowCheck 1 profiles (index 1 (224 * 7 + i.val)) u v :=
  CheckedRows.read_block checked7 i

end Seven.TwoOpen.B1
