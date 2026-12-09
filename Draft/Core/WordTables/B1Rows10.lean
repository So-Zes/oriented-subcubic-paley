module

public import Draft.Core.WordTables.B1Page10_0
public import Draft.Core.WordTables.B1Page10_2
public import Draft.Core.WordTables.B1Page10_4

@[expose] public section

/-! All 224 states in paired-path block 10. -/

namespace Seven.TwoOpen.B1

private theorem checked10 (rank : Fin 7) :
    CheckedRows.block 1 profiles answers10 10 rank = true := by
  fin_cases rank
  exacts [page10_0 0, page10_0 1, page10_2 0, page10_2 1, page10_4 0, page10_4 1, page10_4 2]

theorem block10 (i : Fin 224) :
    ∃ u v, RowCheck 1 profiles (index 1 (224 * 10 + i.val)) u v :=
  CheckedRows.read_block checked10 i

end Seven.TwoOpen.B1
