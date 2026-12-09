module

public import Draft.Core.WordTables.B1Page9_0
public import Draft.Core.WordTables.B1Page9_2
public import Draft.Core.WordTables.B1Page9_4

@[expose] public section

/-! All 224 states in paired-path block 9. -/

namespace Seven.TwoOpen.B1

private theorem checked9 (rank : Fin 7) :
    CheckedRows.block 1 profiles answers9 9 rank = true := by
  fin_cases rank
  exacts [page9_0 0, page9_0 1, page9_2 0, page9_2 1, page9_4 0, page9_4 1, page9_4 2]

theorem block9 (i : Fin 224) :
    ∃ u v, RowCheck 1 profiles (index 1 (224 * 9 + i.val)) u v :=
  CheckedRows.read_block checked9 i

end Seven.TwoOpen.B1
