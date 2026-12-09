module

public import Draft.Core.WordTables.B1Page19_0
public import Draft.Core.WordTables.B1Page19_2
public import Draft.Core.WordTables.B1Page19_4

@[expose] public section

/-! All 224 states in paired-path block 19. -/

namespace Seven.TwoOpen.B1

private theorem checked19 (rank : Fin 7) :
    CheckedRows.block 1 profiles answers19 19 rank = true := by
  fin_cases rank
  exacts [page19_0 0, page19_0 1, page19_2 0, page19_2 1, page19_4 0, page19_4 1, page19_4 2]

theorem block19 (i : Fin 224) :
    ∃ u v, RowCheck 1 profiles (index 1 (224 * 19 + i.val)) u v :=
  CheckedRows.read_block checked19 i

end Seven.TwoOpen.B1
