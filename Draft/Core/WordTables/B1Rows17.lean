module

public import Draft.Core.WordTables.B1Page17_0
public import Draft.Core.WordTables.B1Page17_2
public import Draft.Core.WordTables.B1Page17_4

@[expose] public section

/-! All 224 states in paired-path block 17. -/

namespace Seven.TwoOpen.B1

private theorem checked17 (rank : Fin 7) :
    CheckedRows.block 1 profiles answers17 17 rank = true := by
  fin_cases rank
  exacts [page17_0 0, page17_0 1, page17_2 0, page17_2 1, page17_4 0, page17_4 1, page17_4 2]

theorem block17 (i : Fin 224) :
    ∃ u v, RowCheck 1 profiles (index 1 (224 * 17 + i.val)) u v :=
  CheckedRows.read_block checked17 i

end Seven.TwoOpen.B1
