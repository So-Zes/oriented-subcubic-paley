module

public import Draft.Core.WordTables.B1Page4_0
public import Draft.Core.WordTables.B1Page4_2
public import Draft.Core.WordTables.B1Page4_4

@[expose] public section

/-! All 224 states in paired-path block 4. -/

namespace Seven.TwoOpen.B1

private theorem checked4 (rank : Fin 7) :
    CheckedRows.block 1 profiles answers4 4 rank = true := by
  fin_cases rank
  exacts [page4_0 0, page4_0 1, page4_2 0, page4_2 1, page4_4 0, page4_4 1, page4_4 2]

theorem block4 (i : Fin 224) :
    ∃ u v, RowCheck 1 profiles (index 1 (224 * 4 + i.val)) u v :=
  CheckedRows.read_block checked4 i

end Seven.TwoOpen.B1
