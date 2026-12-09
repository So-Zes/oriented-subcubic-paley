module

public import Draft.Core.WordTables.B1Page15_0
public import Draft.Core.WordTables.B1Page15_2
public import Draft.Core.WordTables.B1Page15_4

@[expose] public section

/-! All 224 states in paired-path block 15. -/

namespace Seven.TwoOpen.B1

private theorem checked15 (rank : Fin 7) :
    CheckedRows.block 1 profiles answers15 15 rank = true := by
  fin_cases rank
  exacts [page15_0 0, page15_0 1, page15_2 0, page15_2 1, page15_4 0, page15_4 1, page15_4 2]

theorem block15 (i : Fin 224) :
    ∃ u v, RowCheck 1 profiles (index 1 (224 * 15 + i.val)) u v :=
  CheckedRows.read_block checked15 i

end Seven.TwoOpen.B1
