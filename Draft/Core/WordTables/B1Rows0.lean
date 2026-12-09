module

public import Draft.Core.WordTables.B1Page0_0
public import Draft.Core.WordTables.B1Page0_2
public import Draft.Core.WordTables.B1Page0_4

@[expose] public section

/-! All 224 states in paired-path block 0. -/

namespace Seven.TwoOpen.B1

private theorem checked0 (rank : Fin 7) :
    CheckedRows.block 1 profiles answers 0 rank = true := by
  fin_cases rank
  exacts [page0_0 0, page0_0 1, page0_2 0, page0_2 1, page0_4 0, page0_4 1, page0_4 2]

theorem block0 (i : Fin 224) :
    ∃ u v, RowCheck 1 profiles (index 1 (224 * 0 + i.val)) u v :=
  CheckedRows.read_block checked0 i

end Seven.TwoOpen.B1
