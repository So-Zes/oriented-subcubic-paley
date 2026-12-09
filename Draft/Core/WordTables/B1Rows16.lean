module

public import Draft.Core.WordTables.B1Page16_0
public import Draft.Core.WordTables.B1Page16_2
public import Draft.Core.WordTables.B1Page16_4

@[expose] public section

/-! All 224 states in paired-path block 16. -/

namespace Seven.TwoOpen.B1

private theorem checked16 (rank : Fin 7) :
    CheckedRows.block 1 profiles answers16 16 rank = true := by
  fin_cases rank
  exacts [page16_0 0, page16_0 1, page16_2 0, page16_2 1, page16_4 0, page16_4 1, page16_4 2]

theorem block16 (i : Fin 224) :
    ∃ u v, RowCheck 1 profiles (index 1 (224 * 16 + i.val)) u v :=
  CheckedRows.read_block checked16 i

end Seven.TwoOpen.B1
