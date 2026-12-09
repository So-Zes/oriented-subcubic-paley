module

public import Draft.Core.WordTables.B1Page20_0
public import Draft.Core.WordTables.B1Page20_2
public import Draft.Core.WordTables.B1Page20_4

@[expose] public section

/-! All 224 states in paired-path block 20. -/

namespace Seven.TwoOpen.B1

private theorem checked20 (rank : Fin 7) :
    CheckedRows.block 1 profiles answers20 20 rank = true := by
  fin_cases rank
  exacts [page20_0 0, page20_0 1, page20_2 0, page20_2 1, page20_4 0, page20_4 1, page20_4 2]

theorem block20 (i : Fin 224) :
    ∃ u v, RowCheck 1 profiles (index 1 (224 * 20 + i.val)) u v :=
  CheckedRows.read_block checked20 i

end Seven.TwoOpen.B1
