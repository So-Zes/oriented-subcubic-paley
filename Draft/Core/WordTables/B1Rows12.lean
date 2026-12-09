module

public import Draft.Core.WordTables.B1Page12_0
public import Draft.Core.WordTables.B1Page12_2
public import Draft.Core.WordTables.B1Page12_4

@[expose] public section

/-! All 224 states in paired-path block 12. -/

namespace Seven.TwoOpen.B1

private theorem checked12 (rank : Fin 7) :
    CheckedRows.block 1 profiles answers12 12 rank = true := by
  fin_cases rank
  exacts [page12_0 0, page12_0 1, page12_2 0, page12_2 1, page12_4 0, page12_4 1, page12_4 2]

theorem block12 (i : Fin 224) :
    ∃ u v, RowCheck 1 profiles (index 1 (224 * 12 + i.val)) u v :=
  CheckedRows.read_block checked12 i

end Seven.TwoOpen.B1
