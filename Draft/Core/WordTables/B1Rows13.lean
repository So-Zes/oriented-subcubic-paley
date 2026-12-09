module

public import Draft.Core.WordTables.B1Page13_0
public import Draft.Core.WordTables.B1Page13_2
public import Draft.Core.WordTables.B1Page13_4

@[expose] public section

/-! All 224 states in paired-path block 13. -/

namespace Seven.TwoOpen.B1

private theorem checked13 (rank : Fin 7) :
    CheckedRows.block 1 profiles answers13 13 rank = true := by
  fin_cases rank
  exacts [page13_0 0, page13_0 1, page13_2 0, page13_2 1, page13_4 0, page13_4 1, page13_4 2]

theorem block13 (i : Fin 224) :
    ∃ u v, RowCheck 1 profiles (index 1 (224 * 13 + i.val)) u v :=
  CheckedRows.read_block checked13 i

end Seven.TwoOpen.B1
