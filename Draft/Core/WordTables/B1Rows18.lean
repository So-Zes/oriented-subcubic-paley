module

public import Draft.Core.WordTables.B1Page18_0
public import Draft.Core.WordTables.B1Page18_2
public import Draft.Core.WordTables.B1Page18_4

@[expose] public section

/-! All 224 states in paired-path block 18. -/

namespace Seven.TwoOpen.B1

private theorem checked18 (rank : Fin 7) :
    CheckedRows.block 1 profiles answers18 18 rank = true := by
  fin_cases rank
  exacts [page18_0 0, page18_0 1, page18_2 0, page18_2 1, page18_4 0, page18_4 1, page18_4 2]

theorem block18 (i : Fin 224) :
    ∃ u v, RowCheck 1 profiles (index 1 (224 * 18 + i.val)) u v :=
  CheckedRows.read_block checked18 i

end Seven.TwoOpen.B1
