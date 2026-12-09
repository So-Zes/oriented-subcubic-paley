module

public import Draft.Core.WordTables.B1Page6_0
public import Draft.Core.WordTables.B1Page6_2
public import Draft.Core.WordTables.B1Page6_4

@[expose] public section

/-! All 224 states in paired-path block 6. -/

namespace Seven.TwoOpen.B1

private theorem checked6 (rank : Fin 7) :
    CheckedRows.block 1 profiles answers6 6 rank = true := by
  fin_cases rank
  exacts [page6_0 0, page6_0 1, page6_2 0, page6_2 1, page6_4 0, page6_4 1, page6_4 2]

theorem block6 (i : Fin 224) :
    ∃ u v, RowCheck 1 profiles (index 1 (224 * 6 + i.val)) u v :=
  CheckedRows.read_block checked6 i

end Seven.TwoOpen.B1
