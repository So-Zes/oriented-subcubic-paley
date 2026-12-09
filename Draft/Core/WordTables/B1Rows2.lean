module

public import Draft.Core.WordTables.B1Page2_0
public import Draft.Core.WordTables.B1Page2_2
public import Draft.Core.WordTables.B1Page2_4

@[expose] public section

/-! All 224 states in paired-path block 2. -/

namespace Seven.TwoOpen.B1

private theorem checked2 (rank : Fin 7) :
    CheckedRows.block 1 profiles answers2 2 rank = true := by
  fin_cases rank
  exacts [page2_0 0, page2_0 1, page2_2 0, page2_2 1, page2_4 0, page2_4 1, page2_4 2]

theorem block2 (i : Fin 224) :
    ∃ u v, RowCheck 1 profiles (index 1 (224 * 2 + i.val)) u v :=
  CheckedRows.read_block checked2 i

end Seven.TwoOpen.B1
