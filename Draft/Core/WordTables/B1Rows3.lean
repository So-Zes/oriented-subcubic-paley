module

public import Draft.Core.WordTables.B1Page3_0
public import Draft.Core.WordTables.B1Page3_2
public import Draft.Core.WordTables.B1Page3_4

@[expose] public section

/-! All 224 states in paired-path block 3. -/

namespace Seven.TwoOpen.B1

private theorem checked3 (rank : Fin 7) :
    CheckedRows.block 1 profiles answers3 3 rank = true := by
  fin_cases rank
  exacts [page3_0 0, page3_0 1, page3_2 0, page3_2 1, page3_4 0, page3_4 1, page3_4 2]

theorem block3 (i : Fin 224) :
    ∃ u v, RowCheck 1 profiles (index 1 (224 * 3 + i.val)) u v :=
  CheckedRows.read_block checked3 i

end Seven.TwoOpen.B1
