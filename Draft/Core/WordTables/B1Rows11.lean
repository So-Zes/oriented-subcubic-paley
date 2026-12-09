module

public import Draft.Core.WordTables.B1Page11_0
public import Draft.Core.WordTables.B1Page11_2
public import Draft.Core.WordTables.B1Page11_4

@[expose] public section

/-! All 224 states in paired-path block 11. -/

namespace Seven.TwoOpen.B1

private theorem checked11 (rank : Fin 7) :
    CheckedRows.block 1 profiles answers11 11 rank = true := by
  fin_cases rank
  exacts [page11_0 0, page11_0 1, page11_2 0, page11_2 1, page11_4 0, page11_4 1, page11_4 2]

theorem block11 (i : Fin 224) :
    ∃ u v, RowCheck 1 profiles (index 1 (224 * 11 + i.val)) u v :=
  CheckedRows.read_block checked11 i

end Seven.TwoOpen.B1
