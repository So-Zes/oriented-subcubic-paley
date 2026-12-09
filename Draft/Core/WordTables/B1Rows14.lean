module

public import Draft.Core.WordTables.B1Page14_0
public import Draft.Core.WordTables.B1Page14_2
public import Draft.Core.WordTables.B1Page14_4

@[expose] public section

/-! All 224 states in paired-path block 14. -/

namespace Seven.TwoOpen.B1

private theorem checked14 (rank : Fin 7) :
    CheckedRows.block 1 profiles answers14 14 rank = true := by
  fin_cases rank
  exacts [page14_0 0, page14_0 1, page14_2 0, page14_2 1, page14_4 0, page14_4 1, page14_4 2]

theorem block14 (i : Fin 224) :
    ∃ u v, RowCheck 1 profiles (index 1 (224 * 14 + i.val)) u v :=
  CheckedRows.read_block checked14 i

end Seven.TwoOpen.B1
