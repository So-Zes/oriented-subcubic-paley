module

public import Draft.Core.WordTables.B1Answers2
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 2 through 3 in paired-path block 2.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval2_64 :
    CheckedRows.interval 1 profiles answers2 2 64 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_72 :
    CheckedRows.interval 1 profiles answers2 2 72 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_80 :
    CheckedRows.interval 1 profiles answers2 2 80 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_88 :
    CheckedRows.interval 1 profiles answers2 2 88 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_96 :
    CheckedRows.interval 1 profiles answers2 2 96 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_104 :
    CheckedRows.interval 1 profiles answers2 2 104 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_112 :
    CheckedRows.interval 1 profiles answers2 2 112 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_120 :
    CheckedRows.interval 1 profiles answers2 2 120 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page2_2 (i : Fin 2) :
    CheckedRows.block 1 profiles answers2 2 (⟨2 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval2_64, interval2_72, interval2_80, interval2_88, interval2_96, interval2_104, interval2_112, interval2_120]

end Seven.TwoOpen.B1
