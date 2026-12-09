module

public import Draft.Core.WordTables.B1Answers5
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 2 through 3 in paired-path block 5.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval5_64 :
    CheckedRows.interval 1 profiles answers5 5 64 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_72 :
    CheckedRows.interval 1 profiles answers5 5 72 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_80 :
    CheckedRows.interval 1 profiles answers5 5 80 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_88 :
    CheckedRows.interval 1 profiles answers5 5 88 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_96 :
    CheckedRows.interval 1 profiles answers5 5 96 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_104 :
    CheckedRows.interval 1 profiles answers5 5 104 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_112 :
    CheckedRows.interval 1 profiles answers5 5 112 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_120 :
    CheckedRows.interval 1 profiles answers5 5 120 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page5_2 (i : Fin 2) :
    CheckedRows.block 1 profiles answers5 5 (⟨2 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval5_64, interval5_72, interval5_80, interval5_88, interval5_96, interval5_104, interval5_112, interval5_120]

end Seven.TwoOpen.B1
