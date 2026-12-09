module

public import Draft.Core.WordTables.B1Answers6
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 2 through 3 in paired-path block 6.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval6_64 :
    CheckedRows.interval 1 profiles answers6 6 64 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_72 :
    CheckedRows.interval 1 profiles answers6 6 72 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_80 :
    CheckedRows.interval 1 profiles answers6 6 80 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_88 :
    CheckedRows.interval 1 profiles answers6 6 88 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_96 :
    CheckedRows.interval 1 profiles answers6 6 96 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_104 :
    CheckedRows.interval 1 profiles answers6 6 104 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_112 :
    CheckedRows.interval 1 profiles answers6 6 112 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_120 :
    CheckedRows.interval 1 profiles answers6 6 120 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page6_2 (i : Fin 2) :
    CheckedRows.block 1 profiles answers6 6 (⟨2 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval6_64, interval6_72, interval6_80, interval6_88, interval6_96, interval6_104, interval6_112, interval6_120]

end Seven.TwoOpen.B1
