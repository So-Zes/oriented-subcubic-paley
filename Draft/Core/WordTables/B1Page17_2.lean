module

public import Draft.Core.WordTables.B1Answers17
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 2 through 3 in paired-path block 17.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval17_64 :
    CheckedRows.interval 1 profiles answers17 17 64 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_72 :
    CheckedRows.interval 1 profiles answers17 17 72 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_80 :
    CheckedRows.interval 1 profiles answers17 17 80 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_88 :
    CheckedRows.interval 1 profiles answers17 17 88 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_96 :
    CheckedRows.interval 1 profiles answers17 17 96 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_104 :
    CheckedRows.interval 1 profiles answers17 17 104 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_112 :
    CheckedRows.interval 1 profiles answers17 17 112 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_120 :
    CheckedRows.interval 1 profiles answers17 17 120 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page17_2 (i : Fin 2) :
    CheckedRows.block 1 profiles answers17 17 (⟨2 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval17_64, interval17_72, interval17_80, interval17_88, interval17_96, interval17_104, interval17_112, interval17_120]

end Seven.TwoOpen.B1
