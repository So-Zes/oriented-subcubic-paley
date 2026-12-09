module

public import Draft.Core.WordTables.B1Answers0
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 2 through 3 in paired-path block 0.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval0_64 :
    CheckedRows.interval 1 profiles answers 0 64 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_72 :
    CheckedRows.interval 1 profiles answers 0 72 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_80 :
    CheckedRows.interval 1 profiles answers 0 80 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_88 :
    CheckedRows.interval 1 profiles answers 0 88 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_96 :
    CheckedRows.interval 1 profiles answers 0 96 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_104 :
    CheckedRows.interval 1 profiles answers 0 104 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_112 :
    CheckedRows.interval 1 profiles answers 0 112 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_120 :
    CheckedRows.interval 1 profiles answers 0 120 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page0_2 (i : Fin 2) :
    CheckedRows.block 1 profiles answers 0 (⟨2 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval0_64, interval0_72, interval0_80, interval0_88, interval0_96, interval0_104, interval0_112, interval0_120]

end Seven.TwoOpen.B1
