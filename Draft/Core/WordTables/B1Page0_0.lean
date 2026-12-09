module

public import Draft.Core.WordTables.B1FirstInterval
public import Draft.Core.WordTables.B1Answers0
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 0 through 1 in paired-path block 0.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval0_8 :
    CheckedRows.interval 1 profiles answers 0 8 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_16 :
    CheckedRows.interval 1 profiles answers 0 16 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_24 :
    CheckedRows.interval 1 profiles answers 0 24 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_32 :
    CheckedRows.interval 1 profiles answers 0 32 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_40 :
    CheckedRows.interval 1 profiles answers 0 40 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_48 :
    CheckedRows.interval 1 profiles answers 0 48 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_56 :
    CheckedRows.interval 1 profiles answers 0 56 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page0_0 (i : Fin 2) :
    CheckedRows.block 1 profiles answers 0 (⟨0 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [first_interval, interval0_8, interval0_16, interval0_24, interval0_32, interval0_40, interval0_48, interval0_56]

end Seven.TwoOpen.B1
