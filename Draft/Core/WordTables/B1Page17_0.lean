module

public import Draft.Core.WordTables.B1Answers17
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 0 through 1 in paired-path block 17.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval17_0 :
    CheckedRows.interval 1 profiles answers17 17 0 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_8 :
    CheckedRows.interval 1 profiles answers17 17 8 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_16 :
    CheckedRows.interval 1 profiles answers17 17 16 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_24 :
    CheckedRows.interval 1 profiles answers17 17 24 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_32 :
    CheckedRows.interval 1 profiles answers17 17 32 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_40 :
    CheckedRows.interval 1 profiles answers17 17 40 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_48 :
    CheckedRows.interval 1 profiles answers17 17 48 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_56 :
    CheckedRows.interval 1 profiles answers17 17 56 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page17_0 (i : Fin 2) :
    CheckedRows.block 1 profiles answers17 17 (⟨0 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval17_0, interval17_8, interval17_16, interval17_24, interval17_32, interval17_40, interval17_48, interval17_56]

end Seven.TwoOpen.B1
