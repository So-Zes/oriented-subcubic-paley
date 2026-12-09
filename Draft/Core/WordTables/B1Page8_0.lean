module

public import Draft.Core.WordTables.B1Answers8
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 0 through 1 in paired-path block 8.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval8_0 :
    CheckedRows.interval 1 profiles answers8 8 0 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval8_8 :
    CheckedRows.interval 1 profiles answers8 8 8 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval8_16 :
    CheckedRows.interval 1 profiles answers8 8 16 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval8_24 :
    CheckedRows.interval 1 profiles answers8 8 24 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval8_32 :
    CheckedRows.interval 1 profiles answers8 8 32 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval8_40 :
    CheckedRows.interval 1 profiles answers8 8 40 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval8_48 :
    CheckedRows.interval 1 profiles answers8 8 48 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval8_56 :
    CheckedRows.interval 1 profiles answers8 8 56 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page8_0 (i : Fin 2) :
    CheckedRows.block 1 profiles answers8 8 (⟨0 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval8_0, interval8_8, interval8_16, interval8_24, interval8_32, interval8_40, interval8_48, interval8_56]

end Seven.TwoOpen.B1
