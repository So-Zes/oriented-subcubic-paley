module

public import Draft.Core.WordTables.B1Answers13
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 0 through 1 in paired-path block 13.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval13_0 :
    CheckedRows.interval 1 profiles answers13 13 0 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_8 :
    CheckedRows.interval 1 profiles answers13 13 8 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_16 :
    CheckedRows.interval 1 profiles answers13 13 16 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_24 :
    CheckedRows.interval 1 profiles answers13 13 24 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_32 :
    CheckedRows.interval 1 profiles answers13 13 32 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_40 :
    CheckedRows.interval 1 profiles answers13 13 40 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_48 :
    CheckedRows.interval 1 profiles answers13 13 48 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_56 :
    CheckedRows.interval 1 profiles answers13 13 56 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page13_0 (i : Fin 2) :
    CheckedRows.block 1 profiles answers13 13 (⟨0 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval13_0, interval13_8, interval13_16, interval13_24, interval13_32, interval13_40, interval13_48, interval13_56]

end Seven.TwoOpen.B1
