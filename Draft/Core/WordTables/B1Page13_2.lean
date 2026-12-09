module

public import Draft.Core.WordTables.B1Answers13
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 2 through 3 in paired-path block 13.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval13_64 :
    CheckedRows.interval 1 profiles answers13 13 64 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_72 :
    CheckedRows.interval 1 profiles answers13 13 72 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_80 :
    CheckedRows.interval 1 profiles answers13 13 80 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_88 :
    CheckedRows.interval 1 profiles answers13 13 88 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_96 :
    CheckedRows.interval 1 profiles answers13 13 96 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_104 :
    CheckedRows.interval 1 profiles answers13 13 104 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_112 :
    CheckedRows.interval 1 profiles answers13 13 112 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_120 :
    CheckedRows.interval 1 profiles answers13 13 120 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page13_2 (i : Fin 2) :
    CheckedRows.block 1 profiles answers13 13 (⟨2 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval13_64, interval13_72, interval13_80, interval13_88, interval13_96, interval13_104, interval13_112, interval13_120]

end Seven.TwoOpen.B1
