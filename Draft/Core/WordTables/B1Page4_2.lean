module

public import Draft.Core.WordTables.B1Answers4
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 2 through 3 in paired-path block 4.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval4_64 :
    CheckedRows.interval 1 profiles answers4 4 64 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_72 :
    CheckedRows.interval 1 profiles answers4 4 72 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_80 :
    CheckedRows.interval 1 profiles answers4 4 80 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_88 :
    CheckedRows.interval 1 profiles answers4 4 88 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_96 :
    CheckedRows.interval 1 profiles answers4 4 96 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_104 :
    CheckedRows.interval 1 profiles answers4 4 104 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_112 :
    CheckedRows.interval 1 profiles answers4 4 112 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_120 :
    CheckedRows.interval 1 profiles answers4 4 120 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page4_2 (i : Fin 2) :
    CheckedRows.block 1 profiles answers4 4 (⟨2 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval4_64, interval4_72, interval4_80, interval4_88, interval4_96, interval4_104, interval4_112, interval4_120]

end Seven.TwoOpen.B1
