module

public import Draft.Core.WordTables.B1Answers1
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 2 through 3 in paired-path block 1.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval1_64 :
    CheckedRows.interval 1 profiles answers1 1 64 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_72 :
    CheckedRows.interval 1 profiles answers1 1 72 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_80 :
    CheckedRows.interval 1 profiles answers1 1 80 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_88 :
    CheckedRows.interval 1 profiles answers1 1 88 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_96 :
    CheckedRows.interval 1 profiles answers1 1 96 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_104 :
    CheckedRows.interval 1 profiles answers1 1 104 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_112 :
    CheckedRows.interval 1 profiles answers1 1 112 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_120 :
    CheckedRows.interval 1 profiles answers1 1 120 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page1_2 (i : Fin 2) :
    CheckedRows.block 1 profiles answers1 1 (⟨2 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval1_64, interval1_72, interval1_80, interval1_88, interval1_96, interval1_104, interval1_112, interval1_120]

end Seven.TwoOpen.B1
