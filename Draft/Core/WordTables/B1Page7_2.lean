module

public import Draft.Core.WordTables.B1Answers7
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 2 through 3 in paired-path block 7.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval7_64 :
    CheckedRows.interval 1 profiles answers7 7 64 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_72 :
    CheckedRows.interval 1 profiles answers7 7 72 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_80 :
    CheckedRows.interval 1 profiles answers7 7 80 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_88 :
    CheckedRows.interval 1 profiles answers7 7 88 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_96 :
    CheckedRows.interval 1 profiles answers7 7 96 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_104 :
    CheckedRows.interval 1 profiles answers7 7 104 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_112 :
    CheckedRows.interval 1 profiles answers7 7 112 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_120 :
    CheckedRows.interval 1 profiles answers7 7 120 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page7_2 (i : Fin 2) :
    CheckedRows.block 1 profiles answers7 7 (⟨2 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval7_64, interval7_72, interval7_80, interval7_88, interval7_96, interval7_104, interval7_112, interval7_120]

end Seven.TwoOpen.B1
