module

public import Draft.Core.WordTables.B1Answers3
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 2 through 3 in paired-path block 3.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval3_64 :
    CheckedRows.interval 1 profiles answers3 3 64 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_72 :
    CheckedRows.interval 1 profiles answers3 3 72 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_80 :
    CheckedRows.interval 1 profiles answers3 3 80 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_88 :
    CheckedRows.interval 1 profiles answers3 3 88 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_96 :
    CheckedRows.interval 1 profiles answers3 3 96 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_104 :
    CheckedRows.interval 1 profiles answers3 3 104 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_112 :
    CheckedRows.interval 1 profiles answers3 3 112 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_120 :
    CheckedRows.interval 1 profiles answers3 3 120 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page3_2 (i : Fin 2) :
    CheckedRows.block 1 profiles answers3 3 (⟨2 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval3_64, interval3_72, interval3_80, interval3_88, interval3_96, interval3_104, interval3_112, interval3_120]

end Seven.TwoOpen.B1
