module

public import Draft.Core.WordTables.B1Answers3
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 0 through 1 in paired-path block 3.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval3_0 :
    CheckedRows.interval 1 profiles answers3 3 0 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_8 :
    CheckedRows.interval 1 profiles answers3 3 8 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_16 :
    CheckedRows.interval 1 profiles answers3 3 16 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_24 :
    CheckedRows.interval 1 profiles answers3 3 24 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_32 :
    CheckedRows.interval 1 profiles answers3 3 32 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_40 :
    CheckedRows.interval 1 profiles answers3 3 40 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_48 :
    CheckedRows.interval 1 profiles answers3 3 48 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_56 :
    CheckedRows.interval 1 profiles answers3 3 56 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page3_0 (i : Fin 2) :
    CheckedRows.block 1 profiles answers3 3 (⟨0 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval3_0, interval3_8, interval3_16, interval3_24, interval3_32, interval3_40, interval3_48, interval3_56]

end Seven.TwoOpen.B1
