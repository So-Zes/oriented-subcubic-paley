module

public import Draft.Core.WordTables.B1Answers2
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 0 through 1 in paired-path block 2.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval2_0 :
    CheckedRows.interval 1 profiles answers2 2 0 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_8 :
    CheckedRows.interval 1 profiles answers2 2 8 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_16 :
    CheckedRows.interval 1 profiles answers2 2 16 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_24 :
    CheckedRows.interval 1 profiles answers2 2 24 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_32 :
    CheckedRows.interval 1 profiles answers2 2 32 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_40 :
    CheckedRows.interval 1 profiles answers2 2 40 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_48 :
    CheckedRows.interval 1 profiles answers2 2 48 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_56 :
    CheckedRows.interval 1 profiles answers2 2 56 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page2_0 (i : Fin 2) :
    CheckedRows.block 1 profiles answers2 2 (⟨0 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval2_0, interval2_8, interval2_16, interval2_24, interval2_32, interval2_40, interval2_48, interval2_56]

end Seven.TwoOpen.B1
