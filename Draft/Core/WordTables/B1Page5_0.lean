module

public import Draft.Core.WordTables.B1Answers5
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 0 through 1 in paired-path block 5.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval5_0 :
    CheckedRows.interval 1 profiles answers5 5 0 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_8 :
    CheckedRows.interval 1 profiles answers5 5 8 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_16 :
    CheckedRows.interval 1 profiles answers5 5 16 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_24 :
    CheckedRows.interval 1 profiles answers5 5 24 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_32 :
    CheckedRows.interval 1 profiles answers5 5 32 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_40 :
    CheckedRows.interval 1 profiles answers5 5 40 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_48 :
    CheckedRows.interval 1 profiles answers5 5 48 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_56 :
    CheckedRows.interval 1 profiles answers5 5 56 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page5_0 (i : Fin 2) :
    CheckedRows.block 1 profiles answers5 5 (⟨0 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval5_0, interval5_8, interval5_16, interval5_24, interval5_32, interval5_40, interval5_48, interval5_56]

end Seven.TwoOpen.B1
