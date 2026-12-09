module

public import Draft.Core.WordTables.B1Answers9
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 0 through 1 in paired-path block 9.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval9_0 :
    CheckedRows.interval 1 profiles answers9 9 0 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval9_8 :
    CheckedRows.interval 1 profiles answers9 9 8 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval9_16 :
    CheckedRows.interval 1 profiles answers9 9 16 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval9_24 :
    CheckedRows.interval 1 profiles answers9 9 24 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval9_32 :
    CheckedRows.interval 1 profiles answers9 9 32 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval9_40 :
    CheckedRows.interval 1 profiles answers9 9 40 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval9_48 :
    CheckedRows.interval 1 profiles answers9 9 48 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval9_56 :
    CheckedRows.interval 1 profiles answers9 9 56 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page9_0 (i : Fin 2) :
    CheckedRows.block 1 profiles answers9 9 (⟨0 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval9_0, interval9_8, interval9_16, interval9_24, interval9_32, interval9_40, interval9_48, interval9_56]

end Seven.TwoOpen.B1
