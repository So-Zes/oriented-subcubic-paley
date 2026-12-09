module

public import Draft.Core.WordTables.B1Answers4
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 0 through 1 in paired-path block 4.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval4_0 :
    CheckedRows.interval 1 profiles answers4 4 0 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_8 :
    CheckedRows.interval 1 profiles answers4 4 8 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_16 :
    CheckedRows.interval 1 profiles answers4 4 16 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_24 :
    CheckedRows.interval 1 profiles answers4 4 24 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_32 :
    CheckedRows.interval 1 profiles answers4 4 32 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_40 :
    CheckedRows.interval 1 profiles answers4 4 40 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_48 :
    CheckedRows.interval 1 profiles answers4 4 48 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_56 :
    CheckedRows.interval 1 profiles answers4 4 56 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page4_0 (i : Fin 2) :
    CheckedRows.block 1 profiles answers4 4 (⟨0 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval4_0, interval4_8, interval4_16, interval4_24, interval4_32, interval4_40, interval4_48, interval4_56]

end Seven.TwoOpen.B1
