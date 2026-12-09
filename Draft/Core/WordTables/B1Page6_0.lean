module

public import Draft.Core.WordTables.B1Answers6
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 0 through 1 in paired-path block 6.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval6_0 :
    CheckedRows.interval 1 profiles answers6 6 0 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_8 :
    CheckedRows.interval 1 profiles answers6 6 8 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_16 :
    CheckedRows.interval 1 profiles answers6 6 16 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_24 :
    CheckedRows.interval 1 profiles answers6 6 24 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_32 :
    CheckedRows.interval 1 profiles answers6 6 32 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_40 :
    CheckedRows.interval 1 profiles answers6 6 40 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_48 :
    CheckedRows.interval 1 profiles answers6 6 48 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_56 :
    CheckedRows.interval 1 profiles answers6 6 56 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page6_0 (i : Fin 2) :
    CheckedRows.block 1 profiles answers6 6 (⟨0 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval6_0, interval6_8, interval6_16, interval6_24, interval6_32, interval6_40, interval6_48, interval6_56]

end Seven.TwoOpen.B1
