module

public import Draft.Core.WordTables.B1Answers1
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 0 through 1 in paired-path block 1.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval1_0 :
    CheckedRows.interval 1 profiles answers1 1 0 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_8 :
    CheckedRows.interval 1 profiles answers1 1 8 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_16 :
    CheckedRows.interval 1 profiles answers1 1 16 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_24 :
    CheckedRows.interval 1 profiles answers1 1 24 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_32 :
    CheckedRows.interval 1 profiles answers1 1 32 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_40 :
    CheckedRows.interval 1 profiles answers1 1 40 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_48 :
    CheckedRows.interval 1 profiles answers1 1 48 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_56 :
    CheckedRows.interval 1 profiles answers1 1 56 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page1_0 (i : Fin 2) :
    CheckedRows.block 1 profiles answers1 1 (⟨0 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval1_0, interval1_8, interval1_16, interval1_24, interval1_32, interval1_40, interval1_48, interval1_56]

end Seven.TwoOpen.B1
