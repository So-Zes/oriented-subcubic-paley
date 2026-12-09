module

public import Draft.Core.WordTables.B1Answers7
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 0 through 1 in paired-path block 7.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval7_0 :
    CheckedRows.interval 1 profiles answers7 7 0 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_8 :
    CheckedRows.interval 1 profiles answers7 7 8 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_16 :
    CheckedRows.interval 1 profiles answers7 7 16 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_24 :
    CheckedRows.interval 1 profiles answers7 7 24 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_32 :
    CheckedRows.interval 1 profiles answers7 7 32 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_40 :
    CheckedRows.interval 1 profiles answers7 7 40 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_48 :
    CheckedRows.interval 1 profiles answers7 7 48 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_56 :
    CheckedRows.interval 1 profiles answers7 7 56 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page7_0 (i : Fin 2) :
    CheckedRows.block 1 profiles answers7 7 (⟨0 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval7_0, interval7_8, interval7_16, interval7_24, interval7_32, interval7_40, interval7_48, interval7_56]

end Seven.TwoOpen.B1
