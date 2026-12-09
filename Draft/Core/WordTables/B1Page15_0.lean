module

public import Draft.Core.WordTables.B1Answers15
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 0 through 1 in paired-path block 15.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval15_0 :
    CheckedRows.interval 1 profiles answers15 15 0 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_8 :
    CheckedRows.interval 1 profiles answers15 15 8 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_16 :
    CheckedRows.interval 1 profiles answers15 15 16 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_24 :
    CheckedRows.interval 1 profiles answers15 15 24 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_32 :
    CheckedRows.interval 1 profiles answers15 15 32 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_40 :
    CheckedRows.interval 1 profiles answers15 15 40 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_48 :
    CheckedRows.interval 1 profiles answers15 15 48 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_56 :
    CheckedRows.interval 1 profiles answers15 15 56 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page15_0 (i : Fin 2) :
    CheckedRows.block 1 profiles answers15 15 (⟨0 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval15_0, interval15_8, interval15_16, interval15_24, interval15_32, interval15_40, interval15_48, interval15_56]

end Seven.TwoOpen.B1
