module

public import Draft.Core.WordTables.B1Answers15
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 2 through 3 in paired-path block 15.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval15_64 :
    CheckedRows.interval 1 profiles answers15 15 64 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_72 :
    CheckedRows.interval 1 profiles answers15 15 72 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_80 :
    CheckedRows.interval 1 profiles answers15 15 80 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_88 :
    CheckedRows.interval 1 profiles answers15 15 88 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_96 :
    CheckedRows.interval 1 profiles answers15 15 96 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_104 :
    CheckedRows.interval 1 profiles answers15 15 104 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_112 :
    CheckedRows.interval 1 profiles answers15 15 112 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_120 :
    CheckedRows.interval 1 profiles answers15 15 120 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page15_2 (i : Fin 2) :
    CheckedRows.block 1 profiles answers15 15 (⟨2 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval15_64, interval15_72, interval15_80, interval15_88, interval15_96, interval15_104, interval15_112, interval15_120]

end Seven.TwoOpen.B1
