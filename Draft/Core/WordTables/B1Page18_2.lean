module

public import Draft.Core.WordTables.B1Answers18
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 2 through 3 in paired-path block 18.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval18_64 :
    CheckedRows.interval 1 profiles answers18 18 64 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_72 :
    CheckedRows.interval 1 profiles answers18 18 72 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_80 :
    CheckedRows.interval 1 profiles answers18 18 80 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_88 :
    CheckedRows.interval 1 profiles answers18 18 88 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_96 :
    CheckedRows.interval 1 profiles answers18 18 96 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_104 :
    CheckedRows.interval 1 profiles answers18 18 104 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_112 :
    CheckedRows.interval 1 profiles answers18 18 112 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_120 :
    CheckedRows.interval 1 profiles answers18 18 120 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page18_2 (i : Fin 2) :
    CheckedRows.block 1 profiles answers18 18 (⟨2 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval18_64, interval18_72, interval18_80, interval18_88, interval18_96, interval18_104, interval18_112, interval18_120]

end Seven.TwoOpen.B1
