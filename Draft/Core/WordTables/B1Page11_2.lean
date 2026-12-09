module

public import Draft.Core.WordTables.B1Answers11
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 2 through 3 in paired-path block 11.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval11_64 :
    CheckedRows.interval 1 profiles answers11 11 64 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_72 :
    CheckedRows.interval 1 profiles answers11 11 72 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_80 :
    CheckedRows.interval 1 profiles answers11 11 80 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_88 :
    CheckedRows.interval 1 profiles answers11 11 88 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_96 :
    CheckedRows.interval 1 profiles answers11 11 96 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_104 :
    CheckedRows.interval 1 profiles answers11 11 104 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_112 :
    CheckedRows.interval 1 profiles answers11 11 112 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_120 :
    CheckedRows.interval 1 profiles answers11 11 120 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page11_2 (i : Fin 2) :
    CheckedRows.block 1 profiles answers11 11 (⟨2 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval11_64, interval11_72, interval11_80, interval11_88, interval11_96, interval11_104, interval11_112, interval11_120]

end Seven.TwoOpen.B1
