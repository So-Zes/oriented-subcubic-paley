module

public import Draft.Core.WordTables.B1Answers20
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 2 through 3 in paired-path block 20.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval20_64 :
    CheckedRows.interval 1 profiles answers20 20 64 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_72 :
    CheckedRows.interval 1 profiles answers20 20 72 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_80 :
    CheckedRows.interval 1 profiles answers20 20 80 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_88 :
    CheckedRows.interval 1 profiles answers20 20 88 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_96 :
    CheckedRows.interval 1 profiles answers20 20 96 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_104 :
    CheckedRows.interval 1 profiles answers20 20 104 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_112 :
    CheckedRows.interval 1 profiles answers20 20 112 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_120 :
    CheckedRows.interval 1 profiles answers20 20 120 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page20_2 (i : Fin 2) :
    CheckedRows.block 1 profiles answers20 20 (⟨2 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval20_64, interval20_72, interval20_80, interval20_88, interval20_96, interval20_104, interval20_112, interval20_120]

end Seven.TwoOpen.B1
