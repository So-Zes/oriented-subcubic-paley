module

public import Draft.Core.WordTables.B1Answers12
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 2 through 3 in paired-path block 12.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval12_64 :
    CheckedRows.interval 1 profiles answers12 12 64 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_72 :
    CheckedRows.interval 1 profiles answers12 12 72 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_80 :
    CheckedRows.interval 1 profiles answers12 12 80 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_88 :
    CheckedRows.interval 1 profiles answers12 12 88 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_96 :
    CheckedRows.interval 1 profiles answers12 12 96 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_104 :
    CheckedRows.interval 1 profiles answers12 12 104 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_112 :
    CheckedRows.interval 1 profiles answers12 12 112 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_120 :
    CheckedRows.interval 1 profiles answers12 12 120 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page12_2 (i : Fin 2) :
    CheckedRows.block 1 profiles answers12 12 (⟨2 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval12_64, interval12_72, interval12_80, interval12_88, interval12_96, interval12_104, interval12_112, interval12_120]

end Seven.TwoOpen.B1
