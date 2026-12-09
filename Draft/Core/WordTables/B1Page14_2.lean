module

public import Draft.Core.WordTables.B1Answers14
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 2 through 3 in paired-path block 14.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval14_64 :
    CheckedRows.interval 1 profiles answers14 14 64 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_72 :
    CheckedRows.interval 1 profiles answers14 14 72 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_80 :
    CheckedRows.interval 1 profiles answers14 14 80 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_88 :
    CheckedRows.interval 1 profiles answers14 14 88 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_96 :
    CheckedRows.interval 1 profiles answers14 14 96 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_104 :
    CheckedRows.interval 1 profiles answers14 14 104 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_112 :
    CheckedRows.interval 1 profiles answers14 14 112 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_120 :
    CheckedRows.interval 1 profiles answers14 14 120 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page14_2 (i : Fin 2) :
    CheckedRows.block 1 profiles answers14 14 (⟨2 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval14_64, interval14_72, interval14_80, interval14_88, interval14_96, interval14_104, interval14_112, interval14_120]

end Seven.TwoOpen.B1
