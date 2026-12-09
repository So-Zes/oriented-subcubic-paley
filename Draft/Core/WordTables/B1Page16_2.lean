module

public import Draft.Core.WordTables.B1Answers16
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 2 through 3 in paired-path block 16.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval16_64 :
    CheckedRows.interval 1 profiles answers16 16 64 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_72 :
    CheckedRows.interval 1 profiles answers16 16 72 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_80 :
    CheckedRows.interval 1 profiles answers16 16 80 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_88 :
    CheckedRows.interval 1 profiles answers16 16 88 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_96 :
    CheckedRows.interval 1 profiles answers16 16 96 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_104 :
    CheckedRows.interval 1 profiles answers16 16 104 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_112 :
    CheckedRows.interval 1 profiles answers16 16 112 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_120 :
    CheckedRows.interval 1 profiles answers16 16 120 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page16_2 (i : Fin 2) :
    CheckedRows.block 1 profiles answers16 16 (⟨2 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval16_64, interval16_72, interval16_80, interval16_88, interval16_96, interval16_104, interval16_112, interval16_120]

end Seven.TwoOpen.B1
