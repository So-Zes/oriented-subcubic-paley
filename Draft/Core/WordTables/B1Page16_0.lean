module

public import Draft.Core.WordTables.B1Answers16
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 0 through 1 in paired-path block 16.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval16_0 :
    CheckedRows.interval 1 profiles answers16 16 0 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_8 :
    CheckedRows.interval 1 profiles answers16 16 8 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_16 :
    CheckedRows.interval 1 profiles answers16 16 16 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_24 :
    CheckedRows.interval 1 profiles answers16 16 24 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_32 :
    CheckedRows.interval 1 profiles answers16 16 32 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_40 :
    CheckedRows.interval 1 profiles answers16 16 40 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_48 :
    CheckedRows.interval 1 profiles answers16 16 48 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_56 :
    CheckedRows.interval 1 profiles answers16 16 56 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page16_0 (i : Fin 2) :
    CheckedRows.block 1 profiles answers16 16 (⟨0 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval16_0, interval16_8, interval16_16, interval16_24, interval16_32, interval16_40, interval16_48, interval16_56]

end Seven.TwoOpen.B1
