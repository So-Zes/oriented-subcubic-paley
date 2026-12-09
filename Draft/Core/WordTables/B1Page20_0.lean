module

public import Draft.Core.WordTables.B1Answers20
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 0 through 1 in paired-path block 20.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval20_0 :
    CheckedRows.interval 1 profiles answers20 20 0 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_8 :
    CheckedRows.interval 1 profiles answers20 20 8 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_16 :
    CheckedRows.interval 1 profiles answers20 20 16 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_24 :
    CheckedRows.interval 1 profiles answers20 20 24 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_32 :
    CheckedRows.interval 1 profiles answers20 20 32 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_40 :
    CheckedRows.interval 1 profiles answers20 20 40 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_48 :
    CheckedRows.interval 1 profiles answers20 20 48 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_56 :
    CheckedRows.interval 1 profiles answers20 20 56 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page20_0 (i : Fin 2) :
    CheckedRows.block 1 profiles answers20 20 (⟨0 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval20_0, interval20_8, interval20_16, interval20_24, interval20_32, interval20_40, interval20_48, interval20_56]

end Seven.TwoOpen.B1
