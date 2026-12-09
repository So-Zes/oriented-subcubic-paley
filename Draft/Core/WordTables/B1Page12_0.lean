module

public import Draft.Core.WordTables.B1Answers12
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 0 through 1 in paired-path block 12.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval12_0 :
    CheckedRows.interval 1 profiles answers12 12 0 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_8 :
    CheckedRows.interval 1 profiles answers12 12 8 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_16 :
    CheckedRows.interval 1 profiles answers12 12 16 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_24 :
    CheckedRows.interval 1 profiles answers12 12 24 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_32 :
    CheckedRows.interval 1 profiles answers12 12 32 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_40 :
    CheckedRows.interval 1 profiles answers12 12 40 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_48 :
    CheckedRows.interval 1 profiles answers12 12 48 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_56 :
    CheckedRows.interval 1 profiles answers12 12 56 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page12_0 (i : Fin 2) :
    CheckedRows.block 1 profiles answers12 12 (⟨0 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval12_0, interval12_8, interval12_16, interval12_24, interval12_32, interval12_40, interval12_48, interval12_56]

end Seven.TwoOpen.B1
