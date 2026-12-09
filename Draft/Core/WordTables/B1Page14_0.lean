module

public import Draft.Core.WordTables.B1Answers14
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 0 through 1 in paired-path block 14.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval14_0 :
    CheckedRows.interval 1 profiles answers14 14 0 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_8 :
    CheckedRows.interval 1 profiles answers14 14 8 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_16 :
    CheckedRows.interval 1 profiles answers14 14 16 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_24 :
    CheckedRows.interval 1 profiles answers14 14 24 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_32 :
    CheckedRows.interval 1 profiles answers14 14 32 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_40 :
    CheckedRows.interval 1 profiles answers14 14 40 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_48 :
    CheckedRows.interval 1 profiles answers14 14 48 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_56 :
    CheckedRows.interval 1 profiles answers14 14 56 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page14_0 (i : Fin 2) :
    CheckedRows.block 1 profiles answers14 14 (⟨0 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval14_0, interval14_8, interval14_16, interval14_24, interval14_32, interval14_40, interval14_48, interval14_56]

end Seven.TwoOpen.B1
