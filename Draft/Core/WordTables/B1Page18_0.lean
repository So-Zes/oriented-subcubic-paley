module

public import Draft.Core.WordTables.B1Answers18
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 0 through 1 in paired-path block 18.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval18_0 :
    CheckedRows.interval 1 profiles answers18 18 0 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_8 :
    CheckedRows.interval 1 profiles answers18 18 8 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_16 :
    CheckedRows.interval 1 profiles answers18 18 16 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_24 :
    CheckedRows.interval 1 profiles answers18 18 24 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_32 :
    CheckedRows.interval 1 profiles answers18 18 32 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_40 :
    CheckedRows.interval 1 profiles answers18 18 40 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_48 :
    CheckedRows.interval 1 profiles answers18 18 48 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_56 :
    CheckedRows.interval 1 profiles answers18 18 56 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page18_0 (i : Fin 2) :
    CheckedRows.block 1 profiles answers18 18 (⟨0 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval18_0, interval18_8, interval18_16, interval18_24, interval18_32, interval18_40, interval18_48, interval18_56]

end Seven.TwoOpen.B1
