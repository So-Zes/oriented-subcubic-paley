module

public import Draft.Core.WordTables.B1Answers11
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 0 through 1 in paired-path block 11.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval11_0 :
    CheckedRows.interval 1 profiles answers11 11 0 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_8 :
    CheckedRows.interval 1 profiles answers11 11 8 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_16 :
    CheckedRows.interval 1 profiles answers11 11 16 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_24 :
    CheckedRows.interval 1 profiles answers11 11 24 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_32 :
    CheckedRows.interval 1 profiles answers11 11 32 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_40 :
    CheckedRows.interval 1 profiles answers11 11 40 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_48 :
    CheckedRows.interval 1 profiles answers11 11 48 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_56 :
    CheckedRows.interval 1 profiles answers11 11 56 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page11_0 (i : Fin 2) :
    CheckedRows.block 1 profiles answers11 11 (⟨0 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval11_0, interval11_8, interval11_16, interval11_24, interval11_32, interval11_40, interval11_48, interval11_56]

end Seven.TwoOpen.B1
