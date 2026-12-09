module

public import Draft.Core.WordTables.B1Answers19
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 0 through 1 in paired-path block 19.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval19_0 :
    CheckedRows.interval 1 profiles answers19 19 0 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_8 :
    CheckedRows.interval 1 profiles answers19 19 8 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_16 :
    CheckedRows.interval 1 profiles answers19 19 16 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_24 :
    CheckedRows.interval 1 profiles answers19 19 24 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_32 :
    CheckedRows.interval 1 profiles answers19 19 32 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_40 :
    CheckedRows.interval 1 profiles answers19 19 40 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_48 :
    CheckedRows.interval 1 profiles answers19 19 48 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_56 :
    CheckedRows.interval 1 profiles answers19 19 56 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page19_0 (i : Fin 2) :
    CheckedRows.block 1 profiles answers19 19 (⟨0 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval19_0, interval19_8, interval19_16, interval19_24, interval19_32, interval19_40, interval19_48, interval19_56]

end Seven.TwoOpen.B1
