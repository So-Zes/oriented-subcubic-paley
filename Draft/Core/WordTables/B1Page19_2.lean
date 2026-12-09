module

public import Draft.Core.WordTables.B1Answers19
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 2 through 3 in paired-path block 19.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval19_64 :
    CheckedRows.interval 1 profiles answers19 19 64 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_72 :
    CheckedRows.interval 1 profiles answers19 19 72 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_80 :
    CheckedRows.interval 1 profiles answers19 19 80 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_88 :
    CheckedRows.interval 1 profiles answers19 19 88 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_96 :
    CheckedRows.interval 1 profiles answers19 19 96 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_104 :
    CheckedRows.interval 1 profiles answers19 19 104 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_112 :
    CheckedRows.interval 1 profiles answers19 19 112 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_120 :
    CheckedRows.interval 1 profiles answers19 19 120 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page19_2 (i : Fin 2) :
    CheckedRows.block 1 profiles answers19 19 (⟨2 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval19_64, interval19_72, interval19_80, interval19_88, interval19_96, interval19_104, interval19_112, interval19_120]

end Seven.TwoOpen.B1
