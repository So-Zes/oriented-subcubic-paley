module

public import Draft.Core.WordTables.B1Answers10
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 2 through 3 in paired-path block 10.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval10_64 :
    CheckedRows.interval 1 profiles answers10 10 64 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_72 :
    CheckedRows.interval 1 profiles answers10 10 72 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_80 :
    CheckedRows.interval 1 profiles answers10 10 80 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_88 :
    CheckedRows.interval 1 profiles answers10 10 88 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_96 :
    CheckedRows.interval 1 profiles answers10 10 96 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_104 :
    CheckedRows.interval 1 profiles answers10 10 104 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_112 :
    CheckedRows.interval 1 profiles answers10 10 112 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_120 :
    CheckedRows.interval 1 profiles answers10 10 120 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page10_2 (i : Fin 2) :
    CheckedRows.block 1 profiles answers10 10 (⟨2 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval10_64, interval10_72, interval10_80, interval10_88, interval10_96, interval10_104, interval10_112, interval10_120]

end Seven.TwoOpen.B1
