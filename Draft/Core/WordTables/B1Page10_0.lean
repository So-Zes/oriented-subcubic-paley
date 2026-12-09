module

public import Draft.Core.WordTables.B1Answers10
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 0 through 1 in paired-path block 10.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval10_0 :
    CheckedRows.interval 1 profiles answers10 10 0 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_8 :
    CheckedRows.interval 1 profiles answers10 10 8 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_16 :
    CheckedRows.interval 1 profiles answers10 10 16 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_24 :
    CheckedRows.interval 1 profiles answers10 10 24 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_32 :
    CheckedRows.interval 1 profiles answers10 10 32 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_40 :
    CheckedRows.interval 1 profiles answers10 10 40 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_48 :
    CheckedRows.interval 1 profiles answers10 10 48 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_56 :
    CheckedRows.interval 1 profiles answers10 10 56 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page10_0 (i : Fin 2) :
    CheckedRows.block 1 profiles answers10 10 (⟨0 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval10_0, interval10_8, interval10_16, interval10_24, interval10_32, interval10_40, interval10_48, interval10_56]

end Seven.TwoOpen.B1
