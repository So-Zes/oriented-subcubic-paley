module

public import Draft.Core.WordTables.B1Answers10
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 4 through 6 in paired-path block 10.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval10_128 :
    CheckedRows.interval 1 profiles answers10 10 128 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_136 :
    CheckedRows.interval 1 profiles answers10 10 136 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_144 :
    CheckedRows.interval 1 profiles answers10 10 144 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_152 :
    CheckedRows.interval 1 profiles answers10 10 152 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_160 :
    CheckedRows.interval 1 profiles answers10 10 160 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_168 :
    CheckedRows.interval 1 profiles answers10 10 168 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_176 :
    CheckedRows.interval 1 profiles answers10 10 176 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_184 :
    CheckedRows.interval 1 profiles answers10 10 184 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_192 :
    CheckedRows.interval 1 profiles answers10 10 192 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_200 :
    CheckedRows.interval 1 profiles answers10 10 200 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_208 :
    CheckedRows.interval 1 profiles answers10 10 208 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval10_216 :
    CheckedRows.interval 1 profiles answers10 10 216 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page10_4 (i : Fin 3) :
    CheckedRows.block 1 profiles answers10 10 (⟨4 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval10_128, interval10_136, interval10_144, interval10_152, interval10_160, interval10_168, interval10_176, interval10_184, interval10_192, interval10_200, interval10_208, interval10_216]

end Seven.TwoOpen.B1
