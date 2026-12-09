module

public import Draft.Core.WordTables.B1Answers17
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 4 through 6 in paired-path block 17.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval17_128 :
    CheckedRows.interval 1 profiles answers17 17 128 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_136 :
    CheckedRows.interval 1 profiles answers17 17 136 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_144 :
    CheckedRows.interval 1 profiles answers17 17 144 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_152 :
    CheckedRows.interval 1 profiles answers17 17 152 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_160 :
    CheckedRows.interval 1 profiles answers17 17 160 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_168 :
    CheckedRows.interval 1 profiles answers17 17 168 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_176 :
    CheckedRows.interval 1 profiles answers17 17 176 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_184 :
    CheckedRows.interval 1 profiles answers17 17 184 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_192 :
    CheckedRows.interval 1 profiles answers17 17 192 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_200 :
    CheckedRows.interval 1 profiles answers17 17 200 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_208 :
    CheckedRows.interval 1 profiles answers17 17 208 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval17_216 :
    CheckedRows.interval 1 profiles answers17 17 216 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page17_4 (i : Fin 3) :
    CheckedRows.block 1 profiles answers17 17 (⟨4 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval17_128, interval17_136, interval17_144, interval17_152, interval17_160, interval17_168, interval17_176, interval17_184, interval17_192, interval17_200, interval17_208, interval17_216]

end Seven.TwoOpen.B1
