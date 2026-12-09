module

public import Draft.Core.WordTables.B1Answers0
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 4 through 6 in paired-path block 0.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval0_128 :
    CheckedRows.interval 1 profiles answers 0 128 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_136 :
    CheckedRows.interval 1 profiles answers 0 136 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_144 :
    CheckedRows.interval 1 profiles answers 0 144 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_152 :
    CheckedRows.interval 1 profiles answers 0 152 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_160 :
    CheckedRows.interval 1 profiles answers 0 160 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_168 :
    CheckedRows.interval 1 profiles answers 0 168 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_176 :
    CheckedRows.interval 1 profiles answers 0 176 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_184 :
    CheckedRows.interval 1 profiles answers 0 184 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_192 :
    CheckedRows.interval 1 profiles answers 0 192 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_200 :
    CheckedRows.interval 1 profiles answers 0 200 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_208 :
    CheckedRows.interval 1 profiles answers 0 208 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval0_216 :
    CheckedRows.interval 1 profiles answers 0 216 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page0_4 (i : Fin 3) :
    CheckedRows.block 1 profiles answers 0 (⟨4 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval0_128, interval0_136, interval0_144, interval0_152, interval0_160, interval0_168, interval0_176, interval0_184, interval0_192, interval0_200, interval0_208, interval0_216]

end Seven.TwoOpen.B1
