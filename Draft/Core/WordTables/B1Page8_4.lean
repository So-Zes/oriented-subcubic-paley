module

public import Draft.Core.WordTables.B1Answers8
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 4 through 6 in paired-path block 8.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval8_128 :
    CheckedRows.interval 1 profiles answers8 8 128 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval8_136 :
    CheckedRows.interval 1 profiles answers8 8 136 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval8_144 :
    CheckedRows.interval 1 profiles answers8 8 144 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval8_152 :
    CheckedRows.interval 1 profiles answers8 8 152 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval8_160 :
    CheckedRows.interval 1 profiles answers8 8 160 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval8_168 :
    CheckedRows.interval 1 profiles answers8 8 168 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval8_176 :
    CheckedRows.interval 1 profiles answers8 8 176 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval8_184 :
    CheckedRows.interval 1 profiles answers8 8 184 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval8_192 :
    CheckedRows.interval 1 profiles answers8 8 192 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval8_200 :
    CheckedRows.interval 1 profiles answers8 8 200 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval8_208 :
    CheckedRows.interval 1 profiles answers8 8 208 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval8_216 :
    CheckedRows.interval 1 profiles answers8 8 216 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page8_4 (i : Fin 3) :
    CheckedRows.block 1 profiles answers8 8 (⟨4 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval8_128, interval8_136, interval8_144, interval8_152, interval8_160, interval8_168, interval8_176, interval8_184, interval8_192, interval8_200, interval8_208, interval8_216]

end Seven.TwoOpen.B1
