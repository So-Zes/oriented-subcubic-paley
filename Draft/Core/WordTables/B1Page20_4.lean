module

public import Draft.Core.WordTables.B1Answers20
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 4 through 6 in paired-path block 20.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval20_128 :
    CheckedRows.interval 1 profiles answers20 20 128 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_136 :
    CheckedRows.interval 1 profiles answers20 20 136 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_144 :
    CheckedRows.interval 1 profiles answers20 20 144 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_152 :
    CheckedRows.interval 1 profiles answers20 20 152 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_160 :
    CheckedRows.interval 1 profiles answers20 20 160 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_168 :
    CheckedRows.interval 1 profiles answers20 20 168 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_176 :
    CheckedRows.interval 1 profiles answers20 20 176 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_184 :
    CheckedRows.interval 1 profiles answers20 20 184 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_192 :
    CheckedRows.interval 1 profiles answers20 20 192 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_200 :
    CheckedRows.interval 1 profiles answers20 20 200 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_208 :
    CheckedRows.interval 1 profiles answers20 20 208 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval20_216 :
    CheckedRows.interval 1 profiles answers20 20 216 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page20_4 (i : Fin 3) :
    CheckedRows.block 1 profiles answers20 20 (⟨4 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval20_128, interval20_136, interval20_144, interval20_152, interval20_160, interval20_168, interval20_176, interval20_184, interval20_192, interval20_200, interval20_208, interval20_216]

end Seven.TwoOpen.B1
