module

public import Draft.Core.WordTables.B1Answers16
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 4 through 6 in paired-path block 16.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval16_128 :
    CheckedRows.interval 1 profiles answers16 16 128 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_136 :
    CheckedRows.interval 1 profiles answers16 16 136 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_144 :
    CheckedRows.interval 1 profiles answers16 16 144 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_152 :
    CheckedRows.interval 1 profiles answers16 16 152 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_160 :
    CheckedRows.interval 1 profiles answers16 16 160 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_168 :
    CheckedRows.interval 1 profiles answers16 16 168 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_176 :
    CheckedRows.interval 1 profiles answers16 16 176 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_184 :
    CheckedRows.interval 1 profiles answers16 16 184 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_192 :
    CheckedRows.interval 1 profiles answers16 16 192 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_200 :
    CheckedRows.interval 1 profiles answers16 16 200 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_208 :
    CheckedRows.interval 1 profiles answers16 16 208 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval16_216 :
    CheckedRows.interval 1 profiles answers16 16 216 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page16_4 (i : Fin 3) :
    CheckedRows.block 1 profiles answers16 16 (⟨4 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval16_128, interval16_136, interval16_144, interval16_152, interval16_160, interval16_168, interval16_176, interval16_184, interval16_192, interval16_200, interval16_208, interval16_216]

end Seven.TwoOpen.B1
