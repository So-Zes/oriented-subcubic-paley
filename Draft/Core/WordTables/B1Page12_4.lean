module

public import Draft.Core.WordTables.B1Answers12
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 4 through 6 in paired-path block 12.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval12_128 :
    CheckedRows.interval 1 profiles answers12 12 128 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_136 :
    CheckedRows.interval 1 profiles answers12 12 136 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_144 :
    CheckedRows.interval 1 profiles answers12 12 144 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_152 :
    CheckedRows.interval 1 profiles answers12 12 152 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_160 :
    CheckedRows.interval 1 profiles answers12 12 160 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_168 :
    CheckedRows.interval 1 profiles answers12 12 168 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_176 :
    CheckedRows.interval 1 profiles answers12 12 176 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_184 :
    CheckedRows.interval 1 profiles answers12 12 184 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_192 :
    CheckedRows.interval 1 profiles answers12 12 192 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_200 :
    CheckedRows.interval 1 profiles answers12 12 200 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_208 :
    CheckedRows.interval 1 profiles answers12 12 208 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval12_216 :
    CheckedRows.interval 1 profiles answers12 12 216 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page12_4 (i : Fin 3) :
    CheckedRows.block 1 profiles answers12 12 (⟨4 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval12_128, interval12_136, interval12_144, interval12_152, interval12_160, interval12_168, interval12_176, interval12_184, interval12_192, interval12_200, interval12_208, interval12_216]

end Seven.TwoOpen.B1
