module

public import Draft.Core.WordTables.B1Answers18
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 4 through 6 in paired-path block 18.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval18_128 :
    CheckedRows.interval 1 profiles answers18 18 128 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_136 :
    CheckedRows.interval 1 profiles answers18 18 136 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_144 :
    CheckedRows.interval 1 profiles answers18 18 144 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_152 :
    CheckedRows.interval 1 profiles answers18 18 152 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_160 :
    CheckedRows.interval 1 profiles answers18 18 160 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_168 :
    CheckedRows.interval 1 profiles answers18 18 168 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_176 :
    CheckedRows.interval 1 profiles answers18 18 176 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_184 :
    CheckedRows.interval 1 profiles answers18 18 184 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_192 :
    CheckedRows.interval 1 profiles answers18 18 192 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_200 :
    CheckedRows.interval 1 profiles answers18 18 200 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_208 :
    CheckedRows.interval 1 profiles answers18 18 208 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval18_216 :
    CheckedRows.interval 1 profiles answers18 18 216 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page18_4 (i : Fin 3) :
    CheckedRows.block 1 profiles answers18 18 (⟨4 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval18_128, interval18_136, interval18_144, interval18_152, interval18_160, interval18_168, interval18_176, interval18_184, interval18_192, interval18_200, interval18_208, interval18_216]

end Seven.TwoOpen.B1
