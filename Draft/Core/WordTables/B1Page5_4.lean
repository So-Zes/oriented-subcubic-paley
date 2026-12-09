module

public import Draft.Core.WordTables.B1Answers5
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 4 through 6 in paired-path block 5.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval5_128 :
    CheckedRows.interval 1 profiles answers5 5 128 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_136 :
    CheckedRows.interval 1 profiles answers5 5 136 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_144 :
    CheckedRows.interval 1 profiles answers5 5 144 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_152 :
    CheckedRows.interval 1 profiles answers5 5 152 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_160 :
    CheckedRows.interval 1 profiles answers5 5 160 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_168 :
    CheckedRows.interval 1 profiles answers5 5 168 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_176 :
    CheckedRows.interval 1 profiles answers5 5 176 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_184 :
    CheckedRows.interval 1 profiles answers5 5 184 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_192 :
    CheckedRows.interval 1 profiles answers5 5 192 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_200 :
    CheckedRows.interval 1 profiles answers5 5 200 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_208 :
    CheckedRows.interval 1 profiles answers5 5 208 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval5_216 :
    CheckedRows.interval 1 profiles answers5 5 216 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page5_4 (i : Fin 3) :
    CheckedRows.block 1 profiles answers5 5 (⟨4 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval5_128, interval5_136, interval5_144, interval5_152, interval5_160, interval5_168, interval5_176, interval5_184, interval5_192, interval5_200, interval5_208, interval5_216]

end Seven.TwoOpen.B1
