module

public import Draft.Core.WordTables.B1Answers9
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 4 through 6 in paired-path block 9.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval9_128 :
    CheckedRows.interval 1 profiles answers9 9 128 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval9_136 :
    CheckedRows.interval 1 profiles answers9 9 136 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval9_144 :
    CheckedRows.interval 1 profiles answers9 9 144 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval9_152 :
    CheckedRows.interval 1 profiles answers9 9 152 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval9_160 :
    CheckedRows.interval 1 profiles answers9 9 160 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval9_168 :
    CheckedRows.interval 1 profiles answers9 9 168 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval9_176 :
    CheckedRows.interval 1 profiles answers9 9 176 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval9_184 :
    CheckedRows.interval 1 profiles answers9 9 184 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval9_192 :
    CheckedRows.interval 1 profiles answers9 9 192 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval9_200 :
    CheckedRows.interval 1 profiles answers9 9 200 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval9_208 :
    CheckedRows.interval 1 profiles answers9 9 208 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval9_216 :
    CheckedRows.interval 1 profiles answers9 9 216 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page9_4 (i : Fin 3) :
    CheckedRows.block 1 profiles answers9 9 (⟨4 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval9_128, interval9_136, interval9_144, interval9_152, interval9_160, interval9_168, interval9_176, interval9_184, interval9_192, interval9_200, interval9_208, interval9_216]

end Seven.TwoOpen.B1
