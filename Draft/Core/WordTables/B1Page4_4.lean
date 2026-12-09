module

public import Draft.Core.WordTables.B1Answers4
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 4 through 6 in paired-path block 4.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval4_128 :
    CheckedRows.interval 1 profiles answers4 4 128 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_136 :
    CheckedRows.interval 1 profiles answers4 4 136 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_144 :
    CheckedRows.interval 1 profiles answers4 4 144 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_152 :
    CheckedRows.interval 1 profiles answers4 4 152 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_160 :
    CheckedRows.interval 1 profiles answers4 4 160 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_168 :
    CheckedRows.interval 1 profiles answers4 4 168 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_176 :
    CheckedRows.interval 1 profiles answers4 4 176 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_184 :
    CheckedRows.interval 1 profiles answers4 4 184 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_192 :
    CheckedRows.interval 1 profiles answers4 4 192 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_200 :
    CheckedRows.interval 1 profiles answers4 4 200 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_208 :
    CheckedRows.interval 1 profiles answers4 4 208 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval4_216 :
    CheckedRows.interval 1 profiles answers4 4 216 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page4_4 (i : Fin 3) :
    CheckedRows.block 1 profiles answers4 4 (⟨4 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval4_128, interval4_136, interval4_144, interval4_152, interval4_160, interval4_168, interval4_176, interval4_184, interval4_192, interval4_200, interval4_208, interval4_216]

end Seven.TwoOpen.B1
