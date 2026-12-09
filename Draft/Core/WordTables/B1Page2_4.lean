module

public import Draft.Core.WordTables.B1Answers2
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 4 through 6 in paired-path block 2.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval2_128 :
    CheckedRows.interval 1 profiles answers2 2 128 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_136 :
    CheckedRows.interval 1 profiles answers2 2 136 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_144 :
    CheckedRows.interval 1 profiles answers2 2 144 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_152 :
    CheckedRows.interval 1 profiles answers2 2 152 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_160 :
    CheckedRows.interval 1 profiles answers2 2 160 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_168 :
    CheckedRows.interval 1 profiles answers2 2 168 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_176 :
    CheckedRows.interval 1 profiles answers2 2 176 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_184 :
    CheckedRows.interval 1 profiles answers2 2 184 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_192 :
    CheckedRows.interval 1 profiles answers2 2 192 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_200 :
    CheckedRows.interval 1 profiles answers2 2 200 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_208 :
    CheckedRows.interval 1 profiles answers2 2 208 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval2_216 :
    CheckedRows.interval 1 profiles answers2 2 216 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page2_4 (i : Fin 3) :
    CheckedRows.block 1 profiles answers2 2 (⟨4 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval2_128, interval2_136, interval2_144, interval2_152, interval2_160, interval2_168, interval2_176, interval2_184, interval2_192, interval2_200, interval2_208, interval2_216]

end Seven.TwoOpen.B1
