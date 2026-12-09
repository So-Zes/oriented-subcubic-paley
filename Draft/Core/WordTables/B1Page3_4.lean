module

public import Draft.Core.WordTables.B1Answers3
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 4 through 6 in paired-path block 3.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval3_128 :
    CheckedRows.interval 1 profiles answers3 3 128 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_136 :
    CheckedRows.interval 1 profiles answers3 3 136 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_144 :
    CheckedRows.interval 1 profiles answers3 3 144 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_152 :
    CheckedRows.interval 1 profiles answers3 3 152 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_160 :
    CheckedRows.interval 1 profiles answers3 3 160 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_168 :
    CheckedRows.interval 1 profiles answers3 3 168 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_176 :
    CheckedRows.interval 1 profiles answers3 3 176 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_184 :
    CheckedRows.interval 1 profiles answers3 3 184 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_192 :
    CheckedRows.interval 1 profiles answers3 3 192 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_200 :
    CheckedRows.interval 1 profiles answers3 3 200 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_208 :
    CheckedRows.interval 1 profiles answers3 3 208 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval3_216 :
    CheckedRows.interval 1 profiles answers3 3 216 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page3_4 (i : Fin 3) :
    CheckedRows.block 1 profiles answers3 3 (⟨4 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval3_128, interval3_136, interval3_144, interval3_152, interval3_160, interval3_168, interval3_176, interval3_184, interval3_192, interval3_200, interval3_208, interval3_216]

end Seven.TwoOpen.B1
