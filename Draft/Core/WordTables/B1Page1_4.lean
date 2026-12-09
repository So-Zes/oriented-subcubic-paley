module

public import Draft.Core.WordTables.B1Answers1
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 4 through 6 in paired-path block 1.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval1_128 :
    CheckedRows.interval 1 profiles answers1 1 128 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_136 :
    CheckedRows.interval 1 profiles answers1 1 136 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_144 :
    CheckedRows.interval 1 profiles answers1 1 144 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_152 :
    CheckedRows.interval 1 profiles answers1 1 152 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_160 :
    CheckedRows.interval 1 profiles answers1 1 160 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_168 :
    CheckedRows.interval 1 profiles answers1 1 168 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_176 :
    CheckedRows.interval 1 profiles answers1 1 176 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_184 :
    CheckedRows.interval 1 profiles answers1 1 184 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_192 :
    CheckedRows.interval 1 profiles answers1 1 192 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_200 :
    CheckedRows.interval 1 profiles answers1 1 200 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_208 :
    CheckedRows.interval 1 profiles answers1 1 208 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval1_216 :
    CheckedRows.interval 1 profiles answers1 1 216 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page1_4 (i : Fin 3) :
    CheckedRows.block 1 profiles answers1 1 (⟨4 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval1_128, interval1_136, interval1_144, interval1_152, interval1_160, interval1_168, interval1_176, interval1_184, interval1_192, interval1_200, interval1_208, interval1_216]

end Seven.TwoOpen.B1
