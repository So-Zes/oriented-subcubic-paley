module

public import Draft.Core.WordTables.B1Answers13
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 4 through 6 in paired-path block 13.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval13_128 :
    CheckedRows.interval 1 profiles answers13 13 128 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_136 :
    CheckedRows.interval 1 profiles answers13 13 136 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_144 :
    CheckedRows.interval 1 profiles answers13 13 144 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_152 :
    CheckedRows.interval 1 profiles answers13 13 152 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_160 :
    CheckedRows.interval 1 profiles answers13 13 160 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_168 :
    CheckedRows.interval 1 profiles answers13 13 168 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_176 :
    CheckedRows.interval 1 profiles answers13 13 176 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_184 :
    CheckedRows.interval 1 profiles answers13 13 184 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_192 :
    CheckedRows.interval 1 profiles answers13 13 192 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_200 :
    CheckedRows.interval 1 profiles answers13 13 200 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_208 :
    CheckedRows.interval 1 profiles answers13 13 208 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval13_216 :
    CheckedRows.interval 1 profiles answers13 13 216 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page13_4 (i : Fin 3) :
    CheckedRows.block 1 profiles answers13 13 (⟨4 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval13_128, interval13_136, interval13_144, interval13_152, interval13_160, interval13_168, interval13_176, interval13_184, interval13_192, interval13_200, interval13_208, interval13_216]

end Seven.TwoOpen.B1
