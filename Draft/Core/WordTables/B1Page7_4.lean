module

public import Draft.Core.WordTables.B1Answers7
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 4 through 6 in paired-path block 7.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval7_128 :
    CheckedRows.interval 1 profiles answers7 7 128 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_136 :
    CheckedRows.interval 1 profiles answers7 7 136 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_144 :
    CheckedRows.interval 1 profiles answers7 7 144 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_152 :
    CheckedRows.interval 1 profiles answers7 7 152 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_160 :
    CheckedRows.interval 1 profiles answers7 7 160 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_168 :
    CheckedRows.interval 1 profiles answers7 7 168 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_176 :
    CheckedRows.interval 1 profiles answers7 7 176 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_184 :
    CheckedRows.interval 1 profiles answers7 7 184 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_192 :
    CheckedRows.interval 1 profiles answers7 7 192 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_200 :
    CheckedRows.interval 1 profiles answers7 7 200 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_208 :
    CheckedRows.interval 1 profiles answers7 7 208 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval7_216 :
    CheckedRows.interval 1 profiles answers7 7 216 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page7_4 (i : Fin 3) :
    CheckedRows.block 1 profiles answers7 7 (⟨4 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval7_128, interval7_136, interval7_144, interval7_152, interval7_160, interval7_168, interval7_176, interval7_184, interval7_192, interval7_200, interval7_208, interval7_216]

end Seven.TwoOpen.B1
