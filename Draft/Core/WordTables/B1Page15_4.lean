module

public import Draft.Core.WordTables.B1Answers15
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 4 through 6 in paired-path block 15.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval15_128 :
    CheckedRows.interval 1 profiles answers15 15 128 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_136 :
    CheckedRows.interval 1 profiles answers15 15 136 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_144 :
    CheckedRows.interval 1 profiles answers15 15 144 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_152 :
    CheckedRows.interval 1 profiles answers15 15 152 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_160 :
    CheckedRows.interval 1 profiles answers15 15 160 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_168 :
    CheckedRows.interval 1 profiles answers15 15 168 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_176 :
    CheckedRows.interval 1 profiles answers15 15 176 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_184 :
    CheckedRows.interval 1 profiles answers15 15 184 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_192 :
    CheckedRows.interval 1 profiles answers15 15 192 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_200 :
    CheckedRows.interval 1 profiles answers15 15 200 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_208 :
    CheckedRows.interval 1 profiles answers15 15 208 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval15_216 :
    CheckedRows.interval 1 profiles answers15 15 216 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page15_4 (i : Fin 3) :
    CheckedRows.block 1 profiles answers15 15 (⟨4 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval15_128, interval15_136, interval15_144, interval15_152, interval15_160, interval15_168, interval15_176, interval15_184, interval15_192, interval15_200, interval15_208, interval15_216]

end Seven.TwoOpen.B1
