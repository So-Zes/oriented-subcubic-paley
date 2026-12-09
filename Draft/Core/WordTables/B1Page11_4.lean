module

public import Draft.Core.WordTables.B1Answers11
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 4 through 6 in paired-path block 11.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval11_128 :
    CheckedRows.interval 1 profiles answers11 11 128 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_136 :
    CheckedRows.interval 1 profiles answers11 11 136 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_144 :
    CheckedRows.interval 1 profiles answers11 11 144 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_152 :
    CheckedRows.interval 1 profiles answers11 11 152 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_160 :
    CheckedRows.interval 1 profiles answers11 11 160 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_168 :
    CheckedRows.interval 1 profiles answers11 11 168 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_176 :
    CheckedRows.interval 1 profiles answers11 11 176 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_184 :
    CheckedRows.interval 1 profiles answers11 11 184 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_192 :
    CheckedRows.interval 1 profiles answers11 11 192 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_200 :
    CheckedRows.interval 1 profiles answers11 11 200 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_208 :
    CheckedRows.interval 1 profiles answers11 11 208 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval11_216 :
    CheckedRows.interval 1 profiles answers11 11 216 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page11_4 (i : Fin 3) :
    CheckedRows.block 1 profiles answers11 11 (⟨4 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval11_128, interval11_136, interval11_144, interval11_152, interval11_160, interval11_168, interval11_176, interval11_184, interval11_192, interval11_200, interval11_208, interval11_216]

end Seven.TwoOpen.B1
