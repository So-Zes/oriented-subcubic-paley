module

public import Draft.Core.WordTables.B1Answers14
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 4 through 6 in paired-path block 14.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval14_128 :
    CheckedRows.interval 1 profiles answers14 14 128 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_136 :
    CheckedRows.interval 1 profiles answers14 14 136 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_144 :
    CheckedRows.interval 1 profiles answers14 14 144 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_152 :
    CheckedRows.interval 1 profiles answers14 14 152 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_160 :
    CheckedRows.interval 1 profiles answers14 14 160 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_168 :
    CheckedRows.interval 1 profiles answers14 14 168 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_176 :
    CheckedRows.interval 1 profiles answers14 14 176 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_184 :
    CheckedRows.interval 1 profiles answers14 14 184 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_192 :
    CheckedRows.interval 1 profiles answers14 14 192 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_200 :
    CheckedRows.interval 1 profiles answers14 14 200 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_208 :
    CheckedRows.interval 1 profiles answers14 14 208 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval14_216 :
    CheckedRows.interval 1 profiles answers14 14 216 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page14_4 (i : Fin 3) :
    CheckedRows.block 1 profiles answers14 14 (⟨4 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval14_128, interval14_136, interval14_144, interval14_152, interval14_160, interval14_168, interval14_176, interval14_184, interval14_192, interval14_200, interval14_208, interval14_216]

end Seven.TwoOpen.B1
