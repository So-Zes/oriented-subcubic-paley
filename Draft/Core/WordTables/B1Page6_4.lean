module

public import Draft.Core.WordTables.B1Answers6
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 4 through 6 in paired-path block 6.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval6_128 :
    CheckedRows.interval 1 profiles answers6 6 128 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_136 :
    CheckedRows.interval 1 profiles answers6 6 136 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_144 :
    CheckedRows.interval 1 profiles answers6 6 144 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_152 :
    CheckedRows.interval 1 profiles answers6 6 152 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_160 :
    CheckedRows.interval 1 profiles answers6 6 160 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_168 :
    CheckedRows.interval 1 profiles answers6 6 168 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_176 :
    CheckedRows.interval 1 profiles answers6 6 176 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_184 :
    CheckedRows.interval 1 profiles answers6 6 184 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_192 :
    CheckedRows.interval 1 profiles answers6 6 192 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_200 :
    CheckedRows.interval 1 profiles answers6 6 200 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_208 :
    CheckedRows.interval 1 profiles answers6 6 208 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval6_216 :
    CheckedRows.interval 1 profiles answers6 6 216 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page6_4 (i : Fin 3) :
    CheckedRows.block 1 profiles answers6 6 (⟨4 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval6_128, interval6_136, interval6_144, interval6_152, interval6_160, interval6_168, interval6_176, interval6_184, interval6_192, interval6_200, interval6_208, interval6_216]

end Seven.TwoOpen.B1
