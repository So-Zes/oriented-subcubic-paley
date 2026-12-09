module

public import Draft.Core.WordTables.B1Answers19
public import Draft.Core.WordTables.B1Packets
public import Draft.Core.PairedRankIntervals

@[expose] public section

/-! The 32-state groups at ranks 4 through 6 in paired-path block 19.
Each eight-state interval is checked independently. -/

namespace Seven.TwoOpen.B1

private theorem interval19_128 :
    CheckedRows.interval 1 profiles answers19 19 128 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_136 :
    CheckedRows.interval 1 profiles answers19 19 136 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_144 :
    CheckedRows.interval 1 profiles answers19 19 144 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_152 :
    CheckedRows.interval 1 profiles answers19 19 152 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_160 :
    CheckedRows.interval 1 profiles answers19 19 160 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_168 :
    CheckedRows.interval 1 profiles answers19 19 168 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_176 :
    CheckedRows.interval 1 profiles answers19 19 176 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_184 :
    CheckedRows.interval 1 profiles answers19 19 184 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_192 :
    CheckedRows.interval 1 profiles answers19 19 192 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_200 :
    CheckedRows.interval 1 profiles answers19 19 200 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_208 :
    CheckedRows.interval 1 profiles answers19 19 208 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

private theorem interval19_216 :
    CheckedRows.interval 1 profiles answers19 19 216 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

theorem page19_4 (i : Fin 3) :
    CheckedRows.block 1 profiles answers19 19 (⟨4 + i.val, by omega⟩ : Fin 7) = true := by
  apply CheckedRows.block_of_intervals
  intro q
  fin_cases i <;> fin_cases q
  exacts [interval19_128, interval19_136, interval19_144, interval19_152, interval19_160, interval19_168, interval19_176, interval19_184, interval19_192, interval19_200, interval19_208, interval19_216]

end Seven.TwoOpen.B1
