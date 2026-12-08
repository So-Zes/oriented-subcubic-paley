import Draft.Core.WordTables.B1Answers0
import Draft.Core.WordTables.B1Packets
import Draft.Core.PairedRankIntervals

/-! The first eight physical states of the two-open-run bank at origin one. -/

namespace Seven.TwoOpen.B1

theorem first_interval : CheckedRows.interval 1 profiles answers 0 0 8 = true := by
  simp only [CheckedRows.interval, CheckedRows.row, Packets.entry]
  decide +kernel

end Seven.TwoOpen.B1
