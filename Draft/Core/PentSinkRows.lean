module

public import Draft.Core.OppositeCover

@[expose] public section

/-! Kernel-checked local colour sets and exterior requests for §11. -/

namespace Seven.OppositeMarks

open CleanWindow AlternatingPath

set_option maxRecDepth 16000

theorem pentSinkInIn_local : LookupCorrect (.pent false false false) := by
  unfold LookupCorrect
  decide +kernel

theorem pentSinkInIn_sink : RowCorrect (.pent false false false) .sink := by
  unfold RowCorrect
  decide +kernel

theorem pentSinkInOut_local : LookupCorrect (.pent false false true) := by
  unfold LookupCorrect
  decide +kernel

theorem pentSinkInOut_sink : RowCorrect (.pent false false true) .sink := by
  unfold RowCorrect
  decide +kernel

theorem pentSinkOutIn_local : LookupCorrect (.pent false true false) := by
  unfold LookupCorrect
  decide +kernel

theorem pentSinkOutIn_sink : RowCorrect (.pent false true false) .sink := by
  unfold RowCorrect
  decide +kernel

theorem pentSinkOutOut_local : LookupCorrect (.pent false true true) := by
  unfold LookupCorrect
  decide +kernel

theorem pentSinkOutOut_sink : RowCorrect (.pent false true true) .sink := by
  unfold RowCorrect
  decide +kernel

end Seven.OppositeMarks
