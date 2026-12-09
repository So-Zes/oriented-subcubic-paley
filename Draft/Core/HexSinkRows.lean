module

public import Draft.Core.OppositeCover

@[expose] public section

/-! Kernel-checked local colour sets and exterior requests for §11. -/

namespace Seven.OppositeMarks

open CleanWindow AlternatingPath

set_option maxRecDepth 16000

theorem hexSinkInIn_local : LookupCorrect (.v1InIn) := by
  unfold LookupCorrect
  decide +kernel

theorem hexSinkInIn_sink : RowCorrect (.v1InIn) .sink := by
  unfold RowCorrect
  decide +kernel

theorem hexSinkInOut_local : LookupCorrect (.v1InOut) := by
  unfold LookupCorrect
  decide +kernel

theorem hexSinkInOut_sink : RowCorrect (.v1InOut) .sink := by
  unfold RowCorrect
  decide +kernel

theorem hexSinkOutIn_local : LookupCorrect (.v1OutIn) := by
  unfold LookupCorrect
  decide +kernel

theorem hexSinkOutIn_sink : RowCorrect (.v1OutIn) .sink := by
  unfold RowCorrect
  decide +kernel

end Seven.OppositeMarks
