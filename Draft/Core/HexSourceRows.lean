module

public import Draft.Core.OppositeCover

@[expose] public section

/-! Kernel-checked local colour sets and exterior requests for §11. -/

namespace Seven.OppositeMarks

open CleanWindow AlternatingPath

set_option maxRecDepth 16000

theorem hexSourceInIn_local : LookupCorrect (.v2 false false) := by
  unfold LookupCorrect
  decide +kernel

theorem hexSourceInIn_sink : RowCorrect (.v2 false false) .sink := by
  unfold RowCorrect
  decide +kernel

theorem hexSourceInOut_local : LookupCorrect (.v2 false true) := by
  unfold LookupCorrect
  decide +kernel

theorem hexSourceInOut_sink : RowCorrect (.v2 false true) .sink := by
  unfold RowCorrect
  decide +kernel

theorem hexSourceOutIn_local : LookupCorrect (.v2 true false) := by
  unfold LookupCorrect
  decide +kernel

theorem hexSourceOutIn_sink : RowCorrect (.v2 true false) .sink := by
  unfold RowCorrect
  decide +kernel

theorem hexSourceOutOut_local : LookupCorrect (.v2 true true) := by
  unfold LookupCorrect
  decide +kernel

theorem hexSourceOutOut_sink : RowCorrect (.v2 true true) .sink := by
  unfold RowCorrect
  decide +kernel

end Seven.OppositeMarks
