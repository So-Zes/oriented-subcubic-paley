module

public import Draft.Core.OppositeCover

@[expose] public section

/-! Kernel-checked local colour sets and exterior requests for §11. -/

namespace Seven.OppositeMarks

open CleanWindow AlternatingPath

set_option maxRecDepth 16000

theorem hexLeafOutOut_local : LookupCorrect (.leaf) := by
  unfold LookupCorrect
  decide +kernel

theorem hexLeafOutOut_source : RowCorrect (.leaf) .source := by
  unfold RowCorrect
  decide +kernel

theorem hexLeafOutOut_mixed : RowCorrect (.leaf) .mixed := by
  unfold RowCorrect
  decide +kernel

end Seven.OppositeMarks
