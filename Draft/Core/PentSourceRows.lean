module

public import Draft.Core.OppositeCover

@[expose] public section

/-! Kernel-checked local colour sets and exterior requests for §11. -/

namespace Seven.OppositeMarks

open CleanWindow AlternatingPath

set_option maxRecDepth 16000

theorem pentSourceInIn_local : LookupCorrect (.pent true false false) := by
  unfold LookupCorrect
  decide +kernel

theorem pentSourceInIn_source : RowCorrect (.pent true false false) .source := by
  unfold RowCorrect
  decide +kernel

theorem pentSourceInOut_local : LookupCorrect (.pent true false true) := by
  unfold LookupCorrect
  decide +kernel

theorem pentSourceInOut_source : RowCorrect (.pent true false true) .source := by
  unfold RowCorrect
  decide +kernel

theorem pentSourceOutIn_local : LookupCorrect (.pent true true false) := by
  unfold LookupCorrect
  decide +kernel

theorem pentSourceOutIn_source : RowCorrect (.pent true true false) .source := by
  unfold RowCorrect
  decide +kernel

theorem pentSourceOutOut_local : LookupCorrect (.pent true true true) := by
  unfold LookupCorrect
  decide +kernel

theorem pentSourceOutOut_source : RowCorrect (.pent true true true) .source := by
  unfold RowCorrect
  decide +kernel

end Seven.OppositeMarks
