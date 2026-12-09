module

public import Draft.Core.WindowRows0
public import Draft.Core.WindowRows1
public import Draft.Core.WindowRows2
public import Draft.Core.WindowRows3
public import Draft.Core.WindowRows4
public import Draft.Core.WindowRows5
public import Draft.Core.WindowRows6

@[expose] public section

/-! Complete window certificate for the clean cycle in §9.2. -/

namespace Seven.CleanWindow

theorem ready {left right : Bool} (o₁ o₂ o₃ : Origin) (a : Colour)
    (hl : left = true → o₃.flexible = true) (hr : right = true → o₁.flexible = true) :
    Ready left right o₁ o₂ o₃ a := by
  apply ready_of_table _ o₁ o₂ o₃ a hl hr
  intro i
  fin_cases i
  · exact window_row_0
  · exact window_row_1
  · exact window_row_2
  · exact window_row_3
  · exact window_row_4
  · exact window_row_5
  · exact window_row_6
  · exact window_row_7
  · exact window_row_8
  · exact window_row_9
  · exact window_row_10
  · exact window_row_11
  · exact window_row_12
  · exact window_row_13
  · exact window_row_14
  · exact window_row_15
  · exact window_row_16
  · exact window_row_17
  · exact window_row_18
  · exact window_row_19
  · exact window_row_20
  · exact window_row_21
  · exact window_row_22
  · exact window_row_23
  · exact window_row_24
  · exact window_row_25
  · exact window_row_26
  · exact window_row_27

end Seven.CleanWindow
