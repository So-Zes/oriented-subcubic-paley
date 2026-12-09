module

public import Draft.Core.WindowCheck

@[expose] public section

/-! Kernel checks for four possible palettes at the first middle origin. -/

namespace Seven.CleanWindow

set_option maxRecDepth 15000

theorem window_row_12 : rowCheck 12 = true := by decide +kernel

theorem window_row_13 : rowCheck 13 = true := by decide +kernel

theorem window_row_14 : rowCheck 14 = true := by decide +kernel

theorem window_row_15 : rowCheck 15 = true := by decide +kernel

end Seven.CleanWindow
