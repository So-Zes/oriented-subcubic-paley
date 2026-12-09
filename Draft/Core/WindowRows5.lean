module

public import Draft.Core.WindowCheck

@[expose] public section

/-! Kernel checks for four possible palettes at the first middle origin. -/

namespace Seven.CleanWindow

set_option maxRecDepth 15000

theorem window_row_20 : rowCheck 20 = true := by decide +kernel

theorem window_row_21 : rowCheck 21 = true := by decide +kernel

theorem window_row_22 : rowCheck 22 = true := by decide +kernel

theorem window_row_23 : rowCheck 23 = true := by decide +kernel

end Seven.CleanWindow
