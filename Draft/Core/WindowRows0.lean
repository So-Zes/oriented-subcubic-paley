module

public import Draft.Core.WindowCheck

@[expose] public section

/-! Kernel checks for four possible palettes at the first middle origin. -/

namespace Seven.CleanWindow

set_option maxRecDepth 15000

theorem window_row_0 : rowCheck 0 = true := by decide +kernel

theorem window_row_1 : rowCheck 1 = true := by decide +kernel

theorem window_row_2 : rowCheck 2 = true := by decide +kernel

theorem window_row_3 : rowCheck 3 = true := by decide +kernel

end Seven.CleanWindow
