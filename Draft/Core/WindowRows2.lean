module

public import Draft.Core.WindowCheck

@[expose] public section

/-! Kernel checks for four possible palettes at the first middle origin. -/

namespace Seven.CleanWindow

set_option maxRecDepth 15000

theorem window_row_8 : rowCheck 8 = true := by decide +kernel

theorem window_row_9 : rowCheck 9 = true := by decide +kernel

theorem window_row_10 : rowCheck 10 = true := by decide +kernel

theorem window_row_11 : rowCheck 11 = true := by decide +kernel

end Seven.CleanWindow
