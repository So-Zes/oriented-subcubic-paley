module

public import Draft.Core.WindowCheck

@[expose] public section

/-! Kernel checks for four possible palettes at the first middle origin. -/

namespace Seven.CleanWindow

set_option maxRecDepth 15000

theorem window_row_4 : rowCheck 4 = true := by decide +kernel

theorem window_row_5 : rowCheck 5 = true := by decide +kernel

theorem window_row_6 : rowCheck 6 = true := by decide +kernel

theorem window_row_7 : rowCheck 7 = true := by decide +kernel

end Seven.CleanWindow
