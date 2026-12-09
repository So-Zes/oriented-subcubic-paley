module

public import Draft.Core.WindowCheck

@[expose] public section

/-! Kernel checks for four possible palettes at the first middle origin. -/

namespace Seven.CleanWindow

set_option maxRecDepth 15000

theorem window_row_24 : rowCheck 24 = true := by decide +kernel

theorem window_row_25 : rowCheck 25 = true := by decide +kernel

theorem window_row_26 : rowCheck 26 = true := by decide +kernel

theorem window_row_27 : rowCheck 27 = true := by decide +kernel

end Seven.CleanWindow
