module

public import Draft.Core.WindowCheck

@[expose] public section

/-! Kernel checks for four possible palettes at the first middle origin. -/

namespace Seven.CleanWindow

set_option maxRecDepth 15000

theorem window_row_16 : rowCheck 16 = true := by decide +kernel

theorem window_row_17 : rowCheck 17 = true := by decide +kernel

theorem window_row_18 : rowCheck 18 = true := by decide +kernel

theorem window_row_19 : rowCheck 19 = true := by decide +kernel

end Seven.CleanWindow
