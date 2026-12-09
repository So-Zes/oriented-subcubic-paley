module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 16 through 19 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 112, with the square pointing away from the hubs. -/
theorem end16v0 : Certificate (diagram 16) 0 :=
  by decide +kernel

theorem end16v1 : Certificate (diagram 16) 1 :=
  by decide +kernel

theorem end16v2 : Certificate (diagram 16) 2 :=
  by decide +kernel

theorem case16 (v : Fin 12) : Certificate (diagram 16) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end16v0
  · exact end16v1
  · exact end16v2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Width code 112, with the square pointing towards the hubs. -/
theorem end17v0 : Certificate (diagram 17) 0 :=
  by decide +kernel

theorem end17v1 : Certificate (diagram 17) 1 :=
  by decide +kernel

theorem end17v2 : Certificate (diagram 17) 2 :=
  by decide +kernel

theorem case17 (v : Fin 12) : Certificate (diagram 17) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end17v0
  · exact end17v1
  · exact end17v2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Width code 94, with the square pointing away from the hubs. -/
theorem end18v0 : Certificate (diagram 18) 0 :=
  by decide +kernel

theorem end18v1 : Certificate (diagram 18) 1 :=
  by decide +kernel

theorem end18v2 : Certificate (diagram 18) 2 :=
  by decide +kernel

theorem case18 (v : Fin 12) : Certificate (diagram 18) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end18v0
  · exact end18v1
  · exact end18v2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Width code 94, with the square pointing towards the hubs. -/
theorem end19v0 : Certificate (diagram 19) 0 :=
  by decide +kernel

theorem end19v1 : Certificate (diagram 19) 1 :=
  by decide +kernel

theorem end19v2 : Certificate (diagram 19) 2 :=
  by decide +kernel

theorem case19 (v : Fin 12) : Certificate (diagram 19) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end19v0
  · exact end19v1
  · exact end19v2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Seven.EndGate.Compute
