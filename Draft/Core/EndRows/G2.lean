module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 8 through 11 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 96, with the square pointing away from the hubs. -/
theorem end8v0 : Certificate (diagram 8) 0 :=
  by decide +kernel

theorem end8v1 : Certificate (diagram 8) 1 :=
  by decide +kernel

theorem end8v2 : Certificate (diagram 8) 2 :=
  by decide +kernel

theorem case8 (v : Fin 12) : Certificate (diagram 8) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end8v0
  · exact end8v1
  · exact end8v2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Width code 96, with the square pointing towards the hubs. -/
theorem end9v0 : Certificate (diagram 9) 0 :=
  by decide +kernel

theorem end9v1 : Certificate (diagram 9) 1 :=
  by decide +kernel

theorem end9v2 : Certificate (diagram 9) 2 :=
  by decide +kernel

theorem case9 (v : Fin 12) : Certificate (diagram 9) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end9v0
  · exact end9v1
  · exact end9v2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Width code 136, with the square pointing away from the hubs. -/
theorem end10v0 : Certificate (diagram 10) 0 :=
  by decide +kernel

theorem end10v1 : Certificate (diagram 10) 1 :=
  by decide +kernel

theorem end10v2 : Certificate (diagram 10) 2 :=
  by decide +kernel

theorem case10 (v : Fin 12) : Certificate (diagram 10) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end10v0
  · exact end10v1
  · exact end10v2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Width code 136, with the square pointing towards the hubs. -/
theorem end11v0 : Certificate (diagram 11) 0 :=
  by decide +kernel

theorem end11v1 : Certificate (diagram 11) 1 :=
  by decide +kernel

theorem end11v2 : Certificate (diagram 11) 2 :=
  by decide +kernel

theorem case11 (v : Fin 12) : Certificate (diagram 11) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end11v0
  · exact end11v1
  · exact end11v2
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
