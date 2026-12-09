module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 4 through 7 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 102, with the square pointing away from the hubs. -/
theorem end4v0 : Certificate (diagram 4) 0 :=
  by decide +kernel

theorem end4v1 : Certificate (diagram 4) 1 :=
  by decide +kernel

theorem end4v2 : Certificate (diagram 4) 2 :=
  by decide +kernel

theorem case4 (v : Fin 12) : Certificate (diagram 4) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end4v0
  · exact end4v1
  · exact end4v2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Width code 102, with the square pointing towards the hubs. -/
theorem end5v0 : Certificate (diagram 5) 0 :=
  by decide +kernel

theorem end5v1 : Certificate (diagram 5) 1 :=
  by decide +kernel

theorem end5v2 : Certificate (diagram 5) 2 :=
  by decide +kernel

theorem case5 (v : Fin 12) : Certificate (diagram 5) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end5v0
  · exact end5v1
  · exact end5v2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Width code 114, with the square pointing away from the hubs. -/
theorem end6v0 : Certificate (diagram 6) 0 :=
  by decide +kernel

theorem end6v1 : Certificate (diagram 6) 1 :=
  by decide +kernel

theorem end6v2 : Certificate (diagram 6) 2 :=
  by decide +kernel

theorem case6 (v : Fin 12) : Certificate (diagram 6) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end6v0
  · exact end6v1
  · exact end6v2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Width code 114, with the square pointing towards the hubs. -/
theorem end7v0 : Certificate (diagram 7) 0 :=
  by decide +kernel

theorem end7v1 : Certificate (diagram 7) 1 :=
  by decide +kernel

theorem end7v2 : Certificate (diagram 7) 2 :=
  by decide +kernel

theorem case7 (v : Fin 12) : Certificate (diagram 7) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end7v0
  · exact end7v1
  · exact end7v2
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
