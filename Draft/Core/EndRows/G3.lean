module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 12 through 15 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 118, with the square pointing away from the hubs. -/
theorem end12v0 : Certificate (diagram 12) 0 :=
  by decide +kernel

theorem end12v1 : Certificate (diagram 12) 1 :=
  by decide +kernel

theorem end12v2 : Certificate (diagram 12) 2 :=
  by decide +kernel

theorem case12 (v : Fin 12) : Certificate (diagram 12) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end12v0
  · exact end12v1
  · exact end12v2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Width code 118, with the square pointing towards the hubs. -/
theorem end13v0 : Certificate (diagram 13) 0 :=
  by decide +kernel

theorem end13v1 : Certificate (diagram 13) 1 :=
  by decide +kernel

theorem end13v2 : Certificate (diagram 13) 2 :=
  by decide +kernel

theorem case13 (v : Fin 12) : Certificate (diagram 13) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end13v0
  · exact end13v1
  · exact end13v2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Width code 100, with the square pointing away from the hubs. -/
theorem end14v0 : Certificate (diagram 14) 0 :=
  by decide +kernel

theorem end14v1 : Certificate (diagram 14) 1 :=
  by decide +kernel

theorem end14v2 : Certificate (diagram 14) 2 :=
  by decide +kernel

theorem case14 (v : Fin 12) : Certificate (diagram 14) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end14v0
  · exact end14v1
  · exact end14v2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Width code 100, with the square pointing towards the hubs. -/
theorem end15v0 : Certificate (diagram 15) 0 :=
  by decide +kernel

theorem end15v1 : Certificate (diagram 15) 1 :=
  by decide +kernel

theorem end15v2 : Certificate (diagram 15) 2 :=
  by decide +kernel

theorem case15 (v : Fin 12) : Certificate (diagram 15) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end15v0
  · exact end15v1
  · exact end15v2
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
