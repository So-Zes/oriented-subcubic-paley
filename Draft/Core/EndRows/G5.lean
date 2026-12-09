module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 20 through 23 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 110, with the square pointing away from the hubs. -/
theorem end20v0 : Certificate (diagram 20) 0 :=
  by decide +kernel

theorem end20v1 : Certificate (diagram 20) 1 :=
  by decide +kernel

theorem end20v2 : Certificate (diagram 20) 2 :=
  by decide +kernel

theorem case20 (v : Fin 12) : Certificate (diagram 20) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end20v0
  · exact end20v1
  · exact end20v2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Width code 110, with the square pointing towards the hubs. -/
theorem end21v0 : Certificate (diagram 21) 0 :=
  by decide +kernel

theorem end21v1 : Certificate (diagram 21) 1 :=
  by decide +kernel

theorem end21v2 : Certificate (diagram 21) 2 :=
  by decide +kernel

theorem case21 (v : Fin 12) : Certificate (diagram 21) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end21v0
  · exact end21v1
  · exact end21v2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Width code 92, with the square pointing away from the hubs. -/
theorem end22v0 : Certificate (diagram 22) 0 :=
  by decide +kernel

theorem end22v1 : Certificate (diagram 22) 1 :=
  by decide +kernel

theorem end22v2 : Certificate (diagram 22) 2 :=
  by decide +kernel

theorem case22 (v : Fin 12) : Certificate (diagram 22) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end22v0
  · exact end22v1
  · exact end22v2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Width code 92, with the square pointing towards the hubs. -/
theorem end23v0 : Certificate (diagram 23) 0 :=
  by decide +kernel

theorem end23v1 : Certificate (diagram 23) 1 :=
  by decide +kernel

theorem end23v2 : Certificate (diagram 23) 2 :=
  by decide +kernel

theorem case23 (v : Fin 12) : Certificate (diagram 23) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end23v0
  · exact end23v1
  · exact end23v2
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
