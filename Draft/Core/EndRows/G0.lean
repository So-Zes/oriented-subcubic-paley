module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 0 through 3 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 138, with the square pointing away from the hubs. -/
theorem end0v0 : Certificate (diagram 0) 0 :=
  by decide +kernel

theorem end0v1 : Certificate (diagram 0) 1 :=
  by decide +kernel

theorem end0v2 : Certificate (diagram 0) 2 :=
  by decide +kernel

theorem case0 (v : Fin 12) : Certificate (diagram 0) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end0v0
  · exact end0v1
  · exact end0v2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Width code 138, with the square pointing towards the hubs. -/
theorem end1v0 : Certificate (diagram 1) 0 :=
  by decide +kernel

theorem end1v1 : Certificate (diagram 1) 1 :=
  by decide +kernel

theorem end1v2 : Certificate (diagram 1) 2 :=
  by decide +kernel

theorem case1 (v : Fin 12) : Certificate (diagram 1) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end1v0
  · exact end1v1
  · exact end1v2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Width code 120, with the square pointing away from the hubs. -/
theorem end2v0 : Certificate (diagram 2) 0 :=
  by decide +kernel

theorem end2v1 : Certificate (diagram 2) 1 :=
  by decide +kernel

theorem end2v2 : Certificate (diagram 2) 2 :=
  by decide +kernel

theorem case2 (v : Fin 12) : Certificate (diagram 2) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end2v0
  · exact end2v1
  · exact end2v2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Width code 120, with the square pointing towards the hubs. -/
theorem end3v0 : Certificate (diagram 3) 0 :=
  by decide +kernel

theorem end3v1 : Certificate (diagram 3) 1 :=
  by decide +kernel

theorem end3v2 : Certificate (diagram 3) 2 :=
  by decide +kernel

theorem case3 (v : Fin 12) : Certificate (diagram 3) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end3v0
  · exact end3v1
  · exact end3v2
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
