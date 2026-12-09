module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 32 through 33 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 135, with the square pointing away from the hubs. -/
theorem end32v0 : Certificate (diagram 32) 0 :=
  by decide +kernel

theorem end32v1 : Certificate (diagram 32) 1 :=
  by decide +kernel

theorem end32v2 : Certificate (diagram 32) 2 :=
  by decide +kernel

theorem end32v3 : Certificate (diagram 32) 3 :=
  by decide +kernel

theorem end32v4 : Certificate (diagram 32) 4 :=
  by decide +kernel

theorem end32v5 : Certificate (diagram 32) 5 :=
  by decide +kernel

theorem end32v6 : Certificate (diagram 32) 6 :=
  by decide +kernel

theorem end32v7 : Certificate (diagram 32) 7 :=
  by decide +kernel

theorem end32v8 : Certificate (diagram 32) 8 :=
  by decide +kernel

theorem end32v9 : Certificate (diagram 32) 9 :=
  by decide +kernel

theorem end32v10 : Certificate (diagram 32) 10 :=
  by decide +kernel

theorem end32v11 : Certificate (diagram 32) 11 :=
  by decide +kernel

theorem case32 (v : Fin 12) : Certificate (diagram 32) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end32v0
  · exact end32v1
  · exact end32v2
  · exact end32v3
  · exact end32v4
  · exact end32v5
  · exact end32v6
  · exact end32v7
  · exact end32v8
  · exact end32v9
  · exact end32v10
  · exact end32v11

/-- Width code 135, with the square pointing towards the hubs. -/
theorem end33v0 : Certificate (diagram 33) 0 :=
  by decide +kernel

theorem end33v1 : Certificate (diagram 33) 1 :=
  by decide +kernel

theorem end33v2 : Certificate (diagram 33) 2 :=
  by decide +kernel

theorem end33v3 : Certificate (diagram 33) 3 :=
  by decide +kernel

theorem end33v4 : Certificate (diagram 33) 4 :=
  by decide +kernel

theorem end33v5 : Certificate (diagram 33) 5 :=
  by decide +kernel

theorem end33v6 : Certificate (diagram 33) 6 :=
  by decide +kernel

theorem end33v7 : Certificate (diagram 33) 7 :=
  by decide +kernel

theorem end33v8 : Certificate (diagram 33) 8 :=
  by decide +kernel

theorem end33v9 : Certificate (diagram 33) 9 :=
  by decide +kernel

theorem end33v10 : Certificate (diagram 33) 10 :=
  by decide +kernel

theorem end33v11 : Certificate (diagram 33) 11 :=
  by decide +kernel

theorem case33 (v : Fin 12) : Certificate (diagram 33) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end33v0
  · exact end33v1
  · exact end33v2
  · exact end33v3
  · exact end33v4
  · exact end33v5
  · exact end33v6
  · exact end33v7
  · exact end33v8
  · exact end33v9
  · exact end33v10
  · exact end33v11

end Seven.EndGate.Compute
