module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 36 through 37 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 333, with the square pointing away from the hubs. -/
theorem end36v0 : Certificate (diagram 36) 0 :=
  by decide +kernel

theorem end36v1 : Certificate (diagram 36) 1 :=
  by decide +kernel

theorem end36v2 : Certificate (diagram 36) 2 :=
  by decide +kernel

theorem end36v3 : Certificate (diagram 36) 3 :=
  by decide +kernel

theorem end36v4 : Certificate (diagram 36) 4 :=
  by decide +kernel

theorem end36v5 : Certificate (diagram 36) 5 :=
  by decide +kernel

theorem end36v6 : Certificate (diagram 36) 6 :=
  by decide +kernel

theorem end36v7 : Certificate (diagram 36) 7 :=
  by decide +kernel

theorem end36v8 : Certificate (diagram 36) 8 :=
  by decide +kernel

theorem end36v9 : Certificate (diagram 36) 9 :=
  by decide +kernel

theorem end36v10 : Certificate (diagram 36) 10 :=
  by decide +kernel

theorem end36v11 : Certificate (diagram 36) 11 :=
  by decide +kernel

theorem case36 (v : Fin 12) : Certificate (diagram 36) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end36v0
  · exact end36v1
  · exact end36v2
  · exact end36v3
  · exact end36v4
  · exact end36v5
  · exact end36v6
  · exact end36v7
  · exact end36v8
  · exact end36v9
  · exact end36v10
  · exact end36v11

/-- Width code 333, with the square pointing towards the hubs. -/
theorem end37v0 : Certificate (diagram 37) 0 :=
  by decide +kernel

theorem end37v1 : Certificate (diagram 37) 1 :=
  by decide +kernel

theorem end37v2 : Certificate (diagram 37) 2 :=
  by decide +kernel

theorem end37v3 : Certificate (diagram 37) 3 :=
  by decide +kernel

theorem end37v4 : Certificate (diagram 37) 4 :=
  by decide +kernel

theorem end37v5 : Certificate (diagram 37) 5 :=
  by decide +kernel

theorem end37v6 : Certificate (diagram 37) 6 :=
  by decide +kernel

theorem end37v7 : Certificate (diagram 37) 7 :=
  by decide +kernel

theorem end37v8 : Certificate (diagram 37) 8 :=
  by decide +kernel

theorem end37v9 : Certificate (diagram 37) 9 :=
  by decide +kernel

theorem end37v10 : Certificate (diagram 37) 10 :=
  by decide +kernel

theorem end37v11 : Certificate (diagram 37) 11 :=
  by decide +kernel

theorem case37 (v : Fin 12) : Certificate (diagram 37) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end37v0
  · exact end37v1
  · exact end37v2
  · exact end37v3
  · exact end37v4
  · exact end37v5
  · exact end37v6
  · exact end37v7
  · exact end37v8
  · exact end37v9
  · exact end37v10
  · exact end37v11

end Seven.EndGate.Compute
