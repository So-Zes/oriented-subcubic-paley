module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 30 through 31 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 297, with the square pointing away from the hubs. -/
theorem end30v0 : Certificate (diagram 30) 0 :=
  by decide +kernel

theorem end30v1 : Certificate (diagram 30) 1 :=
  by decide +kernel

theorem end30v2 : Certificate (diagram 30) 2 :=
  by decide +kernel

theorem end30v3 : Certificate (diagram 30) 3 :=
  by decide +kernel

theorem end30v4 : Certificate (diagram 30) 4 :=
  by decide +kernel

theorem end30v5 : Certificate (diagram 30) 5 :=
  by decide +kernel

theorem end30v6 : Certificate (diagram 30) 6 :=
  by decide +kernel

theorem end30v7 : Certificate (diagram 30) 7 :=
  by decide +kernel

theorem end30v8 : Certificate (diagram 30) 8 :=
  by decide +kernel

theorem end30v9 : Certificate (diagram 30) 9 :=
  by decide +kernel

theorem end30v10 : Certificate (diagram 30) 10 :=
  by decide +kernel

theorem end30v11 : Certificate (diagram 30) 11 :=
  by decide +kernel

theorem case30 (v : Fin 12) : Certificate (diagram 30) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end30v0
  · exact end30v1
  · exact end30v2
  · exact end30v3
  · exact end30v4
  · exact end30v5
  · exact end30v6
  · exact end30v7
  · exact end30v8
  · exact end30v9
  · exact end30v10
  · exact end30v11

/-- Width code 297, with the square pointing towards the hubs. -/
theorem end31v0 : Certificate (diagram 31) 0 :=
  by decide +kernel

theorem end31v1 : Certificate (diagram 31) 1 :=
  by decide +kernel

theorem end31v2 : Certificate (diagram 31) 2 :=
  by decide +kernel

theorem end31v3 : Certificate (diagram 31) 3 :=
  by decide +kernel

theorem end31v4 : Certificate (diagram 31) 4 :=
  by decide +kernel

theorem end31v5 : Certificate (diagram 31) 5 :=
  by decide +kernel

theorem end31v6 : Certificate (diagram 31) 6 :=
  by decide +kernel

theorem end31v7 : Certificate (diagram 31) 7 :=
  by decide +kernel

theorem end31v8 : Certificate (diagram 31) 8 :=
  by decide +kernel

theorem end31v9 : Certificate (diagram 31) 9 :=
  by decide +kernel

theorem end31v10 : Certificate (diagram 31) 10 :=
  by decide +kernel

theorem end31v11 : Certificate (diagram 31) 11 :=
  by decide +kernel

theorem case31 (v : Fin 12) : Certificate (diagram 31) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end31v0
  · exact end31v1
  · exact end31v2
  · exact end31v3
  · exact end31v4
  · exact end31v5
  · exact end31v6
  · exact end31v7
  · exact end31v8
  · exact end31v9
  · exact end31v10
  · exact end31v11

end Seven.EndGate.Compute
