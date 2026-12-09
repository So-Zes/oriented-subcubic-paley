module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 88 through 89 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 253, with the square pointing away from the hubs. -/
theorem end88v0 : Certificate (diagram 88) 0 :=
  by decide +kernel

theorem end88v1 : Certificate (diagram 88) 1 :=
  by decide +kernel

theorem end88v2 : Certificate (diagram 88) 2 :=
  by decide +kernel

theorem end88v3 : Certificate (diagram 88) 3 :=
  by decide +kernel

theorem end88v4 : Certificate (diagram 88) 4 :=
  by decide +kernel

theorem end88v5 : Certificate (diagram 88) 5 :=
  by decide +kernel

theorem end88v6 : Certificate (diagram 88) 6 :=
  by decide +kernel

theorem end88v7 : Certificate (diagram 88) 7 :=
  by decide +kernel

theorem end88v8 : Certificate (diagram 88) 8 :=
  by decide +kernel

theorem end88v9 : Certificate (diagram 88) 9 :=
  by decide +kernel

theorem end88v10 : Certificate (diagram 88) 10 :=
  by decide +kernel

theorem end88v11 : Certificate (diagram 88) 11 :=
  by decide +kernel

theorem case88 (v : Fin 12) : Certificate (diagram 88) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end88v0
  · exact end88v1
  · exact end88v2
  · exact end88v3
  · exact end88v4
  · exact end88v5
  · exact end88v6
  · exact end88v7
  · exact end88v8
  · exact end88v9
  · exact end88v10
  · exact end88v11

/-- Width code 253, with the square pointing towards the hubs. -/
theorem end89v0 : Certificate (diagram 89) 0 :=
  by decide +kernel

theorem end89v1 : Certificate (diagram 89) 1 :=
  by decide +kernel

theorem end89v2 : Certificate (diagram 89) 2 :=
  by decide +kernel

theorem end89v3 : Certificate (diagram 89) 3 :=
  by decide +kernel

theorem end89v4 : Certificate (diagram 89) 4 :=
  by decide +kernel

theorem end89v5 : Certificate (diagram 89) 5 :=
  by decide +kernel

theorem end89v6 : Certificate (diagram 89) 6 :=
  by decide +kernel

theorem end89v7 : Certificate (diagram 89) 7 :=
  by decide +kernel

theorem end89v8 : Certificate (diagram 89) 8 :=
  by decide +kernel

theorem end89v9 : Certificate (diagram 89) 9 :=
  by decide +kernel

theorem end89v10 : Certificate (diagram 89) 10 :=
  by decide +kernel

theorem end89v11 : Certificate (diagram 89) 11 :=
  by decide +kernel

theorem case89 (v : Fin 12) : Certificate (diagram 89) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end89v0
  · exact end89v1
  · exact end89v2
  · exact end89v3
  · exact end89v4
  · exact end89v5
  · exact end89v6
  · exact end89v7
  · exact end89v8
  · exact end89v9
  · exact end89v10
  · exact end89v11

end Seven.EndGate.Compute
