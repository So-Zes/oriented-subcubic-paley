module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 70 through 71 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 87, with the square pointing away from the hubs. -/
theorem end70v0 : Certificate (diagram 70) 0 :=
  by decide +kernel

theorem end70v1 : Certificate (diagram 70) 1 :=
  by decide +kernel

theorem end70v2 : Certificate (diagram 70) 2 :=
  by decide +kernel

theorem end70v3 : Certificate (diagram 70) 3 :=
  by decide +kernel

theorem end70v4 : Certificate (diagram 70) 4 :=
  by decide +kernel

theorem end70v5 : Certificate (diagram 70) 5 :=
  by decide +kernel

theorem end70v6 : Certificate (diagram 70) 6 :=
  by decide +kernel

theorem end70v7 : Certificate (diagram 70) 7 :=
  by decide +kernel

theorem end70v8 : Certificate (diagram 70) 8 :=
  by decide +kernel

theorem end70v9 : Certificate (diagram 70) 9 :=
  by decide +kernel

theorem end70v10 : Certificate (diagram 70) 10 :=
  by decide +kernel

theorem end70v11 : Certificate (diagram 70) 11 :=
  by decide +kernel

theorem case70 (v : Fin 12) : Certificate (diagram 70) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end70v0
  · exact end70v1
  · exact end70v2
  · exact end70v3
  · exact end70v4
  · exact end70v5
  · exact end70v6
  · exact end70v7
  · exact end70v8
  · exact end70v9
  · exact end70v10
  · exact end70v11

/-- Width code 87, with the square pointing towards the hubs. -/
theorem end71v0 : Certificate (diagram 71) 0 :=
  by decide +kernel

theorem end71v1 : Certificate (diagram 71) 1 :=
  by decide +kernel

theorem end71v2 : Certificate (diagram 71) 2 :=
  by decide +kernel

theorem end71v3 : Certificate (diagram 71) 3 :=
  by decide +kernel

theorem end71v4 : Certificate (diagram 71) 4 :=
  by decide +kernel

theorem end71v5 : Certificate (diagram 71) 5 :=
  by decide +kernel

theorem end71v6 : Certificate (diagram 71) 6 :=
  by decide +kernel

theorem end71v7 : Certificate (diagram 71) 7 :=
  by decide +kernel

theorem end71v8 : Certificate (diagram 71) 8 :=
  by decide +kernel

theorem end71v9 : Certificate (diagram 71) 9 :=
  by decide +kernel

theorem end71v10 : Certificate (diagram 71) 10 :=
  by decide +kernel

theorem end71v11 : Certificate (diagram 71) 11 :=
  by decide +kernel

theorem case71 (v : Fin 12) : Certificate (diagram 71) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end71v0
  · exact end71v1
  · exact end71v2
  · exact end71v3
  · exact end71v4
  · exact end71v5
  · exact end71v6
  · exact end71v7
  · exact end71v8
  · exact end71v9
  · exact end71v10
  · exact end71v11

end Seven.EndGate.Compute
