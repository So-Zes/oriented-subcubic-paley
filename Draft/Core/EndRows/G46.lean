module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 104 through 105 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 245, with the square pointing away from the hubs. -/
theorem end104v0 : Certificate (diagram 104) 0 :=
  by decide +kernel

theorem end104v1 : Certificate (diagram 104) 1 :=
  by decide +kernel

theorem end104v2 : Certificate (diagram 104) 2 :=
  by decide +kernel

theorem end104v3 : Certificate (diagram 104) 3 :=
  by decide +kernel

theorem end104v4 : Certificate (diagram 104) 4 :=
  by decide +kernel

theorem end104v5 : Certificate (diagram 104) 5 :=
  by decide +kernel

theorem end104v6 : Certificate (diagram 104) 6 :=
  by decide +kernel

theorem end104v7 : Certificate (diagram 104) 7 :=
  by decide +kernel

theorem end104v8 : Certificate (diagram 104) 8 :=
  by decide +kernel

theorem end104v9 : Certificate (diagram 104) 9 :=
  by decide +kernel

theorem end104v10 : Certificate (diagram 104) 10 :=
  by decide +kernel

theorem end104v11 : Certificate (diagram 104) 11 :=
  by decide +kernel

theorem case104 (v : Fin 12) : Certificate (diagram 104) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end104v0
  · exact end104v1
  · exact end104v2
  · exact end104v3
  · exact end104v4
  · exact end104v5
  · exact end104v6
  · exact end104v7
  · exact end104v8
  · exact end104v9
  · exact end104v10
  · exact end104v11

/-- Width code 245, with the square pointing towards the hubs. -/
theorem end105v0 : Certificate (diagram 105) 0 :=
  by decide +kernel

theorem end105v1 : Certificate (diagram 105) 1 :=
  by decide +kernel

theorem end105v2 : Certificate (diagram 105) 2 :=
  by decide +kernel

theorem end105v3 : Certificate (diagram 105) 3 :=
  by decide +kernel

theorem end105v4 : Certificate (diagram 105) 4 :=
  by decide +kernel

theorem end105v5 : Certificate (diagram 105) 5 :=
  by decide +kernel

theorem end105v6 : Certificate (diagram 105) 6 :=
  by decide +kernel

theorem end105v7 : Certificate (diagram 105) 7 :=
  by decide +kernel

theorem end105v8 : Certificate (diagram 105) 8 :=
  by decide +kernel

theorem end105v9 : Certificate (diagram 105) 9 :=
  by decide +kernel

theorem end105v10 : Certificate (diagram 105) 10 :=
  by decide +kernel

theorem end105v11 : Certificate (diagram 105) 11 :=
  by decide +kernel

theorem case105 (v : Fin 12) : Certificate (diagram 105) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end105v0
  · exact end105v1
  · exact end105v2
  · exact end105v3
  · exact end105v4
  · exact end105v5
  · exact end105v6
  · exact end105v7
  · exact end105v8
  · exact end105v9
  · exact end105v10
  · exact end105v11

end Seven.EndGate.Compute
