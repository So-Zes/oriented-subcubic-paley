module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 54 through 55 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 273, with the square pointing away from the hubs. -/
theorem end54v0 : Certificate (diagram 54) 0 :=
  by decide +kernel

theorem end54v1 : Certificate (diagram 54) 1 :=
  by decide +kernel

theorem end54v2 : Certificate (diagram 54) 2 :=
  by decide +kernel

theorem end54v3 : Certificate (diagram 54) 3 :=
  by decide +kernel

theorem end54v4 : Certificate (diagram 54) 4 :=
  by decide +kernel

theorem end54v5 : Certificate (diagram 54) 5 :=
  by decide +kernel

theorem end54v6 : Certificate (diagram 54) 6 :=
  by decide +kernel

theorem end54v7 : Certificate (diagram 54) 7 :=
  by decide +kernel

theorem end54v8 : Certificate (diagram 54) 8 :=
  by decide +kernel

theorem end54v9 : Certificate (diagram 54) 9 :=
  by decide +kernel

theorem end54v10 : Certificate (diagram 54) 10 :=
  by decide +kernel

theorem end54v11 : Certificate (diagram 54) 11 :=
  by decide +kernel

theorem case54 (v : Fin 12) : Certificate (diagram 54) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end54v0
  · exact end54v1
  · exact end54v2
  · exact end54v3
  · exact end54v4
  · exact end54v5
  · exact end54v6
  · exact end54v7
  · exact end54v8
  · exact end54v9
  · exact end54v10
  · exact end54v11

/-- Width code 273, with the square pointing towards the hubs. -/
theorem end55v0 : Certificate (diagram 55) 0 :=
  by decide +kernel

theorem end55v1 : Certificate (diagram 55) 1 :=
  by decide +kernel

theorem end55v2 : Certificate (diagram 55) 2 :=
  by decide +kernel

theorem end55v3 : Certificate (diagram 55) 3 :=
  by decide +kernel

theorem end55v4 : Certificate (diagram 55) 4 :=
  by decide +kernel

theorem end55v5 : Certificate (diagram 55) 5 :=
  by decide +kernel

theorem end55v6 : Certificate (diagram 55) 6 :=
  by decide +kernel

theorem end55v7 : Certificate (diagram 55) 7 :=
  by decide +kernel

theorem end55v8 : Certificate (diagram 55) 8 :=
  by decide +kernel

theorem end55v9 : Certificate (diagram 55) 9 :=
  by decide +kernel

theorem end55v10 : Certificate (diagram 55) 10 :=
  by decide +kernel

theorem end55v11 : Certificate (diagram 55) 11 :=
  by decide +kernel

theorem case55 (v : Fin 12) : Certificate (diagram 55) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end55v0
  · exact end55v1
  · exact end55v2
  · exact end55v3
  · exact end55v4
  · exact end55v5
  · exact end55v6
  · exact end55v7
  · exact end55v8
  · exact end55v9
  · exact end55v10
  · exact end55v11

end Seven.EndGate.Compute
