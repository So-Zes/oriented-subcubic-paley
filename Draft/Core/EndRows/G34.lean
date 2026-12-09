module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 80 through 81 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 163, with the square pointing away from the hubs. -/
theorem end80v0 : Certificate (diagram 80) 0 :=
  by decide +kernel

theorem end80v1 : Certificate (diagram 80) 1 :=
  by decide +kernel

theorem end80v2 : Certificate (diagram 80) 2 :=
  by decide +kernel

theorem end80v3 : Certificate (diagram 80) 3 :=
  by decide +kernel

theorem end80v4 : Certificate (diagram 80) 4 :=
  by decide +kernel

theorem end80v5 : Certificate (diagram 80) 5 :=
  by decide +kernel

theorem end80v6 : Certificate (diagram 80) 6 :=
  by decide +kernel

theorem end80v7 : Certificate (diagram 80) 7 :=
  by decide +kernel

theorem end80v8 : Certificate (diagram 80) 8 :=
  by decide +kernel

theorem end80v9 : Certificate (diagram 80) 9 :=
  by decide +kernel

theorem end80v10 : Certificate (diagram 80) 10 :=
  by decide +kernel

theorem end80v11 : Certificate (diagram 80) 11 :=
  by decide +kernel

theorem case80 (v : Fin 12) : Certificate (diagram 80) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end80v0
  · exact end80v1
  · exact end80v2
  · exact end80v3
  · exact end80v4
  · exact end80v5
  · exact end80v6
  · exact end80v7
  · exact end80v8
  · exact end80v9
  · exact end80v10
  · exact end80v11

/-- Width code 163, with the square pointing towards the hubs. -/
theorem end81v0 : Certificate (diagram 81) 0 :=
  by decide +kernel

theorem end81v1 : Certificate (diagram 81) 1 :=
  by decide +kernel

theorem end81v2 : Certificate (diagram 81) 2 :=
  by decide +kernel

theorem end81v3 : Certificate (diagram 81) 3 :=
  by decide +kernel

theorem end81v4 : Certificate (diagram 81) 4 :=
  by decide +kernel

theorem end81v5 : Certificate (diagram 81) 5 :=
  by decide +kernel

theorem end81v6 : Certificate (diagram 81) 6 :=
  by decide +kernel

theorem end81v7 : Certificate (diagram 81) 7 :=
  by decide +kernel

theorem end81v8 : Certificate (diagram 81) 8 :=
  by decide +kernel

theorem end81v9 : Certificate (diagram 81) 9 :=
  by decide +kernel

theorem end81v10 : Certificate (diagram 81) 10 :=
  by decide +kernel

theorem end81v11 : Certificate (diagram 81) 11 :=
  by decide +kernel

theorem case81 (v : Fin 12) : Certificate (diagram 81) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end81v0
  · exact end81v1
  · exact end81v2
  · exact end81v3
  · exact end81v4
  · exact end81v5
  · exact end81v6
  · exact end81v7
  · exact end81v8
  · exact end81v9
  · exact end81v10
  · exact end81v11

end Seven.EndGate.Compute
