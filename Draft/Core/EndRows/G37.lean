module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 86 through 87 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 55, with the square pointing away from the hubs. -/
theorem end86v0 : Certificate (diagram 86) 0 :=
  by decide +kernel

theorem end86v1 : Certificate (diagram 86) 1 :=
  by decide +kernel

theorem end86v2 : Certificate (diagram 86) 2 :=
  by decide +kernel

theorem end86v3 : Certificate (diagram 86) 3 :=
  by decide +kernel

theorem end86v4 : Certificate (diagram 86) 4 :=
  by decide +kernel

theorem end86v5 : Certificate (diagram 86) 5 :=
  by decide +kernel

theorem end86v6 : Certificate (diagram 86) 6 :=
  by decide +kernel

theorem end86v7 : Certificate (diagram 86) 7 :=
  by decide +kernel

theorem end86v8 : Certificate (diagram 86) 8 :=
  by decide +kernel

theorem end86v9 : Certificate (diagram 86) 9 :=
  by decide +kernel

theorem end86v10 : Certificate (diagram 86) 10 :=
  by decide +kernel

theorem end86v11 : Certificate (diagram 86) 11 :=
  by decide +kernel

theorem case86 (v : Fin 12) : Certificate (diagram 86) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end86v0
  · exact end86v1
  · exact end86v2
  · exact end86v3
  · exact end86v4
  · exact end86v5
  · exact end86v6
  · exact end86v7
  · exact end86v8
  · exact end86v9
  · exact end86v10
  · exact end86v11

/-- Width code 55, with the square pointing towards the hubs. -/
theorem end87v0 : Certificate (diagram 87) 0 :=
  by decide +kernel

theorem end87v1 : Certificate (diagram 87) 1 :=
  by decide +kernel

theorem end87v2 : Certificate (diagram 87) 2 :=
  by decide +kernel

theorem end87v3 : Certificate (diagram 87) 3 :=
  by decide +kernel

theorem end87v4 : Certificate (diagram 87) 4 :=
  by decide +kernel

theorem end87v5 : Certificate (diagram 87) 5 :=
  by decide +kernel

theorem end87v6 : Certificate (diagram 87) 6 :=
  by decide +kernel

theorem end87v7 : Certificate (diagram 87) 7 :=
  by decide +kernel

theorem end87v8 : Certificate (diagram 87) 8 :=
  by decide +kernel

theorem end87v9 : Certificate (diagram 87) 9 :=
  by decide +kernel

theorem end87v10 : Certificate (diagram 87) 10 :=
  by decide +kernel

theorem end87v11 : Certificate (diagram 87) 11 :=
  by decide +kernel

theorem case87 (v : Fin 12) : Certificate (diagram 87) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end87v0
  · exact end87v1
  · exact end87v2
  · exact end87v3
  · exact end87v4
  · exact end87v5
  · exact end87v6
  · exact end87v7
  · exact end87v8
  · exact end87v9
  · exact end87v10
  · exact end87v11

end Seven.EndGate.Compute
