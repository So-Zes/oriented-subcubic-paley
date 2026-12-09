module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 60 through 61 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 255, with the square pointing away from the hubs. -/
theorem end60v0 : Certificate (diagram 60) 0 :=
  by decide +kernel

theorem end60v1 : Certificate (diagram 60) 1 :=
  by decide +kernel

theorem end60v2 : Certificate (diagram 60) 2 :=
  by decide +kernel

theorem end60v3 : Certificate (diagram 60) 3 :=
  by decide +kernel

theorem end60v4 : Certificate (diagram 60) 4 :=
  by decide +kernel

theorem end60v5 : Certificate (diagram 60) 5 :=
  by decide +kernel

theorem end60v6 : Certificate (diagram 60) 6 :=
  by decide +kernel

theorem end60v7 : Certificate (diagram 60) 7 :=
  by decide +kernel

theorem end60v8 : Certificate (diagram 60) 8 :=
  by decide +kernel

theorem end60v9 : Certificate (diagram 60) 9 :=
  by decide +kernel

theorem end60v10 : Certificate (diagram 60) 10 :=
  by decide +kernel

theorem end60v11 : Certificate (diagram 60) 11 :=
  by decide +kernel

theorem case60 (v : Fin 12) : Certificate (diagram 60) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end60v0
  · exact end60v1
  · exact end60v2
  · exact end60v3
  · exact end60v4
  · exact end60v5
  · exact end60v6
  · exact end60v7
  · exact end60v8
  · exact end60v9
  · exact end60v10
  · exact end60v11

/-- Width code 255, with the square pointing towards the hubs. -/
theorem end61v0 : Certificate (diagram 61) 0 :=
  by decide +kernel

theorem end61v1 : Certificate (diagram 61) 1 :=
  by decide +kernel

theorem end61v2 : Certificate (diagram 61) 2 :=
  by decide +kernel

theorem end61v3 : Certificate (diagram 61) 3 :=
  by decide +kernel

theorem end61v4 : Certificate (diagram 61) 4 :=
  by decide +kernel

theorem end61v5 : Certificate (diagram 61) 5 :=
  by decide +kernel

theorem end61v6 : Certificate (diagram 61) 6 :=
  by decide +kernel

theorem end61v7 : Certificate (diagram 61) 7 :=
  by decide +kernel

theorem end61v8 : Certificate (diagram 61) 8 :=
  by decide +kernel

theorem end61v9 : Certificate (diagram 61) 9 :=
  by decide +kernel

theorem end61v10 : Certificate (diagram 61) 10 :=
  by decide +kernel

theorem end61v11 : Certificate (diagram 61) 11 :=
  by decide +kernel

theorem case61 (v : Fin 12) : Certificate (diagram 61) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end61v0
  · exact end61v1
  · exact end61v2
  · exact end61v3
  · exact end61v4
  · exact end61v5
  · exact end61v6
  · exact end61v7
  · exact end61v8
  · exact end61v9
  · exact end61v10
  · exact end61v11

end Seven.EndGate.Compute
