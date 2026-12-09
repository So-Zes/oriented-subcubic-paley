module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 34 through 35 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 495, with the square pointing away from the hubs. -/
theorem end34v0 : Certificate (diagram 34) 0 :=
  by decide +kernel

theorem end34v1 : Certificate (diagram 34) 1 :=
  by decide +kernel

theorem end34v2 : Certificate (diagram 34) 2 :=
  by decide +kernel

theorem end34v3 : Certificate (diagram 34) 3 :=
  by decide +kernel

theorem end34v4 : Certificate (diagram 34) 4 :=
  by decide +kernel

theorem end34v5 : Certificate (diagram 34) 5 :=
  by decide +kernel

theorem end34v6 : Certificate (diagram 34) 6 :=
  by decide +kernel

theorem end34v7 : Certificate (diagram 34) 7 :=
  by decide +kernel

theorem end34v8 : Certificate (diagram 34) 8 :=
  by decide +kernel

theorem end34v9 : Certificate (diagram 34) 9 :=
  by decide +kernel

theorem end34v10 : Certificate (diagram 34) 10 :=
  by decide +kernel

theorem end34v11 : Certificate (diagram 34) 11 :=
  by decide +kernel

theorem case34 (v : Fin 12) : Certificate (diagram 34) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end34v0
  · exact end34v1
  · exact end34v2
  · exact end34v3
  · exact end34v4
  · exact end34v5
  · exact end34v6
  · exact end34v7
  · exact end34v8
  · exact end34v9
  · exact end34v10
  · exact end34v11

/-- Width code 495, with the square pointing towards the hubs. -/
theorem end35v0 : Certificate (diagram 35) 0 :=
  by decide +kernel

theorem end35v1 : Certificate (diagram 35) 1 :=
  by decide +kernel

theorem end35v2 : Certificate (diagram 35) 2 :=
  by decide +kernel

theorem end35v3 : Certificate (diagram 35) 3 :=
  by decide +kernel

theorem end35v4 : Certificate (diagram 35) 4 :=
  by decide +kernel

theorem end35v5 : Certificate (diagram 35) 5 :=
  by decide +kernel

theorem end35v6 : Certificate (diagram 35) 6 :=
  by decide +kernel

theorem end35v7 : Certificate (diagram 35) 7 :=
  by decide +kernel

theorem end35v8 : Certificate (diagram 35) 8 :=
  by decide +kernel

theorem end35v9 : Certificate (diagram 35) 9 :=
  by decide +kernel

theorem end35v10 : Certificate (diagram 35) 10 :=
  by decide +kernel

theorem end35v11 : Certificate (diagram 35) 11 :=
  by decide +kernel

theorem case35 (v : Fin 12) : Certificate (diagram 35) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end35v0
  · exact end35v1
  · exact end35v2
  · exact end35v3
  · exact end35v4
  · exact end35v5
  · exact end35v6
  · exact end35v7
  · exact end35v8
  · exact end35v9
  · exact end35v10
  · exact end35v11

end Seven.EndGate.Compute
