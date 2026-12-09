module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 78 through 79 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 325, with the square pointing away from the hubs. -/
theorem end78v0 : Certificate (diagram 78) 0 :=
  by decide +kernel

theorem end78v1 : Certificate (diagram 78) 1 :=
  by decide +kernel

theorem end78v2 : Certificate (diagram 78) 2 :=
  by decide +kernel

theorem end78v3 : Certificate (diagram 78) 3 :=
  by decide +kernel

theorem end78v4 : Certificate (diagram 78) 4 :=
  by decide +kernel

theorem end78v5 : Certificate (diagram 78) 5 :=
  by decide +kernel

theorem end78v6 : Certificate (diagram 78) 6 :=
  by decide +kernel

theorem end78v7 : Certificate (diagram 78) 7 :=
  by decide +kernel

theorem end78v8 : Certificate (diagram 78) 8 :=
  by decide +kernel

theorem end78v9 : Certificate (diagram 78) 9 :=
  by decide +kernel

theorem end78v10 : Certificate (diagram 78) 10 :=
  by decide +kernel

theorem end78v11 : Certificate (diagram 78) 11 :=
  by decide +kernel

theorem case78 (v : Fin 12) : Certificate (diagram 78) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end78v0
  · exact end78v1
  · exact end78v2
  · exact end78v3
  · exact end78v4
  · exact end78v5
  · exact end78v6
  · exact end78v7
  · exact end78v8
  · exact end78v9
  · exact end78v10
  · exact end78v11

/-- Width code 325, with the square pointing towards the hubs. -/
theorem end79v0 : Certificate (diagram 79) 0 :=
  by decide +kernel

theorem end79v1 : Certificate (diagram 79) 1 :=
  by decide +kernel

theorem end79v2 : Certificate (diagram 79) 2 :=
  by decide +kernel

theorem end79v3 : Certificate (diagram 79) 3 :=
  by decide +kernel

theorem end79v4 : Certificate (diagram 79) 4 :=
  by decide +kernel

theorem end79v5 : Certificate (diagram 79) 5 :=
  by decide +kernel

theorem end79v6 : Certificate (diagram 79) 6 :=
  by decide +kernel

theorem end79v7 : Certificate (diagram 79) 7 :=
  by decide +kernel

theorem end79v8 : Certificate (diagram 79) 8 :=
  by decide +kernel

theorem end79v9 : Certificate (diagram 79) 9 :=
  by decide +kernel

theorem end79v10 : Certificate (diagram 79) 10 :=
  by decide +kernel

theorem end79v11 : Certificate (diagram 79) 11 :=
  by decide +kernel

theorem case79 (v : Fin 12) : Certificate (diagram 79) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end79v0
  · exact end79v1
  · exact end79v2
  · exact end79v3
  · exact end79v4
  · exact end79v5
  · exact end79v6
  · exact end79v7
  · exact end79v8
  · exact end79v9
  · exact end79v10
  · exact end79v11

end Seven.EndGate.Compute
