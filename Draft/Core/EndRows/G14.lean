module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 40 through 41 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 279, with the square pointing away from the hubs. -/
theorem end40v0 : Certificate (diagram 40) 0 :=
  by decide +kernel

theorem end40v1 : Certificate (diagram 40) 1 :=
  by decide +kernel

theorem end40v2 : Certificate (diagram 40) 2 :=
  by decide +kernel

theorem end40v3 : Certificate (diagram 40) 3 :=
  by decide +kernel

theorem end40v4 : Certificate (diagram 40) 4 :=
  by decide +kernel

theorem end40v5 : Certificate (diagram 40) 5 :=
  by decide +kernel

theorem end40v6 : Certificate (diagram 40) 6 :=
  by decide +kernel

theorem end40v7 : Certificate (diagram 40) 7 :=
  by decide +kernel

theorem end40v8 : Certificate (diagram 40) 8 :=
  by decide +kernel

theorem end40v9 : Certificate (diagram 40) 9 :=
  by decide +kernel

theorem end40v10 : Certificate (diagram 40) 10 :=
  by decide +kernel

theorem end40v11 : Certificate (diagram 40) 11 :=
  by decide +kernel

theorem case40 (v : Fin 12) : Certificate (diagram 40) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end40v0
  · exact end40v1
  · exact end40v2
  · exact end40v3
  · exact end40v4
  · exact end40v5
  · exact end40v6
  · exact end40v7
  · exact end40v8
  · exact end40v9
  · exact end40v10
  · exact end40v11

/-- Width code 279, with the square pointing towards the hubs. -/
theorem end41v0 : Certificate (diagram 41) 0 :=
  by decide +kernel

theorem end41v1 : Certificate (diagram 41) 1 :=
  by decide +kernel

theorem end41v2 : Certificate (diagram 41) 2 :=
  by decide +kernel

theorem end41v3 : Certificate (diagram 41) 3 :=
  by decide +kernel

theorem end41v4 : Certificate (diagram 41) 4 :=
  by decide +kernel

theorem end41v5 : Certificate (diagram 41) 5 :=
  by decide +kernel

theorem end41v6 : Certificate (diagram 41) 6 :=
  by decide +kernel

theorem end41v7 : Certificate (diagram 41) 7 :=
  by decide +kernel

theorem end41v8 : Certificate (diagram 41) 8 :=
  by decide +kernel

theorem end41v9 : Certificate (diagram 41) 9 :=
  by decide +kernel

theorem end41v10 : Certificate (diagram 41) 10 :=
  by decide +kernel

theorem end41v11 : Certificate (diagram 41) 11 :=
  by decide +kernel

theorem case41 (v : Fin 12) : Certificate (diagram 41) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end41v0
  · exact end41v1
  · exact end41v2
  · exact end41v3
  · exact end41v4
  · exact end41v5
  · exact end41v6
  · exact end41v7
  · exact end41v8
  · exact end41v9
  · exact end41v10
  · exact end41v11

end Seven.EndGate.Compute
