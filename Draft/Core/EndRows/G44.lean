module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 100 through 101 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 31, with the square pointing away from the hubs. -/
theorem end100v0 : Certificate (diagram 100) 0 :=
  by decide +kernel

theorem end100v1 : Certificate (diagram 100) 1 :=
  by decide +kernel

theorem end100v2 : Certificate (diagram 100) 2 :=
  by decide +kernel

theorem end100v3 : Certificate (diagram 100) 3 :=
  by decide +kernel

theorem end100v4 : Certificate (diagram 100) 4 :=
  by decide +kernel

theorem end100v5 : Certificate (diagram 100) 5 :=
  by decide +kernel

theorem end100v6 : Certificate (diagram 100) 6 :=
  by decide +kernel

theorem end100v7 : Certificate (diagram 100) 7 :=
  by decide +kernel

theorem end100v8 : Certificate (diagram 100) 8 :=
  by decide +kernel

theorem end100v9 : Certificate (diagram 100) 9 :=
  by decide +kernel

theorem end100v10 : Certificate (diagram 100) 10 :=
  by decide +kernel

theorem end100v11 : Certificate (diagram 100) 11 :=
  by decide +kernel

theorem case100 (v : Fin 12) : Certificate (diagram 100) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end100v0
  · exact end100v1
  · exact end100v2
  · exact end100v3
  · exact end100v4
  · exact end100v5
  · exact end100v6
  · exact end100v7
  · exact end100v8
  · exact end100v9
  · exact end100v10
  · exact end100v11

/-- Width code 31, with the square pointing towards the hubs. -/
theorem end101v0 : Certificate (diagram 101) 0 :=
  by decide +kernel

theorem end101v1 : Certificate (diagram 101) 1 :=
  by decide +kernel

theorem end101v2 : Certificate (diagram 101) 2 :=
  by decide +kernel

theorem end101v3 : Certificate (diagram 101) 3 :=
  by decide +kernel

theorem end101v4 : Certificate (diagram 101) 4 :=
  by decide +kernel

theorem end101v5 : Certificate (diagram 101) 5 :=
  by decide +kernel

theorem end101v6 : Certificate (diagram 101) 6 :=
  by decide +kernel

theorem end101v7 : Certificate (diagram 101) 7 :=
  by decide +kernel

theorem end101v8 : Certificate (diagram 101) 8 :=
  by decide +kernel

theorem end101v9 : Certificate (diagram 101) 9 :=
  by decide +kernel

theorem end101v10 : Certificate (diagram 101) 10 :=
  by decide +kernel

theorem end101v11 : Certificate (diagram 101) 11 :=
  by decide +kernel

theorem case101 (v : Fin 12) : Certificate (diagram 101) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end101v0
  · exact end101v1
  · exact end101v2
  · exact end101v3
  · exact end101v4
  · exact end101v5
  · exact end101v6
  · exact end101v7
  · exact end101v8
  · exact end101v9
  · exact end101v10
  · exact end101v11

end Seven.EndGate.Compute
