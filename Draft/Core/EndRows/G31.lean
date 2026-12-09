module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 74 through 75 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 15, with the square pointing away from the hubs. -/
theorem end74v0 : Certificate (diagram 74) 0 :=
  by decide +kernel

theorem end74v1 : Certificate (diagram 74) 1 :=
  by decide +kernel

theorem end74v2 : Certificate (diagram 74) 2 :=
  by decide +kernel

theorem end74v3 : Certificate (diagram 74) 3 :=
  by decide +kernel

theorem end74v4 : Certificate (diagram 74) 4 :=
  by decide +kernel

theorem end74v5 : Certificate (diagram 74) 5 :=
  by decide +kernel

theorem end74v6 : Certificate (diagram 74) 6 :=
  by decide +kernel

theorem end74v7 : Certificate (diagram 74) 7 :=
  by decide +kernel

theorem end74v8 : Certificate (diagram 74) 8 :=
  by decide +kernel

theorem end74v9 : Certificate (diagram 74) 9 :=
  by decide +kernel

theorem end74v10 : Certificate (diagram 74) 10 :=
  by decide +kernel

theorem end74v11 : Certificate (diagram 74) 11 :=
  by decide +kernel

theorem case74 (v : Fin 12) : Certificate (diagram 74) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end74v0
  · exact end74v1
  · exact end74v2
  · exact end74v3
  · exact end74v4
  · exact end74v5
  · exact end74v6
  · exact end74v7
  · exact end74v8
  · exact end74v9
  · exact end74v10
  · exact end74v11

/-- Width code 15, with the square pointing towards the hubs. -/
theorem end75v0 : Certificate (diagram 75) 0 :=
  by decide +kernel

theorem end75v1 : Certificate (diagram 75) 1 :=
  by decide +kernel

theorem end75v2 : Certificate (diagram 75) 2 :=
  by decide +kernel

theorem end75v3 : Certificate (diagram 75) 3 :=
  by decide +kernel

theorem end75v4 : Certificate (diagram 75) 4 :=
  by decide +kernel

theorem end75v5 : Certificate (diagram 75) 5 :=
  by decide +kernel

theorem end75v6 : Certificate (diagram 75) 6 :=
  by decide +kernel

theorem end75v7 : Certificate (diagram 75) 7 :=
  by decide +kernel

theorem end75v8 : Certificate (diagram 75) 8 :=
  by decide +kernel

theorem end75v9 : Certificate (diagram 75) 9 :=
  by decide +kernel

theorem end75v10 : Certificate (diagram 75) 10 :=
  by decide +kernel

theorem end75v11 : Certificate (diagram 75) 11 :=
  by decide +kernel

theorem case75 (v : Fin 12) : Certificate (diagram 75) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end75v0
  · exact end75v1
  · exact end75v2
  · exact end75v3
  · exact end75v4
  · exact end75v5
  · exact end75v6
  · exact end75v7
  · exact end75v8
  · exact end75v9
  · exact end75v10
  · exact end75v11

end Seven.EndGate.Compute
