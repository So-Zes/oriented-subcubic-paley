module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 68 through 69 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 249, with the square pointing away from the hubs. -/
theorem end68v0 : Certificate (diagram 68) 0 :=
  by decide +kernel

theorem end68v1 : Certificate (diagram 68) 1 :=
  by decide +kernel

theorem end68v2 : Certificate (diagram 68) 2 :=
  by decide +kernel

theorem end68v3 : Certificate (diagram 68) 3 :=
  by decide +kernel

theorem end68v4 : Certificate (diagram 68) 4 :=
  by decide +kernel

theorem end68v5 : Certificate (diagram 68) 5 :=
  by decide +kernel

theorem end68v6 : Certificate (diagram 68) 6 :=
  by decide +kernel

theorem end68v7 : Certificate (diagram 68) 7 :=
  by decide +kernel

theorem end68v8 : Certificate (diagram 68) 8 :=
  by decide +kernel

theorem end68v9 : Certificate (diagram 68) 9 :=
  by decide +kernel

theorem end68v10 : Certificate (diagram 68) 10 :=
  by decide +kernel

theorem end68v11 : Certificate (diagram 68) 11 :=
  by decide +kernel

theorem case68 (v : Fin 12) : Certificate (diagram 68) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end68v0
  · exact end68v1
  · exact end68v2
  · exact end68v3
  · exact end68v4
  · exact end68v5
  · exact end68v6
  · exact end68v7
  · exact end68v8
  · exact end68v9
  · exact end68v10
  · exact end68v11

/-- Width code 249, with the square pointing towards the hubs. -/
theorem end69v0 : Certificate (diagram 69) 0 :=
  by decide +kernel

theorem end69v1 : Certificate (diagram 69) 1 :=
  by decide +kernel

theorem end69v2 : Certificate (diagram 69) 2 :=
  by decide +kernel

theorem end69v3 : Certificate (diagram 69) 3 :=
  by decide +kernel

theorem end69v4 : Certificate (diagram 69) 4 :=
  by decide +kernel

theorem end69v5 : Certificate (diagram 69) 5 :=
  by decide +kernel

theorem end69v6 : Certificate (diagram 69) 6 :=
  by decide +kernel

theorem end69v7 : Certificate (diagram 69) 7 :=
  by decide +kernel

theorem end69v8 : Certificate (diagram 69) 8 :=
  by decide +kernel

theorem end69v9 : Certificate (diagram 69) 9 :=
  by decide +kernel

theorem end69v10 : Certificate (diagram 69) 10 :=
  by decide +kernel

theorem end69v11 : Certificate (diagram 69) 11 :=
  by decide +kernel

theorem case69 (v : Fin 12) : Certificate (diagram 69) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end69v0
  · exact end69v1
  · exact end69v2
  · exact end69v3
  · exact end69v4
  · exact end69v5
  · exact end69v6
  · exact end69v7
  · exact end69v8
  · exact end69v9
  · exact end69v10
  · exact end69v11

end Seven.EndGate.Compute
