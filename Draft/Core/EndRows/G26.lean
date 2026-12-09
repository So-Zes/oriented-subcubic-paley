module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 64 through 65 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 39, with the square pointing away from the hubs. -/
theorem end64v0 : Certificate (diagram 64) 0 :=
  by decide +kernel

theorem end64v1 : Certificate (diagram 64) 1 :=
  by decide +kernel

theorem end64v2 : Certificate (diagram 64) 2 :=
  by decide +kernel

theorem end64v3 : Certificate (diagram 64) 3 :=
  by decide +kernel

theorem end64v4 : Certificate (diagram 64) 4 :=
  by decide +kernel

theorem end64v5 : Certificate (diagram 64) 5 :=
  by decide +kernel

theorem end64v6 : Certificate (diagram 64) 6 :=
  by decide +kernel

theorem end64v7 : Certificate (diagram 64) 7 :=
  by decide +kernel

theorem end64v8 : Certificate (diagram 64) 8 :=
  by decide +kernel

theorem end64v9 : Certificate (diagram 64) 9 :=
  by decide +kernel

theorem end64v10 : Certificate (diagram 64) 10 :=
  by decide +kernel

theorem end64v11 : Certificate (diagram 64) 11 :=
  by decide +kernel

theorem case64 (v : Fin 12) : Certificate (diagram 64) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end64v0
  · exact end64v1
  · exact end64v2
  · exact end64v3
  · exact end64v4
  · exact end64v5
  · exact end64v6
  · exact end64v7
  · exact end64v8
  · exact end64v9
  · exact end64v10
  · exact end64v11

/-- Width code 39, with the square pointing towards the hubs. -/
theorem end65v0 : Certificate (diagram 65) 0 :=
  by decide +kernel

theorem end65v1 : Certificate (diagram 65) 1 :=
  by decide +kernel

theorem end65v2 : Certificate (diagram 65) 2 :=
  by decide +kernel

theorem end65v3 : Certificate (diagram 65) 3 :=
  by decide +kernel

theorem end65v4 : Certificate (diagram 65) 4 :=
  by decide +kernel

theorem end65v5 : Certificate (diagram 65) 5 :=
  by decide +kernel

theorem end65v6 : Certificate (diagram 65) 6 :=
  by decide +kernel

theorem end65v7 : Certificate (diagram 65) 7 :=
  by decide +kernel

theorem end65v8 : Certificate (diagram 65) 8 :=
  by decide +kernel

theorem end65v9 : Certificate (diagram 65) 9 :=
  by decide +kernel

theorem end65v10 : Certificate (diagram 65) 10 :=
  by decide +kernel

theorem end65v11 : Certificate (diagram 65) 11 :=
  by decide +kernel

theorem case65 (v : Fin 12) : Certificate (diagram 65) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end65v0
  · exact end65v1
  · exact end65v2
  · exact end65v3
  · exact end65v4
  · exact end65v5
  · exact end65v6
  · exact end65v7
  · exact end65v8
  · exact end65v9
  · exact end65v10
  · exact end65v11

end Seven.EndGate.Compute
