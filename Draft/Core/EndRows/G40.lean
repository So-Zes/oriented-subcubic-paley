module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 92 through 93 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 37, with the square pointing away from the hubs. -/
theorem end92v0 : Certificate (diagram 92) 0 :=
  by decide +kernel

theorem end92v1 : Certificate (diagram 92) 1 :=
  by decide +kernel

theorem end92v2 : Certificate (diagram 92) 2 :=
  by decide +kernel

theorem end92v3 : Certificate (diagram 92) 3 :=
  by decide +kernel

theorem end92v4 : Certificate (diagram 92) 4 :=
  by decide +kernel

theorem end92v5 : Certificate (diagram 92) 5 :=
  by decide +kernel

theorem end92v6 : Certificate (diagram 92) 6 :=
  by decide +kernel

theorem end92v7 : Certificate (diagram 92) 7 :=
  by decide +kernel

theorem end92v8 : Certificate (diagram 92) 8 :=
  by decide +kernel

theorem end92v9 : Certificate (diagram 92) 9 :=
  by decide +kernel

theorem end92v10 : Certificate (diagram 92) 10 :=
  by decide +kernel

theorem end92v11 : Certificate (diagram 92) 11 :=
  by decide +kernel

theorem case92 (v : Fin 12) : Certificate (diagram 92) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end92v0
  · exact end92v1
  · exact end92v2
  · exact end92v3
  · exact end92v4
  · exact end92v5
  · exact end92v6
  · exact end92v7
  · exact end92v8
  · exact end92v9
  · exact end92v10
  · exact end92v11

/-- Width code 37, with the square pointing towards the hubs. -/
theorem end93v0 : Certificate (diagram 93) 0 :=
  by decide +kernel

theorem end93v1 : Certificate (diagram 93) 1 :=
  by decide +kernel

theorem end93v2 : Certificate (diagram 93) 2 :=
  by decide +kernel

theorem end93v3 : Certificate (diagram 93) 3 :=
  by decide +kernel

theorem end93v4 : Certificate (diagram 93) 4 :=
  by decide +kernel

theorem end93v5 : Certificate (diagram 93) 5 :=
  by decide +kernel

theorem end93v6 : Certificate (diagram 93) 6 :=
  by decide +kernel

theorem end93v7 : Certificate (diagram 93) 7 :=
  by decide +kernel

theorem end93v8 : Certificate (diagram 93) 8 :=
  by decide +kernel

theorem end93v9 : Certificate (diagram 93) 9 :=
  by decide +kernel

theorem end93v10 : Certificate (diagram 93) 10 :=
  by decide +kernel

theorem end93v11 : Certificate (diagram 93) 11 :=
  by decide +kernel

theorem case93 (v : Fin 12) : Certificate (diagram 93) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end93v0
  · exact end93v1
  · exact end93v2
  · exact end93v3
  · exact end93v4
  · exact end93v5
  · exact end93v6
  · exact end93v7
  · exact end93v8
  · exact end93v9
  · exact end93v10
  · exact end93v11

end Seven.EndGate.Compute
