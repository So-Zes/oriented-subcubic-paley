module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 102 through 103 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 13, with the square pointing away from the hubs. -/
theorem end102v0 : Certificate (diagram 102) 0 :=
  by decide +kernel

theorem end102v1 : Certificate (diagram 102) 1 :=
  by decide +kernel

theorem end102v2 : Certificate (diagram 102) 2 :=
  by decide +kernel

theorem end102v3 : Certificate (diagram 102) 3 :=
  by decide +kernel

theorem end102v4 : Certificate (diagram 102) 4 :=
  by decide +kernel

theorem end102v5 : Certificate (diagram 102) 5 :=
  by decide +kernel

theorem end102v6 : Certificate (diagram 102) 6 :=
  by decide +kernel

theorem end102v7 : Certificate (diagram 102) 7 :=
  by decide +kernel

theorem end102v8 : Certificate (diagram 102) 8 :=
  by decide +kernel

theorem end102v9 : Certificate (diagram 102) 9 :=
  by decide +kernel

theorem end102v10 : Certificate (diagram 102) 10 :=
  by decide +kernel

theorem end102v11 : Certificate (diagram 102) 11 :=
  by decide +kernel

theorem case102 (v : Fin 12) : Certificate (diagram 102) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end102v0
  · exact end102v1
  · exact end102v2
  · exact end102v3
  · exact end102v4
  · exact end102v5
  · exact end102v6
  · exact end102v7
  · exact end102v8
  · exact end102v9
  · exact end102v10
  · exact end102v11

/-- Width code 13, with the square pointing towards the hubs. -/
theorem end103v0 : Certificate (diagram 103) 0 :=
  by decide +kernel

theorem end103v1 : Certificate (diagram 103) 1 :=
  by decide +kernel

theorem end103v2 : Certificate (diagram 103) 2 :=
  by decide +kernel

theorem end103v3 : Certificate (diagram 103) 3 :=
  by decide +kernel

theorem end103v4 : Certificate (diagram 103) 4 :=
  by decide +kernel

theorem end103v5 : Certificate (diagram 103) 5 :=
  by decide +kernel

theorem end103v6 : Certificate (diagram 103) 6 :=
  by decide +kernel

theorem end103v7 : Certificate (diagram 103) 7 :=
  by decide +kernel

theorem end103v8 : Certificate (diagram 103) 8 :=
  by decide +kernel

theorem end103v9 : Certificate (diagram 103) 9 :=
  by decide +kernel

theorem end103v10 : Certificate (diagram 103) 10 :=
  by decide +kernel

theorem end103v11 : Certificate (diagram 103) 11 :=
  by decide +kernel

theorem case103 (v : Fin 12) : Certificate (diagram 103) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end103v0
  · exact end103v1
  · exact end103v2
  · exact end103v3
  · exact end103v4
  · exact end103v5
  · exact end103v6
  · exact end103v7
  · exact end103v8
  · exact end103v9
  · exact end103v10
  · exact end103v11

end Seven.EndGate.Compute
