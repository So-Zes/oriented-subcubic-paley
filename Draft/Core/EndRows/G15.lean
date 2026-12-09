module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 42 through 43 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 117, with the square pointing away from the hubs. -/
theorem end42v0 : Certificate (diagram 42) 0 :=
  by decide +kernel

theorem end42v1 : Certificate (diagram 42) 1 :=
  by decide +kernel

theorem end42v2 : Certificate (diagram 42) 2 :=
  by decide +kernel

theorem end42v3 : Certificate (diagram 42) 3 :=
  by decide +kernel

theorem end42v4 : Certificate (diagram 42) 4 :=
  by decide +kernel

theorem end42v5 : Certificate (diagram 42) 5 :=
  by decide +kernel

theorem end42v6 : Certificate (diagram 42) 6 :=
  by decide +kernel

theorem end42v7 : Certificate (diagram 42) 7 :=
  by decide +kernel

theorem end42v8 : Certificate (diagram 42) 8 :=
  by decide +kernel

theorem end42v9 : Certificate (diagram 42) 9 :=
  by decide +kernel

theorem end42v10 : Certificate (diagram 42) 10 :=
  by decide +kernel

theorem end42v11 : Certificate (diagram 42) 11 :=
  by decide +kernel

theorem case42 (v : Fin 12) : Certificate (diagram 42) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end42v0
  · exact end42v1
  · exact end42v2
  · exact end42v3
  · exact end42v4
  · exact end42v5
  · exact end42v6
  · exact end42v7
  · exact end42v8
  · exact end42v9
  · exact end42v10
  · exact end42v11

/-- Width code 117, with the square pointing towards the hubs. -/
theorem end43v0 : Certificate (diagram 43) 0 :=
  by decide +kernel

theorem end43v1 : Certificate (diagram 43) 1 :=
  by decide +kernel

theorem end43v2 : Certificate (diagram 43) 2 :=
  by decide +kernel

theorem end43v3 : Certificate (diagram 43) 3 :=
  by decide +kernel

theorem end43v4 : Certificate (diagram 43) 4 :=
  by decide +kernel

theorem end43v5 : Certificate (diagram 43) 5 :=
  by decide +kernel

theorem end43v6 : Certificate (diagram 43) 6 :=
  by decide +kernel

theorem end43v7 : Certificate (diagram 43) 7 :=
  by decide +kernel

theorem end43v8 : Certificate (diagram 43) 8 :=
  by decide +kernel

theorem end43v9 : Certificate (diagram 43) 9 :=
  by decide +kernel

theorem end43v10 : Certificate (diagram 43) 10 :=
  by decide +kernel

theorem end43v11 : Certificate (diagram 43) 11 :=
  by decide +kernel

theorem case43 (v : Fin 12) : Certificate (diagram 43) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end43v0
  · exact end43v1
  · exact end43v2
  · exact end43v3
  · exact end43v4
  · exact end43v5
  · exact end43v6
  · exact end43v7
  · exact end43v8
  · exact end43v9
  · exact end43v10
  · exact end43v11

end Seven.EndGate.Compute
