module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 72 through 73 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 33, with the square pointing away from the hubs. -/
theorem end72v0 : Certificate (diagram 72) 0 :=
  by decide +kernel

theorem end72v1 : Certificate (diagram 72) 1 :=
  by decide +kernel

theorem end72v2 : Certificate (diagram 72) 2 :=
  by decide +kernel

theorem end72v3 : Certificate (diagram 72) 3 :=
  by decide +kernel

theorem end72v4 : Certificate (diagram 72) 4 :=
  by decide +kernel

theorem end72v5 : Certificate (diagram 72) 5 :=
  by decide +kernel

theorem end72v6 : Certificate (diagram 72) 6 :=
  by decide +kernel

theorem end72v7 : Certificate (diagram 72) 7 :=
  by decide +kernel

theorem end72v8 : Certificate (diagram 72) 8 :=
  by decide +kernel

theorem end72v9 : Certificate (diagram 72) 9 :=
  by decide +kernel

theorem end72v10 : Certificate (diagram 72) 10 :=
  by decide +kernel

theorem end72v11 : Certificate (diagram 72) 11 :=
  by decide +kernel

theorem case72 (v : Fin 12) : Certificate (diagram 72) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end72v0
  · exact end72v1
  · exact end72v2
  · exact end72v3
  · exact end72v4
  · exact end72v5
  · exact end72v6
  · exact end72v7
  · exact end72v8
  · exact end72v9
  · exact end72v10
  · exact end72v11

/-- Width code 33, with the square pointing towards the hubs. -/
theorem end73v0 : Certificate (diagram 73) 0 :=
  by decide +kernel

theorem end73v1 : Certificate (diagram 73) 1 :=
  by decide +kernel

theorem end73v2 : Certificate (diagram 73) 2 :=
  by decide +kernel

theorem end73v3 : Certificate (diagram 73) 3 :=
  by decide +kernel

theorem end73v4 : Certificate (diagram 73) 4 :=
  by decide +kernel

theorem end73v5 : Certificate (diagram 73) 5 :=
  by decide +kernel

theorem end73v6 : Certificate (diagram 73) 6 :=
  by decide +kernel

theorem end73v7 : Certificate (diagram 73) 7 :=
  by decide +kernel

theorem end73v8 : Certificate (diagram 73) 8 :=
  by decide +kernel

theorem end73v9 : Certificate (diagram 73) 9 :=
  by decide +kernel

theorem end73v10 : Certificate (diagram 73) 10 :=
  by decide +kernel

theorem end73v11 : Certificate (diagram 73) 11 :=
  by decide +kernel

theorem case73 (v : Fin 12) : Certificate (diagram 73) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end73v0
  · exact end73v1
  · exact end73v2
  · exact end73v3
  · exact end73v4
  · exact end73v5
  · exact end73v6
  · exact end73v7
  · exact end73v8
  · exact end73v9
  · exact end73v10
  · exact end73v11

end Seven.EndGate.Compute
