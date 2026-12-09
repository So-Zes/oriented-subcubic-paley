module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 94 through 95 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 19, with the square pointing away from the hubs. -/
theorem end94v0 : Certificate (diagram 94) 0 :=
  by decide +kernel

theorem end94v1 : Certificate (diagram 94) 1 :=
  by decide +kernel

theorem end94v2 : Certificate (diagram 94) 2 :=
  by decide +kernel

theorem end94v3 : Certificate (diagram 94) 3 :=
  by decide +kernel

theorem end94v4 : Certificate (diagram 94) 4 :=
  by decide +kernel

theorem end94v5 : Certificate (diagram 94) 5 :=
  by decide +kernel

theorem end94v6 : Certificate (diagram 94) 6 :=
  by decide +kernel

theorem end94v7 : Certificate (diagram 94) 7 :=
  by decide +kernel

theorem end94v8 : Certificate (diagram 94) 8 :=
  by decide +kernel

theorem end94v9 : Certificate (diagram 94) 9 :=
  by decide +kernel

theorem end94v10 : Certificate (diagram 94) 10 :=
  by decide +kernel

theorem end94v11 : Certificate (diagram 94) 11 :=
  by decide +kernel

theorem case94 (v : Fin 12) : Certificate (diagram 94) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end94v0
  · exact end94v1
  · exact end94v2
  · exact end94v3
  · exact end94v4
  · exact end94v5
  · exact end94v6
  · exact end94v7
  · exact end94v8
  · exact end94v9
  · exact end94v10
  · exact end94v11

/-- Width code 19, with the square pointing towards the hubs. -/
theorem end95v0 : Certificate (diagram 95) 0 :=
  by decide +kernel

theorem end95v1 : Certificate (diagram 95) 1 :=
  by decide +kernel

theorem end95v2 : Certificate (diagram 95) 2 :=
  by decide +kernel

theorem end95v3 : Certificate (diagram 95) 3 :=
  by decide +kernel

theorem end95v4 : Certificate (diagram 95) 4 :=
  by decide +kernel

theorem end95v5 : Certificate (diagram 95) 5 :=
  by decide +kernel

theorem end95v6 : Certificate (diagram 95) 6 :=
  by decide +kernel

theorem end95v7 : Certificate (diagram 95) 7 :=
  by decide +kernel

theorem end95v8 : Certificate (diagram 95) 8 :=
  by decide +kernel

theorem end95v9 : Certificate (diagram 95) 9 :=
  by decide +kernel

theorem end95v10 : Certificate (diagram 95) 10 :=
  by decide +kernel

theorem end95v11 : Certificate (diagram 95) 11 :=
  by decide +kernel

theorem case95 (v : Fin 12) : Certificate (diagram 95) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end95v0
  · exact end95v1
  · exact end95v2
  · exact end95v3
  · exact end95v4
  · exact end95v5
  · exact end95v6
  · exact end95v7
  · exact end95v8
  · exact end95v9
  · exact end95v10
  · exact end95v11

end Seven.EndGate.Compute
