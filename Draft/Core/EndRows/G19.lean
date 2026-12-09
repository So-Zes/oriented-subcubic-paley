module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 50 through 51 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 327, with the square pointing away from the hubs. -/
theorem end50v0 : Certificate (diagram 50) 0 :=
  by decide +kernel

theorem end50v1 : Certificate (diagram 50) 1 :=
  by decide +kernel

theorem end50v2 : Certificate (diagram 50) 2 :=
  by decide +kernel

theorem end50v3 : Certificate (diagram 50) 3 :=
  by decide +kernel

theorem end50v4 : Certificate (diagram 50) 4 :=
  by decide +kernel

theorem end50v5 : Certificate (diagram 50) 5 :=
  by decide +kernel

theorem end50v6 : Certificate (diagram 50) 6 :=
  by decide +kernel

theorem end50v7 : Certificate (diagram 50) 7 :=
  by decide +kernel

theorem end50v8 : Certificate (diagram 50) 8 :=
  by decide +kernel

theorem end50v9 : Certificate (diagram 50) 9 :=
  by decide +kernel

theorem end50v10 : Certificate (diagram 50) 10 :=
  by decide +kernel

theorem end50v11 : Certificate (diagram 50) 11 :=
  by decide +kernel

theorem case50 (v : Fin 12) : Certificate (diagram 50) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end50v0
  · exact end50v1
  · exact end50v2
  · exact end50v3
  · exact end50v4
  · exact end50v5
  · exact end50v6
  · exact end50v7
  · exact end50v8
  · exact end50v9
  · exact end50v10
  · exact end50v11

/-- Width code 327, with the square pointing towards the hubs. -/
theorem end51v0 : Certificate (diagram 51) 0 :=
  by decide +kernel

theorem end51v1 : Certificate (diagram 51) 1 :=
  by decide +kernel

theorem end51v2 : Certificate (diagram 51) 2 :=
  by decide +kernel

theorem end51v3 : Certificate (diagram 51) 3 :=
  by decide +kernel

theorem end51v4 : Certificate (diagram 51) 4 :=
  by decide +kernel

theorem end51v5 : Certificate (diagram 51) 5 :=
  by decide +kernel

theorem end51v6 : Certificate (diagram 51) 6 :=
  by decide +kernel

theorem end51v7 : Certificate (diagram 51) 7 :=
  by decide +kernel

theorem end51v8 : Certificate (diagram 51) 8 :=
  by decide +kernel

theorem end51v9 : Certificate (diagram 51) 9 :=
  by decide +kernel

theorem end51v10 : Certificate (diagram 51) 10 :=
  by decide +kernel

theorem end51v11 : Certificate (diagram 51) 11 :=
  by decide +kernel

theorem case51 (v : Fin 12) : Certificate (diagram 51) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end51v0
  · exact end51v1
  · exact end51v2
  · exact end51v3
  · exact end51v4
  · exact end51v5
  · exact end51v6
  · exact end51v7
  · exact end51v8
  · exact end51v9
  · exact end51v10
  · exact end51v11

end Seven.EndGate.Compute
