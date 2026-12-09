module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 98 through 99 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 85, with the square pointing away from the hubs. -/
theorem end98v0 : Certificate (diagram 98) 0 :=
  by decide +kernel

theorem end98v1 : Certificate (diagram 98) 1 :=
  by decide +kernel

theorem end98v2 : Certificate (diagram 98) 2 :=
  by decide +kernel

theorem end98v3 : Certificate (diagram 98) 3 :=
  by decide +kernel

theorem end98v4 : Certificate (diagram 98) 4 :=
  by decide +kernel

theorem end98v5 : Certificate (diagram 98) 5 :=
  by decide +kernel

theorem end98v6 : Certificate (diagram 98) 6 :=
  by decide +kernel

theorem end98v7 : Certificate (diagram 98) 7 :=
  by decide +kernel

theorem end98v8 : Certificate (diagram 98) 8 :=
  by decide +kernel

theorem end98v9 : Certificate (diagram 98) 9 :=
  by decide +kernel

theorem end98v10 : Certificate (diagram 98) 10 :=
  by decide +kernel

theorem end98v11 : Certificate (diagram 98) 11 :=
  by decide +kernel

theorem case98 (v : Fin 12) : Certificate (diagram 98) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end98v0
  · exact end98v1
  · exact end98v2
  · exact end98v3
  · exact end98v4
  · exact end98v5
  · exact end98v6
  · exact end98v7
  · exact end98v8
  · exact end98v9
  · exact end98v10
  · exact end98v11

/-- Width code 85, with the square pointing towards the hubs. -/
theorem end99v0 : Certificate (diagram 99) 0 :=
  by decide +kernel

theorem end99v1 : Certificate (diagram 99) 1 :=
  by decide +kernel

theorem end99v2 : Certificate (diagram 99) 2 :=
  by decide +kernel

theorem end99v3 : Certificate (diagram 99) 3 :=
  by decide +kernel

theorem end99v4 : Certificate (diagram 99) 4 :=
  by decide +kernel

theorem end99v5 : Certificate (diagram 99) 5 :=
  by decide +kernel

theorem end99v6 : Certificate (diagram 99) 6 :=
  by decide +kernel

theorem end99v7 : Certificate (diagram 99) 7 :=
  by decide +kernel

theorem end99v8 : Certificate (diagram 99) 8 :=
  by decide +kernel

theorem end99v9 : Certificate (diagram 99) 9 :=
  by decide +kernel

theorem end99v10 : Certificate (diagram 99) 10 :=
  by decide +kernel

theorem end99v11 : Certificate (diagram 99) 11 :=
  by decide +kernel

theorem case99 (v : Fin 12) : Certificate (diagram 99) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end99v0
  · exact end99v1
  · exact end99v2
  · exact end99v3
  · exact end99v4
  · exact end99v5
  · exact end99v6
  · exact end99v7
  · exact end99v8
  · exact end99v9
  · exact end99v10
  · exact end99v11

end Seven.EndGate.Compute
