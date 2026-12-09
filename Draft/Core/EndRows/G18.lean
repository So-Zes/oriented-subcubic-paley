module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 48 through 49 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 489, with the square pointing away from the hubs. -/
theorem end48v0 : Certificate (diagram 48) 0 :=
  by decide +kernel

theorem end48v1 : Certificate (diagram 48) 1 :=
  by decide +kernel

theorem end48v2 : Certificate (diagram 48) 2 :=
  by decide +kernel

theorem end48v3 : Certificate (diagram 48) 3 :=
  by decide +kernel

theorem end48v4 : Certificate (diagram 48) 4 :=
  by decide +kernel

theorem end48v5 : Certificate (diagram 48) 5 :=
  by decide +kernel

theorem end48v6 : Certificate (diagram 48) 6 :=
  by decide +kernel

theorem end48v7 : Certificate (diagram 48) 7 :=
  by decide +kernel

theorem end48v8 : Certificate (diagram 48) 8 :=
  by decide +kernel

theorem end48v9 : Certificate (diagram 48) 9 :=
  by decide +kernel

theorem end48v10 : Certificate (diagram 48) 10 :=
  by decide +kernel

theorem end48v11 : Certificate (diagram 48) 11 :=
  by decide +kernel

theorem case48 (v : Fin 12) : Certificate (diagram 48) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end48v0
  · exact end48v1
  · exact end48v2
  · exact end48v3
  · exact end48v4
  · exact end48v5
  · exact end48v6
  · exact end48v7
  · exact end48v8
  · exact end48v9
  · exact end48v10
  · exact end48v11

/-- Width code 489, with the square pointing towards the hubs. -/
theorem end49v0 : Certificate (diagram 49) 0 :=
  by decide +kernel

theorem end49v1 : Certificate (diagram 49) 1 :=
  by decide +kernel

theorem end49v2 : Certificate (diagram 49) 2 :=
  by decide +kernel

theorem end49v3 : Certificate (diagram 49) 3 :=
  by decide +kernel

theorem end49v4 : Certificate (diagram 49) 4 :=
  by decide +kernel

theorem end49v5 : Certificate (diagram 49) 5 :=
  by decide +kernel

theorem end49v6 : Certificate (diagram 49) 6 :=
  by decide +kernel

theorem end49v7 : Certificate (diagram 49) 7 :=
  by decide +kernel

theorem end49v8 : Certificate (diagram 49) 8 :=
  by decide +kernel

theorem end49v9 : Certificate (diagram 49) 9 :=
  by decide +kernel

theorem end49v10 : Certificate (diagram 49) 10 :=
  by decide +kernel

theorem end49v11 : Certificate (diagram 49) 11 :=
  by decide +kernel

theorem case49 (v : Fin 12) : Certificate (diagram 49) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end49v0
  · exact end49v1
  · exact end49v2
  · exact end49v3
  · exact end49v4
  · exact end49v5
  · exact end49v6
  · exact end49v7
  · exact end49v8
  · exact end49v9
  · exact end49v10
  · exact end49v11

end Seven.EndGate.Compute
