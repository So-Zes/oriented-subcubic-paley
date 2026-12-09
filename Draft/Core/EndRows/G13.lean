module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 38 through 39 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 171, with the square pointing away from the hubs. -/
theorem end38v0 : Certificate (diagram 38) 0 :=
  by decide +kernel

theorem end38v1 : Certificate (diagram 38) 1 :=
  by decide +kernel

theorem end38v2 : Certificate (diagram 38) 2 :=
  by decide +kernel

theorem end38v3 : Certificate (diagram 38) 3 :=
  by decide +kernel

theorem end38v4 : Certificate (diagram 38) 4 :=
  by decide +kernel

theorem end38v5 : Certificate (diagram 38) 5 :=
  by decide +kernel

theorem end38v6 : Certificate (diagram 38) 6 :=
  by decide +kernel

theorem end38v7 : Certificate (diagram 38) 7 :=
  by decide +kernel

theorem end38v8 : Certificate (diagram 38) 8 :=
  by decide +kernel

theorem end38v9 : Certificate (diagram 38) 9 :=
  by decide +kernel

theorem end38v10 : Certificate (diagram 38) 10 :=
  by decide +kernel

theorem end38v11 : Certificate (diagram 38) 11 :=
  by decide +kernel

theorem case38 (v : Fin 12) : Certificate (diagram 38) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end38v0
  · exact end38v1
  · exact end38v2
  · exact end38v3
  · exact end38v4
  · exact end38v5
  · exact end38v6
  · exact end38v7
  · exact end38v8
  · exact end38v9
  · exact end38v10
  · exact end38v11

/-- Width code 171, with the square pointing towards the hubs. -/
theorem end39v0 : Certificate (diagram 39) 0 :=
  by decide +kernel

theorem end39v1 : Certificate (diagram 39) 1 :=
  by decide +kernel

theorem end39v2 : Certificate (diagram 39) 2 :=
  by decide +kernel

theorem end39v3 : Certificate (diagram 39) 3 :=
  by decide +kernel

theorem end39v4 : Certificate (diagram 39) 4 :=
  by decide +kernel

theorem end39v5 : Certificate (diagram 39) 5 :=
  by decide +kernel

theorem end39v6 : Certificate (diagram 39) 6 :=
  by decide +kernel

theorem end39v7 : Certificate (diagram 39) 7 :=
  by decide +kernel

theorem end39v8 : Certificate (diagram 39) 8 :=
  by decide +kernel

theorem end39v9 : Certificate (diagram 39) 9 :=
  by decide +kernel

theorem end39v10 : Certificate (diagram 39) 10 :=
  by decide +kernel

theorem end39v11 : Certificate (diagram 39) 11 :=
  by decide +kernel

theorem case39 (v : Fin 12) : Certificate (diagram 39) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end39v0
  · exact end39v1
  · exact end39v2
  · exact end39v3
  · exact end39v4
  · exact end39v5
  · exact end39v6
  · exact end39v7
  · exact end39v8
  · exact end39v9
  · exact end39v10
  · exact end39v11

end Seven.EndGate.Compute
