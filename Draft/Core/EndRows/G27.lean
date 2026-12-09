module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 66 through 67 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 21, with the square pointing away from the hubs. -/
theorem end66v0 : Certificate (diagram 66) 0 :=
  by decide +kernel

theorem end66v1 : Certificate (diagram 66) 1 :=
  by decide +kernel

theorem end66v2 : Certificate (diagram 66) 2 :=
  by decide +kernel

theorem end66v3 : Certificate (diagram 66) 3 :=
  by decide +kernel

theorem end66v4 : Certificate (diagram 66) 4 :=
  by decide +kernel

theorem end66v5 : Certificate (diagram 66) 5 :=
  by decide +kernel

theorem end66v6 : Certificate (diagram 66) 6 :=
  by decide +kernel

theorem end66v7 : Certificate (diagram 66) 7 :=
  by decide +kernel

theorem end66v8 : Certificate (diagram 66) 8 :=
  by decide +kernel

theorem end66v9 : Certificate (diagram 66) 9 :=
  by decide +kernel

theorem end66v10 : Certificate (diagram 66) 10 :=
  by decide +kernel

theorem end66v11 : Certificate (diagram 66) 11 :=
  by decide +kernel

theorem case66 (v : Fin 12) : Certificate (diagram 66) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end66v0
  · exact end66v1
  · exact end66v2
  · exact end66v3
  · exact end66v4
  · exact end66v5
  · exact end66v6
  · exact end66v7
  · exact end66v8
  · exact end66v9
  · exact end66v10
  · exact end66v11

/-- Width code 21, with the square pointing towards the hubs. -/
theorem end67v0 : Certificate (diagram 67) 0 :=
  by decide +kernel

theorem end67v1 : Certificate (diagram 67) 1 :=
  by decide +kernel

theorem end67v2 : Certificate (diagram 67) 2 :=
  by decide +kernel

theorem end67v3 : Certificate (diagram 67) 3 :=
  by decide +kernel

theorem end67v4 : Certificate (diagram 67) 4 :=
  by decide +kernel

theorem end67v5 : Certificate (diagram 67) 5 :=
  by decide +kernel

theorem end67v6 : Certificate (diagram 67) 6 :=
  by decide +kernel

theorem end67v7 : Certificate (diagram 67) 7 :=
  by decide +kernel

theorem end67v8 : Certificate (diagram 67) 8 :=
  by decide +kernel

theorem end67v9 : Certificate (diagram 67) 9 :=
  by decide +kernel

theorem end67v10 : Certificate (diagram 67) 10 :=
  by decide +kernel

theorem end67v11 : Certificate (diagram 67) 11 :=
  by decide +kernel

theorem case67 (v : Fin 12) : Certificate (diagram 67) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end67v0
  · exact end67v1
  · exact end67v2
  · exact end67v3
  · exact end67v4
  · exact end67v5
  · exact end67v6
  · exact end67v7
  · exact end67v8
  · exact end67v9
  · exact end67v10
  · exact end67v11

end Seven.EndGate.Compute
