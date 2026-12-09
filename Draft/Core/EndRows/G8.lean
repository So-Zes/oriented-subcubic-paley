module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 28 through 29 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 189, with the square pointing away from the hubs. -/
theorem end28v0 : Certificate (diagram 28) 0 :=
  by decide +kernel

theorem end28v1 : Certificate (diagram 28) 1 :=
  by decide +kernel

theorem end28v2 : Certificate (diagram 28) 2 :=
  by decide +kernel

theorem end28v3 : Certificate (diagram 28) 3 :=
  by decide +kernel

theorem end28v4 : Certificate (diagram 28) 4 :=
  by decide +kernel

theorem end28v5 : Certificate (diagram 28) 5 :=
  by decide +kernel

theorem end28v6 : Certificate (diagram 28) 6 :=
  by decide +kernel

theorem end28v7 : Certificate (diagram 28) 7 :=
  by decide +kernel

theorem end28v8 : Certificate (diagram 28) 8 :=
  by decide +kernel

theorem end28v9 : Certificate (diagram 28) 9 :=
  by decide +kernel

theorem end28v10 : Certificate (diagram 28) 10 :=
  by decide +kernel

theorem end28v11 : Certificate (diagram 28) 11 :=
  by decide +kernel

theorem case28 (v : Fin 12) : Certificate (diagram 28) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end28v0
  · exact end28v1
  · exact end28v2
  · exact end28v3
  · exact end28v4
  · exact end28v5
  · exact end28v6
  · exact end28v7
  · exact end28v8
  · exact end28v9
  · exact end28v10
  · exact end28v11

/-- Width code 189, with the square pointing towards the hubs. -/
theorem end29v0 : Certificate (diagram 29) 0 :=
  by decide +kernel

theorem end29v1 : Certificate (diagram 29) 1 :=
  by decide +kernel

theorem end29v2 : Certificate (diagram 29) 2 :=
  by decide +kernel

theorem end29v3 : Certificate (diagram 29) 3 :=
  by decide +kernel

theorem end29v4 : Certificate (diagram 29) 4 :=
  by decide +kernel

theorem end29v5 : Certificate (diagram 29) 5 :=
  by decide +kernel

theorem end29v6 : Certificate (diagram 29) 6 :=
  by decide +kernel

theorem end29v7 : Certificate (diagram 29) 7 :=
  by decide +kernel

theorem end29v8 : Certificate (diagram 29) 8 :=
  by decide +kernel

theorem end29v9 : Certificate (diagram 29) 9 :=
  by decide +kernel

theorem end29v10 : Certificate (diagram 29) 10 :=
  by decide +kernel

theorem end29v11 : Certificate (diagram 29) 11 :=
  by decide +kernel

theorem case29 (v : Fin 12) : Certificate (diagram 29) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end29v0
  · exact end29v1
  · exact end29v2
  · exact end29v3
  · exact end29v4
  · exact end29v5
  · exact end29v6
  · exact end29v7
  · exact end29v8
  · exact end29v9
  · exact end29v10
  · exact end29v11

end Seven.EndGate.Compute
