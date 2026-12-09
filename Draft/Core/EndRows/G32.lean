module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 76 through 77 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 487, with the square pointing away from the hubs. -/
theorem end76v0 : Certificate (diagram 76) 0 :=
  by decide +kernel

theorem end76v1 : Certificate (diagram 76) 1 :=
  by decide +kernel

theorem end76v2 : Certificate (diagram 76) 2 :=
  by decide +kernel

theorem end76v3 : Certificate (diagram 76) 3 :=
  by decide +kernel

theorem end76v4 : Certificate (diagram 76) 4 :=
  by decide +kernel

theorem end76v5 : Certificate (diagram 76) 5 :=
  by decide +kernel

theorem end76v6 : Certificate (diagram 76) 6 :=
  by decide +kernel

theorem end76v7 : Certificate (diagram 76) 7 :=
  by decide +kernel

theorem end76v8 : Certificate (diagram 76) 8 :=
  by decide +kernel

theorem end76v9 : Certificate (diagram 76) 9 :=
  by decide +kernel

theorem end76v10 : Certificate (diagram 76) 10 :=
  by decide +kernel

theorem end76v11 : Certificate (diagram 76) 11 :=
  by decide +kernel

theorem case76 (v : Fin 12) : Certificate (diagram 76) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end76v0
  · exact end76v1
  · exact end76v2
  · exact end76v3
  · exact end76v4
  · exact end76v5
  · exact end76v6
  · exact end76v7
  · exact end76v8
  · exact end76v9
  · exact end76v10
  · exact end76v11

/-- Width code 487, with the square pointing towards the hubs. -/
theorem end77v0 : Certificate (diagram 77) 0 :=
  by decide +kernel

theorem end77v1 : Certificate (diagram 77) 1 :=
  by decide +kernel

theorem end77v2 : Certificate (diagram 77) 2 :=
  by decide +kernel

theorem end77v3 : Certificate (diagram 77) 3 :=
  by decide +kernel

theorem end77v4 : Certificate (diagram 77) 4 :=
  by decide +kernel

theorem end77v5 : Certificate (diagram 77) 5 :=
  by decide +kernel

theorem end77v6 : Certificate (diagram 77) 6 :=
  by decide +kernel

theorem end77v7 : Certificate (diagram 77) 7 :=
  by decide +kernel

theorem end77v8 : Certificate (diagram 77) 8 :=
  by decide +kernel

theorem end77v9 : Certificate (diagram 77) 9 :=
  by decide +kernel

theorem end77v10 : Certificate (diagram 77) 10 :=
  by decide +kernel

theorem end77v11 : Certificate (diagram 77) 11 :=
  by decide +kernel

theorem case77 (v : Fin 12) : Certificate (diagram 77) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end77v0
  · exact end77v1
  · exact end77v2
  · exact end77v3
  · exact end77v4
  · exact end77v5
  · exact end77v6
  · exact end77v7
  · exact end77v8
  · exact end77v9
  · exact end77v10
  · exact end77v11

end Seven.EndGate.Compute
