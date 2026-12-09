module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 90 through 91 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 91, with the square pointing away from the hubs. -/
theorem end90v0 : Certificate (diagram 90) 0 :=
  by decide +kernel

theorem end90v1 : Certificate (diagram 90) 1 :=
  by decide +kernel

theorem end90v2 : Certificate (diagram 90) 2 :=
  by decide +kernel

theorem end90v3 : Certificate (diagram 90) 3 :=
  by decide +kernel

theorem end90v4 : Certificate (diagram 90) 4 :=
  by decide +kernel

theorem end90v5 : Certificate (diagram 90) 5 :=
  by decide +kernel

theorem end90v6 : Certificate (diagram 90) 6 :=
  by decide +kernel

theorem end90v7 : Certificate (diagram 90) 7 :=
  by decide +kernel

theorem end90v8 : Certificate (diagram 90) 8 :=
  by decide +kernel

theorem end90v9 : Certificate (diagram 90) 9 :=
  by decide +kernel

theorem end90v10 : Certificate (diagram 90) 10 :=
  by decide +kernel

theorem end90v11 : Certificate (diagram 90) 11 :=
  by decide +kernel

theorem case90 (v : Fin 12) : Certificate (diagram 90) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end90v0
  · exact end90v1
  · exact end90v2
  · exact end90v3
  · exact end90v4
  · exact end90v5
  · exact end90v6
  · exact end90v7
  · exact end90v8
  · exact end90v9
  · exact end90v10
  · exact end90v11

/-- Width code 91, with the square pointing towards the hubs. -/
theorem end91v0 : Certificate (diagram 91) 0 :=
  by decide +kernel

theorem end91v1 : Certificate (diagram 91) 1 :=
  by decide +kernel

theorem end91v2 : Certificate (diagram 91) 2 :=
  by decide +kernel

theorem end91v3 : Certificate (diagram 91) 3 :=
  by decide +kernel

theorem end91v4 : Certificate (diagram 91) 4 :=
  by decide +kernel

theorem end91v5 : Certificate (diagram 91) 5 :=
  by decide +kernel

theorem end91v6 : Certificate (diagram 91) 6 :=
  by decide +kernel

theorem end91v7 : Certificate (diagram 91) 7 :=
  by decide +kernel

theorem end91v8 : Certificate (diagram 91) 8 :=
  by decide +kernel

theorem end91v9 : Certificate (diagram 91) 9 :=
  by decide +kernel

theorem end91v10 : Certificate (diagram 91) 10 :=
  by decide +kernel

theorem end91v11 : Certificate (diagram 91) 11 :=
  by decide +kernel

theorem case91 (v : Fin 12) : Certificate (diagram 91) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end91v0
  · exact end91v1
  · exact end91v2
  · exact end91v3
  · exact end91v4
  · exact end91v5
  · exact end91v6
  · exact end91v7
  · exact end91v8
  · exact end91v9
  · exact end91v10
  · exact end91v11

end Seven.EndGate.Compute
