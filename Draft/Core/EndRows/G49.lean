module

public import Draft.Core.EndGateFastView

@[expose] public section

/-! # Difference and tip slices for tight ends 110 through 111 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 11, with the square pointing away from the hubs. -/
theorem end110v0 : Certificate (diagram 110) 0 :=
  Fast.certificate (by decide +kernel)

theorem end110v1 : Certificate (diagram 110) 1 :=
  Fast.certificate (by decide +kernel)

theorem end110v2 : Certificate (diagram 110) 2 :=
  Fast.certificate (by decide +kernel)

theorem end110v3 : Certificate (diagram 110) 3 :=
  Fast.certificate (by decide +kernel)

theorem end110v4 : Certificate (diagram 110) 4 :=
  Fast.certificate (by decide +kernel)

theorem end110v5 : Certificate (diagram 110) 5 :=
  Fast.certificate (by decide +kernel)

theorem end110v6 : Certificate (diagram 110) 6 :=
  Fast.certificate (by decide +kernel)

theorem end110v7 : Certificate (diagram 110) 7 :=
  Fast.certificate (by decide +kernel)

theorem end110v8 : Certificate (diagram 110) 8 :=
  Fast.certificate (by decide +kernel)

theorem end110v9 : Certificate (diagram 110) 9 :=
  Fast.certificate (by decide +kernel)

theorem end110v10 : Certificate (diagram 110) 10 :=
  Fast.certificate (by decide +kernel)

theorem end110v11 : Certificate (diagram 110) 11 :=
  Fast.certificate (by decide +kernel)

theorem case110 (v : Fin 12) : Certificate (diagram 110) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end110v0
  · exact end110v1
  · exact end110v2
  · exact end110v3
  · exact end110v4
  · exact end110v5
  · exact end110v6
  · exact end110v7
  · exact end110v8
  · exact end110v9
  · exact end110v10
  · exact end110v11

/-- Width code 11, with the square pointing towards the hubs. -/
theorem end111v0 : Certificate (diagram 111) 0 :=
  Fast.certificate (by decide +kernel)

theorem end111v1 : Certificate (diagram 111) 1 :=
  Fast.certificate (by decide +kernel)

theorem end111v2 : Certificate (diagram 111) 2 :=
  Fast.certificate (by decide +kernel)

theorem end111v3 : Certificate (diagram 111) 3 :=
  Fast.certificate (by decide +kernel)

theorem end111v4 : Certificate (diagram 111) 4 :=
  Fast.certificate (by decide +kernel)

theorem end111v5 : Certificate (diagram 111) 5 :=
  Fast.certificate (by decide +kernel)

theorem end111v6 : Certificate (diagram 111) 6 :=
  Fast.certificate (by decide +kernel)

theorem end111v7 : Certificate (diagram 111) 7 :=
  Fast.certificate (by decide +kernel)

theorem end111v8 : Certificate (diagram 111) 8 :=
  Fast.certificate (by decide +kernel)

theorem end111v9 : Certificate (diagram 111) 9 :=
  Fast.certificate (by decide +kernel)

theorem end111v10 : Certificate (diagram 111) 10 :=
  Fast.certificate (by decide +kernel)

theorem end111v11 : Certificate (diagram 111) 11 :=
  Fast.certificate (by decide +kernel)

theorem case111 (v : Fin 12) : Certificate (diagram 111) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end111v0
  · exact end111v1
  · exact end111v2
  · exact end111v3
  · exact end111v4
  · exact end111v5
  · exact end111v6
  · exact end111v7
  · exact end111v8
  · exact end111v9
  · exact end111v10
  · exact end111v11

end Seven.EndGate.Compute
