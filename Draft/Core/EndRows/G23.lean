module

public import Draft.Core.EndGateFastView

@[expose] public section

/-! # Difference and tip slices for tight ends 58 through 59 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 57, with the square pointing away from the hubs. -/
theorem end58v0 : Certificate (diagram 58) 0 :=
  Fast.certificate (by decide +kernel)

theorem end58v1 : Certificate (diagram 58) 1 :=
  Fast.certificate (by decide +kernel)

theorem end58v2 : Certificate (diagram 58) 2 :=
  Fast.certificate (by decide +kernel)

theorem end58v3 : Certificate (diagram 58) 3 :=
  Fast.certificate (by decide +kernel)

theorem end58v4 : Certificate (diagram 58) 4 :=
  Fast.certificate (by decide +kernel)

theorem end58v5 : Certificate (diagram 58) 5 :=
  Fast.certificate (by decide +kernel)

theorem end58v6 : Certificate (diagram 58) 6 :=
  Fast.certificate (by decide +kernel)

theorem end58v7 : Certificate (diagram 58) 7 :=
  Fast.certificate (by decide +kernel)

theorem end58v8 : Certificate (diagram 58) 8 :=
  Fast.certificate (by decide +kernel)

theorem end58v9 : Certificate (diagram 58) 9 :=
  Fast.certificate (by decide +kernel)

theorem end58v10 : Certificate (diagram 58) 10 :=
  Fast.certificate (by decide +kernel)

theorem end58v11 : Certificate (diagram 58) 11 :=
  Fast.certificate (by decide +kernel)

theorem case58 (v : Fin 12) : Certificate (diagram 58) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end58v0
  · exact end58v1
  · exact end58v2
  · exact end58v3
  · exact end58v4
  · exact end58v5
  · exact end58v6
  · exact end58v7
  · exact end58v8
  · exact end58v9
  · exact end58v10
  · exact end58v11

/-- Width code 57, with the square pointing towards the hubs. -/
theorem end59v0 : Certificate (diagram 59) 0 :=
  Fast.certificate (by decide +kernel)

theorem end59v1 : Certificate (diagram 59) 1 :=
  Fast.certificate (by decide +kernel)

theorem end59v2 : Certificate (diagram 59) 2 :=
  Fast.certificate (by decide +kernel)

theorem end59v3 : Certificate (diagram 59) 3 :=
  Fast.certificate (by decide +kernel)

theorem end59v4 : Certificate (diagram 59) 4 :=
  Fast.certificate (by decide +kernel)

theorem end59v5 : Certificate (diagram 59) 5 :=
  Fast.certificate (by decide +kernel)

theorem end59v6 : Certificate (diagram 59) 6 :=
  Fast.certificate (by decide +kernel)

theorem end59v7 : Certificate (diagram 59) 7 :=
  Fast.certificate (by decide +kernel)

theorem end59v8 : Certificate (diagram 59) 8 :=
  Fast.certificate (by decide +kernel)

theorem end59v9 : Certificate (diagram 59) 9 :=
  Fast.certificate (by decide +kernel)

theorem end59v10 : Certificate (diagram 59) 10 :=
  Fast.certificate (by decide +kernel)

theorem end59v11 : Certificate (diagram 59) 11 :=
  Fast.certificate (by decide +kernel)

theorem case59 (v : Fin 12) : Certificate (diagram 59) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end59v0
  · exact end59v1
  · exact end59v2
  · exact end59v3
  · exact end59v4
  · exact end59v5
  · exact end59v6
  · exact end59v7
  · exact end59v8
  · exact end59v9
  · exact end59v10
  · exact end59v11

end Seven.EndGate.Compute
