module

public import Draft.Core.EndGateFastView

@[expose] public section

/-! # The twelve boundary views of tight end 109 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 29, with the square pointing towards the hubs. -/
theorem end109v0 : Certificate (diagram 109) 0 :=
  Fast.certificate (by decide +kernel)

theorem end109v1 : Certificate (diagram 109) 1 :=
  Fast.certificate (by decide +kernel)

theorem end109v2 : Certificate (diagram 109) 2 :=
  Fast.certificate (by decide +kernel)

theorem end109v3 : Certificate (diagram 109) 3 :=
  Fast.certificate (by decide +kernel)

theorem end109v4 : Certificate (diagram 109) 4 :=
  Fast.certificate (by decide +kernel)

theorem end109v5 : Certificate (diagram 109) 5 :=
  Fast.certificate (by decide +kernel)

theorem end109v6 : Certificate (diagram 109) 6 :=
  Fast.certificate (by decide +kernel)

theorem end109v7 : Certificate (diagram 109) 7 :=
  Fast.certificate (by decide +kernel)

theorem end109v8 : Certificate (diagram 109) 8 :=
  Fast.certificate (by decide +kernel)

theorem end109v9 : Certificate (diagram 109) 9 :=
  Fast.certificate (by decide +kernel)

theorem end109v10 : Certificate (diagram 109) 10 :=
  Fast.certificate (by decide +kernel)

theorem end109v11 : Certificate (diagram 109) 11 :=
  Fast.certificate (by decide +kernel)

theorem case109 (v : Fin 12) : Certificate (diagram 109) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end109v0
  · exact end109v1
  · exact end109v2
  · exact end109v3
  · exact end109v4
  · exact end109v5
  · exact end109v6
  · exact end109v7
  · exact end109v8
  · exact end109v9
  · exact end109v10
  · exact end109v11

end Seven.EndGate.Compute
