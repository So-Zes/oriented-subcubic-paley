module

public import Draft.Core.EndGateFastView

@[expose] public section

/-! # The twelve boundary views of tight end 108 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 29, with the square pointing away from the hubs. -/
theorem end108v0 : Certificate (diagram 108) 0 :=
  Fast.certificate (by decide +kernel)

theorem end108v1 : Certificate (diagram 108) 1 :=
  Fast.certificate (by decide +kernel)

theorem end108v2 : Certificate (diagram 108) 2 :=
  Fast.certificate (by decide +kernel)

theorem end108v3 : Certificate (diagram 108) 3 :=
  Fast.certificate (by decide +kernel)

theorem end108v4 : Certificate (diagram 108) 4 :=
  Fast.certificate (by decide +kernel)

theorem end108v5 : Certificate (diagram 108) 5 :=
  Fast.certificate (by decide +kernel)

theorem end108v6 : Certificate (diagram 108) 6 :=
  Fast.certificate (by decide +kernel)

theorem end108v7 : Certificate (diagram 108) 7 :=
  Fast.certificate (by decide +kernel)

theorem end108v8 : Certificate (diagram 108) 8 :=
  Fast.certificate (by decide +kernel)

theorem end108v9 : Certificate (diagram 108) 9 :=
  Fast.certificate (by decide +kernel)

theorem end108v10 : Certificate (diagram 108) 10 :=
  Fast.certificate (by decide +kernel)

theorem end108v11 : Certificate (diagram 108) 11 :=
  Fast.certificate (by decide +kernel)

theorem case108 (v : Fin 12) : Certificate (diagram 108) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end108v0
  · exact end108v1
  · exact end108v2
  · exact end108v3
  · exact end108v4
  · exact end108v5
  · exact end108v6
  · exact end108v7
  · exact end108v8
  · exact end108v9
  · exact end108v10
  · exact end108v11

end Seven.EndGate.Compute
