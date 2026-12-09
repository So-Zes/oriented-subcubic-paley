module

public import Draft.Core.EndGateFastView

@[expose] public section

/-! # Difference and tip slices for tight ends 44 through 45 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 261, with the square pointing away from the hubs. -/
theorem end44v0 : Certificate (diagram 44) 0 :=
  Fast.certificate (by decide +kernel)

theorem end44v1 : Certificate (diagram 44) 1 :=
  Fast.certificate (by decide +kernel)

theorem end44v2 : Certificate (diagram 44) 2 :=
  Fast.certificate (by decide +kernel)

theorem end44v3 : Certificate (diagram 44) 3 :=
  Fast.certificate (by decide +kernel)

theorem end44v4 : Certificate (diagram 44) 4 :=
  Fast.certificate (by decide +kernel)

theorem end44v5 : Certificate (diagram 44) 5 :=
  Fast.certificate (by decide +kernel)

theorem end44v6 : Certificate (diagram 44) 6 :=
  Fast.certificate (by decide +kernel)

theorem end44v7 : Certificate (diagram 44) 7 :=
  Fast.certificate (by decide +kernel)

theorem end44v8 : Certificate (diagram 44) 8 :=
  Fast.certificate (by decide +kernel)

theorem end44v9 : Certificate (diagram 44) 9 :=
  Fast.certificate (by decide +kernel)

theorem end44v10 : Certificate (diagram 44) 10 :=
  Fast.certificate (by decide +kernel)

theorem end44v11 : Certificate (diagram 44) 11 :=
  Fast.certificate (by decide +kernel)

theorem case44 (v : Fin 12) : Certificate (diagram 44) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end44v0
  · exact end44v1
  · exact end44v2
  · exact end44v3
  · exact end44v4
  · exact end44v5
  · exact end44v6
  · exact end44v7
  · exact end44v8
  · exact end44v9
  · exact end44v10
  · exact end44v11

/-- Width code 261, with the square pointing towards the hubs. -/
theorem end45v0 : Certificate (diagram 45) 0 :=
  Fast.certificate (by decide +kernel)

theorem end45v1 : Certificate (diagram 45) 1 :=
  Fast.certificate (by decide +kernel)

theorem end45v2 : Certificate (diagram 45) 2 :=
  Fast.certificate (by decide +kernel)

theorem end45v3 : Certificate (diagram 45) 3 :=
  Fast.certificate (by decide +kernel)

theorem end45v4 : Certificate (diagram 45) 4 :=
  Fast.certificate (by decide +kernel)

theorem end45v5 : Certificate (diagram 45) 5 :=
  Fast.certificate (by decide +kernel)

theorem end45v6 : Certificate (diagram 45) 6 :=
  Fast.certificate (by decide +kernel)

theorem end45v7 : Certificate (diagram 45) 7 :=
  Fast.certificate (by decide +kernel)

theorem end45v8 : Certificate (diagram 45) 8 :=
  Fast.certificate (by decide +kernel)

theorem end45v9 : Certificate (diagram 45) 9 :=
  Fast.certificate (by decide +kernel)

theorem end45v10 : Certificate (diagram 45) 10 :=
  Fast.certificate (by decide +kernel)

theorem end45v11 : Certificate (diagram 45) 11 :=
  Fast.certificate (by decide +kernel)

theorem case45 (v : Fin 12) : Certificate (diagram 45) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end45v0
  · exact end45v1
  · exact end45v2
  · exact end45v3
  · exact end45v4
  · exact end45v5
  · exact end45v6
  · exact end45v7
  · exact end45v8
  · exact end45v9
  · exact end45v10
  · exact end45v11

end Seven.EndGate.Compute
