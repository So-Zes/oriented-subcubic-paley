module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 52 through 53 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 165, with the square pointing away from the hubs. -/
theorem end52v0 : Certificate (diagram 52) 0 :=
  by decide +kernel

theorem end52v1 : Certificate (diagram 52) 1 :=
  by decide +kernel

theorem end52v2 : Certificate (diagram 52) 2 :=
  by decide +kernel

theorem end52v3 : Certificate (diagram 52) 3 :=
  by decide +kernel

theorem end52v4 : Certificate (diagram 52) 4 :=
  by decide +kernel

theorem end52v5 : Certificate (diagram 52) 5 :=
  by decide +kernel

theorem end52v6 : Certificate (diagram 52) 6 :=
  by decide +kernel

theorem end52v7 : Certificate (diagram 52) 7 :=
  by decide +kernel

theorem end52v8 : Certificate (diagram 52) 8 :=
  by decide +kernel

theorem end52v9 : Certificate (diagram 52) 9 :=
  by decide +kernel

theorem end52v10 : Certificate (diagram 52) 10 :=
  by decide +kernel

theorem end52v11 : Certificate (diagram 52) 11 :=
  by decide +kernel

theorem case52 (v : Fin 12) : Certificate (diagram 52) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end52v0
  · exact end52v1
  · exact end52v2
  · exact end52v3
  · exact end52v4
  · exact end52v5
  · exact end52v6
  · exact end52v7
  · exact end52v8
  · exact end52v9
  · exact end52v10
  · exact end52v11

/-- Width code 165, with the square pointing towards the hubs. -/
theorem end53v0 : Certificate (diagram 53) 0 :=
  by decide +kernel

theorem end53v1 : Certificate (diagram 53) 1 :=
  by decide +kernel

theorem end53v2 : Certificate (diagram 53) 2 :=
  by decide +kernel

theorem end53v3 : Certificate (diagram 53) 3 :=
  by decide +kernel

theorem end53v4 : Certificate (diagram 53) 4 :=
  by decide +kernel

theorem end53v5 : Certificate (diagram 53) 5 :=
  by decide +kernel

theorem end53v6 : Certificate (diagram 53) 6 :=
  by decide +kernel

theorem end53v7 : Certificate (diagram 53) 7 :=
  by decide +kernel

theorem end53v8 : Certificate (diagram 53) 8 :=
  by decide +kernel

theorem end53v9 : Certificate (diagram 53) 9 :=
  by decide +kernel

theorem end53v10 : Certificate (diagram 53) 10 :=
  by decide +kernel

theorem end53v11 : Certificate (diagram 53) 11 :=
  by decide +kernel

theorem case53 (v : Fin 12) : Certificate (diagram 53) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end53v0
  · exact end53v1
  · exact end53v2
  · exact end53v3
  · exact end53v4
  · exact end53v5
  · exact end53v6
  · exact end53v7
  · exact end53v8
  · exact end53v9
  · exact end53v10
  · exact end53v11

end Seven.EndGate.Compute
