module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 56 through 57 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 111, with the square pointing away from the hubs. -/
theorem end56v0 : Certificate (diagram 56) 0 :=
  by decide +kernel

theorem end56v1 : Certificate (diagram 56) 1 :=
  by decide +kernel

theorem end56v2 : Certificate (diagram 56) 2 :=
  by decide +kernel

theorem end56v3 : Certificate (diagram 56) 3 :=
  by decide +kernel

theorem end56v4 : Certificate (diagram 56) 4 :=
  by decide +kernel

theorem end56v5 : Certificate (diagram 56) 5 :=
  by decide +kernel

theorem end56v6 : Certificate (diagram 56) 6 :=
  by decide +kernel

theorem end56v7 : Certificate (diagram 56) 7 :=
  by decide +kernel

theorem end56v8 : Certificate (diagram 56) 8 :=
  by decide +kernel

theorem end56v9 : Certificate (diagram 56) 9 :=
  by decide +kernel

theorem end56v10 : Certificate (diagram 56) 10 :=
  by decide +kernel

theorem end56v11 : Certificate (diagram 56) 11 :=
  by decide +kernel

theorem case56 (v : Fin 12) : Certificate (diagram 56) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end56v0
  · exact end56v1
  · exact end56v2
  · exact end56v3
  · exact end56v4
  · exact end56v5
  · exact end56v6
  · exact end56v7
  · exact end56v8
  · exact end56v9
  · exact end56v10
  · exact end56v11

/-- Width code 111, with the square pointing towards the hubs. -/
theorem end57v0 : Certificate (diagram 57) 0 :=
  by decide +kernel

theorem end57v1 : Certificate (diagram 57) 1 :=
  by decide +kernel

theorem end57v2 : Certificate (diagram 57) 2 :=
  by decide +kernel

theorem end57v3 : Certificate (diagram 57) 3 :=
  by decide +kernel

theorem end57v4 : Certificate (diagram 57) 4 :=
  by decide +kernel

theorem end57v5 : Certificate (diagram 57) 5 :=
  by decide +kernel

theorem end57v6 : Certificate (diagram 57) 6 :=
  by decide +kernel

theorem end57v7 : Certificate (diagram 57) 7 :=
  by decide +kernel

theorem end57v8 : Certificate (diagram 57) 8 :=
  by decide +kernel

theorem end57v9 : Certificate (diagram 57) 9 :=
  by decide +kernel

theorem end57v10 : Certificate (diagram 57) 10 :=
  by decide +kernel

theorem end57v11 : Certificate (diagram 57) 11 :=
  by decide +kernel

theorem case57 (v : Fin 12) : Certificate (diagram 57) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end57v0
  · exact end57v1
  · exact end57v2
  · exact end57v3
  · exact end57v4
  · exact end57v5
  · exact end57v6
  · exact end57v7
  · exact end57v8
  · exact end57v9
  · exact end57v10
  · exact end57v11

end Seven.EndGate.Compute
