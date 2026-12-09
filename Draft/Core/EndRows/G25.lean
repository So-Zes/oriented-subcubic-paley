module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 62 through 63 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 93, with the square pointing away from the hubs. -/
theorem end62v0 : Certificate (diagram 62) 0 :=
  by decide +kernel

theorem end62v1 : Certificate (diagram 62) 1 :=
  by decide +kernel

theorem end62v2 : Certificate (diagram 62) 2 :=
  by decide +kernel

theorem end62v3 : Certificate (diagram 62) 3 :=
  by decide +kernel

theorem end62v4 : Certificate (diagram 62) 4 :=
  by decide +kernel

theorem end62v5 : Certificate (diagram 62) 5 :=
  by decide +kernel

theorem end62v6 : Certificate (diagram 62) 6 :=
  by decide +kernel

theorem end62v7 : Certificate (diagram 62) 7 :=
  by decide +kernel

theorem end62v8 : Certificate (diagram 62) 8 :=
  by decide +kernel

theorem end62v9 : Certificate (diagram 62) 9 :=
  by decide +kernel

theorem end62v10 : Certificate (diagram 62) 10 :=
  by decide +kernel

theorem end62v11 : Certificate (diagram 62) 11 :=
  by decide +kernel

theorem case62 (v : Fin 12) : Certificate (diagram 62) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end62v0
  · exact end62v1
  · exact end62v2
  · exact end62v3
  · exact end62v4
  · exact end62v5
  · exact end62v6
  · exact end62v7
  · exact end62v8
  · exact end62v9
  · exact end62v10
  · exact end62v11

/-- Width code 93, with the square pointing towards the hubs. -/
theorem end63v0 : Certificate (diagram 63) 0 :=
  by decide +kernel

theorem end63v1 : Certificate (diagram 63) 1 :=
  by decide +kernel

theorem end63v2 : Certificate (diagram 63) 2 :=
  by decide +kernel

theorem end63v3 : Certificate (diagram 63) 3 :=
  by decide +kernel

theorem end63v4 : Certificate (diagram 63) 4 :=
  by decide +kernel

theorem end63v5 : Certificate (diagram 63) 5 :=
  by decide +kernel

theorem end63v6 : Certificate (diagram 63) 6 :=
  by decide +kernel

theorem end63v7 : Certificate (diagram 63) 7 :=
  by decide +kernel

theorem end63v8 : Certificate (diagram 63) 8 :=
  by decide +kernel

theorem end63v9 : Certificate (diagram 63) 9 :=
  by decide +kernel

theorem end63v10 : Certificate (diagram 63) 10 :=
  by decide +kernel

theorem end63v11 : Certificate (diagram 63) 11 :=
  by decide +kernel

theorem case63 (v : Fin 12) : Certificate (diagram 63) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end63v0
  · exact end63v1
  · exact end63v2
  · exact end63v3
  · exact end63v4
  · exact end63v5
  · exact end63v6
  · exact end63v7
  · exact end63v8
  · exact end63v9
  · exact end63v10
  · exact end63v11

end Seven.EndGate.Compute
