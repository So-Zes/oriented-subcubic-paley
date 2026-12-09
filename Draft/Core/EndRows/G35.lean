module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 82 through 83 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 271, with the square pointing away from the hubs. -/
theorem end82v0 : Certificate (diagram 82) 0 :=
  by decide +kernel

theorem end82v1 : Certificate (diagram 82) 1 :=
  by decide +kernel

theorem end82v2 : Certificate (diagram 82) 2 :=
  by decide +kernel

theorem end82v3 : Certificate (diagram 82) 3 :=
  by decide +kernel

theorem end82v4 : Certificate (diagram 82) 4 :=
  by decide +kernel

theorem end82v5 : Certificate (diagram 82) 5 :=
  by decide +kernel

theorem end82v6 : Certificate (diagram 82) 6 :=
  by decide +kernel

theorem end82v7 : Certificate (diagram 82) 7 :=
  by decide +kernel

theorem end82v8 : Certificate (diagram 82) 8 :=
  by decide +kernel

theorem end82v9 : Certificate (diagram 82) 9 :=
  by decide +kernel

theorem end82v10 : Certificate (diagram 82) 10 :=
  by decide +kernel

theorem end82v11 : Certificate (diagram 82) 11 :=
  by decide +kernel

theorem case82 (v : Fin 12) : Certificate (diagram 82) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end82v0
  · exact end82v1
  · exact end82v2
  · exact end82v3
  · exact end82v4
  · exact end82v5
  · exact end82v6
  · exact end82v7
  · exact end82v8
  · exact end82v9
  · exact end82v10
  · exact end82v11

/-- Width code 271, with the square pointing towards the hubs. -/
theorem end83v0 : Certificate (diagram 83) 0 :=
  by decide +kernel

theorem end83v1 : Certificate (diagram 83) 1 :=
  by decide +kernel

theorem end83v2 : Certificate (diagram 83) 2 :=
  by decide +kernel

theorem end83v3 : Certificate (diagram 83) 3 :=
  by decide +kernel

theorem end83v4 : Certificate (diagram 83) 4 :=
  by decide +kernel

theorem end83v5 : Certificate (diagram 83) 5 :=
  by decide +kernel

theorem end83v6 : Certificate (diagram 83) 6 :=
  by decide +kernel

theorem end83v7 : Certificate (diagram 83) 7 :=
  by decide +kernel

theorem end83v8 : Certificate (diagram 83) 8 :=
  by decide +kernel

theorem end83v9 : Certificate (diagram 83) 9 :=
  by decide +kernel

theorem end83v10 : Certificate (diagram 83) 10 :=
  by decide +kernel

theorem end83v11 : Certificate (diagram 83) 11 :=
  by decide +kernel

theorem case83 (v : Fin 12) : Certificate (diagram 83) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end83v0
  · exact end83v1
  · exact end83v2
  · exact end83v3
  · exact end83v4
  · exact end83v5
  · exact end83v6
  · exact end83v7
  · exact end83v8
  · exact end83v9
  · exact end83v10
  · exact end83v11

end Seven.EndGate.Compute
