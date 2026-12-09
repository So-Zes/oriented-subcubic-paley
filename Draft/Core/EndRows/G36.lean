module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 84 through 85 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 109, with the square pointing away from the hubs. -/
theorem end84v0 : Certificate (diagram 84) 0 :=
  by decide +kernel

theorem end84v1 : Certificate (diagram 84) 1 :=
  by decide +kernel

theorem end84v2 : Certificate (diagram 84) 2 :=
  by decide +kernel

theorem end84v3 : Certificate (diagram 84) 3 :=
  by decide +kernel

theorem end84v4 : Certificate (diagram 84) 4 :=
  by decide +kernel

theorem end84v5 : Certificate (diagram 84) 5 :=
  by decide +kernel

theorem end84v6 : Certificate (diagram 84) 6 :=
  by decide +kernel

theorem end84v7 : Certificate (diagram 84) 7 :=
  by decide +kernel

theorem end84v8 : Certificate (diagram 84) 8 :=
  by decide +kernel

theorem end84v9 : Certificate (diagram 84) 9 :=
  by decide +kernel

theorem end84v10 : Certificate (diagram 84) 10 :=
  by decide +kernel

theorem end84v11 : Certificate (diagram 84) 11 :=
  by decide +kernel

theorem case84 (v : Fin 12) : Certificate (diagram 84) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end84v0
  · exact end84v1
  · exact end84v2
  · exact end84v3
  · exact end84v4
  · exact end84v5
  · exact end84v6
  · exact end84v7
  · exact end84v8
  · exact end84v9
  · exact end84v10
  · exact end84v11

/-- Width code 109, with the square pointing towards the hubs. -/
theorem end85v0 : Certificate (diagram 85) 0 :=
  by decide +kernel

theorem end85v1 : Certificate (diagram 85) 1 :=
  by decide +kernel

theorem end85v2 : Certificate (diagram 85) 2 :=
  by decide +kernel

theorem end85v3 : Certificate (diagram 85) 3 :=
  by decide +kernel

theorem end85v4 : Certificate (diagram 85) 4 :=
  by decide +kernel

theorem end85v5 : Certificate (diagram 85) 5 :=
  by decide +kernel

theorem end85v6 : Certificate (diagram 85) 6 :=
  by decide +kernel

theorem end85v7 : Certificate (diagram 85) 7 :=
  by decide +kernel

theorem end85v8 : Certificate (diagram 85) 8 :=
  by decide +kernel

theorem end85v9 : Certificate (diagram 85) 9 :=
  by decide +kernel

theorem end85v10 : Certificate (diagram 85) 10 :=
  by decide +kernel

theorem end85v11 : Certificate (diagram 85) 11 :=
  by decide +kernel

theorem case85 (v : Fin 12) : Certificate (diagram 85) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end85v0
  · exact end85v1
  · exact end85v2
  · exact end85v3
  · exact end85v4
  · exact end85v5
  · exact end85v6
  · exact end85v7
  · exact end85v8
  · exact end85v9
  · exact end85v10
  · exact end85v11

end Seven.EndGate.Compute
