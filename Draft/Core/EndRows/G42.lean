module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 96 through 97 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 247, with the square pointing away from the hubs. -/
theorem end96v0 : Certificate (diagram 96) 0 :=
  by decide +kernel

theorem end96v1 : Certificate (diagram 96) 1 :=
  by decide +kernel

theorem end96v2 : Certificate (diagram 96) 2 :=
  by decide +kernel

theorem end96v3 : Certificate (diagram 96) 3 :=
  by decide +kernel

theorem end96v4 : Certificate (diagram 96) 4 :=
  by decide +kernel

theorem end96v5 : Certificate (diagram 96) 5 :=
  by decide +kernel

theorem end96v6 : Certificate (diagram 96) 6 :=
  by decide +kernel

theorem end96v7 : Certificate (diagram 96) 7 :=
  by decide +kernel

theorem end96v8 : Certificate (diagram 96) 8 :=
  by decide +kernel

theorem end96v9 : Certificate (diagram 96) 9 :=
  by decide +kernel

theorem end96v10 : Certificate (diagram 96) 10 :=
  by decide +kernel

theorem end96v11 : Certificate (diagram 96) 11 :=
  by decide +kernel

theorem case96 (v : Fin 12) : Certificate (diagram 96) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end96v0
  · exact end96v1
  · exact end96v2
  · exact end96v3
  · exact end96v4
  · exact end96v5
  · exact end96v6
  · exact end96v7
  · exact end96v8
  · exact end96v9
  · exact end96v10
  · exact end96v11

/-- Width code 247, with the square pointing towards the hubs. -/
theorem end97v0 : Certificate (diagram 97) 0 :=
  by decide +kernel

theorem end97v1 : Certificate (diagram 97) 1 :=
  by decide +kernel

theorem end97v2 : Certificate (diagram 97) 2 :=
  by decide +kernel

theorem end97v3 : Certificate (diagram 97) 3 :=
  by decide +kernel

theorem end97v4 : Certificate (diagram 97) 4 :=
  by decide +kernel

theorem end97v5 : Certificate (diagram 97) 5 :=
  by decide +kernel

theorem end97v6 : Certificate (diagram 97) 6 :=
  by decide +kernel

theorem end97v7 : Certificate (diagram 97) 7 :=
  by decide +kernel

theorem end97v8 : Certificate (diagram 97) 8 :=
  by decide +kernel

theorem end97v9 : Certificate (diagram 97) 9 :=
  by decide +kernel

theorem end97v10 : Certificate (diagram 97) 10 :=
  by decide +kernel

theorem end97v11 : Certificate (diagram 97) 11 :=
  by decide +kernel

theorem case97 (v : Fin 12) : Certificate (diagram 97) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end97v0
  · exact end97v1
  · exact end97v2
  · exact end97v3
  · exact end97v4
  · exact end97v5
  · exact end97v6
  · exact end97v7
  · exact end97v8
  · exact end97v9
  · exact end97v10
  · exact end97v11

end Seven.EndGate.Compute
