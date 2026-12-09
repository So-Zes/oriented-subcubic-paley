module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 26 through 27 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 351, with the square pointing away from the hubs. -/
theorem end26v0 : Certificate (diagram 26) 0 :=
  by decide +kernel

theorem end26v1 : Certificate (diagram 26) 1 :=
  by decide +kernel

theorem end26v2 : Certificate (diagram 26) 2 :=
  by decide +kernel

theorem end26v3 : Certificate (diagram 26) 3 :=
  by decide +kernel

theorem end26v4 : Certificate (diagram 26) 4 :=
  by decide +kernel

theorem end26v5 : Certificate (diagram 26) 5 :=
  by decide +kernel

theorem end26v6 : Certificate (diagram 26) 6 :=
  by decide +kernel

theorem end26v7 : Certificate (diagram 26) 7 :=
  by decide +kernel

theorem end26v8 : Certificate (diagram 26) 8 :=
  by decide +kernel

theorem end26v9 : Certificate (diagram 26) 9 :=
  by decide +kernel

theorem end26v10 : Certificate (diagram 26) 10 :=
  by decide +kernel

theorem end26v11 : Certificate (diagram 26) 11 :=
  by decide +kernel

theorem case26 (v : Fin 12) : Certificate (diagram 26) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end26v0
  · exact end26v1
  · exact end26v2
  · exact end26v3
  · exact end26v4
  · exact end26v5
  · exact end26v6
  · exact end26v7
  · exact end26v8
  · exact end26v9
  · exact end26v10
  · exact end26v11

/-- Width code 351, with the square pointing towards the hubs. -/
theorem end27v0 : Certificate (diagram 27) 0 :=
  by decide +kernel

theorem end27v1 : Certificate (diagram 27) 1 :=
  by decide +kernel

theorem end27v2 : Certificate (diagram 27) 2 :=
  by decide +kernel

theorem end27v3 : Certificate (diagram 27) 3 :=
  by decide +kernel

theorem end27v4 : Certificate (diagram 27) 4 :=
  by decide +kernel

theorem end27v5 : Certificate (diagram 27) 5 :=
  by decide +kernel

theorem end27v6 : Certificate (diagram 27) 6 :=
  by decide +kernel

theorem end27v7 : Certificate (diagram 27) 7 :=
  by decide +kernel

theorem end27v8 : Certificate (diagram 27) 8 :=
  by decide +kernel

theorem end27v9 : Certificate (diagram 27) 9 :=
  by decide +kernel

theorem end27v10 : Certificate (diagram 27) 10 :=
  by decide +kernel

theorem end27v11 : Certificate (diagram 27) 11 :=
  by decide +kernel

theorem case27 (v : Fin 12) : Certificate (diagram 27) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end27v0
  · exact end27v1
  · exact end27v2
  · exact end27v3
  · exact end27v4
  · exact end27v5
  · exact end27v6
  · exact end27v7
  · exact end27v8
  · exact end27v9
  · exact end27v10
  · exact end27v11

end Seven.EndGate.Compute
