module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 24 through 25 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 513, with the square pointing away from the hubs. -/
theorem end24v0 : Certificate (diagram 24) 0 :=
  by decide +kernel

theorem end24v1 : Certificate (diagram 24) 1 :=
  by decide +kernel

theorem end24v2 : Certificate (diagram 24) 2 :=
  by decide +kernel

theorem end24v3 : Certificate (diagram 24) 3 :=
  by decide +kernel

theorem end24v4 : Certificate (diagram 24) 4 :=
  by decide +kernel

theorem end24v5 : Certificate (diagram 24) 5 :=
  by decide +kernel

theorem end24v6 : Certificate (diagram 24) 6 :=
  by decide +kernel

theorem end24v7 : Certificate (diagram 24) 7 :=
  by decide +kernel

theorem end24v8 : Certificate (diagram 24) 8 :=
  by decide +kernel

theorem end24v9 : Certificate (diagram 24) 9 :=
  by decide +kernel

theorem end24v10 : Certificate (diagram 24) 10 :=
  by decide +kernel

theorem end24v11 : Certificate (diagram 24) 11 :=
  by decide +kernel

theorem case24 (v : Fin 12) : Certificate (diagram 24) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end24v0
  · exact end24v1
  · exact end24v2
  · exact end24v3
  · exact end24v4
  · exact end24v5
  · exact end24v6
  · exact end24v7
  · exact end24v8
  · exact end24v9
  · exact end24v10
  · exact end24v11

/-- Width code 513, with the square pointing towards the hubs. -/
theorem end25v0 : Certificate (diagram 25) 0 :=
  by decide +kernel

theorem end25v1 : Certificate (diagram 25) 1 :=
  by decide +kernel

theorem end25v2 : Certificate (diagram 25) 2 :=
  by decide +kernel

theorem end25v3 : Certificate (diagram 25) 3 :=
  by decide +kernel

theorem end25v4 : Certificate (diagram 25) 4 :=
  by decide +kernel

theorem end25v5 : Certificate (diagram 25) 5 :=
  by decide +kernel

theorem end25v6 : Certificate (diagram 25) 6 :=
  by decide +kernel

theorem end25v7 : Certificate (diagram 25) 7 :=
  by decide +kernel

theorem end25v8 : Certificate (diagram 25) 8 :=
  by decide +kernel

theorem end25v9 : Certificate (diagram 25) 9 :=
  by decide +kernel

theorem end25v10 : Certificate (diagram 25) 10 :=
  by decide +kernel

theorem end25v11 : Certificate (diagram 25) 11 :=
  by decide +kernel

theorem case25 (v : Fin 12) : Certificate (diagram 25) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end25v0
  · exact end25v1
  · exact end25v2
  · exact end25v3
  · exact end25v4
  · exact end25v5
  · exact end25v6
  · exact end25v7
  · exact end25v8
  · exact end25v9
  · exact end25v10
  · exact end25v11

end Seven.EndGate.Compute
