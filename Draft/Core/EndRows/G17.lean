module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 46 through 47 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 99, with the square pointing away from the hubs. -/
theorem end46v0 : Certificate (diagram 46) 0 :=
  by decide +kernel

theorem end46v1 : Certificate (diagram 46) 1 :=
  by decide +kernel

theorem end46v2 : Certificate (diagram 46) 2 :=
  by decide +kernel

theorem end46v3 : Certificate (diagram 46) 3 :=
  by decide +kernel

theorem end46v4 : Certificate (diagram 46) 4 :=
  by decide +kernel

theorem end46v5 : Certificate (diagram 46) 5 :=
  by decide +kernel

theorem end46v6 : Certificate (diagram 46) 6 :=
  by decide +kernel

theorem end46v7 : Certificate (diagram 46) 7 :=
  by decide +kernel

theorem end46v8 : Certificate (diagram 46) 8 :=
  by decide +kernel

theorem end46v9 : Certificate (diagram 46) 9 :=
  by decide +kernel

theorem end46v10 : Certificate (diagram 46) 10 :=
  by decide +kernel

theorem end46v11 : Certificate (diagram 46) 11 :=
  by decide +kernel

theorem case46 (v : Fin 12) : Certificate (diagram 46) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end46v0
  · exact end46v1
  · exact end46v2
  · exact end46v3
  · exact end46v4
  · exact end46v5
  · exact end46v6
  · exact end46v7
  · exact end46v8
  · exact end46v9
  · exact end46v10
  · exact end46v11

/-- Width code 99, with the square pointing towards the hubs. -/
theorem end47v0 : Certificate (diagram 47) 0 :=
  by decide +kernel

theorem end47v1 : Certificate (diagram 47) 1 :=
  by decide +kernel

theorem end47v2 : Certificate (diagram 47) 2 :=
  by decide +kernel

theorem end47v3 : Certificate (diagram 47) 3 :=
  by decide +kernel

theorem end47v4 : Certificate (diagram 47) 4 :=
  by decide +kernel

theorem end47v5 : Certificate (diagram 47) 5 :=
  by decide +kernel

theorem end47v6 : Certificate (diagram 47) 6 :=
  by decide +kernel

theorem end47v7 : Certificate (diagram 47) 7 :=
  by decide +kernel

theorem end47v8 : Certificate (diagram 47) 8 :=
  by decide +kernel

theorem end47v9 : Certificate (diagram 47) 9 :=
  by decide +kernel

theorem end47v10 : Certificate (diagram 47) 10 :=
  by decide +kernel

theorem end47v11 : Certificate (diagram 47) 11 :=
  by decide +kernel

theorem case47 (v : Fin 12) : Certificate (diagram 47) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end47v0
  · exact end47v1
  · exact end47v2
  · exact end47v3
  · exact end47v4
  · exact end47v5
  · exact end47v6
  · exact end47v7
  · exact end47v8
  · exact end47v9
  · exact end47v10
  · exact end47v11

end Seven.EndGate.Compute
