module

public import Draft.Core.EndGateProtocol

@[expose] public section

/-! # Difference and tip slices for tight ends 106 through 107 -/

namespace Seven.EndGate.Compute

set_option maxRecDepth 20000

/-- Width code 83, with the square pointing away from the hubs. -/
theorem end106v0 : Certificate (diagram 106) 0 :=
  by decide +kernel

theorem end106v1 : Certificate (diagram 106) 1 :=
  by decide +kernel

theorem end106v2 : Certificate (diagram 106) 2 :=
  by decide +kernel

theorem end106v3 : Certificate (diagram 106) 3 :=
  by decide +kernel

theorem end106v4 : Certificate (diagram 106) 4 :=
  by decide +kernel

theorem end106v5 : Certificate (diagram 106) 5 :=
  by decide +kernel

theorem end106v6 : Certificate (diagram 106) 6 :=
  by decide +kernel

theorem end106v7 : Certificate (diagram 106) 7 :=
  by decide +kernel

theorem end106v8 : Certificate (diagram 106) 8 :=
  by decide +kernel

theorem end106v9 : Certificate (diagram 106) 9 :=
  by decide +kernel

theorem end106v10 : Certificate (diagram 106) 10 :=
  by decide +kernel

theorem end106v11 : Certificate (diagram 106) 11 :=
  by decide +kernel

theorem case106 (v : Fin 12) : Certificate (diagram 106) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end106v0
  · exact end106v1
  · exact end106v2
  · exact end106v3
  · exact end106v4
  · exact end106v5
  · exact end106v6
  · exact end106v7
  · exact end106v8
  · exact end106v9
  · exact end106v10
  · exact end106v11

/-- Width code 83, with the square pointing towards the hubs. -/
theorem end107v0 : Certificate (diagram 107) 0 :=
  by decide +kernel

theorem end107v1 : Certificate (diagram 107) 1 :=
  by decide +kernel

theorem end107v2 : Certificate (diagram 107) 2 :=
  by decide +kernel

theorem end107v3 : Certificate (diagram 107) 3 :=
  by decide +kernel

theorem end107v4 : Certificate (diagram 107) 4 :=
  by decide +kernel

theorem end107v5 : Certificate (diagram 107) 5 :=
  by decide +kernel

theorem end107v6 : Certificate (diagram 107) 6 :=
  by decide +kernel

theorem end107v7 : Certificate (diagram 107) 7 :=
  by decide +kernel

theorem end107v8 : Certificate (diagram 107) 8 :=
  by decide +kernel

theorem end107v9 : Certificate (diagram 107) 9 :=
  by decide +kernel

theorem end107v10 : Certificate (diagram 107) 10 :=
  by decide +kernel

theorem end107v11 : Certificate (diagram 107) 11 :=
  by decide +kernel

theorem case107 (v : Fin 12) : Certificate (diagram 107) v := by
  rcases views v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact end107v0
  · exact end107v1
  · exact end107v2
  · exact end107v3
  · exact end107v4
  · exact end107v5
  · exact end107v6
  · exact end107v7
  · exact end107v8
  · exact end107v9
  · exact end107v10
  · exact end107v11

end Seven.EndGate.Compute
