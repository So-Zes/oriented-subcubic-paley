module

public import Draft.Core.ThroughPalette
public import Draft.Core.LimbTable

@[expose] public section

/-! Boundary certificates for sixteen through-pentagon orientations. -/

namespace Seven.Through.Colour
open LimbMasks

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem orientation64 : ∃ a, checked library 64 a = true :=
  ⟨.ordinary [(1,0),(3,2),(5,4)] [],by decide +kernel⟩

theorem orientation65 : ∃ a, checked library 65 a = true :=
  ⟨.ordinary [(1,0),(2,5)] [],by decide +kernel⟩

theorem orientation66 : ∃ a, checked library 66 a = true :=
  ⟨.ordinary [(1,0),(2,5),(4,3)] [],by decide +kernel⟩

theorem orientation67 : ∃ a, checked library 67 a = true :=
  ⟨.ordinary [(1,0),(2,3),(4,5)] [],by decide +kernel⟩

theorem orientation68 : ∃ a, checked library 68 a = true :=
  ⟨.ordinary [(1,0),(2,3),(5,4)] [],by decide +kernel⟩

theorem orientation69 : ∃ a, checked library 69 a = true :=
  ⟨.ordinary [(1,0),(2,3),(5,4)] [],by decide +kernel⟩

theorem orientation70 : ∃ a, checked library 70 a = true :=
  ⟨.ordinary [(1,0),(2,3),(4,5)] [],by decide +kernel⟩

theorem orientation71 : ∃ a, checked library 71 a = true :=
  ⟨.ordinary [(1,0),(3,2),(4,5)] [],by decide +kernel⟩

theorem orientation72 : ∃ a, checked library 72 a = true :=
  ⟨.ordinary [(1,0),(3,2),(5,4)] [],by decide +kernel⟩

theorem orientation73 : ∃ a, checked library 73 a = true :=
  ⟨.ordinary [(1,0),(3,2),(5,4)] [],by decide +kernel⟩

theorem orientation74 : ∃ a, checked library 74 a = true :=
  ⟨.ordinary [(1,0),(2,4),(5,3)] [],by decide +kernel⟩

theorem orientation75 : ∃ a, checked library 75 a = true :=
  ⟨.ordinary [(1,0),(3,2),(4,5)] [],by decide +kernel⟩

theorem orientation76 : ∃ a, checked library 76 a = true :=
  ⟨.ordinary [(1,0),(3,2),(5,4)] [],by decide +kernel⟩

theorem orientation77 : ∃ a, checked library 77 a = true :=
  ⟨.ordinary [(1,0),(3,4)] [],by decide +kernel⟩

theorem orientation78 : ∃ a, checked library 78 a = true :=
  ⟨.ordinary [(1,0),(3,4),(5,2)] [],by decide +kernel⟩

theorem orientation79 : ∃ a, checked library 79 a = true :=
  ⟨.ordinary [(1,0),(2,3),(4,5)] [],by decide +kernel⟩

end Seven.Through.Colour
