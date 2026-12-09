module

public import Draft.Core.ThroughPalette
public import Draft.Core.LimbTable

@[expose] public section

/-! Boundary certificates for sixteen through-pentagon orientations. -/

namespace Seven.Through.Colour
open LimbMasks

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem orientation48 : ∃ a, checked library 48 a = true :=
  ⟨.ordinary [(1,0),(3,2)] [],by decide +kernel⟩

theorem orientation49 : ∃ a, checked library 49 a = true :=
  ⟨.ordinary [(1,0),(4,3)] [],by decide +kernel⟩

theorem orientation50 : ∃ a, checked library 50 a = true :=
  ⟨.ordinary [(1,0),(2,5)] [],by decide +kernel⟩

theorem orientation51 : ∃ a, checked library 51 a = true :=
  ⟨.ordinary [(1,0),(2,4),(3,5)] [],by decide +kernel⟩

theorem orientation52 : ∃ a, checked library 52 a = true :=
  ⟨.ordinary [(1,0),(2,3),(5,4)] [],by decide +kernel⟩

theorem orientation53 : ∃ a, checked library 53 a = true :=
  ⟨.ordinary [(1,0),(4,3)] [],by decide +kernel⟩

theorem orientation54 : ∃ a, checked library 54 a = true :=
  ⟨.ordinary [(1,0),(2,3),(4,5)] [],by decide +kernel⟩

theorem orientation55 : ∃ a, checked library 55 a = true :=
  ⟨.ordinary [(1,0),(3,5)] [(2,4)],by decide +kernel⟩

theorem orientation56 : ∃ a, checked library 56 a = true :=
  ⟨.ordinary [(1,0),(2,3)] [],by decide +kernel⟩

theorem orientation57 : ∃ a, checked library 57 a = true :=
  ⟨.ordinary [(1,0),(3,2),(5,4)] [],by decide +kernel⟩

theorem orientation58 : ∃ a, checked library 58 a = true :=
  ⟨.ordinary [(1,0),(4,3)] [],by decide +kernel⟩

theorem orientation59 : ∃ a, checked library 59 a = true :=
  ⟨.ordinary [(1,0),(2,4),(3,5)] [],by decide +kernel⟩

theorem orientation60 : ∃ a, checked library 60 a = true :=
  ⟨.ordinary [(1,0),(3,2),(5,4)] [],by decide +kernel⟩

theorem orientation61 : ∃ a, checked library 61 a = true :=
  ⟨.ordinary [(1,0),(2,3)] [],by decide +kernel⟩

theorem orientation62 : ∃ a, checked library 62 a = true :=
  ⟨.ordinary [(1,0),(2,5),(4,3)] [],by decide +kernel⟩

theorem orientation63 : ∃ a, checked library 63 a = true :=
  ⟨.ordinary [(1,0),(2,3),(4,5)] [],by decide +kernel⟩

end Seven.Through.Colour
