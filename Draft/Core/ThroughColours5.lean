module

public import Draft.Core.ThroughPalette
public import Draft.Core.LimbTable

@[expose] public section

/-! Boundary certificates for sixteen through-pentagon orientations. -/

namespace Seven.Through.Colour
open LimbMasks

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem orientation80 : ∃ a, checked library 80 a = true :=
  ⟨.ordinary [(1,0),(3,2),(4,5)] [],by decide +kernel⟩

theorem orientation81 : ∃ a, checked library 81 a = true :=
  ⟨.ordinary [(1,0),(2,5),(4,3)] [],by decide +kernel⟩

theorem orientation82 : ∃ a, checked library 82 a = true :=
  ⟨.ordinary [(1,0),(3,2)] [],by decide +kernel⟩

theorem orientation83 : ∃ a, checked library 83 a = true :=
  ⟨.ordinary [(1,0),(2,4)] [(3,5)],by decide +kernel⟩

theorem orientation84 : ∃ a, checked library 84 a = true :=
  ⟨.ordinary [(1,0),(2,4),(5,3)] [],by decide +kernel⟩

theorem orientation85 : ∃ a, checked library 85 a = true :=
  ⟨.ordinary [(1,0),(4,3),(5,2)] [],by decide +kernel⟩

theorem orientation86 : ∃ a, checked library 86 a = true :=
  ⟨.ordinary [(1,0),(2,3),(5,4)] [],by decide +kernel⟩

theorem orientation87 : ∃ a, checked library 87 a = true :=
  ⟨.ordinary [(1,0),(4,2),(5,3)] [],by decide +kernel⟩

theorem orientation88 : ∃ a, checked library 88 a = true :=
  ⟨.ordinary [(1,0),(2,3),(4,5)] [],by decide +kernel⟩

theorem orientation89 : ∃ a, checked library 89 a = true :=
  ⟨.ordinary [(1,0),(3,2),(4,5)] [],by decide +kernel⟩

theorem orientation90 : ∃ a, checked library 90 a = true :=
  ⟨.ordinary [(1,0),(2,3)] [],by decide +kernel⟩

theorem orientation91 : ∃ a, checked library 91 a = true :=
  ⟨.ordinary [(1,0),(2,4),(5,3)] [],by decide +kernel⟩

theorem orientation92 : ∃ a, checked library 92 a = true :=
  ⟨.ordinary [(1,0),(3,2),(4,5)] [],by decide +kernel⟩

theorem orientation93 : ∃ a, checked library 93 a = true :=
  ⟨.ordinary [(1,0),(2,3),(4,5)] [],by decide +kernel⟩

theorem orientation94 : ∃ a, checked library 94 a = true :=
  ⟨.ordinary [(1,0),(4,3),(5,2)] [],by decide +kernel⟩

theorem orientation95 : ∃ a, checked library 95 a = true :=
  ⟨.ordinary [(1,0),(2,3),(5,4)] [],by decide +kernel⟩

end Seven.Through.Colour
