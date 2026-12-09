module

public import Draft.Core.ThroughPalette
public import Draft.Core.LimbTable

@[expose] public section

/-! Boundary certificates for sixteen through-pentagon orientations. -/

namespace Seven.Through.Colour
open LimbMasks

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem orientation0 : ∃ a, checked library 0 a = true :=
  ⟨.ordinary [(1,0),(3,2),(5,4)] [],by decide +kernel⟩

theorem orientation1 : ∃ a, checked library 1 a = true :=
  ⟨.ordinary [(1,0),(2,5)] [],by decide +kernel⟩

theorem orientation2 : ∃ a, checked library 2 a = true :=
  ⟨.ordinary [(1,0),(2,5),(4,3)] [],by decide +kernel⟩

theorem orientation3 : ∃ a, checked library 3 a = true :=
  ⟨.ordinary [(1,0),(2,3),(4,5)] [],by decide +kernel⟩

theorem orientation4 : ∃ a, checked library 4 a = true :=
  ⟨.ordinary [(1,0),(2,3),(5,4)] [],by decide +kernel⟩

theorem orientation5 : ∃ a, checked library 5 a = true :=
  ⟨.ordinary [(1,0),(2,3),(5,4)] [],by decide +kernel⟩

theorem orientation6 : ∃ a, checked library 6 a = true :=
  ⟨.ordinary [(1,0),(2,3),(4,5)] [],by decide +kernel⟩

theorem orientation7 : ∃ a, checked library 7 a = true :=
  ⟨.ordinary [(1,0),(3,2),(4,5)] [],by decide +kernel⟩

theorem orientation8 : ∃ a, checked library 8 a = true :=
  ⟨.ordinary [(1,0),(3,2),(5,4)] [],by decide +kernel⟩

theorem orientation9 : ∃ a, checked library 9 a = true :=
  ⟨.ordinary [(1,0),(3,2),(5,4)] [],by decide +kernel⟩

theorem orientation10 : ∃ a, checked library 10 a = true :=
  ⟨.ordinary [(1,0),(2,4),(5,3)] [],by decide +kernel⟩

theorem orientation11 : ∃ a, checked library 11 a = true :=
  ⟨.ordinary [(1,0),(3,2),(4,5)] [],by decide +kernel⟩

theorem orientation12 : ∃ a, checked library 12 a = true :=
  ⟨.ordinary [(1,0),(3,2),(5,4)] [],by decide +kernel⟩

theorem orientation13 : ∃ a, checked library 13 a = true :=
  ⟨.ordinary [(1,0),(3,4)] [],by decide +kernel⟩

theorem orientation14 : ∃ a, checked library 14 a = true :=
  ⟨.ordinary [(1,0),(3,4),(5,2)] [],by decide +kernel⟩

theorem orientation15 : ∃ a, checked library 15 a = true :=
  ⟨.ordinary [(1,0),(2,3),(4,5)] [],by decide +kernel⟩

end Seven.Through.Colour
