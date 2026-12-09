module

public import Draft.Core.ThroughPalette
public import Draft.Core.LimbTable

@[expose] public section

/-! Boundary certificates for sixteen through-pentagon orientations. -/

namespace Seven.Through.Colour
open LimbMasks

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem orientation16 : ∃ a, checked library 16 a = true :=
  ⟨.ordinary [(1,0),(3,2),(4,5)] [],by decide +kernel⟩

theorem orientation17 : ∃ a, checked library 17 a = true :=
  ⟨.ordinary [(1,0),(2,5),(4,3)] [],by decide +kernel⟩

theorem orientation18 : ∃ a, checked library 18 a = true :=
  ⟨.ordinary [(1,0),(3,2)] [],by decide +kernel⟩

theorem orientation19 : ∃ a, checked library 19 a = true :=
  ⟨.ordinary [(1,0),(2,4)] [(3,5)],by decide +kernel⟩

theorem orientation20 : ∃ a, checked library 20 a = true :=
  ⟨.ordinary [(1,0),(2,4),(5,3)] [],by decide +kernel⟩

theorem orientation21 : ∃ a, checked library 21 a = true :=
  ⟨.ordinary [(1,0),(4,3),(5,2)] [],by decide +kernel⟩

theorem orientation22 : ∃ a, checked library 22 a = true :=
  ⟨.ordinary [(1,0),(2,3),(5,4)] [],by decide +kernel⟩

theorem orientation23 : ∃ a, checked library 23 a = true :=
  ⟨.ordinary [(1,0),(4,2),(5,3)] [],by decide +kernel⟩

theorem orientation24 : ∃ a, checked library 24 a = true :=
  ⟨.ordinary [(1,0),(2,3),(4,5)] [],by decide +kernel⟩

theorem orientation25 : ∃ a, checked library 25 a = true :=
  ⟨.ordinary [(1,0),(3,2),(4,5)] [],by decide +kernel⟩

theorem orientation26 : ∃ a, checked library 26 a = true :=
  ⟨.ordinary [(1,0),(2,3)] [],by decide +kernel⟩

theorem orientation27 : ∃ a, checked library 27 a = true :=
  ⟨.ordinary [(1,0),(2,4),(5,3)] [],by decide +kernel⟩

theorem orientation28 : ∃ a, checked library 28 a = true :=
  ⟨.ordinary [(1,0),(3,2),(4,5)] [],by decide +kernel⟩

theorem orientation29 : ∃ a, checked library 29 a = true :=
  ⟨.ordinary [(1,0),(2,3),(4,5)] [],by decide +kernel⟩

theorem orientation30 : ∃ a, checked library 30 a = true :=
  ⟨.ordinary [(1,0),(4,3),(5,2)] [],by decide +kernel⟩

theorem orientation31 : ∃ a, checked library 31 a = true :=
  ⟨.ordinary [(1,0),(2,3),(5,4)] [],by decide +kernel⟩

end Seven.Through.Colour
