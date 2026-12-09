module

public import Draft.Core.ThroughPalette
public import Draft.Core.LimbTable

@[expose] public section

/-! Boundary certificates for sixteen through-pentagon orientations. -/

namespace Seven.Through.Colour
open LimbMasks

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem orientation96 : ∃ a, checked library 96 a = true :=
  ⟨.ordinary [(1,0),(4,3)] [],by decide +kernel⟩

theorem orientation97 : ∃ a, checked library 97 a = true :=
  ⟨.ordinary [(1,0)] [],by decide +kernel⟩

theorem orientation98 : ∃ a, checked library 98 a = true :=
  ⟨.rim (0,1) (4,3),by decide +kernel⟩

theorem orientation99 : ∃ a, checked library 99 a = true :=
  ⟨.ordinary [(1,0),(2,4),(3,5)] [],by decide +kernel⟩

theorem orientation100 : ∃ a, checked library 100 a = true :=
  ⟨.ordinary [(1,0),(2,3),(4,5)] [],by decide +kernel⟩

theorem orientation101 : ∃ a, checked library 101 a = true :=
  ⟨.ordinary [(1,0),(3,4)] [],by decide +kernel⟩

theorem orientation102 : ∃ a, checked library 102 a = true :=
  ⟨.rim (0,3) (4,1),by decide +kernel⟩

theorem orientation103 : ∃ a, checked library 103 a = true :=
  ⟨.ordinary [(1,0),(3,5),(4,2)] [],by decide +kernel⟩

theorem orientation104 : ∃ a, checked library 104 a = true :=
  ⟨.ordinary [(1,0),(3,4)] [],by decide +kernel⟩

theorem orientation105 : ∃ a, checked library 105 a = true :=
  ⟨.ordinary [(1,0),(3,2)] [],by decide +kernel⟩

theorem orientation106 : ∃ a, checked library 106 a = true :=
  ⟨.ordinary [(1,0),(2,5),(3,4)] [],by decide +kernel⟩

theorem orientation107 : ∃ a, checked library 107 a = true :=
  ⟨.fork,by decide +kernel⟩

theorem orientation108 : ∃ a, checked library 108 a = true :=
  ⟨.ordinary [(1,0),(3,2),(5,4)] [],by decide +kernel⟩

theorem orientation109 : ∃ a, checked library 109 a = true :=
  ⟨.ordinary [(1,0)] [],by decide +kernel⟩

theorem orientation110 : ∃ a, checked library 110 a = true :=
  ⟨.ordinary [(1,0),(2,5),(3,4)] [],by decide +kernel⟩

theorem orientation111 : ∃ a, checked library 111 a = true :=
  ⟨.ordinary [(1,0),(2,3),(5,4)] [],by decide +kernel⟩

end Seven.Through.Colour
