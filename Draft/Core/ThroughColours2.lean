module

public import Draft.Core.ThroughPalette
public import Draft.Core.LimbTable

@[expose] public section

/-! Boundary certificates for sixteen through-pentagon orientations. -/

namespace Seven.Through.Colour
open LimbMasks

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem orientation32 : ∃ a, checked library 32 a = true :=
  ⟨.ordinary [(1,0),(4,3)] [],by decide +kernel⟩

theorem orientation33 : ∃ a, checked library 33 a = true :=
  ⟨.ordinary [(1,0)] [],by decide +kernel⟩

theorem orientation34 : ∃ a, checked library 34 a = true :=
  ⟨.rim (1,0) (4,3),by decide +kernel⟩

theorem orientation35 : ∃ a, checked library 35 a = true :=
  ⟨.ordinary [(1,0),(2,4),(3,5)] [],by decide +kernel⟩

theorem orientation36 : ∃ a, checked library 36 a = true :=
  ⟨.ordinary [(1,0),(2,3),(4,5)] [],by decide +kernel⟩

theorem orientation37 : ∃ a, checked library 37 a = true :=
  ⟨.ordinary [(1,0),(3,4)] [],by decide +kernel⟩

theorem orientation38 : ∃ a, checked library 38 a = true :=
  ⟨.rim (3,0) (4,1),by decide +kernel⟩

theorem orientation39 : ∃ a, checked library 39 a = true :=
  ⟨.ordinary [(1,0),(3,5),(4,2)] [],by decide +kernel⟩

theorem orientation40 : ∃ a, checked library 40 a = true :=
  ⟨.ordinary [(1,0),(3,4)] [],by decide +kernel⟩

theorem orientation41 : ∃ a, checked library 41 a = true :=
  ⟨.ordinary [(1,0),(3,2)] [],by decide +kernel⟩

theorem orientation42 : ∃ a, checked library 42 a = true :=
  ⟨.ordinary [(1,0),(2,5),(3,4)] [],by decide +kernel⟩

theorem orientation43 : ∃ a, checked library 43 a = true :=
  ⟨.fork,by decide +kernel⟩

theorem orientation44 : ∃ a, checked library 44 a = true :=
  ⟨.ordinary [(1,0),(3,2),(5,4)] [],by decide +kernel⟩

theorem orientation45 : ∃ a, checked library 45 a = true :=
  ⟨.ordinary [(1,0)] [],by decide +kernel⟩

theorem orientation46 : ∃ a, checked library 46 a = true :=
  ⟨.ordinary [(1,0),(2,5),(3,4)] [],by decide +kernel⟩

theorem orientation47 : ∃ a, checked library 47 a = true :=
  ⟨.ordinary [(1,0),(2,3),(5,4)] [],by decide +kernel⟩

end Seven.Through.Colour
