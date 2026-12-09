module

public import Draft.Core.ThroughPalette
public import Draft.Core.LimbTable

@[expose] public section

/-! Boundary certificates for sixteen through-pentagon orientations. -/

namespace Seven.Through.Colour
open LimbMasks

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem orientation112 : ∃ a, checked library 112 a = true :=
  ⟨.ordinary [(1,0),(3,2)] [],by decide +kernel⟩

theorem orientation113 : ∃ a, checked library 113 a = true :=
  ⟨.ordinary [(1,0),(4,3)] [],by decide +kernel⟩

theorem orientation114 : ∃ a, checked library 114 a = true :=
  ⟨.ordinary [(1,0),(2,5)] [],by decide +kernel⟩

theorem orientation115 : ∃ a, checked library 115 a = true :=
  ⟨.ordinary [(1,0),(2,4),(3,5)] [],by decide +kernel⟩

theorem orientation116 : ∃ a, checked library 116 a = true :=
  ⟨.ordinary [(1,0),(2,3),(5,4)] [],by decide +kernel⟩

theorem orientation117 : ∃ a, checked library 117 a = true :=
  ⟨.ordinary [(1,0),(4,3)] [],by decide +kernel⟩

theorem orientation118 : ∃ a, checked library 118 a = true :=
  ⟨.ordinary [(1,0),(2,3),(4,5)] [],by decide +kernel⟩

theorem orientation119 : ∃ a, checked library 119 a = true :=
  ⟨.ordinary [(1,0),(3,5)] [(2,4)],by decide +kernel⟩

theorem orientation120 : ∃ a, checked library 120 a = true :=
  ⟨.ordinary [(1,0),(2,3)] [],by decide +kernel⟩

theorem orientation121 : ∃ a, checked library 121 a = true :=
  ⟨.ordinary [(1,0),(3,2),(5,4)] [],by decide +kernel⟩

theorem orientation122 : ∃ a, checked library 122 a = true :=
  ⟨.ordinary [(1,0),(4,3)] [],by decide +kernel⟩

theorem orientation123 : ∃ a, checked library 123 a = true :=
  ⟨.ordinary [(1,0),(2,4),(3,5)] [],by decide +kernel⟩

theorem orientation124 : ∃ a, checked library 124 a = true :=
  ⟨.ordinary [(1,0),(3,2),(5,4)] [],by decide +kernel⟩

theorem orientation125 : ∃ a, checked library 125 a = true :=
  ⟨.ordinary [(1,0),(2,3)] [],by decide +kernel⟩

theorem orientation126 : ∃ a, checked library 126 a = true :=
  ⟨.ordinary [(1,0),(2,5),(4,3)] [],by decide +kernel⟩

theorem orientation127 : ∃ a, checked library 127 a = true :=
  ⟨.ordinary [(1,0),(2,3),(4,5)] [],by decide +kernel⟩

end Seven.Through.Colour
