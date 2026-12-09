module

public import Draft.Core.GateRowsData.BicliqueRectangle298Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F298

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0x3528b3e1d6a13b98c1408, 0x3367b3599c8a3211c6a22, 0x3477cbad489b429acb647, 0x33f80bc5d2a346a20c053]

def area8 : Nat := 0x100000080000100000000000000080400001000800000000000000000000000000000000000000000000000080

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

end Seven.GateStar.Joint.F298
