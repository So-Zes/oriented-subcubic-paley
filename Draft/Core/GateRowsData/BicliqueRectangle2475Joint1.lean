module

public import Draft.Core.GateRowsData.BicliqueRectangle2475Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F2475

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs12 : List Nat :=
  [0x82541396d28ca027, 0x46739811394827, 0x4f8646c3062234, 0x81d36c81251d7a68,
   0x81e2a641729e1434]

def area12 : Nat := 0x90500000208000000241c0000080000000000100004004401000000000004000000000000110510000000001601

theorem checked12 : Covered area12 :=
  Masks.Cover.packed hubs12 (by decide +kernel)

end Seven.GateStar.Joint.F2475
