module

public import Draft.Core.GateRowsData.BicliqueRectangle2496Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F2496

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0x34366b05468a3c154983f]

def area8 : Nat := 0x208000000000000000000008000

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

end Seven.GateStar.Joint.F2496
