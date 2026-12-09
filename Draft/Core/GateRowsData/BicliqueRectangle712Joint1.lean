module

public import Draft.Core.GateRowsData.BicliqueRectangle712Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F712

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs12 : List Nat :=
  [0xd228af24b21cd03d]

def area12 : Nat := 0x100040000400000000000000000000000000000000020040000000000000000000000000000000000000000000000000

theorem checked12 : Covered area12 :=
  Masks.Cover.packed hubs12 (by decide +kernel)

end Seven.GateStar.Joint.F712
