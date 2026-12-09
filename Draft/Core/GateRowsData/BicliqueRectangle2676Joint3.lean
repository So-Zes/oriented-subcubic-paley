module

public import Draft.Core.GateRowsData.BicliqueRectangle2676Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F2676

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs12 : List Nat :=
  [0x69b0f7f255026f259005614, 0x6550b6bb4580a547a004a21, 0x69f437b3b59ebf28110320a, 0x691227bb596e9d4891c8a32,
   0x69b32823ede6db67a611e4f]

def area12 : Nat := 0x80000000000000000000000002000080082000

theorem checked12 : Covered area12 :=
  Masks.Cover.packed hubs12 (by decide +kernel)

end Seven.GateStar.Joint.F2676
