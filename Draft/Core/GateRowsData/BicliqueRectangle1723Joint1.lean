module

public import Draft.Core.GateRowsData.BicliqueRectangle1723Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F1723

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0x1aacda1cff702207c1e, 0x1a9c65c4d338120781b, 0x1aacbe38e6549cc2e0a, 0x1a8c6da6ae1f0e05c21,
   0x1aac8216e0441205a0d, 0x3548cb8dbe9c3a9687a3b]

def area8 : Nat := 0x800000000000000000000008000801000004000000000008c80000002201

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

end Seven.GateStar.Joint.F1723
