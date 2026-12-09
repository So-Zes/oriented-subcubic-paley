module

public import Draft.Core.GateRowsData.BicliqueRectangle279Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F279

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0x34f90451bea344190b804, 0x34687b7d90b85021cc001, 0x355a4461ac9a3c9d86431, 0x3348dc05e4e554190c44e,
   0x35088b2188ae521acaa3b, 0x33a8b3e1d6aa4ea387232, 0x3288b3ad489a49214d647]

def area8 : Nat := 0x30012000400080010082000000000000000000000030e980a1008000042000000000ca0000000000000000000000000

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

end Seven.GateStar.Joint.F279
