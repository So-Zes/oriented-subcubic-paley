module

public import Draft.Core.GateRowsData.BicliqueRectangle2894Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F2894

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0x3246e2f112823c9042208, 0x34688339769346a288036, 0x32e92b69849644990a241]

def area8 : Nat := 0x800000000000000000000800000000000000000000000800010008000000c00100040204000000000000000000000000

theorem checked8 : Covered area8 :=
  Masks.Cover.product (Masks.Product.column 392) hubs8 (by decide +kernel)

end Seven.GateStar.Joint.F2894
