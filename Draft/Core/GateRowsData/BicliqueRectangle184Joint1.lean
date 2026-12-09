module

public import Draft.Core.GateRowsData.BicliqueRectangle184Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F184

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs12 : List Nat :=
  [0xcd238cc3f0c03c02, 0xb5d8272379402e11, 0xcba590b7499cc011]

def area12 : Nat := 0x8000000000020000000028800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020004003

theorem checked12 : Covered area12 :=
  Masks.Cover.packed hubs12 (by decide +kernel)

end Seven.GateStar.Joint.F184
