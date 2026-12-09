module

public import Draft.Core.GateRowsData.BicliqueRectangle235Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F235

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0x196409e4d7419546411, 0x1a44919ebf5ca34f240, 0x34ca0c8e3cf240100260c, 0x3428cb81aeb04b238d058,
   0x32c80bc98e87401543403, 0x333843e1dce2651e49c07, 0x3528cbd594b24189c0e01, 0x34b9ebe9bad152234401f]

def area8 : Nat := 0x8080000200200a0000120220000000000000480000601200a4015000000200042100004000000000000046140000a01001

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

end Seven.GateStar.Joint.F235
