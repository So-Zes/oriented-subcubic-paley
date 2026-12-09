module

public import Draft.Core.GateRowsData.BicliqueRectangle134Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F134

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs12 : List Nat :=
  [0x60e5d343966827, 0x5ea7d9a3954827, 0x80d56728c554de16, 0x636386c8914e34,
   0x8002e247e5514e34, 0x48c6b174454e34, 0x808991b5221dba60, 0x638c950d48de16,
   0x462d61226a8e68, 0x41136174454e34]

def area12 : Nat := 0x5085041310d574000010c000145910a1412401400010094770000000000000000001000000000000000000000000000005

theorem checked12 : Covered area12 :=
  Masks.Cover.packed hubs12 (by decide +kernel)

end Seven.GateStar.Joint.F134
