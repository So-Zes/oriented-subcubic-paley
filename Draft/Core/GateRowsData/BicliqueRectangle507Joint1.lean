module

public import Draft.Core.GateRowsData.BicliqueRectangle507Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F507

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs12 : List Nat :=
  [0x8099429353561860, 0x9d46406a53561860, 0x4c2dc1b4d604c1, 0x41eab1e466aa68,
   0x99222f21d1d69016, 0x4731b5221dba60, 0x831f6183214694a6, 0x81003458e1baa4df,
   0x6a4303abf1c627, 0x6382871a847c16, 0x91428fda93954227, 0x8e0383b6b1ae9016]

def area12 : Nat := 0x28004280000308000000000004004020809120000100008000200000ca5400090040009006001004010012000000400000

theorem checked12 : Covered area12 :=
  Masks.Cover.packed hubs12 (by decide +kernel)

def hubs13 : List Nat :=
  [0x40aa81d1d29016]

def area13 : Nat := 0x4200080000000000000000000000000000000000004008080000000000000000000000000000000000000000000000000

theorem checked13 : Covered area13 :=
  Masks.Cover.packed hubs13 (by decide +kernel)

end Seven.GateStar.Joint.F507
