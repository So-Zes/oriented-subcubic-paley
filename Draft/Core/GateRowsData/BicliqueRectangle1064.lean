module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs043FSound
public import Draft.Core.GateRowsData.Hubs543FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1064

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs043F.chart Hubs543F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xbd0f459, 0xcba0ab3, 0x19f3284003, 0x1928d81006,
   0x1972ccf403, 0x1651643010, 0x192aec1001, 0x1a2a60d010,
   0x17a1942e08, 0x18f2cc822d, 0x15da403408, 0x1929e8400a]

def area0 : Nat := 0x3dfffffddffffff2dfbbfe29f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x182accb20c, 0x1662ec3c10, 0x17a1a88228, 0x3556a13c9003,
   0x19f44c1002, 0x19f2ec2002, 0x16facc8202, 0x19f4944004,
   0x17a1e8480a, 0x15da08a210, 0x1972ecce30]

def area1 : Nat := 0x202080b6e7480ff6b5487def

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| area1) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F1064

namespace Seven.GateStar.Bank

theorem r005043543 : AllLabels ⟨0,0,5⟩ ⟨0,4,3⟩ ⟨5,4,3⟩ :=
  Masks.labels Hubs005N.fits Hubs043F.fits Hubs543F.fits Hubs005N.sound Hubs043F.sound Hubs543F.sound Joint.F1064.complete.read

end Seven.GateStar.Bank
