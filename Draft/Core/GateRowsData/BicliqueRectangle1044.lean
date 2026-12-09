module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs243FSound
public import Draft.Core.GateRowsData.Hubs344FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1044

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs344F.chart Hubs243F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1973d4e400, 0x1ab2ec7208, 0x1ab4748202, 0xc15d851,
   0x192aac4001, 0x1661c8ae0b, 0xc75a892, 0x1721c89203,
   0x186b302002, 0x1619044004, 0x1722487200, 0x18ea8d0405]

def area0 : Nat := 0xf7ffffdfffffff7bfffffbbfbdfffffffffffffffffffff7ff7ffffff7dfff759ffdffb7dbffffffffffcfffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xbb12449, 0x1a31c82c08, 0xaccd449, 0x1a72081001,
   0x1ab4152601, 0x1619304004, 0x1ab1047608, 0x19f4747610]

def area1 : Nat := 0xbffd8c2e7faebbdd8d240f7ffbeaffeb5db9efe9cafffe79fca6beff2da943defe9f6dca7db683da769ffffdcbfea7d4bf

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| area1) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F1044

namespace Seven.GateStar.Bank

theorem r004344243 : AllLabels ⟨0,0,4⟩ ⟨3,4,4⟩ ⟨2,4,3⟩ :=
  Masks.labels Hubs004N.fits Hubs344F.fits Hubs243F.fits Hubs004N.sound Hubs344F.sound Hubs243F.sound Joint.F1044.complete.read

end Seven.GateStar.Bank
