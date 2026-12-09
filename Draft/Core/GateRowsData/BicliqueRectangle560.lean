module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs013FSound
public import Draft.Core.GateRowsData.Hubs243FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F560

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs013F.chart Hubs243F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1498f86218, 0x1829e8701e, 0x1548e06210, 0x16326cb205,
   0x14c9646003, 0xaccd418, 0x1a3188be10, 0x17628c6e20,
   0x17a1885002, 0x19ba487808, 0x1931641a05, 0x1519846608]

def area0 : Nat := 0x3fffffeffffef72dbcf7ffdfc

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1599a86201, 0x176288a201, 0x13d0c46003, 0x17aa88f404,
   0x1a32486c10, 0x17e9649e30, 0x17eb106620, 0x17e9649a30]

def area1 : Nat := 0x1460001021096bf7fb084230b

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| area1) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F560

namespace Seven.GateStar.Bank

theorem r002013243 : AllLabels ⟨0,0,2⟩ ⟨0,1,3⟩ ⟨2,4,3⟩ :=
  Masks.labels Hubs002N.fits Hubs013F.fits Hubs243F.fits Hubs002N.sound Hubs013F.sound Hubs243F.sound Joint.F560.complete.read

end Seven.GateStar.Bank
