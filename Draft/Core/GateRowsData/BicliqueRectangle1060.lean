module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs043FSound
public import Draft.Core.GateRowsData.Hubs201FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1060

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs043F.chart Hubs201F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd19faa3, 0x1351443006, 0x18e3506005, 0x1549445003,
   0x1869a86004, 0x16a1445008, 0x18aa8cc602, 0x1519440c01,
   0x1a91a83008, 0xcda2a9b, 0x17fa8c5001, 0x16a30c5001]

def area0 : Nat := 0x3ffffffeffff7fff7ffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x186b0ca202, 0x1a326c3003, 0x18e3506010]

def area1 : Nat := 0x110ddff45bc0000000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| area1) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F1060

namespace Seven.GateStar.Bank

theorem r005043201 : AllLabels ⟨0,0,5⟩ ⟨0,4,3⟩ ⟨2,0,1⟩ :=
  Masks.labels Hubs005N.fits Hubs043F.fits Hubs201F.fits Hubs005N.sound Hubs043F.sound Hubs201F.sound Joint.F1060.complete.read

end Seven.GateStar.Bank
