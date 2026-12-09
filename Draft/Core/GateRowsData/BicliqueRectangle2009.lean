module

public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs014NSound
public import Draft.Core.GateRowsData.Hubs243FSound
public import Draft.Core.GateRowsData.Hubs334FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2009

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs334F.chart Hubs243F.chart
abbrev Covered := Masks.Cover ⟨28,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x18eb101000, 0xb717639, 0x1558c42000, 0xcf8e461,
   0x1a31c82c08, 0x1ab1884000, 0x18ea8cf42d, 0x1491c47220,
   0x197414922c, 0xb913659, 0xbb14651, 0x1ab3b07608]

def area0 : Nat := 0xfcfffdffefffffffdff5fdffffffffffffffffffdfffdfffffbff9efafff7f4bbee9efbffefefaff7fffeffffefbfffbff

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x159a207c18, 0x1559387210, 0x1762cc7015, 0x1558c41000,
   0x186b302002, 0x1ab1247a20, 0xcb9a8b3, 0x192b90f407,
   0x18ebd0400c, 0x19b494b215, 0x14d9243c0b, 0x1973d0e40e]

def area1 : Nat := 0xe3fe8bbe1bc000befc7b5e373fffbefc000fffe82be1328bbd34d7fef73ed0b4cb1fbfe33932cfcad12c5b69fdff73f7ef

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x19f30c5014, 0x16e1c8b217]

def area2 : Nat := 0x8420000a4600002042108842291800000008422108a462108

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs2 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F2009

namespace Seven.GateStar.Bank

theorem r014334243 : AllLabels ⟨0,1,4⟩ ⟨3,3,4⟩ ⟨2,4,3⟩ :=
  Masks.labels Hubs014N.fits Hubs334F.fits Hubs243F.fits Hubs014N.sound Hubs334F.sound Hubs243F.sound Joint.F2009.complete.read

end Seven.GateStar.Bank
