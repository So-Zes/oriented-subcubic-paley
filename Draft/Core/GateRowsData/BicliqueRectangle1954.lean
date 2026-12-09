module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs014NSound
public import Draft.Core.GateRowsData.Hubs043FSound
public import Draft.Core.GateRowsData.Hubs111FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1954

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs043F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨28,14,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1aac6d5c10, 0x18cb8cea38, 0x3548db80600d, 0x18e38d5270,
   0x3548cc607013, 0x3558d8f06013, 0x352389305013, 0x31971a44c405,
   0x197415b820, 0x171aa8e03e, 0x1aac6d5c51, 0x1a72489220]

def area0 : Nat := 0x16fa7ff96fcdcf3fbc7eb3fbefff3fbcfef3fbcfefbffefff36fe7ffb7fcdcf3fbeeff47ecfeff7fd7fbbffd1fb37befff

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x355551c03e18, 0x2e24da2d142e]

def area1 : Nat := 0x4464000446400000000000001119000000000000004464000446400044640000001119198466144646615de57791985119

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,4⟩ ⟨0,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,1,4⟩ ⟨0,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1954

namespace Seven.GateStar.Bank

theorem r014043111 : AllLabels ⟨0,1,4⟩ ⟨0,4,3⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs014N.fits Hubs043F.fits Hubs111F.fits Hubs014N.sound Hubs043F.sound Hubs111F.sound true 1 Joint.F1954.selected Joint.F1954.complete

end Seven.GateStar.Bank
