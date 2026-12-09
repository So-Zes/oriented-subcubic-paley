module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs015FSound
public import Draft.Core.GateRowsData.Hubs403FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1397

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs403F.chart Hubs015F.chart
abbrev Covered := Masks.Cover ⟨28,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1551c49a3b, 0x1aa461c438, 0x1702b11c3e, 0xc715a73,
   0x1a8bacea38, 0x1aac2dcc17, 0x154268e205, 0x1a9d1638ae,
   0x18d368e01b, 0x1a8b8d5875, 0x1a844a203d, 0x1a6ab8e624]

def area0 : Nat := 0xdf7d5cfbfef58fd6ff5ffdf7d5cfffbf5bfdfff5cfbfed7dfbfedfef7ffffffffff59f922d5cffffe5be9ffd5cfbfedfff

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xc715c73, 0xc61c473]

def area1 : Nat := 0x1000000104300010434001043400100000000000000000010c000010c043010d04340010434001000010c000010c

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨4,0,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨4,0,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1397

namespace Seven.GateStar.Bank

theorem r011403015 : AllLabels ⟨0,1,1⟩ ⟨4,0,3⟩ ⟨0,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs403F.fits Hubs015F.fits Hubs011N.sound Hubs403F.sound Hubs015F.sound true 0 Joint.F1397.selected Joint.F1397.complete

end Seven.GateStar.Bank
