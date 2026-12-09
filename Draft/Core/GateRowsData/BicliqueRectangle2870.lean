module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs113NSound
public import Draft.Core.GateRowsData.Hubs133FSound
public import Draft.Core.GateRowsData.Hubs355FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2870

def table : Masks.Tables := Masks.Tables.stored Hubs113N.chart Hubs133F.chart Hubs355F.chart
abbrev Covered := Masks.Cover ⟨28,14,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a74358861, 0x34686aa94e6a, 0x1a73718662, 0x34d8ebf5a8c3,
   0x3467e8dc3000, 0x19b434c451, 0x34469218300c, 0x34e9f370d461,
   0x1a33f58662, 0x356a3434d467, 0x355a6b1cd463, 0x2d4450f06026]

def area0 : Nat := 0xfeaff8ffe77fabfefef9ffefef9ebe7ffabfe6ff8dfefe40afebff9bfeeff9ffe3ff9ffe6ff9bbe6f38fce3ff9ffe8ffaf

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a73f588a3, 0x3247fb510c31, 0x2dc53a28c23c, 0x18ab11866a,
   0x34e7a371a831, 0x2863a97c5a18]

def area1 : Nat := 0x8406191fe1e1010002101ff0ff8700037410003fc30002191ffb40000003fc35907f87ff1c000ff0d6415904000feb6101

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,1,3⟩ ⟨1,3,3⟩ true 0 &&& exteriorArea = Palette.area ⟨1,1,3⟩ ⟨1,3,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2870

namespace Seven.GateStar.Bank

theorem r113133355 : AllLabels ⟨1,1,3⟩ ⟨1,3,3⟩ ⟨3,5,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs113N.fits Hubs133F.fits Hubs355F.fits Hubs113N.sound Hubs133F.sound Hubs355F.sound true 0 Joint.F2870.selected Joint.F2870.complete

end Seven.GateStar.Bank
