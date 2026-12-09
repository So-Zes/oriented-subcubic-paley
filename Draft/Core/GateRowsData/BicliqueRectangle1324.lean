module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs301FSound
public import Draft.Core.GateRowsData.Hubs414FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1324

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs301F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨28,14,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3255bac4b208, 0x32c8b3ad180e, 0x1791e4aa0e, 0x32b67a450016,
   0x2eb4ca388e08, 0x1792e4f207, 0x199c91640e, 0x293491607e10,
   0x2f44ca008e10, 0x341843c56487, 0x33a962591c59, 0x1923ac8e0e]

def area0 : Nat := 0xfb7eada824bfffc6fbbdefffc000d2061b8fffd086fefbffbf96ffb91cc7f7beb3bffffffc7203da3e13ff77886fccff99

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2f45a1243e13, 0x2f8759e88008, 0x2ec491444e07, 0x33e843b10e20,
   0x1791e4aa1c, 0x19643d1c55, 0x179274f255, 0x32b67a38b220,
   0x2f23c9643e0d, 0x33d98aecf610]

def area1 : Nat := 0x7fadfef4b289600001ee57fbd2ca33900004804fee7f3dfef3d85f617d85ff7bdac0002583f6b0480000bdac0005f3dff7

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨3,0,1⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨3,0,1⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1324

namespace Seven.GateStar.Bank

theorem r011301414 : AllLabels ⟨0,1,1⟩ ⟨3,0,1⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs301F.fits Hubs414F.fits Hubs011N.sound Hubs301F.sound Hubs414F.sound false 2 Joint.F1324.selected Joint.F1324.complete

end Seven.GateStar.Bank
