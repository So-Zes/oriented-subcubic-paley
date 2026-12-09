module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs144FSound
public import Draft.Core.GateRowsData.Hubs353FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1048

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs353F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨2,49,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3196e9c85a2a, 0x30f6b3547206, 0x356a33f5c8ab, 0x2c03914c9c05,
   0x3568b1c8c439, 0x2e4551705223, 0x34e6426c4c03, 0x34e8236cc835,
   0x19b3f55620, 0x2d4558e46200, 0x3448b274c45c, 0x336868c83606]

def area0 : Nat := 0x2fff9ebf5fed67bfab9f7d7de

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x315619905e05, 0x3388e94c7215]

def area1 : Nat := 0x220008151012c0000000023

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨3,5,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨3,5,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1048

namespace Seven.GateStar.Bank

theorem r004353144 : AllLabels ⟨0,0,4⟩ ⟨3,5,3⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs353F.fits Hubs144F.fits Hubs004N.sound Hubs353F.sound Hubs144F.sound true 1 Joint.F1048.selected Joint.F1048.complete

end Seven.GateStar.Bank
