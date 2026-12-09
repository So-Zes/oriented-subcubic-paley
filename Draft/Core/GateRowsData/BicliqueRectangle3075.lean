module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs134NSound
public import Draft.Core.GateRowsData.Hubs343FSound
public import Draft.Core.GateRowsData.Hubs414FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3075

def table : Masks.Tables := Masks.Tables.stored Hubs134N.chart Hubs343F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨28,14,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab3e93a80, 0x1a7bc95640, 0x1791e4aa0e, 0x199c21722a,
   0x32467ac8e640, 0x1ab43d0055, 0x1a0c216400, 0x1a44219e79,
   0x19d3c8f255, 0x33e75a6d0041, 0x3335ca009c40, 0x356723512c40]

def area0 : Nat := 0x27fddfff7fc9fff7ffdff2dbfdffffff0dbf7fc3ff25ac9ff52f6dff9ffc36d77ff6fb5ffedff1ffdfff57ff7ff5ffc9cf

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1792c90e40, 0x32c721c8c455, 0x1963ac9c0e, 0x3418433d006b,
   0x324723492c79, 0x18eb3d2c40, 0x199bad2c80, 0x1792587223,
   0x32c792591855]

def area1 : Nat := 0x30ded7f000255d000267f17f05fc000253e04d267f17f2f7fb5fc00000035dfb1ff1feb9fc000c37bcffb5fee7fb5fce57

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,4⟩ ⟨3,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨1,3,4⟩ ⟨3,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F3075

namespace Seven.GateStar.Bank

theorem r134343414 : AllLabels ⟨1,3,4⟩ ⟨3,4,3⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs134N.fits Hubs343F.fits Hubs414F.fits Hubs134N.sound Hubs343F.sound Hubs414F.sound true 1 Joint.F3075.selected Joint.F3075.complete

end Seven.GateStar.Bank
