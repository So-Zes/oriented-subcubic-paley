module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs030FSound
public import Draft.Core.GateRowsData.Hubs112FSound
public import Draft.Core.GateRowsData.Hubs123NSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2945

def table : Masks.Tables := Masks.Tables.stored Hubs123N.chart Hubs030F.chart Hubs112F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6711f62ad11084, 0x649095a23c8e25, 0xc058cb65a1fc8435, 0xd3e14c55a2188435,
   0xce63f1777ae1087b, 0xcca3f124394c2409, 0xc7ddec74fa103812, 0x692ef53a3cda4b,
   0xbbdb0d6461ecac21, 0xd123eed6823d1643, 0x5eed95325d082b, 0x68f0a76b4d1e56]

def area0 : Nat := 0x18b16ad4ab172e9cb962e5c9

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6970960998841d, 0x64f116aaf4f64b, 0xd223f0968318c643, 0xcee72f964ad9085e]

def area1 : Nat := 0x50800011000409428508002a

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,2,3⟩ ⟨0,3,0⟩ false 1 &&& exteriorArea = Palette.area ⟨1,2,3⟩ ⟨0,3,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2945

namespace Seven.GateStar.Bank

theorem r123030112 : AllLabels ⟨1,2,3⟩ ⟨0,3,0⟩ ⟨1,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs123N.fits Hubs030F.fits Hubs112F.fits Hubs123N.sound Hubs030F.sound Hubs112F.sound false 1 Joint.F2945.selected Joint.F2945.complete

end Seven.GateStar.Bank
