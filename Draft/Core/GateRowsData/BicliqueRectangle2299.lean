module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs024NSound
public import Draft.Core.GateRowsData.Hubs333FSound
public import Draft.Core.GateRowsData.Hubs415FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2299

def table : Masks.Tables := Masks.Tables.stored Hubs024N.chart Hubs333F.chart Hubs415F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x650f1381681c04, 0x6ab248c1fcb40a, 0x6a14178ab88621, 0xc81e4b5230840802,
   0x6510672b3cfe3c, 0xd52a0eb57200f20a, 0xc656a8c1e8e40e04, 0x6a91e66ab0ea1c,
   0x6a31971ab48607, 0x6a71e7aaa4ea02, 0x6a12071ab48601, 0x6a4e14a1ccb404]

def area0 : Nat := 0x8ff596dfffcc6ffffff7f

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xcfd70712d0ec4208]

def area1 : Nat := 0x80

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,4⟩ ⟨3,3,3⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,4⟩ ⟨3,3,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2299

namespace Seven.GateStar.Bank

theorem r024333415 : AllLabels ⟨0,2,4⟩ ⟨3,3,3⟩ ⟨4,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs024N.fits Hubs333F.fits Hubs415F.fits Hubs024N.sound Hubs333F.sound Hubs415F.sound false 1 Joint.F2299.selected Joint.F2299.complete

end Seven.GateStar.Bank
