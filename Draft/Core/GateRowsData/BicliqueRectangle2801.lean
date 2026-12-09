module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs045NSound
public import Draft.Core.GateRowsData.Hubs151FSound
public import Draft.Core.GateRowsData.Hubs333FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2801

def table : Masks.Tables := Masks.Tables.stored Hubs045N.chart Hubs333F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6ad3a67a910047, 0x63b014b1ac8e0e, 0x61ee46ea90aa07, 0x690c03c970720e,
   0x691016b2383815, 0x604eb69990802a, 0x33a7d3750e40, 0x6ad487d3ac9c07,
   0x69f017921ce41c, 0x5acb9359383807, 0x623086eb00d01c, 0x31679274f240]

def area0 : Nat := 0xddf1e6d9df2f2c49d56bc589

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6ad4f84258f223, 0x602dd521384207, 0x6a30f75b0cd640, 0x667206b190641c,
   0x63cf967a98f24e]

def area1 : Nat := 0x800180c8078001020004003

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,4,5⟩ ⟨3,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,4,5⟩ ⟨3,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2801

namespace Seven.GateStar.Bank

theorem r045333151 : AllLabels ⟨0,4,5⟩ ⟨3,3,3⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs045N.fits Hubs333F.fits Hubs151F.fits Hubs045N.sound Hubs333F.sound Hubs151F.sound false 2 Joint.F2801.selected Joint.F2801.complete

end Seven.GateStar.Bank
