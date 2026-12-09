module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs055NSound
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs444FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2846

def table : Masks.Tables := Masks.Tables.stored Hubs055N.chart Hubs303F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨343,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x192274801c, 0x1a14217279, 0x30867974380e, 0x666b1421e49c24,
   0x3338b3c99e0e, 0x1a633d0040, 0x1a44117279, 0x34167b008022,
   0x67510790fc2407, 0x19d3ad8007, 0x198c914855, 0x167b090040]

def area0 : Nat := 0x74d1a747bdffb47af7f7e69fdfff80b5feff5fffffffffffffd3a37f80ca57ffffffffff7fffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 343) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1842e4f22e]

def area1 : Nat := 0xddb80000000021d30000000028800000000008b5740000000c1034000000079f2000000002400

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 343) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,5,5⟩ ⟨3,0,3⟩ false 1 &&& exteriorArea = Palette.area ⟨0,5,5⟩ ⟨3,0,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2846

namespace Seven.GateStar.Bank

theorem r055303444 : AllLabels ⟨0,5,5⟩ ⟨3,0,3⟩ ⟨4,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs055N.fits Hubs303F.fits Hubs444F.fits Hubs055N.sound Hubs303F.sound Hubs444F.sound false 1 Joint.F2846.selected Joint.F2846.complete

end Seven.GateStar.Bank
