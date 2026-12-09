module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs055NSound
public import Draft.Core.GateRowsData.Hubs114FSound
public import Draft.Core.GateRowsData.Hubs333FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2847

def table : Masks.Tables := Masks.Tables.stored Hubs055N.chart Hubs333F.chart Hubs114F.chart
abbrev Covered := Masks.Cover ⟨343,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x333719c4600a, 0x31c618e0400e, 0x31b6b3511c38, 0x308710f85014,
   0x34e833815271, 0x3247026ce027, 0x2b23a8f04218, 0x18dab8e03a,
   0x341759d49c3c, 0x2d45ca38f83e, 0x336702e47238, 0x308702b91408]

def area0 : Nat := 0x6ff7bfffff7ff7ebfeaf5f9fffedffff7fdf9ffff7fff7fffbfffff7ef7fbeffeffbf7f3f56edffdfbede9

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 343) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2e0551d87438, 0x2e2549548230, 0x3085c2c87818, 0x319791c8e218,
   0x3418a9c8e038]

def area1 : Nat := 0x74d1b2300f3fc07ef49802af5c3f782603fbe11eb40c00abd34fc327004bf35eb14a802bd6a758c06039cb

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 343) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,5,5⟩ ⟨3,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,5,5⟩ ⟨3,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2847

namespace Seven.GateStar.Bank

theorem r055333114 : AllLabels ⟨0,5,5⟩ ⟨3,3,3⟩ ⟨1,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs055N.fits Hubs333F.fits Hubs114F.fits Hubs055N.sound Hubs333F.sound Hubs114F.sound false 2 Joint.F2847.selected Joint.F2847.complete

end Seven.GateStar.Bank
