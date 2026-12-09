module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs033FSound
public import Draft.Core.GateRowsData.Hubs114FSound
public import Draft.Core.GateRowsData.Hubs355NSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3378

def table : Masks.Tables := Masks.Tables.stored Hubs355N.chart Hubs033F.chart Hubs114F.chart
abbrev Covered := Masks.Cover ⟨343,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x34b8ab518686, 0x34ea6455a4a0, 0x698fd6a2fc2208, 0x3428a3711461,
   0x3366e284d461, 0x31583b2d8686, 0x3045f9443e18, 0x33988435364d,
   0x3106e26ca228, 0x33185b505013, 0x3156a30d0a4c, 0x3368a30d8469]

def area0 : Nat := 0x6bdffffffbffffeffe63fdfffefdff77fffffd7fffa9fffffbefffd7ff5ffedfff7fffffffef7fbf7fd7ff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 343) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x34e85b48602e, 0x34e6c9e07e20]

def area1 : Nat := 0x8100000300018d000001c000ff74000000007ea4000070003ffe000000000c8d0000000006c64000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 343) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,5,5⟩ ⟨0,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨3,5,5⟩ ⟨0,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3378

namespace Seven.GateStar.Bank

theorem r355033114 : AllLabels ⟨3,5,5⟩ ⟨0,3,3⟩ ⟨1,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs355N.fits Hubs033F.fits Hubs114F.fits Hubs355N.sound Hubs033F.sound Hubs114F.sound false 2 Joint.F3378.selected Joint.F3378.complete

end Seven.GateStar.Bank
