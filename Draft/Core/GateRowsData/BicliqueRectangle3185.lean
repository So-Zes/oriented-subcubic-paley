module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs003FSound
public import Draft.Core.GateRowsData.Hubs144NSound
public import Draft.Core.GateRowsData.Hubs444FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3185

def table : Masks.Tables := Masks.Tables.stored Hubs144N.chart Hubs003F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨392,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x18d3995a73, 0x1a84655875, 0x18c3947c04, 0x353a9479543d,
   0x355a89c07a02, 0x3554c9d07434, 0x1a8c71c602, 0x35090479c6aa,
   0x1a93955c01, 0x32b8db84e868, 0x3318d2b4e668, 0x3508f2c47a35]

def area0 : Nat := 0x16eede7b5aefffffbfdff04a2febfffcd79ffbedefb7ae7bf0e381b237fc7bf77ff5dffffddff57fccf796fffffbffedbf

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 392) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x353823998ca8, 0x355a8ab0e03d, 0x6511e57aa47a35, 0x1a92b0ea01,
   0x18daa4ec04, 0x35071a181e02, 0x350712b5503b, 0x2e1539d0740a]

def area1 : Nat := 0xa20459dbbe8238003eff930feeffbeeebbffffc6dbbaecf31097c7f0000000b5f986e8403c2f0013d7f256b01e1492c37

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 392) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,4,4⟩ ⟨0,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨1,4,4⟩ ⟨0,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3185

namespace Seven.GateStar.Bank

theorem r144003444 : AllLabels ⟨1,4,4⟩ ⟨0,0,3⟩ ⟨4,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs144N.fits Hubs003F.fits Hubs444F.fits Hubs144N.sound Hubs003F.sound Hubs444F.sound false 2 Joint.F3185.selected Joint.F3185.complete

end Seven.GateStar.Bank
