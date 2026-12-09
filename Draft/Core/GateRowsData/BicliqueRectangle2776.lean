module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs003FSound
public import Draft.Core.GateRowsData.Hubs045NSound
public import Draft.Core.GateRowsData.Hubs211FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2776

def table : Masks.Tables := Masks.Tables.stored Hubs045N.chart Hubs003F.chart Hubs211F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x624ff692f8f853, 0xb658ca6369345a05, 0x5f2d96aa9d0c2d, 0x69b02511a4a62c,
   0x69b006da9d022f, 0xd36250e703553460, 0xc2e04d35f94c7626, 0x6710b5f214a60a,
   0x6970069204b02f, 0xce1f6db3194c5e21, 0x697126cafcdc14, 0x68ed54a1a4b629]

def area0 : Nat := 0x7fb5ebddcbdd2c5eb53eedfb

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x68eff6da9d0c5f, 0xb6d96a74317c7005]

def area1 : Nat := 0x2e000000c00001

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,4,5⟩ ⟨0,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,4,5⟩ ⟨0,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2776

namespace Seven.GateStar.Bank

theorem r045003211 : AllLabels ⟨0,4,5⟩ ⟨0,0,3⟩ ⟨2,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs045N.fits Hubs003F.fits Hubs211F.fits Hubs045N.sound Hubs003F.sound Hubs211F.sound false 2 Joint.F2776.selected Joint.F2776.complete

end Seven.GateStar.Bank
