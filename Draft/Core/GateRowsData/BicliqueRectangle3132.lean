module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs003FSound
public import Draft.Core.GateRowsData.Hubs135NSound
public import Draft.Core.GateRowsData.Hubs211FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3132

def table : Masks.Tables := Masks.Tables.stored Hubs135N.chart Hubs003F.chart Hubs211F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd2a731a85afcda53, 0xd1e00ff4ca18be57, 0x662ff6dabd0c5f, 0x697347fb654453,
   0x689118729cdc5b, 0x6a4ff79a88f84d, 0x646c74ca189a0b, 0x68f006aaf93485,
   0x68f0c7fb18b61b, 0xd2d4469341803601, 0x69b1479ac46e13, 0x68b0b69280da35]

def area0 : Nat := 0x58c9e2d5dbd3bdfaf3f8e4fb

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x628db5f1b46e16, 0x665126da60be06, 0x671145fae0ce46, 0x69ac75aa80f85b]

def area1 : Nat := 0x4300000c114000000020500

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,5⟩ ⟨0,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨1,3,5⟩ ⟨0,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3132

namespace Seven.GateStar.Bank

theorem r135003211 : AllLabels ⟨1,3,5⟩ ⟨0,0,3⟩ ⟨2,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs135N.fits Hubs003F.fits Hubs211F.fits Hubs135N.sound Hubs003F.sound Hubs211F.sound false 2 Joint.F3132.selected Joint.F3132.complete

end Seven.GateStar.Bank
