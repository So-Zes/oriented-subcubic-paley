module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs355NSound
public import Draft.Core.GateRowsData.Hubs441FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3383

def table : Masks.Tables := Masks.Tables.stored Hubs355N.chart Hubs303F.chart Hubs441F.chart
abbrev Covered := Masks.Cover ⟨343,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x30f5021cb81d, 0x34880b596c6b, 0x2ed612909c07, 0x34f6e9ac802a,
   0x33a87a0cb809, 0x3486eb014287, 0x3396eb010e09, 0x34ca41ac960e,
   0x32d87bbd48a1, 0x32d87a0cb812, 0x65ad647938461c, 0x34f80b58b850]

def area0 : Nat := 0x5f75bf76ffbaa67d7fabdfcde6edffbef2ffbbe6afffdfef597ff7f7eeaffefb73ffdfdbff3d8ff3faefff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 343) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x303673010e1d, 0x6910176b596c1e, 0x3166eb00b809, 0x34f80a74f62a,
   0x34f4ea1cb812, 0x34f8a374b812, 0x34f6eabc8a09]

def area1 : Nat := 0x7bc344be2c787fff024407391c7f80207eeb791fc013fd07c7f5e0c2ff1cdf92b0405b804fddf81240e8b7

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 343) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,5,5⟩ ⟨3,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨3,5,5⟩ ⟨3,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3383

namespace Seven.GateStar.Bank

theorem r355303441 : AllLabels ⟨3,5,5⟩ ⟨3,0,3⟩ ⟨4,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs355N.fits Hubs303F.fits Hubs441F.fits Hubs355N.sound Hubs303F.sound Hubs441F.sound false 2 Joint.F3383.selected Joint.F3383.complete

end Seven.GateStar.Bank
