module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs015NSound
public import Draft.Core.GateRowsData.Hubs030FSound
public import Draft.Core.GateRowsData.Hubs112FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2083

def table : Masks.Tables := Masks.Tables.stored Hubs015N.chart Hubs030F.chart Hubs112F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd0dfced5e9ec2407, 0xcc23ed93d9485412, 0x62ede439b4bc12, 0xd25fcef5292c3a0e,
   0xcddeeef6fb353e8b, 0xd2a771769a9cbc09, 0x62e853718cbc19, 0xbf9cea7330d03a07,
   0xd0dbca5459782409, 0xcde22f96f210ac33, 0x69f45853153e8f, 0x66f176f1a4aa33]

def area0 : Nat := 0x4eb9ea558b1f3cd9a1e0276b

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x67f1769a14bc1a, 0x5eebd4412c8012, 0xd0e671f6f22ca412, 0xc298ac14216c2409,
   0xcca14ed601b4240a, 0xd3e0cd35e92c3a14, 0xd261eb54793c4209]

def area1 : Nat := 0x103000800000000099dbe080

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,5⟩ ⟨0,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,5⟩ ⟨0,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2083

namespace Seven.GateStar.Bank

theorem r015030112 : AllLabels ⟨0,1,5⟩ ⟨0,3,0⟩ ⟨1,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs015N.fits Hubs030F.fits Hubs112F.fits Hubs015N.sound Hubs030F.sound Hubs112F.sound false 2 Joint.F2083.selected Joint.F2083.complete

end Seven.GateStar.Bank
