module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs003FSound
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs514FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1459

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs003F.chart Hubs514F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xc31cac9609b4b41e, 0xc31bea6428e04e0d, 0xd4aa3036fae8be16, 0x6a311649a09027,
   0x604b153240ae16, 0x6a50357a20be1b, 0x5f69a409204e02, 0x6531c6fa98782c,
   0x6730c689d4680b, 0x6a502712611016, 0x69511571b48806, 0x68afb549c4c027]

def area0 : Nat := 0x58b5ea459b12ad10b142850b

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x632df57a18c01e, 0x68b3174298fa2c, 0x68b04813cc9027, 0x69afb71a98fa4d]

def area1 : Nat := 0x80000420c800224081

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,2⟩ ⟨0,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,2⟩ ⟨0,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1459

namespace Seven.GateStar.Bank

theorem r012003514 : AllLabels ⟨0,1,2⟩ ⟨0,0,3⟩ ⟨5,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs012N.fits Hubs003F.fits Hubs514F.fits Hubs012N.sound Hubs003F.sound Hubs514F.sound false 2 Joint.F1459.selected Joint.F1459.complete

end Seven.GateStar.Bank
