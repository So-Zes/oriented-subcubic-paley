module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs030FSound
public import Draft.Core.GateRowsData.Hubs421FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1490

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs030F.chart Hubs421F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x68b026ea909627, 0xcd222fe6f968ac2f, 0xd2a04d2258b04e15, 0x68b0176a990e2c,
   0xc59d6c0359a0c815, 0xc9e18ed4f9905827, 0x5bea44ba3c9e2b, 0xcea02eb471a09c34,
   0x691025323cb816, 0x64f11641b4c015, 0x64ed053210bc09, 0x68af76822c8412]

def area0 : Nat := 0x5cf166e78f3e7cf8b3e24197

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x604ef5e9389627, 0x6910875a74f223, 0x612e7609ac9e16]

def area1 : Nat := 0x8000000008201001c28408

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,2⟩ ⟨0,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,2⟩ ⟨0,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1490

namespace Seven.GateStar.Bank

theorem r012030421 : AllLabels ⟨0,1,2⟩ ⟨0,3,0⟩ ⟨4,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs012N.fits Hubs030F.fits Hubs421F.fits Hubs012N.sound Hubs030F.sound Hubs421F.sound false 2 Joint.F1490.selected Joint.F1490.complete

end Seven.GateStar.Bank
