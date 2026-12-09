module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs114FSound
public import Draft.Core.GateRowsData.Hubs303FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1611

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs303F.chart Hubs114F.chart
abbrev Covered := Masks.Cover ⟨98,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3338436d844e, 0x34287bad7e0e, 0x2eb6719cbe4c, 0x2eb4ca00a80e,
   0x3086d2c4be1b, 0x34863a448e1e, 0x2f24f190801b, 0x2ea501f4be0e,
   0x32c6da88b01e, 0x341922e49a07, 0x333883596486, 0x32484b6cae07]

def area0 : Nat := 0x35ab372d5ab567fdabdfadd9f

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,2⟩ ⟨3,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,2⟩ ⟨3,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1611

namespace Seven.GateStar.Bank

theorem r012303114 : AllLabels ⟨0,1,2⟩ ⟨3,0,3⟩ ⟨1,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs012N.fits Hubs303F.fits Hubs114F.fits Hubs012N.sound Hubs303F.sound Hubs114F.sound false 2 Joint.F1611.selected Joint.F1611.complete

end Seven.GateStar.Bank
