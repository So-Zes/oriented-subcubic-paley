module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs345NSound
public import Draft.Core.GateRowsData.Hubs421FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3354

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs303F.chart Hubs421F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x684f24e9106c15, 0x690f04f1f49032, 0x65ad659224fa5c, 0x69f23688d82a0b,
   0x5949d4895c2e07, 0x610dd579acba57, 0x667086eac8f25c, 0x648d1582850e15,
   0x6670379b690e4e, 0xc21ac6b2811c5424, 0xd2202f8792909032, 0xd126af04f0d83815]

def area0 : Nat := 0x1fdaefbaf3ebc2c58956bcd9f

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x653167da749824, 0x642da5ca850e0d, 0x691236ba744815, 0x67b16521bc5c23,
   0xccdd6d7359385c15, 0xb59648e379384617, 0xb5d3a6f270b84c17]

def area1 : Nat := 0x37105c1910600027008c001

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨3,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨3,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3354

namespace Seven.GateStar.Bank

theorem r345303421 : AllLabels ⟨3,4,5⟩ ⟨3,0,3⟩ ⟨4,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs303F.fits Hubs421F.fits Hubs345N.sound Hubs303F.sound Hubs421F.sound false 2 Joint.F3354.selected Joint.F3354.complete

end Seven.GateStar.Bank
