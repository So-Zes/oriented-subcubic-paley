module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs030FSound
public import Draft.Core.GateRowsData.Hubs045NSound
public import Draft.Core.GateRowsData.Hubs112FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2780

def table : Masks.Tables := Masks.Tables.stored Hubs045N.chart Hubs030F.chart Hubs112F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xcb24f096f258d827, 0xc7db6c95c998a41c, 0xc2e04f769ad1165e, 0xcee2ecf529801207,
   0xd2614ed6fa7c841d, 0xd0e28fe682f4240e, 0xcde1cef420742409, 0xc258abd36990b84b,
   0xcddfcdf5b2003a1c, 0xcde14bd421809609, 0xd262ed05ea3d1012, 0xbf9b07b340d0541d]

def area0 : Nat := 0x27bffb7b7fb1b2cd1f16bc19f

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x66ede459709e09, 0x6610a76af8cc4f, 0x66ede2d94c6a25, 0x6933a7f3bcf652,
   0xd2e12c13d91c841d]

def area1 : Nat := 0x1004240000400088000166c

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,4,5⟩ ⟨0,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,4,5⟩ ⟨0,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2780

namespace Seven.GateStar.Bank

theorem r045030112 : AllLabels ⟨0,4,5⟩ ⟨0,3,0⟩ ⟨1,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs045N.fits Hubs030F.fits Hubs112F.fits Hubs045N.sound Hubs030F.sound Hubs112F.sound false 2 Joint.F2780.selected Joint.F2780.complete

end Seven.GateStar.Bank
