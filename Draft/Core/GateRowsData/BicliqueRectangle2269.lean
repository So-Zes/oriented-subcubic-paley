module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs024NSound
public import Draft.Core.GateRowsData.Hubs412FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2269

def table : Masks.Tables := Masks.Tables.stored Hubs024N.chart Hubs000F.chart Hubs412F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6a940712f11a11, 0x638e0388f41003, 0x5d2a9542484411, 0x6a51b82b80e805,
   0x6a55076128440c, 0x65f22581d8701c, 0x6ab2f8e3b96045, 0xd0248e4701c48a04,
   0xd4a44e4711281c06, 0x6aace581c08206, 0x6a9195d9dc7c11, 0x6a51c6620c7c03]

def area0 : Nat := 0x225a2198000fffc10dfffdfff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6ab1a76380e23c]

def area1 : Nat := 0x300000002001

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,4⟩ ⟨0,0,0⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,4⟩ ⟨0,0,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2269

namespace Seven.GateStar.Bank

theorem r024000412 : AllLabels ⟨0,2,4⟩ ⟨0,0,0⟩ ⟨4,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs024N.fits Hubs000F.fits Hubs412F.fits Hubs024N.sound Hubs000F.sound Hubs412F.sound false 1 Joint.F2269.selected Joint.F2269.complete

end Seven.GateStar.Bank
