module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs015NSound
public import Draft.Core.GateRowsData.Hubs412FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2072

def table : Masks.Tables := Masks.Tables.stored Hubs015N.chart Hubs000F.chart Hubs412F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6a919712b9583b, 0x6ab1a701d0e23c, 0x6a91e8cab47c03, 0x6a71872aa8ec3c,
   0xd4a36e9702b8ea1c, 0x63ce0549d07a02, 0xd5636a9469c07c0e, 0x6a51c702a4ec3b,
   0x6a318719d07405, 0x5ecce5520c7c06, 0x6a91e72aa0e23b, 0x68119772b87c11]

def area0 : Nat := 0x2d8bdeef7ffffaffaf97ad4ff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x65f0772af0e007]

def area1 : Nat := 0x2400100

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,5⟩ ⟨0,0,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,5⟩ ⟨0,0,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2072

namespace Seven.GateStar.Bank

theorem r015000412 : AllLabels ⟨0,1,5⟩ ⟨0,0,0⟩ ⟨4,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs015N.fits Hubs000F.fits Hubs412F.fits Hubs015N.sound Hubs000F.sound Hubs412F.sound false 2 Joint.F2072.selected Joint.F2072.complete

end Seven.GateStar.Bank
