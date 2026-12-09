module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs015NSound
public import Draft.Core.GateRowsData.Hubs333FSound
public import Draft.Core.GateRowsData.Hubs514FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2108

def table : Masks.Tables := Masks.Tables.stored Hubs015N.chart Hubs333F.chart Hubs514F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x68b0269a286018, 0x66d116fa991427, 0xd29faab519e85827, 0xcd204ec440ec6018,
   0x61ac94d9b49e16, 0x695116a30d3668, 0x5bea631184a227, 0x68cfd51a28c018,
   0x69d086fb0cda4f, 0x618c4531b46818, 0x6690c619446227, 0x604eb532006818]

def area0 : Nat := 0x25eb128c5ebd4f8d2bac3f7fe

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x69cf2619c4a218, 0xc75889b441847218, 0xcb2330c723510428, 0xcb9a6b94513c3007,
   0xd060adc3693c600e, 0xc91a6b336984501c, 0xd1a04eb5191c5007]

def area1 : Nat := 0x4621000d2040801708017

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,5⟩ ⟨3,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,5⟩ ⟨3,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2108

namespace Seven.GateStar.Bank

theorem r015333514 : AllLabels ⟨0,1,5⟩ ⟨3,3,3⟩ ⟨5,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs015N.fits Hubs333F.fits Hubs514F.fits Hubs015N.sound Hubs333F.sound Hubs514F.sound false 2 Joint.F2108.selected Joint.F2108.complete

end Seven.GateStar.Bank
