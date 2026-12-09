module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs024NSound
public import Draft.Core.GateRowsData.Hubs333FSound
public import Draft.Core.GateRowsData.Hubs514FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2302

def table : Masks.Tables := Masks.Tables.stored Hubs024N.chart Hubs333F.chart Hubs514F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x68b0267a98b230, 0xd15eadc3013c5000, 0xc91d89a391889e08, 0x66d1b721c46230,
   0x61ad4619e47828, 0x68b026628ce228, 0xd19a8934913c300e, 0xbd592a94913c501c,
   0x6a51569b0c6810, 0x68af5699646018, 0x69cf2619c4a218, 0x69d0d711a8aa30]

def area0 : Nat := 0x8490084000fdec000fffcbff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x68aec531b48018, 0x64adf531e4a227, 0x68b0269a009230, 0x68af54da387028,
   0xd51fac93b13c5003]

def area1 : Nat := 0x2d00000003f68

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,4⟩ ⟨3,3,3⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,4⟩ ⟨3,3,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2302

namespace Seven.GateStar.Bank

theorem r024333514 : AllLabels ⟨0,2,4⟩ ⟨3,3,3⟩ ⟨5,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs024N.fits Hubs333F.fits Hubs514F.fits Hubs024N.sound Hubs333F.sound Hubs514F.sound false 1 Joint.F2302.selected Joint.F2302.complete

end Seven.GateStar.Bank
