module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs123NSound
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs454FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2965

def table : Masks.Tables := Masks.Tables.stored Hubs123N.chart Hubs303F.chart Hubs454F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6751674b010c58, 0x590a4400dc461f, 0x301522389c23, 0x6912275b210e47,
   0x69f146b2c5062a, 0x690ea4719c6415, 0x66316671704609, 0x69ec8521a4b844,
   0x67304601ac8a15, 0x667146b32c9c2a, 0x691015221cb854]

def area0 : Nat := 0x58f373c58bfe2c58f162c58b

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,2,3⟩ ⟨3,0,3⟩ false 1 &&& exteriorArea = Palette.area ⟨1,2,3⟩ ⟨3,0,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2965

namespace Seven.GateStar.Bank

theorem r123303454 : AllLabels ⟨1,2,3⟩ ⟨3,0,3⟩ ⟨4,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs123N.fits Hubs303F.fits Hubs454F.fits Hubs123N.sound Hubs303F.sound Hubs454F.sound false 1 Joint.F2965.selected Joint.F2965.complete

end Seven.GateStar.Bank
