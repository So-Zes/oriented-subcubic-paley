module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs024NSound
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs454FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2293

def table : Masks.Tables := Masks.Tables.stored Hubs024N.chart Hubs303F.chart Hubs454F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x68107421704611, 0x659096b2c9062a, 0xce644c8359384c0f, 0x6830776a389c23,
   0x2dd522008e23, 0x69124771ac801d, 0x308601e49c23, 0x324792910e15,
   0x5babc400c82611, 0x3084b1909c23, 0x33367a90c82a, 0x5ba872e088220c]

def area0 : Nat := 0x185044a4100fffc000fffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,4⟩ ⟨3,0,3⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,4⟩ ⟨3,0,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2293

namespace Seven.GateStar.Bank

theorem r024303454 : AllLabels ⟨0,2,4⟩ ⟨3,0,3⟩ ⟨4,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs024N.fits Hubs303F.fits Hubs454F.fits Hubs024N.sound Hubs303F.sound Hubs454F.sound false 1 Joint.F2293.selected Joint.F2293.complete

end Seven.GateStar.Bank
