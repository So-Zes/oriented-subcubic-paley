module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs024NSound
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs544FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2295

def table : Masks.Tables := Masks.Tables.stored Hubs024N.chart Hubs303F.chart Hubs544F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6770979a18ae1e, 0x65f1f431103a0e, 0xd023ee96da343a12, 0x6771f76a611a12,
   0x6610976ad12054, 0xbdda2af479a4c812, 0x676fb79a38a012, 0x6772176ac10812,
   0xcb5f0ed651103a0f, 0xd0244ed582102e12, 0x660f35b1f4be0f, 0xcb5e6c7479103a09]

def area0 : Nat := 0xa5221a064bfdfc000fffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xca9a2b0479543c12]

def area1 : Nat := 0x2000000000000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,4⟩ ⟨3,0,3⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,4⟩ ⟨3,0,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2295

namespace Seven.GateStar.Bank

theorem r024303544 : AllLabels ⟨0,2,4⟩ ⟨3,0,3⟩ ⟨5,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs024N.fits Hubs303F.fits Hubs544F.fits Hubs024N.sound Hubs303F.sound Hubs544F.sound false 1 Joint.F2295.selected Joint.F2295.complete

end Seven.GateStar.Bank
