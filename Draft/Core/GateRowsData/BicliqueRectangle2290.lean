module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs024NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs303FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2290

def table : Masks.Tables := Masks.Tables.stored Hubs024N.chart Hubs303F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨98,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a4421902a, 0x3489121c5415, 0x2cf52138541c, 0x34064154a02a,
   0x3017920cee23, 0x2eb35994b811, 0x33a3595c6c1c, 0x5ba87419703c11,
   0x2f2521545c15, 0x3483c9545424]

def area0 : Nat := 0x968d4b621cfffe676fffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,4⟩ ⟨3,0,3⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,4⟩ ⟨3,0,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2290

namespace Seven.GateStar.Bank

theorem r024303111 : AllLabels ⟨0,2,4⟩ ⟨3,0,3⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs024N.fits Hubs303F.fits Hubs111F.fits Hubs024N.sound Hubs303F.sound Hubs111F.sound false 1 Joint.F2290.selected Joint.F2290.complete

end Seven.GateStar.Bank
