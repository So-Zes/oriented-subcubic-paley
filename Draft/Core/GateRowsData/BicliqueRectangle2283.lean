module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs024NSound
public import Draft.Core.GateRowsData.Hubs030FSound
public import Draft.Core.GateRowsData.Hubs211FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2283

def table : Masks.Tables := Masks.Tables.stored Hubs024N.chart Hubs030F.chart Hubs211F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x688a73497c5226, 0xcee28c63e1785221, 0xb498ea2371344c07, 0x68eff6da9d0c5f,
   0xd2e00eb6917c9a2f, 0xd11a4b8318d45a0e, 0x5aabf31980a61a, 0x69ac6441b8a62d,
   0x600eb69220a62f, 0x5bea2371348e26, 0x68917692f86a1a, 0xce5bcb6319685a14]

def area0 : Nat := 0x2842329ca7cfffc9fefffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,4⟩ ⟨0,3,0⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,4⟩ ⟨0,3,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2283

namespace Seven.GateStar.Bank

theorem r024030211 : AllLabels ⟨0,2,4⟩ ⟨0,3,0⟩ ⟨2,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs024N.fits Hubs030F.fits Hubs211F.fits Hubs024N.sound Hubs030F.sound Hubs211F.sound false 1 Joint.F2283.selected Joint.F2283.complete

end Seven.GateStar.Bank
