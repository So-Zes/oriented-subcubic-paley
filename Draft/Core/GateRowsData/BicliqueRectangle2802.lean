module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs045NSound
public import Draft.Core.GateRowsData.Hubs214FSound
public import Draft.Core.GateRowsData.Hubs333FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2802

def table : Masks.Tables := Masks.Tables.stored Hubs045N.chart Hubs333F.chart Hubs214F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5bed4531b49e28, 0x604d3441a89e30, 0x68adf61a691460, 0x68ad336980a218,
   0x6331169a59102c, 0xc71bea9519844008, 0x6230d6fa991061, 0x68ad4609c4c008,
   0x62b0264a8c9e27, 0x694e06fa691c4f]

def area0 : Nat := 0x27effeeefaff7fddfb9ffefff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,4,5⟩ ⟨3,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,4,5⟩ ⟨3,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2802

namespace Seven.GateStar.Bank

theorem r045333214 : AllLabels ⟨0,4,5⟩ ⟨3,3,3⟩ ⟨2,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs045N.fits Hubs333F.fits Hubs214F.fits Hubs045N.sound Hubs333F.sound Hubs214F.sound false 2 Joint.F2802.selected Joint.F2802.complete

end Seven.GateStar.Bank
