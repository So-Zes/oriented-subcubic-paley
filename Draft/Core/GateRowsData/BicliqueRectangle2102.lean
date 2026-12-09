module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs015NSound
public import Draft.Core.GateRowsData.Hubs144FSound
public import Draft.Core.GateRowsData.Hubs333FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2102

def table : Masks.Tables := Masks.Tables.stored Hubs015N.chart Hubs333F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨98,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3506e9d4c238, 0x3568cb887614, 0x35472aace20a, 0x19b3f55630,
   0x1ab350a228, 0x354569fc7203, 0x355713113a02, 0x1a726ce431]

def area0 : Nat := 0x1fcbffbd5ffffafffb5faffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,5⟩ ⟨3,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,5⟩ ⟨3,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2102

namespace Seven.GateStar.Bank

theorem r015333144 : AllLabels ⟨0,1,5⟩ ⟨3,3,3⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs015N.fits Hubs333F.fits Hubs144F.fits Hubs015N.sound Hubs333F.sound Hubs144F.sound false 2 Joint.F2102.selected Joint.F2102.complete

end Seven.GateStar.Bank
