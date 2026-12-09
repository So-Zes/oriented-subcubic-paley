module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs035FSound
public import Draft.Core.GateRowsData.Hubs444FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1670

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs035F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨2,49,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3368ab645828, 0x17eb711461, 0x188350d451, 0x34e86a6cd431,
   0x3154d96c4e18, 0x1a33714628, 0x1a33f4c218, 0x19b4358828,
   0x1a73f4c217, 0x18ab10de28, 0x17ea8d1430]

def area0 : Nat := 0x3ffbfffffeffffefffff7d7ff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨0,3,5⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨0,3,5⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1670

namespace Seven.GateStar.Bank

theorem r013035444 : AllLabels ⟨0,1,3⟩ ⟨0,3,5⟩ ⟨4,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs035F.fits Hubs444F.fits Hubs013N.sound Hubs035F.sound Hubs444F.sound true 2 Joint.F1670.selected Joint.F1670.complete

end Seven.GateStar.Bank
