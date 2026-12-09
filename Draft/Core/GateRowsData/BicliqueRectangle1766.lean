module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs112FSound
public import Draft.Core.GateRowsData.Hubs230FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1766

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs230F.chart Hubs112F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6a11872a70ec21, 0x6a10e70a307402, 0x6a7439fb9cec3d, 0x6a71e66aa0fe43,
   0x3508d2b0e23d, 0x6a2e73b160761a, 0x3518c3895873, 0x6a11e709d0c048]

def area0 : Nat := 0x58b162c58b16ac5bb362cdab

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨2,3,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨2,3,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1766

namespace Seven.GateStar.Bank

theorem r013230112 : AllLabels ⟨0,1,3⟩ ⟨2,3,0⟩ ⟨1,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs230F.fits Hubs112F.fits Hubs013N.sound Hubs230F.sound Hubs112F.sound true 0 Joint.F1766.selected Joint.F1766.complete

end Seven.GateStar.Bank
