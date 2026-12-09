module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs350FSound
public import Draft.Core.GateRowsData.Hubs501FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F526

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs350F.chart Hubs501F.chart
abbrev Covered := Masks.Cover ⟨2,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x17628c9208, 0xc990428, 0xcba0a51, 0x186bd17e28,
   0x1519e85002, 0xa4c8230, 0xbd59818, 0xd1a4a49,
   0xcd9e893]

def area0 : Nat := 0x2ffbfebf7fb3eedfaf17bdfff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨3,5,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨3,5,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F526

namespace Seven.GateStar.Bank

theorem r001350501 : AllLabels ⟨0,0,1⟩ ⟨3,5,0⟩ ⟨5,0,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs350F.fits Hubs501F.fits Hubs001N.sound Hubs350F.sound Hubs501F.sound true 1 Joint.F526.selected Joint.F526.complete

end Seven.GateStar.Bank
