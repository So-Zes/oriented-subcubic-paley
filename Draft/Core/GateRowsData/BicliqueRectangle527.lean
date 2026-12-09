module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs350FSound
public import Draft.Core.GateRowsData.Hubs510FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F527

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs350F.chart Hubs510F.chart
abbrev Covered := Masks.Cover ⟨2,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x17628c9208, 0xc990428, 0xcba0a51, 0x1519e85004,
   0xd1a4a49, 0xa4c8230, 0xbd59818, 0xb0c9220,
   0xcd9e893]

def area0 : Nat := 0x2ffbfebf7fb3eedf8f173cfff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨3,5,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨3,5,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F527

namespace Seven.GateStar.Bank

theorem r001350510 : AllLabels ⟨0,0,1⟩ ⟨3,5,0⟩ ⟨5,1,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs350F.fits Hubs510F.fits Hubs001N.sound Hubs350F.sound Hubs510F.sound true 1 Joint.F527.selected Joint.F527.complete

end Seven.GateStar.Bank
