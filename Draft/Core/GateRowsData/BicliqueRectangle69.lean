module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs023FSound
public import Draft.Core.GateRowsData.Hubs510FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F69

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs023F.chart Hubs510F.chart
abbrev Covered := Masks.Cover ⟨2,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a9519b830, 0x18e3f4c228, 0xcd9e862, 0xc14d451]

def area0 : Nat := 0x17af1ebd79f5fbf78f5ebefaf

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,2,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,2,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F69

namespace Seven.GateStar.Bank

theorem r001023510 : AllLabels ⟨0,0,1⟩ ⟨0,2,3⟩ ⟨5,1,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs023F.fits Hubs510F.fits Hubs001N.sound Hubs023F.sound Hubs510F.sound true 1 Joint.F69.selected Joint.F69.complete

end Seven.GateStar.Bank
