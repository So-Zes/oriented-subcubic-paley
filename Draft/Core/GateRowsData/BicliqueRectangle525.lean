module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs350FSound
public import Draft.Core.GateRowsData.Hubs411FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F525

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs350F.chart Hubs411F.chart
abbrev Covered := Masks.Cover ⟨2,49,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1762489210, 0x2922c9404008, 0x17a28c9220, 0x1972ccb210,
   0x193384f459, 0x197494f420, 0x17abd0f43a, 0x182bd17608,
   0x17a24ce859]

def area0 : Nat := 0x2ffff7ff7ffbfbffebffbcfff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨3,5,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨3,5,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F525

namespace Seven.GateStar.Bank

theorem r001350411 : AllLabels ⟨0,0,1⟩ ⟨3,5,0⟩ ⟨4,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs350F.fits Hubs411F.fits Hubs001N.sound Hubs350F.sound Hubs411F.sound true 1 Joint.F525.selected Joint.F525.complete

end Seven.GateStar.Bank
