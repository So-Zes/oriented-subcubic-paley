module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs313FSound
public import Draft.Core.GateRowsData.Hubs444FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2577

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs313F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨7,14,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x324759908e1b, 0x31667ae51c55, 0x3417936c9c26, 0x3368aa40a028,
   0x167ae50040, 0x199c90aa11, 0x2c85ca388e2f, 0x34175a74f240]

def area0 : Nat := 0x3f9ffe7ff9fff7ffdbfe7ffcb

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨3,1,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨3,1,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2577

namespace Seven.GateStar.Bank

theorem r035313444 : AllLabels ⟨0,3,5⟩ ⟨3,1,3⟩ ⟨4,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs313F.fits Hubs444F.fits Hubs035N.sound Hubs313F.sound Hubs444F.sound true 1 Joint.F2577.selected Joint.F2577.complete

end Seven.GateStar.Bank
