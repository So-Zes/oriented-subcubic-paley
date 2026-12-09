module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs014FSound
public import Draft.Core.GateRowsData.Hubs243FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F14

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs014F.chart Hubs243F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab2282005, 0x18eb704003, 0x1722b8c208, 0x1ab3f4b239,
   0x1a33d15603, 0x18ea8cf472, 0x1518e44005, 0x17a35d1439]

def area0 : Nat := 0x3efeffffffdfffbffdfdfbffefff5ffcfff3ffefffbffcfff3efeffffffdfffbffdfdfbffefff5ffcfff3ffefffbffcfff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F14

namespace Seven.GateStar.Bank

theorem r001014243 : AllLabels ⟨0,0,1⟩ ⟨0,1,4⟩ ⟨2,4,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs014F.fits Hubs243F.fits Hubs001N.sound Hubs014F.sound Hubs243F.sound true 2 Joint.F14.selected Joint.F14.complete

end Seven.GateStar.Bank
