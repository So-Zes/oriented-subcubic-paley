module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs014FSound
public import Draft.Core.GateRowsData.Hubs510FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F28

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs014F.chart Hubs510F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd591410, 0xc75b820, 0x17e9c87230, 0x1a3474ea61,
   0x1aa3911418, 0xaacc208, 0x1a3320e461, 0xcba3a51,
   0x17228c7830, 0xb90c441, 0xd5a2a59]

def area0 : Nat := 0x7ffefffdffdfffffefffbffff7bffffdffbfffffffbffdfff7ffefff9ffdfff7feffffffee7bf7ffdffb7ffffffbffdfff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F28

namespace Seven.GateStar.Bank

theorem r001014510 : AllLabels ⟨0,0,1⟩ ⟨0,1,4⟩ ⟨5,1,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs014F.fits Hubs510F.fits Hubs001N.sound Hubs014F.sound Hubs510F.sound true 2 Joint.F28.selected Joint.F28.complete

end Seven.GateStar.Bank
