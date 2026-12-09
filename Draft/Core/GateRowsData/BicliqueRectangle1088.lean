module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs144FSound
public import Draft.Core.GateRowsData.Hubs343FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1088

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs343F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨7,14,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x18e9a8a218, 0x356aabf5a8ad, 0x1a34753618, 0x31d72b507206,
   0x356722a85001, 0x16a2acd430, 0x354390e43002, 0x3538ec6d4651]

def area0 : Nat := 0x153d44f5d75fffddfefffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,5⟩ ⟨3,4,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,5⟩ ⟨3,4,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1088

namespace Seven.GateStar.Bank

theorem r005343144 : AllLabels ⟨0,0,5⟩ ⟨3,4,3⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs005N.fits Hubs343F.fits Hubs144F.fits Hubs005N.sound Hubs343F.sound Hubs144F.sound false 2 Joint.F1088.selected Joint.F1088.complete

end Seven.GateStar.Bank
