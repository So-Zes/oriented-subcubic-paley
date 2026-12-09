module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs343FSound
public import Draft.Core.GateRowsData.Hubs414FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1091

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs343F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨7,14,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x18eb3d2c40, 0x3568eaad0055, 0x32c722ad0039, 0x2f24b1d0e23d,
   0x354a9b952c40, 0x35675aac8012]

def area0 : Nat := 0x1c6677dc3ffffff27ffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,5⟩ ⟨3,4,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,5⟩ ⟨3,4,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1091

namespace Seven.GateStar.Bank

theorem r005343414 : AllLabels ⟨0,0,5⟩ ⟨3,4,3⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs005N.fits Hubs343F.fits Hubs414F.fits Hubs005N.sound Hubs343F.sound Hubs414F.sound false 2 Joint.F1091.selected Joint.F1091.complete

end Seven.GateStar.Bank
