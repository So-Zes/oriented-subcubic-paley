module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs043FSound
public import Draft.Core.GateRowsData.Hubs111FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1059

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs043F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨7,14,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1aaab8e203, 0x18cb8c7806, 0x171aa4ea3e]

def area0 : Nat := 0x35fbd7ef5fbd7ef5fbd7ef5fb

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,5⟩ ⟨0,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,5⟩ ⟨0,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1059

namespace Seven.GateStar.Bank

theorem r005043111 : AllLabels ⟨0,0,5⟩ ⟨0,4,3⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs005N.fits Hubs043F.fits Hubs111F.fits Hubs005N.sound Hubs043F.sound Hubs111F.sound true 1 Joint.F1059.selected Joint.F1059.complete

end Seven.GateStar.Bank
