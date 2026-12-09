module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs133FSound
public import Draft.Core.GateRowsData.Hubs444FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1084

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs133F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨7,14,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab475c872]

def area0 : Nat := 0x3f8bfe2ff8bfe2ff8bfe2ff8b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,5⟩ ⟨1,3,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,5⟩ ⟨1,3,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1084

namespace Seven.GateStar.Bank

theorem r005133444 : AllLabels ⟨0,0,5⟩ ⟨1,3,3⟩ ⟨4,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs005N.fits Hubs133F.fits Hubs444F.fits Hubs005N.sound Hubs133F.sound Hubs444F.sound true 0 Joint.F1084.selected Joint.F1084.complete

end Seven.GateStar.Bank
