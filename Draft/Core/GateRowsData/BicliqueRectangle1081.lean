module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs133FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1081

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs133F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨7,14,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x18eb915672, 0x1ab390e439]

def area0 : Nat := 0x3febffaffebffaffebffaffeb

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,5⟩ ⟨1,3,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,5⟩ ⟨1,3,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1081

namespace Seven.GateStar.Bank

theorem r005133111 : AllLabels ⟨0,0,5⟩ ⟨1,3,3⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs005N.fits Hubs133F.fits Hubs111F.fits Hubs005N.sound Hubs133F.sound Hubs111F.sound true 0 Joint.F1081.selected Joint.F1081.complete

end Seven.GateStar.Bank
