module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs043FSound
public import Draft.Core.GateRowsData.Hubs444FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1062

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs043F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨7,14,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x16a30cd451, 0x19b1e8a228, 0x1a7350d451, 0x1a33314628,
   0x315519a85022, 0x18d2b4e62e, 0x33662998a230, 0x31972b0ce833]

def area0 : Nat := 0x35bf976d5ff96fe5ffd7ff5bf

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,5⟩ ⟨0,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,5⟩ ⟨0,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1062

namespace Seven.GateStar.Bank

theorem r005043444 : AllLabels ⟨0,0,5⟩ ⟨0,4,3⟩ ⟨4,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs005N.fits Hubs043F.fits Hubs444F.fits Hubs005N.sound Hubs043F.sound Hubs444F.sound true 1 Joint.F1062.selected Joint.F1062.complete

end Seven.GateStar.Bank
