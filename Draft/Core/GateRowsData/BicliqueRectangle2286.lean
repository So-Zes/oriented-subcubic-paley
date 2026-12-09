module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs024NSound
public import Draft.Core.GateRowsData.Hubs033FSound
public import Draft.Core.GateRowsData.Hubs444FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2286

def table : Masks.Tables := Masks.Tables.stored Hubs024N.chart Hubs033F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨98,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x19b188a230, 0x1a73f54261, 0x191350d451, 0x1a33718654,
   0x18ab111a28, 0x186bb9468a, 0x33662998a230, 0x18a3112428]

def area0 : Nat := 0x408290afffe619fffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,4⟩ ⟨0,3,3⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,4⟩ ⟨0,3,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2286

namespace Seven.GateStar.Bank

theorem r024033444 : AllLabels ⟨0,2,4⟩ ⟨0,3,3⟩ ⟨4,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs024N.fits Hubs033F.fits Hubs444F.fits Hubs024N.sound Hubs033F.sound Hubs444F.sound false 1 Joint.F2286.selected Joint.F2286.complete

end Seven.GateStar.Bank
