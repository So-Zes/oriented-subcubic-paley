module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs353FSound
public import Draft.Core.GateRowsData.Hubs424FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2403

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs353F.chart Hubs424F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x659016b2583807, 0x62cd64c990b82d, 0x6910f642f8b623, 0x691016eb590e47,
   0x348642750e5c, 0x674dd4ea38c832, 0x69701602146415, 0x69f016b1382a07,
   0x658fa521381c07, 0x62cdd4e990b82d, 0x6750867a74c85c, 0x6910f609b8d60e]

def area0 : Nat := 0x35fffefef8bff7ffdffffd7ff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨3,5,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨3,5,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2403

namespace Seven.GateStar.Bank

theorem r034353424 : AllLabels ⟨0,3,4⟩ ⟨3,5,3⟩ ⟨4,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs353F.fits Hubs424F.fits Hubs034N.sound Hubs353F.sound Hubs424F.sound true 1 Joint.F2403.selected Joint.F2403.complete

end Seven.GateStar.Bank
