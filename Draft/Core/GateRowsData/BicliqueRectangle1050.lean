module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs353FSound
public import Draft.Core.GateRowsData.Hubs414FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1050

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs353F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨2,49,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x31d591c87207, 0x34175aad1c55, 0x324791d08203, 0x35554200921c,
   0x31d722e4e408, 0x356679c81c00, 0x2e455a487207, 0x18ebc8c847,
   0x199aad0023, 0x18eac8802a, 0x3548424c8001, 0x341722ac7210]

def area0 : Nat := 0x3efbfe3effff7fff9fffffdff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2e53c9540c02]

def area1 : Nat := 0xb80000024100000000000000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨3,5,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨3,5,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1050

namespace Seven.GateStar.Bank

theorem r004353414 : AllLabels ⟨0,0,4⟩ ⟨3,5,3⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs353F.fits Hubs414F.fits Hubs004N.sound Hubs353F.sound Hubs414F.sound true 1 Joint.F1050.selected Joint.F1050.complete

end Seven.GateStar.Bank
