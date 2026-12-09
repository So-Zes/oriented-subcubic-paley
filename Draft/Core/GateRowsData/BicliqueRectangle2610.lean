module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs141FSound
public import Draft.Core.GateRowsData.Hubs353FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2610

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs353F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨7,49,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x19d3750e32, 0x18b374c85c, 0x2dd359705a08, 0x19d4598032,
   0x2dd43938401a, 0x2d6439705210, 0x3086ea1d044e, 0x1642750e5c,
   0x19d405e432, 0x19d43dd65c]

def area0 : Nat := 0x37fffffffdffffffffffeffffff3f77b7ffffffffffffffffffdffffdfffdfffffffffffffffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨3,5,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨3,5,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2610

namespace Seven.GateStar.Bank

theorem r035353141 : AllLabels ⟨0,3,5⟩ ⟨3,5,3⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs353F.fits Hubs141F.fits Hubs035N.sound Hubs353F.sound Hubs141F.sound false 2 Joint.F2610.selected Joint.F2610.complete

end Seven.GateStar.Bank
