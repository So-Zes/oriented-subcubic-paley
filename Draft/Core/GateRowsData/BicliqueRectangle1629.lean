module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs141FSound
public import Draft.Core.GateRowsData.Hubs330FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1629

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs330F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨98,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x31a70ab0ec3d, 0x2fe732f4e870, 0x350730f41204, 0x3538d3955076,
   0x31a70a9c4819]

def area0 : Nat := 0x5ab16acd8b562d59b766c5bb

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,2⟩ ⟨3,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,2⟩ ⟨3,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1629

namespace Seven.GateStar.Bank

theorem r012330141 : AllLabels ⟨0,1,2⟩ ⟨3,3,0⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs012N.fits Hubs330F.fits Hubs141F.fits Hubs012N.sound Hubs330F.sound Hubs141F.sound false 2 Joint.F1629.selected Joint.F1629.complete

end Seven.GateStar.Bank
