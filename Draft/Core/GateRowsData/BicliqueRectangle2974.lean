module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs123NSound
public import Draft.Core.GateRowsData.Hubs333FSound
public import Draft.Core.GateRowsData.Hubs415FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2974

def table : Masks.Tables := Masks.Tables.stored Hubs123N.chart Hubs333F.chart Hubs415F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd060cf172ae16a43, 0x6aae75a9d07c0a, 0x6a532833ad6aa8, 0xcce0cf172b897043,
   0x5f2e03e1681c01, 0x6ab06733352876, 0x6a51e7cb98fe46, 0xcfe36eb71250ec71,
   0x6511b72ad4863d, 0x632f172ab48c14, 0x6a4f973250f846, 0x640e35c230b404]

def area0 : Nat := 0x258b173c78fd73c58b97af7ef

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,2,3⟩ ⟨3,3,3⟩ false 1 &&& exteriorArea = Palette.area ⟨1,2,3⟩ ⟨3,3,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2974

namespace Seven.GateStar.Bank

theorem r123333415 : AllLabels ⟨1,2,3⟩ ⟨3,3,3⟩ ⟨4,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs123N.fits Hubs333F.fits Hubs415F.fits Hubs123N.sound Hubs333F.sound Hubs415F.sound false 1 Joint.F2974.selected Joint.F2974.complete

end Seven.GateStar.Bank
