module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs123NSound
public import Draft.Core.GateRowsData.Hubs303FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2962

def table : Masks.Tables := Masks.Tables.stored Hubs123N.chart Hubs303F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨98,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x18b3598064, 0x34f9d43d804d, 0x348642446e23, 0x18b3750e5c,
   0x3483c970460e, 0x19d491909d, 0x19d1acb81c, 0x19d3acd65c,
   0x34f8b41daec0, 0x3017921c3815, 0x2dd521545407]

def area0 : Nat := 0x159f1efd59f7e6ddab7e6cd8b

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,2,3⟩ ⟨3,0,3⟩ false 1 &&& exteriorArea = Palette.area ⟨1,2,3⟩ ⟨3,0,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2962

namespace Seven.GateStar.Bank

theorem r123303111 : AllLabels ⟨1,2,3⟩ ⟨3,0,3⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs123N.fits Hubs303F.fits Hubs111F.fits Hubs123N.sound Hubs303F.sound Hubs111F.sound false 1 Joint.F2962.selected Joint.F2962.complete

end Seven.GateStar.Bank
