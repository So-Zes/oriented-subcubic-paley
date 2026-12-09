module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs024NSound
public import Draft.Core.GateRowsData.Hubs144FSound
public import Draft.Core.GateRowsData.Hubs333FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2297

def table : Masks.Tables := Masks.Tables.stored Hubs024N.chart Hubs333F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨98,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x31e8438cc228, 0x33f6a2a4aa30, 0x2f56a1445000, 0x19728d1451,
   0x2e26e9a8600e, 0x31c792e0d418, 0x3368d9446420, 0x161988a228,
   0x3368db100e02]

def area0 : Nat := 0x24db00931eafffe008fffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,4⟩ ⟨3,3,3⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,4⟩ ⟨3,3,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2297

namespace Seven.GateStar.Bank

theorem r024333144 : AllLabels ⟨0,2,4⟩ ⟨3,3,3⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs024N.fits Hubs333F.fits Hubs144F.fits Hubs024N.sound Hubs333F.sound Hubs144F.sound false 1 Joint.F2297.selected Joint.F2297.complete

end Seven.GateStar.Bank
