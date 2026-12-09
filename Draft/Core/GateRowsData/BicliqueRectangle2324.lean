module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs025NSound
public import Draft.Core.GateRowsData.Hubs414FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2324

def table : Masks.Tables := Masks.Tables.stored Hubs025N.chart Hubs000F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨343,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3256a238aa20, 0x15da388e1c, 0x199c91640e, 0x1ab42190b2,
   0x648cf288e04607, 0x19f3ad1c07, 0x1aaae4801c, 0x1791e4aa05,
   0x192bac8e0e, 0x64ab3391007608, 0x2e55c9c8380e, 0x2b23a9448007]

def area0 : Nat := 0x7b01fc07ffe03d800003fe8d196300b71887ffffffbdfffffff2a13dbaf5ffffffffffffffffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 343) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3086a33c7c1c, 0x2e2388f06206]

def area1 : Nat := 0xbe03f80fe0006701fc07f00000000000000016c07f01fc00000000000000000000000000000002000000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 343) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,5⟩ ⟨0,0,0⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,5⟩ ⟨0,0,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2324

namespace Seven.GateStar.Bank

theorem r025000414 : AllLabels ⟨0,2,5⟩ ⟨0,0,0⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs025N.fits Hubs000F.fits Hubs414F.fits Hubs025N.sound Hubs000F.sound Hubs414F.sound false 1 Joint.F2324.selected Joint.F2324.complete

end Seven.GateStar.Bank
