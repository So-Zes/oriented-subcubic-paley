module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs015NSound
public import Draft.Core.GateRowsData.Hubs333FSound
public import Draft.Core.GateRowsData.Hubs415FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2105

def table : Masks.Tables := Masks.Tables.stored Hubs015N.chart Hubs333F.chart Hubs415F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6a71b72aa0ec3e, 0x6ab1a722b0e23b, 0x6a91870ab0ec3e, 0x638e6551d07a02,
   0x6ad1e71ab47004, 0x6a11d702a8e80a, 0x6a11e73aa8e80a, 0x638e1559cc7002,
   0x6511e722b8e23b, 0x67f1b732a0e23d]

def area0 : Nat := 0x25bb16eeffbf7bfdfb77ef5ff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,5⟩ ⟨3,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,5⟩ ⟨3,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2105

namespace Seven.GateStar.Bank

theorem r015333415 : AllLabels ⟨0,1,5⟩ ⟨3,3,3⟩ ⟨4,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs015N.fits Hubs333F.fits Hubs415F.fits Hubs015N.sound Hubs333F.sound Hubs415F.sound false 2 Joint.F2105.selected Joint.F2105.complete

end Seven.GateStar.Bank
