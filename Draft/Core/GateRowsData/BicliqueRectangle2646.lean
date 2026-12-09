module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs433FSound
public import Draft.Core.GateRowsData.Hubs514FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2646

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs433F.chart Hubs514F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x66d156d3311434, 0x5fac93c8d05c24, 0x6731474b08da17, 0x66cdc619a0a228,
   0x68b026b9a8d02c, 0x69d15649a8c218, 0x69d0d69acd3c30, 0x66b0c6fa8d1260,
   0x61ad44da286830, 0x66d0c65220a224, 0xd1a08df660d05c27]

def area0 : Nat := 0x7ff9eec5ff573d5df96ec59b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨4,3,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨4,3,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2646

namespace Seven.GateStar.Bank

theorem r035433514 : AllLabels ⟨0,3,5⟩ ⟨4,3,3⟩ ⟨5,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs433F.fits Hubs514F.fits Hubs035N.sound Hubs433F.sound Hubs514F.sound true 0 Joint.F2646.selected Joint.F2646.complete

end Seven.GateStar.Bank
