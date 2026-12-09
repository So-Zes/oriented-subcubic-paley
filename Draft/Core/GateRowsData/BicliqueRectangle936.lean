module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs044FSound
public import Draft.Core.GateRowsData.Hubs444FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F936

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs044F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2c3430f40c03, 0x2d2572a4c202, 0x18db90e205, 0x1ab465c6aa,
   0x31d6a310d462, 0x187b21467f, 0x171b0ce424, 0x3459ab11648a,
   0x1aa475543e, 0x19b4557205, 0x1722acea39, 0x1aa9c87806]

def area0 : Nat := 0x8eee423239adff25c3dfffff9044a7bbdfaefffcfffffbb9fbaed005e33e7bf05c3efbfff8040f7bf5f7feefcf6fbbff77

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1ab4715605, 0x1702ace405, 0x1ab3887800, 0x31d631acd039,
   0x2e1451d0c23a, 0x18e9c07206, 0x1a9421b862, 0x1a9455be05,
   0x170b08e83a, 0x3567218c9c34]

def area1 : Nat := 0x308c6d30925a530da47fc02042490da42011ff05b4000def3a4bd97f2db9cf7492636d0205a692db96518db592e24dbdef

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,4,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,4,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F936

namespace Seven.GateStar.Bank

theorem r004044444 : AllLabels ⟨0,0,4⟩ ⟨0,4,4⟩ ⟨4,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs044F.fits Hubs444F.fits Hubs004N.sound Hubs044F.sound Hubs444F.sound true 1 Joint.F936.selected Joint.F936.complete

end Seven.GateStar.Bank
