module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs011FSound
public import Draft.Core.GateRowsData.Hubs144FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F889

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs011F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x35639188a200, 0x3568ebf54639, 0x31b70350722a, 0x35472aace20b,
   0x31e722a88805, 0x3567eb584c24, 0x315619905e05, 0x3568b2894262,
   0x336868c83606, 0x31d551d8781e, 0x3538cb44e406, 0x346559c45c05]

def area0 : Nat := 0xfbffffffdf7fffefaffffffff21bef5ffbdfefd90affffffffffdadeffffffffffffffffff20bfffa821fffc000fefdffe

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2ae451c8a22d, 0x2e06baad145c, 0x34e643097e39]

def area1 : Nat := 0xd1056414100749510464141000000001641d1056410000000c415ad43b5ced7791d004631800000000000000000731ffd7

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F889

namespace Seven.GateStar.Bank

theorem r004011144 : AllLabels ⟨0,0,4⟩ ⟨0,1,1⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs011F.fits Hubs144F.fits Hubs004N.sound Hubs011F.sound Hubs144F.sound true 1 Joint.F889.selected Joint.F889.complete

end Seven.GateStar.Bank
