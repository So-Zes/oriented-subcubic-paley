module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs013FSound
public import Draft.Core.GateRowsData.Hubs154FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F552

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs013F.chart Hubs154F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6a8fd6db250c22, 0x632db5197c6e0c, 0xd4a00a7428d41804, 0xd19c4c64ca14be11,
   0xd1ddce54e1c46a2f, 0xbe58c7e3a8f0441a, 0x68caa431a0be11, 0x5e2953f90c360c,
   0x6ab0073a88c622, 0x651196920cbe29, 0x654cd3f9685e11, 0x5eccd3e10c4c22]

def area0 : Nat := 0x808000fef0000ff68bfe

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x68ef9772a4b406, 0x632f1519206e0c, 0x68caa4819cb411, 0x6a8fd7431cf822,
   0x684f0539f06a0c, 0xcda24f054950780d, 0xbf58cb13a9604402, 0xba55c541a8b41806,
   0xd1946863e8c0260a, 0xd1238ee539f0360b]

def area1 : Nat := 0xa10c8021097417

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨0,1,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨0,1,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F552

namespace Seven.GateStar.Bank

theorem r002013154 : AllLabels ⟨0,0,2⟩ ⟨0,1,3⟩ ⟨1,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs013F.fits Hubs154F.fits Hubs002N.sound Hubs013F.sound Hubs154F.sound false 2 Joint.F552.selected Joint.F552.complete

end Seven.GateStar.Bank
