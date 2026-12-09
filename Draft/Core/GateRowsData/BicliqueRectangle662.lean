module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs043FSound
public import Draft.Core.GateRowsData.Hubs151FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F662

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs043F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xce22e9f330b44a06, 0xcdde099429483619, 0xcde56ca58a183619, 0x19b4c608f0331506c21,
   0x195c01b0c5589f85222, 0xbf9e28b290cc3e19, 0xb794a6c33168560d, 0xc5de8d24f8d4521f,
   0xb694a85240dc5621, 0xcd9dc9e4e198b416, 0xce22efe64920560d, 0x1a2bf9b29f2910c2811]

def area0 : Nat := 0xf5f88201fdff68

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xcde2e7033950320d, 0xd0a6f176ca7ccc2d, 0xca626d23e97c5a27, 0xcae229c4597c2c04,
   0xce18ab1458d8320a, 0xcc624de328cc5614, 0xc11949c331784a21, 0xd0a04a542974420f,
   0xca9d29f3e9145a27, 0x17e36d8ab1482285204, 0x19bbf5c4c9481205208, 0x1a1c69b0cd53248320a]

def area1 : Nat := 0xa07011e564097

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨0,4,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨0,4,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F662

namespace Seven.GateStar.Bank

theorem r002043151 : AllLabels ⟨0,0,2⟩ ⟨0,4,3⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs043F.fits Hubs151F.fits Hubs002N.sound Hubs043F.sound Hubs151F.sound false 2 Joint.F662.selected Joint.F662.complete

end Seven.GateStar.Bank
