module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs115FSound
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs335FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2987

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs335F.chart Hubs115F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6a31a560f80c04, 0x6a11e559c4c23a, 0x6a71d70b71503c, 0x6a31b7238d5c3d,
   0x6a11e712b53274, 0xcf636bd399887a02, 0x6ab1a571cc7c39, 0x6652365ab8e602,
   0x6a11871264e839, 0x6a71e72250e23a, 0x67b1b5a9f87a01, 0x6a0ca56aace839]

def area0 : Nat := 0x2db9ff2d5efffeffcb77ec5a9

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6a2d5560f80400, 0xd5a5715751c4783a]

def area1 : Nat := 0x3a000000000000000000017

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,3⟩ ⟨3,3,5⟩ true 2 &&& exteriorArea = Palette.area ⟨1,3,3⟩ ⟨3,3,5⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F2987

namespace Seven.GateStar.Bank

theorem r133335115 : AllLabels ⟨1,3,3⟩ ⟨3,3,5⟩ ⟨1,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs133N.fits Hubs335F.fits Hubs115F.fits Hubs133N.sound Hubs335F.sound Hubs115F.sound true 2 Joint.F2987.selected Joint.F2987.complete

end Seven.GateStar.Bank
