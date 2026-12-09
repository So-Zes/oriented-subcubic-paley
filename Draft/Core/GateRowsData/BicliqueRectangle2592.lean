module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs343FSound
public import Draft.Core.GateRowsData.Hubs415FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2592

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs343F.chart Hubs415F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x648dc5ca34940d, 0x682eb4a2442e11, 0xd1648d1501283a18, 0xc1d6eb34ea38180a,
   0x610f24a9303a0a, 0x60c99471544c0c, 0x65f0875ac8f010, 0x67cf24aa0c8e11,
   0xce604b9469106009, 0xc91e0b93c1288a0a, 0xc8de8b947100440c, 0x656eb5a9e43611]

def area0 : Nat := 0x58a120a39b162c58b3338082

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x664f87911c5e22, 0x67b2475ac09411, 0x667057b2c90658, 0x5ecf24a9e4800a,
   0x650f447a0cb00f, 0x65702749fc861e, 0x648ce4a9fc9414, 0xcf5e467238844011,
   0xc8d8e8e2a8881408, 0xcf648eb431304011, 0xc21e495409549816]

def area1 : Nat := 0x11051c6442004200004404509

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨3,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨3,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2592

namespace Seven.GateStar.Bank

theorem r035343415 : AllLabels ⟨0,3,5⟩ ⟨3,4,3⟩ ⟨4,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs343F.fits Hubs415F.fits Hubs035N.sound Hubs343F.sound Hubs415F.sound true 1 Joint.F2592.selected Joint.F2592.complete

end Seven.GateStar.Bank
