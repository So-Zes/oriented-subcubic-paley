module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs141FSound
public import Draft.Core.GateRowsData.Hubs533FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2678

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs533F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨7,49,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3368ab711430, 0x3366e2750432, 0x3459b4593a32, 0x33686bb1405c,
   0x2dc511acc220, 0x33a6e21c6632, 0x1a7c593a64, 0x2dd45104642c,
   0x2dc41190b827, 0x3364da28c218, 0x3155d9ac5a1b, 0x336929ac9c28]

def area0 : Nat := 0x5378fef4bb7a5f3e7f7a5dbd7bdfafb60ecaf7cfdfdf976f6c17ebc58306be99b377c1db5fbdd83160c1af

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2dd359705826, 0x33a643005022, 0x34b6ea98c250, 0x3358ab713664,
   0x30f6c3206008, 0x2c0290c85010, 0x3156e26cc228, 0x34686a8cd461,
   0x33686b58b80b, 0x33a80bccd418, 0x34e6ea6cd61e, 0x34ea3358d618]

def area1 : Nat := 0x6e1f66befffeb78f215f7fb00207000c23d7ade28844d6e0d6e000036b99eb703b3135d1f4205598929c7a

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨5,3,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨5,3,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2678

namespace Seven.GateStar.Bank

theorem r035533141 : AllLabels ⟨0,3,5⟩ ⟨5,3,3⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs533F.fits Hubs141F.fits Hubs035N.sound Hubs533F.sound Hubs141F.sound true 0 Joint.F2678.selected Joint.F2678.complete

end Seven.GateStar.Bank
