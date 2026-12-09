module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs134FSound
public import Draft.Core.GateRowsData.Hubs444FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1745

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs134F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3368ab645021, 0x3364da146014, 0x186b50d451, 0x186bd14686,
   0x18a3112428, 0x19b4558662, 0x1a33714628, 0x1a33f4c218,
   0x34e6a26c6008, 0x1a336d8659, 0x34e86a6cd431, 0x18ab10d418]

def area0 : Nat := 0xffffdfffbeffffffffffff7ffbff73df73dfffc5e5ffffffffffdbfd3ffffbfdfffffffff58e6f7fd6fdddbf7fff7fddf7

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x18ab0c6218, 0x1a73f4f45f, 0x1a33718628, 0x1a73f4c218]

def area1 : Nat := 0x4905262494c3180cb037a496536e000031c000137f0000000a936bff2a50bf82f56b9baffc0000caaaffab78bff0b5e29b

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨1,3,4⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨1,3,4⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1745

namespace Seven.GateStar.Bank

theorem r013134444 : AllLabels ⟨0,1,3⟩ ⟨1,3,4⟩ ⟨4,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs134F.fits Hubs444F.fits Hubs013N.sound Hubs134F.sound Hubs444F.sound true 0 Joint.F1745.selected Joint.F1745.complete

end Seven.GateStar.Bank
