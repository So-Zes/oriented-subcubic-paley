module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs023NSound
public import Draft.Core.GateRowsData.Hubs304FSound
public import Draft.Core.GateRowsData.Hubs544FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2202

def table : Masks.Tables := Masks.Tables.stored Hubs023N.chart Hubs304F.chart Hubs544F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x69925762d0920b, 0x67cf579ad8ca10, 0x677256524cae20, 0x612f56623c881e,
   0x698cc5a248821d, 0x6531f74ad8961d, 0x65b25741084009, 0x5eaec4217c1208,
   0x33e7ebcd6c41, 0x33b92a8d0457, 0x34e7ab451e41, 0x3468fb31767d]

def area0 : Nat := 0x212575fda7bedffffb

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x67d0976309241e, 0x663037431d1e1e, 0x65b25760d0400d, 0x64ac45d9ec2410,
   0x698fb661044011, 0x6530979adcf61e]

def area1 : Nat := 0x4018b28240120c94c

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,3⟩ ⟨3,0,4⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,3⟩ ⟨3,0,4⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2202

namespace Seven.GateStar.Bank

theorem r023304544 : AllLabels ⟨0,2,3⟩ ⟨3,0,4⟩ ⟨5,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs023N.fits Hubs304F.fits Hubs544F.fits Hubs023N.sound Hubs304F.sound Hubs544F.sound false 1 Joint.F2202.selected Joint.F2202.complete

end Seven.GateStar.Bank
