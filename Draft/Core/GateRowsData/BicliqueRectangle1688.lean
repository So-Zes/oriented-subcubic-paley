module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs044FSound
public import Draft.Core.GateRowsData.Hubs111FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1688

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs044F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a9454e23e, 0x1aac6dc4ae, 0x30d71b88ea38, 0x1a94715a38,
   0x31c752b8e218, 0x33671b810a3c, 0x171aa47830, 0x18e3893675,
   0x34e892a8e270, 0x31c71b88622d, 0x1aac71c4a9, 0x1aa46cec38]

def area0 : Nat := 0xfeff5dbdfbf7ffff6ffbffffffcbf7ffffffeeffffffff79ffeff5dbdfbf7f7ff6efbffffffcbf7ffefffeeffffffff797

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x64ae04417c420a, 0x18e388ea18]

def area1 : Nat := 0x8000000000000000021b586e204b86d61b2800612c8022000800000000003480da21b586e234b86f61b2802612c8022348

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨0,4,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨0,4,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1688

namespace Seven.GateStar.Bank

theorem r013044111 : AllLabels ⟨0,1,3⟩ ⟨0,4,4⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs044F.fits Hubs111F.fits Hubs013N.sound Hubs044F.sound Hubs111F.sound true 2 Joint.F1688.selected Joint.F1688.complete

end Seven.GateStar.Bank
