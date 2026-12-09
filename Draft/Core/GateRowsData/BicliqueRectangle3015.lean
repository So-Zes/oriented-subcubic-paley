module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs223FSound
public import Draft.Core.GateRowsData.Hubs344FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3015

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs344F.chart Hubs223F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x18d398e63d, 0x3538f3855072, 0x3518d3995804, 0x3538f3912874,
   0x318722b4e83a, 0x1732b0e63d, 0x3508f461c23a, 0x3268c384e836,
   0x351732f4e604, 0x3518d2b0e602, 0x3537cab4e43a, 0x3498d3987a01]

def area0 : Nat := 0x3dbd379c275f7b73df6df0fffffffbff3fffffe6977ffdf7c19c41f407d36ff60baefbf5ecffefffff7b7ffff7ffdfcfff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x342659cc7a04, 0x3508c3854a3a, 0x351731cc7c01, 0x3288f385424f,
   0x3506524ce83a, 0x3518d308e601, 0x35171ab07a04, 0x3538f3795074,
   0x67ee959a6d1a41, 0x1a8b98e63d, 0x351732b0e623, 0x3518d3987a15]

def area1 : Nat := 0x907afb0263acf32ddaff739d2fdebfdad7f3ffcc7fbdfa4b60395705d2510c0001b6e1ff97584c317bfedb9c365ff7141

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x31a561cc7a2a, 0x3288f3853e63, 0x314843091602, 0x634e3609f01001]

def area2 : Nat := 0x8474968028094c80661df06f29f902e211c00401b02108000000080221080000000000000084021080000000802

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,3⟩ ⟨3,4,4⟩ true 1 &&& exteriorArea = Palette.area ⟨1,3,3⟩ ⟨3,4,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F3015

namespace Seven.GateStar.Bank

theorem r133344223 : AllLabels ⟨1,3,3⟩ ⟨3,4,4⟩ ⟨2,2,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs133N.fits Hubs344F.fits Hubs223F.fits Hubs133N.sound Hubs344F.sound Hubs223F.sound true 1 Joint.F3015.selected Joint.F3015.complete

end Seven.GateStar.Bank
