module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs011FSound
public import Draft.Core.GateRowsData.Hubs145FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F890

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs011F.chart Hubs145F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd563cad56284e251, 0x66b1a63a78c23d, 0xd1232db3797c7015, 0x600d5569d4a624,
   0x5cac3602247c17, 0x6531e6ba78702c, 0xd5236e6518900802, 0xcd626a8508f07205,
   0x684c74e1d0781a, 0x6a6fc72b195c87, 0xd1a32ae1e85c0801, 0xce21ea03a8ec6817]

def area0 : Nat := 0x9207483c4194031e114019207505000248390070831205403962df5bed24d8b9c2c98b3d243482608503100ce1a8423788

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xce620d62e8ec4c24, 0x6891e6a9b87c2e, 0x688da3b1b8be05, 0x6a3136eb70de03,
   0x630df5119ca005, 0x68ed3368f84817, 0xce1fac6489a0c017, 0x670fc709c46e2d,
   0x620e23a94c762e, 0x68ad74f0c45200, 0x66aac4521ca005, 0x62ac661270a624]

def area1 : Nat := 0x8025108f62df03bc2cb8ac824088bc2e108a02910800011091654c02360cc236a165213488c03248400006101013244000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x674d257228a02c, 0x60ee65f2247a17, 0xd328c681e8782e04, 0x66b1a551a46a1a,
   0x624e25099c7429, 0x6a913692b0c62d, 0x6990b72a706a05, 0x66b13562707005,
   0x5b6a24494c7606, 0x6510f719d8ba24, 0x688c7541bcc003, 0x6a1006ba206e06]

def area2 : Nat := 0x84cb15826a18ca2fc1501940c9600000000000340384400888d2229267e910ebbe9fe8ef612d03da138c04220822908002

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x68efd6aab8d62e, 0x6aaff6b28ca624, 0x61ee65197c8224, 0x6891b6ea88de1a,
   0xd1a3ac0340982e05, 0xd194e6e2785c0803]

def area3 : Nat := 0x9225000a02948108001000226082f204000d60600282280000200000020200008003000000200000000000000000001081

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F890

namespace Seven.GateStar.Bank

theorem r004011145 : AllLabels ⟨0,0,4⟩ ⟨0,1,1⟩ ⟨1,4,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs011F.fits Hubs145F.fits Hubs004N.sound Hubs011F.sound Hubs145F.sound true 2 Joint.F890.selected Joint.F890.complete

end Seven.GateStar.Bank
