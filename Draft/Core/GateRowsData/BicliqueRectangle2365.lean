module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs214FSound
public import Draft.Core.GateRowsData.Hubs344FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2365

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs344F.chart Hubs214F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x604d3471404e08, 0x6950c609a0c642, 0xd1604ec640b04e10, 0x69d256e2686808,
   0xd2a22cc64b045e0e, 0xc35dea6329448016, 0xd2a22d4609a0400e, 0x5d6a63793c2c10,
   0x68b08762811c1a, 0xcfa4adb4d1745007, 0x6690d5d9a0c210, 0x6950c341341808]

def area0 : Nat := 0x31000000001be000220872d000002608818baa6de66f8187108400020ab443300d5fe248bcd620a80007fbc96c2dab483

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x699116630caa2f, 0x68ac7532486e08, 0x69af43393c6416, 0x66301699e8a22c,
   0x604d3652d09e27, 0x6690d79309041b, 0x626d34ca48ca27, 0x62eea60a186807,
   0xcd24abb4497c300e, 0xcf628a6459e8b816, 0x67d1550988b210, 0x6730275ac8922d]

def area1 : Nat := 0x1ef10000c7484280081141001106094c872ca8200002400000a3820003050c308000960100080030c0000b61

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x66714532488e29, 0x694fa6da086e08, 0x657007a1e8b216, 0x68cca4d1e08218,
   0x69b3486304d434, 0x5f0de5f9b48218, 0x618c9609f84807, 0x68cc6532484e16,
   0x656f84f200b016, 0x69f1564a68b010, 0xcfa22da5da18601c, 0xd19a4a34d1b09a30]

def area2 : Nat := 0x90000001006d0043020100026f94288000c168124000000069440009495a50c06000042db419

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xcf626eb69b0c9227, 0xd2a6cfd1f8d05c17, 0x66d0d76248ba08, 0x62aec61a249210,
   0x64cfd652ed0430, 0x69cda4da489220, 0x668f2431e86810, 0x656ec652789e16,
   0x658c760a188220, 0x69cf44f1949e16, 0x6950c611e0d01c, 0x604a3319245827]

def area3 : Nat := 0x10040002110000082d13100009400c801102925884180d084000000000004d12153848000044000000d2203200c1005405

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x5f2d35f99ca027, 0x668c44b1a8be26, 0x68cc751a18802c, 0x69af87a1bc9e10,
   0x66d15762485816, 0xcf9fcf0489442008, 0xd1a68fd6c1a49a28, 0xc45fad2519a4a418,
   0xd014c8b278d44816]

def area4 : Nat := 0x2098000009202040000002098410008500000850000000884800000000009204000000000000000048a48000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨3,4,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨3,4,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2365

namespace Seven.GateStar.Bank

theorem r034344214 : AllLabels ⟨0,3,4⟩ ⟨3,4,4⟩ ⟨2,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs344F.fits Hubs214F.fits Hubs034N.sound Hubs344F.sound Hubs214F.sound true 1 Joint.F2365.selected Joint.F2365.complete

end Seven.GateStar.Bank
