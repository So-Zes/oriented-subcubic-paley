module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs134FSound
public import Draft.Core.GateRowsData.Hubs211FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1005

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs134F.chart Hubs211F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x34e9b3f5c8ab, 0x356451a8a200, 0x3468eb0d3672, 0x689386a311566a,
   0x6acd463214dc31, 0x69cfd73355862f, 0x60af5722a0c661, 0x66d15781a08608,
   0x63ad96a988a235, 0x6a5506e2891400, 0x66d2486a087a0a, 0x3568ac354639]

def area0 : Nat := 0xa7f99f62afcdfe03dd1fffffc00000005ef479d8fbaaff4fef19c52dfddf67f7dbfd573dad767b0dc24abdfc000e1b9d77

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x356761c87206, 0x588ab3518cb653, 0x6ad1d4d94c9c35, 0x31d6e278e400,
   0x3468ec34e439, 0x6a0c659a4d1439, 0x66d1d559b8d663, 0x6ad156b3558cab,
   0x35672370e431, 0x3568c9c87220, 0x31d721c89205, 0x6acd443a14dc00]

def area1 : Nat := 0xe7757f74327eef82a64a3029000000032ef92cc5616127fffb7fd177dd7efddfdddf3be6f733ffbfc00077dc00035fe239

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x65d1d559c8a235, 0x68d0d3b1b8722f, 0x683367eb24a62f, 0x31d722a8e408,
   0x63ae4310b43415, 0x6acdc67a891402, 0x68f0d75a9ce839, 0x66d1d7237d5603]

def area2 : Nat := 0x9bf08f406605ae0a04a5203f2009000000029a8c3016f0094009609e0df004006060820b4a37a021804104000000bf00d4

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨1,3,4⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨1,3,4⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1005

namespace Seven.GateStar.Bank

theorem r004134211 : AllLabels ⟨0,0,4⟩ ⟨1,3,4⟩ ⟨2,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs134F.fits Hubs211F.fits Hubs004N.sound Hubs134F.sound Hubs211F.sound true 0 Joint.F1005.selected Joint.F1005.complete

end Seven.GateStar.Bank
