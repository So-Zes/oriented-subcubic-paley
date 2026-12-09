module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs355FSound
public import Draft.Core.GateRowsData.Hubs404FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1878

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs404F.chart Hubs355F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x344801c06026, 0x30070288501b, 0x3156d9a83602, 0x2db441844e16,
   0x344510e05e18, 0x3156199c9834, 0x353a72b89a18, 0x3368d454ea1b,
   0x2e23517c3613, 0x628d42c1206e2f, 0x2de5e2a9145f, 0x3448cb652018]

def area0 : Nat := 0x1ebe08f2ca74ef0d8458d02021ef4eef7ef163c5ad269ffcf128f08b2da75fd0d2418d16d21cf66ff7ff16ac18f36dff01

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x62abf4306c260b, 0x33495a88a228, 0x3558e3507c31, 0x19b3f5b861,
   0x30d5499ca23b, 0x3188034d4c30, 0x66d1c7fbe43601, 0x354512149028,
   0x34e8e395a837, 0x354a03710c5e, 0x34483a6c9a28, 0x600a348934983b]

def area1 : Nat := 0x82262b930c5201a4c0009ef84d297887b898aa5a7992c20016c642b82180001a0c4008e7e49d92140941a8a7bf9e7c4bb

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x69ce26cb347637, 0x2dc4517c5813, 0x2fd692b8dc1e, 0x3298e270d41b,
   0x3478aafcfa38, 0x31571ab1362f, 0x3397838cc631, 0x3208abc4d21b]

def area2 : Nat := 0x10c000000005210c7a18c10c0000148430a82100080828a6a10414f03b60240c3700005140ac89969252c178248001

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,0,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,0,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1878

namespace Seven.GateStar.Bank

theorem r013404355 : AllLabels ⟨0,1,3⟩ ⟨4,0,4⟩ ⟨3,5,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs404F.fits Hubs355F.fits Hubs013N.sound Hubs404F.sound Hubs355F.sound true 2 Joint.F1878.selected Joint.F1878.complete

end Seven.GateStar.Bank
